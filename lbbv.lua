-- Lazy basic block versioning (docs/JIT.md § Block versioning, § Running).
--
-- A version is PE of one block of INTERP under a context. Versions are compiled lazily: an exit is
-- linked to its target version the first time it is taken. The run loop executes native code, and on
-- each exit resolves the target and continues; with fusion on, it also records the path of components
-- (fusion.lua).
--
-- A jit run J holds:
--   program    { nodes, address } (vm.instantiate), live (image.liveness)
--   backend    compiles residual units to native entries (native/backend.lua)
--   versions   node .. "@" .. context key -> entry
--   skeletons  skeleton -> the contexts compiled under it (for generalization)
--   stats      { versions, fusions, transfers }
--   fuse       whether to fuse cycles; dump: print the native code
-- An entry is { version, fn (its native code), component }. A version is { uid, node, ctx, residual,
-- exits }. An exit is { node, ctx } and, for a dynamic exit, `dynamic`: "ip" (the value is the next ip)
-- or { at = place } (the value is a promoted word).
local hir = require "hir"
local vm = require "vm"
local pe = require "pe"
local context = require "context"
local fusion = require "fusion"
local util = require "util"
local alu = require "alu"
local memory = require "memory"

local cat, copy = util.cat, util.copy

local lbbv = {}

function lbbv.new(program, backend, options)
  return { program = program, backend = backend, versions = {}, skeletons = {},
           stats = { versions = 0, fusions = 0, transfers = 0 }, fuse = options.fuse, dump = options.dump }
end

-- PE a block of INTERP under its context. Known control is followed. The version ends at an `if` on an
-- unknown value (two exits; each arm's context keeps what the arm learned), at a promotion of a value
-- not yet known, or at the dispatch point when ip became unknown (a dynamic exit: ip is read at run
-- time). At each, the top stack cells not in memory stay cached in registers.
local function compile_version(J, node, c)
  local nodes, address, live = J.program.nodes, J.program.address, J.program.live
  local S = context.enter(c, vm.ring(c.cached))
  local exits = {}
  local id = node
  while true do
    if S.env.ip.id and id == vm.HEADER then
      local t = context.cached_top(S)
      local moves, ip, facts = context.leave(S, { map = vm.ring(t) }, S.env.ip)
      exits[#exits + 1] = { node = id, ctx = facts(nil, t), dynamic = "ip" }
      for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
      pe.emit(S, { "exit", #exits, ip })
      break
    end
    if id == vm.HEADER then id = assert(address[S.env.ip.const], "invalid dispatch address") end
    local n = nodes[id]
    if n.st.inputs then pe.bind_inputs(S, n.st.inputs) end
    if hir.MEANING[n.op] then pe.data(S, n.st); id = n.next
    elseif n.op == "if" then
      local cv = pe.read(S, n.cond)
      if cv.const ~= nil or cv.base then id = (cv.base or alu.truth(cv.const)) and n.t or n.e
      else
        local ip, t = S.env.ip.const, context.cached_top(S)
        local moves, cond, facts = context.leave(S, { live = live[ip], map = vm.ring(t) }, cv)
        local function arm(truth)                -- what each arm learns is in its context
          local ops, learned, env = S.ops, S.learned, S.env
          S.ops, S.learned, S.env = copy(ops), copy(learned), copy(env)
          pe.learn(S, cv, truth)
          local ctx = facts(ip, t)
          S.ops, S.learned, S.env = ops, learned, env
          return ctx
        end
        local ct, ce = arm(true), arm(false)
        exits[#exits + 1] = { node = n.t, ctx = ct }
        exits[#exits + 1] = { node = n.e, ctx = ce }
        local kind = pe.kind_of(S, cv)
        pe.emit(S, { "if", cond, cat(moves, { { "exit", #exits - 1 } }), cat(moves, { { "exit", #exits } }),
                     after = {}, inputs = kind and { [cond] = kind } })
        break
      end
    elseif n.op == "promote" then
      -- promote a run-time value into the context: the version ends with a dynamic exit carrying it,
      -- and the next version knows it (like `ip` after a return)
      local ip, k = S.env.ip.const, n.st[2]
      local v = pe.read(S, memory.name("M", S.env.M.offset - k))
      if v.base or (v.id and S.env[memory.place(v.id, hir.SHAPE)]) then id = n.next
      else
        local t = context.cached_top(S)
        local moves, x, facts = context.leave(S, { live = live[ip], map = vm.ring(t) }, v)
        local sh = hir.temp()
        pe.emit(S, hir.shape(sh, x))
        exits[#exits + 1] = { node = n.next, ctx = facts(ip, t), dynamic = { at = "S" .. -k .. ">" .. hir.SHAPE } }
        for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
        pe.emit(S, { "exit", #exits, sh })
        break
      end
    elseif n.op == "dispatch" then S.env.ip = pe.read(S, n.st[2]); id = vm.HEADER
    elseif n.op == "loop" or n.op == "block" or n.op == "break" or n.op == "cont" then id = n.next
    elseif n.op == "halt" then pe.emit(S, { "halt", pe.operand(S, pe.read(S, n.st[2])) }); break
    else error("version: " .. n.op) end
  end
  J.stats.versions = J.stats.versions + 1
  return { uid = J.stats.versions, node = node, ctx = c, residual = vm.make_room(S.out), exits = exits }
end

-- A version alone, as its own component.
local function install(J, v)
  local e = { version = v, fn = J.backend({ v.residual }, {})[1] }
  e.component = { members = { e }, exits = v.exits }
  return e
end

-- A block reached under `c` that its generalization `g` serves: put c's state where g has it.
local function adapter(J, node, c, g)
  local S = context.enter(c, vm.ring(c.cached))
  context.leave(S, { live = J.program.live[c.ip], map = vm.ring(g.cached),
                     objects = { refs = g.refs, objects = g.objects } })
  pe.emit(S, { "exit", 1 })
  J.stats.versions = J.stats.versions + 1
  return install(J, { uid = J.stats.versions, node = node, ctx = c, residual = vm.make_room(S.out),
                      exits = { { node = node, ctx = g } } })
end

-- The entry for block `node` under context `c`. Links always point to a stable entry, never to a
-- particular compilation.
function lbbv.entry(J, node, c)
  local k = node .. "@" .. context.key(c)
  if J.versions[k] then return J.versions[k] end
  local sk = context.skeleton(node, c)
  for _, old in ipairs(J.skeletons[sk] or {}) do
    local g = context.generalize(c, old)
    if g then J.versions[k] = adapter(J, node, c, g); return J.versions[k] end
  end
  J.skeletons[sk] = J.skeletons[sk] or {}
  table.insert(J.skeletons[sk], c)
  J.versions[k] = install(J, compile_version(J, node, c))
  return J.versions[k]
end

-- The entry exit `x` leads to when it carries `value`, and whether that link is new. A new exit
-- outcome, not a new vertex, is the unit of graph discovery.
local function resolve(J, x, value)
  if not x.dynamic then
    if x.link then return x.link, false end
    x.link = lbbv.entry(J, x.node, x.ctx)
    return x.link, true
  end
  x.links = x.links or {}
  if x.links[value] then return x.links[value], false end
  local c = copy(x.ctx)
  if x.dynamic == "ip" then c.ip = value
  else                                           -- the promoted word is known in the next block
    c.places = copy(x.ctx.places)
    c.places[x.dynamic.at] = value
  end
  x.links[value] = lbbv.entry(J, x.node, c)
  return x.links[value], true
end

-- Run the program from `entry_ip` with `args` and return its result.
function lbbv.run(J, entry_ip, args)
  local stack = {}
  -- the arguments are in r0 .. r(n-1): the top n cells of the ring
  local target = lbbv.entry(J, vm.HEADER, { ip = entry_ip, cached = #args, known = {}, places = {}, equal = {},
                                            refs = {}, objects = {} })
  if J.fuse then fusion.observe(J, stack, target) end
  while true do
    J.stats.transfers = J.stats.transfers + 1
    local e, value = target.fn()
    if e == 0 then return value end
    local x = target.component.exits[e]
    local next_entry, fresh = resolve(J, x, value)
    if J.fuse and fresh then fusion.observe(J, stack, next_entry) end
    target = next_entry
  end
end

return lbbv
