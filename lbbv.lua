-- Lazy basic block versioning (docs/JIT.md § Block versioning, § Running).
--
-- A version is PE of one block of INTERP under a context. Versions are compiled lazily: an exit is
-- linked to its target version the first time it is taken. A static exit is a jump to a stub that
-- returns to Lua; once its target is compiled, the jump goes there, and native code runs from version
-- to version without coming back. When the jump is the last code compiled, the target is compiled in
-- its place: the code that jumped falls through into it. Only stubs, dynamic exits and the end of the
-- program return to the run loop, which resolves the target and continues; with fusion on, it also
-- records the path of components (fusion.lua).
--
-- A jit run J holds:
--   program    { nodes, address } (vm.instantiate), live (image.liveness)
--   backend    compiles residual units into the code arena (native/backend.lua)
--   versions   node .. "@" .. context key -> entry
--   skeletons  skeleton -> the contexts compiled under it (for generalization)
--   exits      the exits of all compiled code, by the id native code returns: { x = the exit,
--              site = its jump while it still goes to its stub }
--   stats      { versions, fusions, transfers }
--   fuse       whether to fuse cycles; hot: after how many runs; dump: print the native code
-- An entry is { version, at (where its native code starts), component, incoming (the sites linked to
-- it), fell (whether code falls into it) }. A version is { uid, node, ctx, residual, exits }. An exit is { node, ctx } and, for a dynamic exit, `dynamic`: "ip" (the value is the
-- next ip), { at = place } (the value is a promoted word) or { cell = name } (a promoted value).
local hir = require "hir"
local vm = require "vm"
local pe = require "pe"
local context = require "context"
local fusion = require "fusion"
local util = require "util"
local alu = require "alu"

local cat, copy = util.cat, util.copy

local lbbv = {}

-- How many times a cycle of versions runs before it is fused, unless options.hot says otherwise.
lbbv.HOT = 512

function lbbv.new(program, backend, options)
  local J = { program = program, backend = backend, versions = {}, skeletons = {}, exits = {},
              stats = { versions = 0, fusions = 0, transfers = 0 }, fuse = options.fuse, dump = options.dump,
              hot = options.hot or lbbv.HOT }
  -- Compile units into native code, the code jumping to `site` continuing into them if it can.
  -- `records[id]` is the exit that exit `id` of the units takes. Returns their offsets, and whether
  -- they were placed at the site.
  function J.compile(bodies, destinations, records, site)
    local entries, sites, placed = backend.compile(bodies, destinations, function(id)
      J.exits[#J.exits + 1] = { x = records[id] }
      return #J.exits
    end, site)
    for id, s in pairs(sites) do J.exits[id].site = s end
    return entries, placed
  end
  -- Link a site to entry e: its jump goes there, and goes again wherever e's code moves.
  local patched = {}                             -- a linked site, by where its jump starts
  function J.link(e, site)
    backend.patch(site, e.at)
    e.incoming[#e.incoming + 1] = site
    patched[site.insn] = site
  end
  -- Entry e's code is now at `to` (a fused region): its linked sites go there, and the code that falls
  -- into its old code does too, through a jump written there. A linked jump that jump covers is dead
  -- code, never to be patched again.
  function J.move(e, to)
    for _, s in ipairs(e.incoming) do if not s.dead then backend.patch(s, to) end end
    if e.fell then
      for k = 0, 4 do if patched[e.at + k] then patched[e.at + k].dead = true end end
      backend.redirect(e.at, to)
    end
    e.at = to
  end
  return J
end

-- PE a block of INTERP under its context. Known control is followed. The version ends at an `if` on an
-- unknown value (two exits; each arm's context keeps what the arm learned), at a promotion of a value
-- not yet known, or at the dispatch point when ip became unknown (a dynamic exit: ip is read at run
-- time). At each, the top stack cells not in memory stay cached in registers.
local function compile_version(J, node, c)
  local nodes, address, live = J.program.nodes, J.program.address, J.program.live
  local S = context.enter(c, vm.ring(c.cached))
  -- an exit's target at instruction ip: its frame's depth (D, which each instruction sets) and locals
  local function target(ip, map)
    return { live = live[ip], frame = S.env.D and S.env.D.const, locals = J.program.locals[ip], map = map }
  end
  local exits = {}
  local id = node
  while true do
    if S.env.ip.id and id == vm.HEADER then
      local t = context.cached_top(S)
      local moves, ip, facts = context.leave(S, { map = vm.ring(t) }, S.env.ip)
      -- where it returns to is known when it is taken: the facts are then of that instruction's frame
      local P = J.program
      local ctx, project = facts(S, nil, t)
      exits[#exits + 1] = { node = id, ctx = ctx, dynamic = "ip", at = function(to)
        return project(to, { frame = P.depth[to], locals = P.locals[to], live = P.live[to] })
      end }
      for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
      pe.emit(S, { "exit", #exits, ip })
      break
    end
    if id == vm.HEADER then id = assert(address[S.env.ip.const], "invalid dispatch address") end
    local n = nodes[id]
    if n.st.inputs then pe.bind_inputs(S, n.st.inputs) end
    local promoted = n.op == "promote" and pe.promotion(S, n.st)
    if promoted then
      -- promote a run-time word into the context: the version ends with a dynamic exit carrying it,
      -- and the next version, which starts at this statement, knows it (like `ip` after a return)
      -- (a promoted value goes the same way, and is the constant of its cell there)
      local ip, k = S.env.ip.const, -n.st[3][2]
      local t = context.cached_top(S)
      local moves, x, facts = context.leave(S, target(ip, vm.ring(t)), promoted)
      local carried, dynamic = x, { cell = "S" .. -k }
      if n.st[4] ~= nil then
        carried, dynamic = hir.temp(), { at = "S" .. -k .. ">" .. n.st[4] }
        pe.emit(S, { "load", carried, x, n.st[4] })
      end
      exits[#exits + 1] = { node = id, ctx = facts(S, ip, t), dynamic = dynamic }
      for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
      pe.emit(S, { "exit", #exits, carried })
      break
    elseif hir.MEANING[n.op] then pe.data(S, n.st); id = n.next
    elseif n.op == "if" then
      local cv = pe.read(S, n.cond)
      if cv.const ~= nil or cv.base then id = (cv.base or alu.truth(cv.const)) and n.t or n.e
      else
        local ip, t = S.env.ip.const, context.cached_top(S)
        local moves, cond, facts = context.leave(S, target(ip, vm.ring(t)), cv)
        local function arm(truth)                -- what each arm learns is in its context
          local path = pe.fork(S)
          pe.learn(path, cv, truth)
          return facts(path, ip, t)
        end
        local ct, ce = arm(true), arm(false)
        exits[#exits + 1] = { node = n.t, ctx = ct }
        exits[#exits + 1] = { node = n.e, ctx = ce }
        local kind = pe.kind_of(S, cv)
        pe.emit(S, { "if", cond, cat(moves, { { "exit", #exits - 1 } }), cat(moves, { { "exit", #exits } }),
                     after = {}, inputs = kind and { [cond] = kind } })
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

-- A version alone, as its own component, placed at `site` if it can be.
local function install(J, v, site)
  local entries, placed = J.compile({ v.residual }, {}, v.exits, site)
  local e = { version = v, at = entries[1], incoming = {}, fell = placed }
  e.component = { members = { e } }
  return e, placed
end

-- A block reached under `c` that its generalization `g` serves: put c's state where g has it.
local function adapter(J, node, c, g, site)
  local S = context.enter(c, vm.ring(c.cached))
  context.leave(S, { live = J.program.live[c.ip], frame = c.frame, locals = J.program.locals[c.ip],
                     map = vm.ring(g.cached),
                     objects = { refs = g.refs, objects = g.objects } })
  pe.emit(S, { "exit", 1 })
  J.stats.versions = J.stats.versions + 1
  return install(J, { uid = J.stats.versions, node = node, ctx = c, residual = vm.make_room(S.out),
                      exits = { { node = node, ctx = g } } }, site)
end

-- The entry for block `node` under context `c`, and whether it was compiled at `site` (the jump that
-- reached it, or nil). Links always point to a stable entry, never to a particular compilation.
function lbbv.entry(J, node, c, site)
  local k = node .. "@" .. context.key(c)
  if J.versions[k] then return J.versions[k], false end
  local sk = context.skeleton(node, c)
  local e, placed
  for _, old in ipairs(J.skeletons[sk] or {}) do
    local g = context.generalize(c, old)
    if g then
      e, placed = adapter(J, node, c, g, site)
      J.versions[k] = e
      return e, placed
    end
  end
  J.skeletons[sk] = J.skeletons[sk] or {}
  table.insert(J.skeletons[sk], c)
  e, placed = install(J, compile_version(J, node, c), site)
  J.versions[k] = e
  return e, placed
end

-- Before compiling the target of record `r`: when its jump is not the last code but ends one arm of
-- the `if` that is, and the other arm is not linked yet either, lay that `if` out the other way round,
-- so that the target can be compiled where the jump is.
local function flip(J, r)
  local s = r.site
  if not (s and s.flip) or J.backend.last(s) then return end
  for _, id in pairs(s.flip.ids) do if not J.exits[id].site then return end end
  local sites = J.backend.flip(s.flip)
  for id, site in pairs(sites or {}) do J.exits[id].site = site end
end

-- The entry exit record `r` leads to when it carries `value`, and whether that link is new. A new
-- exit outcome, not a new vertex, is the unit of graph discovery. When the target is compiled right
-- where the exit's jump was, that jump is gone; otherwise the jump is linked by the run loop.
local function resolve(J, r, value)
  local x = r.x
  if not x.dynamic then
    local fresh, placed = not x.link, false
    if fresh then
      if not J.versions[x.node .. "@" .. context.key(x.ctx)] then flip(J, r) end
      x.link, placed = lbbv.entry(J, x.node, x.ctx, r.site)
    end
    if placed then r.site = nil end
    return x.link, fresh
  end
  x.links = x.links or {}
  if x.links[value] then return x.links[value], false end
  local c = copy(x.ctx)
  if x.dynamic == "ip" then c = x.at(value)
  elseif x.dynamic.cell then                     -- the promoted value is its cell's in the next block
    c.consts = copy(x.ctx.consts)
    c.consts[x.dynamic.cell] = value
  else                                           -- the promoted word is known in the next block
    c.places = copy(x.ctx.places)
    c.places[x.dynamic.at] = value
  end
  x.links[value] = lbbv.entry(J, x.node, c)
  return x.links[value], true
end

-- Run the program from `entry_ip` with `args` and return its result.
--
-- A cycle of versions is fused once it has run `J.hot` times. Until then its component is pending: the
-- jumps into it stay on their stubs, so each time one is taken it comes back here and counts. Once it is
-- fused, the next time each is taken it is linked to the fused code.
function lbbv.run(J, entry_ip, args)
  local stack = {}
  -- the arguments are in r0 .. r(n-1): the top n cells of the ring
  local target = lbbv.entry(J, vm.HEADER, { ip = entry_ip, cached = #args, known = {}, places = {}, consts = {}, equal = {},
                                            refs = {}, objects = {} })
  if J.fuse then fusion.observe(J, stack, target) end
  while true do
    J.stats.transfers = J.stats.transfers + 1
    local id, value = J.backend.enter(target.at)
    if id == 0 then return value end
    local r = J.exits[id]
    local next_entry, fresh = resolve(J, r, value)
    if J.fuse and fresh then fusion.observe(J, stack, next_entry) end
    local c = next_entry.component
    if c.pending then
      c.heat = c.heat + 1
      if c.heat >= J.hot then fusion.fuse(J, c) end
    end
    if r.site and not c.pending then J.link(next_entry, r.site); r.site = nil end
    target = next_entry
  end
end

return lbbv
