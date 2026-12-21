-- Lazy basic block versioning (docs/JIT.md § Block versioning, § Running).
--
-- A version is PE of one block of INTERP under a context. Versions are compiled lazily: an exit is
-- linked to its target version the first time it is taken. A static exit is a jump to a stub that
-- returns to Lua; once its target is compiled, the jump goes there, and native code runs from version
-- to version without coming back. When the jump is the last code compiled, the target is compiled in
-- its place: the code that jumped falls through into it. Only stubs, dynamic exits and the end of the
-- program return to the run loop, which resolves the target, fuses any newly closed cycle (fusion.lua),
-- and continues.
local alu = require "alu"
local vm = require "vm"
local pe = require "pe"
local context = require "context"
local fusion = require "fusion"

local lbbv = {}

function lbbv.new(program, backend, options)
  local J = { program = program, backend = backend, versions = {}, skeletons = {}, exits = {},
              stats = { versions = 0, fusions = 0, transfers = 0 }, fuse = options.fuse, dump = options.dump }
  local function frame_base(c)
    local locals = c.locals or (c.ip and program.locals[c.ip]) or 0
    local h = c.ip and program.h[c.ip] or 0
    return locals + (h > vm.NTEMPS and (1 + h - vm.NTEMPS) or 0)
  end
  J.frame_base = frame_base
  function J.compile(bodies, destinations, records, site, bases)
    local entries, sites, placed = backend.compile(bodies, destinations, function(id)
      J.exits[#J.exits + 1] = { x = records[id] }
      return #J.exits
    end, site, function(id, live)
      local c = records[id].ctx
      if not c then return end
      for _, r in pairs(c.regs) do live[r] = true end
      if c.ip and program.live[c.ip] then
        local locals = program.locals[c.ip] or 0
        local bank = program.bank[c.ip]
        for k in pairs(program.live[c.ip]) do
          if not c.regs["S" .. k] and not (bank and bank["L" .. k]) then live["S" .. k] = true end
        end
        for k = locals, frame_base(c) - 1 do live["S" .. k] = true end
      elseif c.locals then
        for k = 0, frame_base(c) - 1 do
          if not c.regs["S" .. k] then live["S" .. k] = true end
        end
      else
        live["*S"] = true
      end
      for _, o in ipairs(c.objects) do
        for _, w in pairs(o.words) do if w.reg then live[w.reg] = true end end
      end
    end, bases)
    for id, s in pairs(sites) do J.exits[id].site = s end
    return entries, placed
  end
  local patched = {}
  function J.link(e, site)
    backend.patch(site, e.at)
    e.incoming[#e.incoming + 1] = site
    patched[site.insn] = site
  end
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

-- PE a single block of INTERP under its context using the shared walker.
local function compile_version(J, node, c)
  local S, exits = context.enter(c), {}
  local dm = fusion.walk(J.program, S, node, c.ip, c.input, exits)
  J.stats.versions = J.stats.versions + 1
  return { uid = J.stats.versions, node = node, ctx = c, exits = exits, dm = dm }, S.out
end

local function install(J, v, residual, site)
  local entries, placed = J.compile({ residual }, {}, v.exits, site, { J.frame_base(v.ctx) })
  local e = { version = v, at = entries[1], incoming = {}, fell = placed }
  e.component = { members = { e } }
  return e, placed
end

-- A block reached under `c` that its generalization `g` serves: put c's state where g has it.
local function adapter(J, node, c, g, site)
  local S = context.enter(c)
  context.leave(S, { live = J.program.live[c.ip], locals = c.locals, bank = J.program.bank[c.ip],
                     h = J.program.h[c.ip], regs = g.regs, program = J.program,
                     objects = { refs = g.refs, objects = g.objects } })
  if #S.out == 0 then return lbbv.entry(J, node, g, site) end
  pe.emit(S, { "exit", 1 })
  J.stats.versions = J.stats.versions + 1
  return install(J, { uid = J.stats.versions, node = node, ctx = c,
                      adapter = true, exits = { { node = node, ctx = g } } }, S.out, site)
end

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
  local v, residual = compile_version(J, node, c)
  e, placed = install(J, v, residual, site)
  J.versions[k] = e
  return e, placed
end

local function flip(J, r)
  local s = r.site
  if not (s and s.flip) or J.backend.last(s) then return end
  for _, id in pairs(s.flip.ids) do if not J.exits[id].site then return end end
  local sites = J.backend.flip(s.flip)
  for id, site in pairs(sites or {}) do J.exits[id].site = site end
end

local function resolve(J, r, value)
  local x = r.x
  if not x.at then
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
  x.links[value] = lbbv.entry(J, x.node, x.at(value))
  return x.links[value], true
end

function lbbv.run(J, entry_ip, args)
  local stack = {}
  local entry_regs = {}
  for r in pairs(vm.arguments(#args)) do entry_regs[r] = r end
  local target = lbbv.entry(J, vm.HEADER, { ip = entry_ip, dest = 0, locals = J.program.locals[entry_ip],
                                            regs = entry_regs, known = {}, places = {}, consts = {},
                                            green = {}, equal = {}, refs = {}, objects = {} })
  if J.fuse then fusion.observe(J, stack, target) end
  while true do
    J.stats.transfers = J.stats.transfers + 1
    local id, value = J.backend.enter(target.at)
    if id == 0 then
      for _, c in ipairs(stack) do c.position = nil end
      return value
    end
    local r = J.exits[id]
    if r.x.hook == "throw" then
      local catch_ip, msg = J.backend.pcall_throw()
      if not catch_ip then
        error("uncaught error: " .. (msg or alu.show(value)), 0)
      end
      target = lbbv.entry(J, vm.HEADER, {
        ip = catch_ip, dest = 0, locals = J.program.locals[catch_ip],
        regs = { r0 = "r0", t0 = "t0" }, known = {}, places = {}, consts = {},
        green = {}, equal = {}, refs = {}, objects = {}
      })
    elseif r.x.hook == "pcall_push" then
      J.backend.pcall_push(r.x.catch_ip)
      target = resolve(J, { x = r.x }, value)
    elseif r.x.hook == "pcall_pop" then
      J.backend.pcall_pop()
      target = resolve(J, { x = r.x }, value)
    else
      local next_entry, fresh = resolve(J, r, value)
      if J.fuse and fresh then fusion.observe(J, stack, next_entry, r.site ~= nil) end
      if r.site then J.link(next_entry, r.site); r.site = nil end
      target = next_entry
    end
  end
end

return lbbv
