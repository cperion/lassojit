-- SCC fusion (docs/JIT.md § Running: incremental strongly connected components,
-- § Fusing a region).
--
-- The run loop (lbbv.lua) records the path of components it walks on a stack. Returning to a component
-- already on the stack makes every component above it part of one cycle: they are contracted into one
-- component, and its members' residual code is fused into one native region. Inside it, edges between
-- members are direct jumps; every other exit stays an exit.
local hir = require "hir"
local vm = require "vm"
local pe = require "pe"
local context = require "context"
local lower = require "lower"

local memory = require "memory"
local cell_of = memory.of

local fusion = {}

-- A Patricia split on nonnegative integer keys: skip the common high bits; only the highest
-- differing bit separates these keys. A leaf still tests equality, since an unseen key may take
-- exactly the same branches. `hit(key)` is the code for a key, `miss` the code for any other value.
local function dispatch(keys, value, hit, miss)
  table.sort(keys)
  local function branch(lo, hi)
    local test = hir.temp()
    if lo == hi then
      return { { "bin", "eq", test, value, keys[lo] },
               { "if", test, hit(keys[lo]), miss, after = {} } }
    end
    local diff, bit = keys[lo] ~ keys[hi], 1
    while diff > 1 do diff, bit = diff >> 1, bit << 1 end
    local split = keys[hi] & -bit
    local mid = lo + 1
    while keys[mid] < split do mid = mid + 1 end
    return { { "bin", "lt", test, value, split },
             { "if", test, branch(lo, mid - 1), branch(mid, hi), after = {} } }
  end
  return branch(1, #keys)
end

-- The PE state a fused member starts in: its context, its cache `map`, the registers its residual
-- reads by name (`entry`), and where its own operand stack starts above M (`base`).
local function member_state(ctx, map, entry, base)
  local S = context.enter(ctx, map)
  S.stack_base = base or 0
  if base then S.env.M = { base = "M", offset = base } end
  for _, r in ipairs(entry) do
    if S.holder[r] then S.env[r] = { id = S.holder[r] } else pe.bind(S, r) end
  end
  return S
end

-- Compile a component's members into one native region and install an entry for each.
local function fuse(J, component)
  local members, live = component.members, J.program.live
  local index, exits, destinations, bodies = {}, {}, {}, {}
  for i, e in ipairs(members) do index[e] = i end
  -- Inside the region, the locals its members write (the values carried around its cycles) stay cached
  -- in the registers the data stack leaves free, but one: a result needs a register. Read-only locals
  -- stay in memory, where reading them costs no more than reading a register.
  local written = {}
  local function writes(list)
    for _, st in ipairs(list) do
      for _, d in ipairs(hir.defs(st)) do if cell_of(d) == "L" then written[d] = true end end
      if st[1] == "if" then writes(st[3]); writes(st[4]) end
    end
  end
  for _, e in ipairs(members) do writes(e.version.residual) end
  local maps = {}
  for i, e in ipairs(members) do
    local ctx = e.version.ctx
    -- the cached stack cells, the next push (S0) and the object words keep their registers
    local map, used = vm.ring(ctx.cached), { ["r" .. ctx.cached % vm.NREGS] = true }
    for _, r in pairs(map) do used[r] = true end
    for _, o in ipairs(ctx.objects) do for _, w in pairs(o.words) do if w.reg then used[w.reg] = true end end end
    local free = {}
    for _, r in ipairs(vm.REGS) do if not used[r] then free[#free + 1] = r end end
    for k = 0, vm.NLOC - 1 do
      local c = "L" .. k
      if written[c] and (not live[ctx.ip] or live[ctx.ip][k]) and #free > 0 then
        map[c] = table.remove(free, 1)
      end
    end
    maps[i] = map
  end
  -- An exit's target: the frame cells live there, its cache and the fresh objects it follows. An exit
  -- record is a version's exit (ctx), or a transfer to a member (ctx and the member's region map).
  local function target(x)
    local c = x.ctx
    return { live = c.ip and live[c.ip] or nil, map = x.map or vm.ring(c.cached),
             objects = { refs = c.refs, objects = c.objects } }
  end
  -- A version's own exits leave the target's state as its context has it.
  local function arrival(x)
    local c = x.ctx
    return { map = vm.ring(c.cached), refs = c.refs, objects = c.objects }
  end
  local function transfer(e)
    local id = #exits + 1
    exits[id] = { ctx = e.version.ctx, map = maps[index[e]] }
    destinations[id] = assert(index[e])
    return { { "exit", id } }
  end
  -- The code for a version's exit `x` carrying `value`: a transfer when it goes to a member, a Patricia
  -- dispatch over the members a dynamic exit has gone to, the original exit otherwise.
  local function route(x, value)
    if x.link and index[x.link] then return transfer(x.link) end
    exits[#exits + 1] = x
    local miss = { { "exit", #exits, value } }
    if not x.links then return miss end
    local keys = {}
    for key, e in pairs(x.links) do
      if index[e] then keys[#keys + 1] = key end
    end
    if #keys == 0 then return miss end
    return dispatch(keys, value, function(key) return transfer(x.links[key]) end, miss)
  end
  local function rewrite(v, list)
    local out = {}
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "exit" then
        for _, n in ipairs(route(v.exits[st[2]], st[3])) do out[#out + 1] = n end
      elseif op == "if" then
        out[#out + 1] = { op, st[2], rewrite(v, st[3]), rewrite(v, st[4]), after = st.after, inputs = st.inputs }
      elseif op == "loop" or op == "block" then
        out[#out + 1] = { op, rewrite(v, st[2]), live = st.live, after = st.after }
      else out[#out + 1] = st end
    end
    return out
  end

  for i, e in ipairs(members) do
    local v = e.version
    -- Placement is decided once, by the PE that produces register code: before it, every exit leaves
    -- its cells in memory.
    local in_memory = context.exits(function(id)
      return { live = target(exits[id]).live, map = {}, from = arrival(exits[id]),
               objects = { refs = {}, objects = {} } }
    end)
    -- the registers the version's residual reads by name: its context's cache and object words
    local held = {}
    for _, r in pairs(vm.ring(v.ctx.cached)) do held[#held + 1] = r end
    for _, o in ipairs(v.ctx.objects) do for _, w in pairs(o.words) do if w.reg then held[#held + 1] = w.reg end end end
    table.sort(held)
    local residual = pe.unit(member_state(v.ctx, vm.ring(v.ctx.cached), held), rewrite(v, v.residual), in_memory)
    -- Relowered, the residual is a program again. Its cells and registers keep their names; its other
    -- variables must not meet INTERP's own. Its operand stack starts above the stack cells it names.
    local names, cells = {}, {}
    local function slot(s)
      if memory.is(s) or s:match("^r%d+$") then return s end
      names[s] = names[s] or hir.temp()
      return names[s]
    end
    local base = 0
    local function scan(l)
      for _, x in ipairs(l) do
        if type(x) == "table" then scan(x)
        elseif cell_of(x) then
          cells[#cells + 1] = x
          local b, o = cell_of(x)
          if b == "S" and o >= base then base = o + 1 end
        end
      end
    end
    scan(residual)
    local lir = lower(residual, slot, function() return cells end)
    local body = vm.INTERP(lir)
    -- The member's cached cells arrive in their registers. The residual reads its context's cache by
    -- register name: those registers hold live values until their last read.
    local read = {}
    local function reads(l)
      for _, x in ipairs(l) do if type(x) == "table" then reads(x) elseif type(x) == "string" then read[x] = true end end
    end
    reads(lir)
    local cached = {}
    for _, r in ipairs(held) do if read[r] then cached[#cached + 1] = r end end
    local to_targets = context.exits(function(id) return target(exits[id]) end)
    bodies[i] = vm.make_room(pe.unit(member_state(v.ctx, maps[i], cached, base), body, to_targets))
  end
  J.stats.fusions = J.stats.fusions + 1
  if J.dump then
    local ids = {}
    for i, e in ipairs(members) do ids[i] = e.version.uid end
    print(("-- fusion #%d: SCC [%s]"):format(J.stats.fusions, table.concat(ids, ", ")))
  end
  -- Entered from outside, a member first fills the cells its region caches.
  local n = #members
  for i, e in ipairs(members) do
    local entry = {}
    for c, r in pairs(maps[i]) do if cell_of(c) == "L" then entry[#entry + 1] = { "mov", r, c } end end
    exits[#exits + 1] = { ctx = e.version.ctx, map = maps[i] }
    destinations[#exits] = i
    entry[#entry + 1] = { "exit", #exits }
    bodies[n + i] = entry
  end
  -- Every member is entered at its new entry, by the run loop and by the jumps already linked to it.
  local entries = J.compile(bodies, destinations, exits)
  for i, e in ipairs(members) do J.move(e, entries[n + i]) end
end

-- A newly reached entry. The graph is the history of one walk, so its condensation is exactly the
-- stack: every component on it reaches the top, and returning to a component on it proves the suffix
-- can reach its start. That suffix is contracted into one component, to be fused once it runs hot. No
-- traversal of the graph is needed.
function fusion.observe(J, stack, entry)
  local c = entry.component
  if not c.position then
    c.position = #stack + 1
    stack[c.position] = c
    return
  end
  for i = c.position + 1, #stack do
    for _, member in ipairs(stack[i].members) do
      member.component = c
      c.members[#c.members + 1] = member
    end
    stack[i] = nil
  end
  -- it is fused once it has run hot (lbbv.run)
  if not c.pending then c.pending, c.heat = true, 0 end
end

-- Fuse a pending component.
function fusion.fuse(J, c)
  c.pending = nil
  fuse(J, c)
end

return fusion
