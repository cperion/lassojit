-- SCC fusion (docs/JIT.md § Running: incremental strongly connected components,
-- § Fusing a region).
--
-- The run loop (lbbv.lua) records the path of components it walks on a stack. Returning to a component
-- already on the stack makes every component above it part of one cycle: they are contracted into one
-- component, and its members' residual code is composed and fused into one native region. Inside it,
-- edges between members are inlined code or direct jumps; every other exit stays an exit.
local hir = require "hir"
local alu = require "alu"
local vm = require "vm"
local pe = require "pe"
local context = require "context"
local lower = require "lower"

local memory = require "memory"
local cell_of = memory.of

local fusion = {}

-- A dispatch on a value over the keys it has been seen to carry: one equality test per key, in order.
-- On each test's arm the value is that key, which PE knows from there on. `hit(key)` is the code for a
-- key, `miss` the code for any other value.
-- The values dispatched on are ints (return addresses, promoted shapes), so the test is on two ints.
local function dispatch(keys, value, hit, miss)
  table.sort(keys)
  local function from(i)
    if i > #keys then return miss end
    assert(alu.kind(keys[i]) == "int", "a dispatch on a value that is not an int")
    local test = hir.temp()
    local eq = { "bin", "eq", test, value, keys[i], inputs = { [value] = { tag = hir.INT } } }
    return { eq, { "if", test, hit(keys[i]), from(i + 1), after = {} } }
  end
  return from(1)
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

-- A cell name from the entry of an inlined residual, named from the label's entry instead: `dm` and
-- `df` are how far M and F moved on the way.
local function renamed(x, dm, df)
  local b, o = cell_of(x)
  if b == "S" then return "S" .. (o + dm) elseif b == "R" then return "R" .. (o + df) end
  return x
end
-- The operands of a statement that are not names: shape tables, C names and types, texts.
local NOT_NAMES = { kget = { [3] = true }, ffi = { [3] = true, [4] = true }, cstr = { [3] = true },
                    cload = { [3] = true }, cstore = { [2] = true } }
local function renamed_set(set, dm, df)
  if not set then return nil end
  local out = {}
  for x, v in pairs(set) do out[renamed(x, dm, df)] = v end
  return out
end

-- Compile a component into one native region (docs/JIT.md § Fusing a region): one body per label, the
-- members with one edge into them inlined, each body partially evaluated as a whole. Installs an entry
-- for each label.
local function fuse(J, component)
  local members, live = component.members, J.program.live
  local member = {}
  for _, e in ipairs(members) do member[e] = true end
  -- The edges inside the region, into each member: control joins where there are several.
  local into = {}
  for _, e in ipairs(members) do
    for _, x in ipairs(e.version.exits) do
      if x.link and member[x.link] then into[x.link] = (into[x.link] or 0) + 1 end
      for _, t in pairs(x.links or {}) do if member[t] then into[t] = (into[t] or 0) + 1 end end
    end
  end
  local labels, index = {}, {}
  for i, e in ipairs(members) do
    if i == 1 or into[e] ~= 1 then labels[#labels + 1] = e; index[e] = #labels end
  end
  local exits, destinations, bodies = {}, {}, {}
  -- A label is entered with its context's cache: the locals are stack cells, and the ring keeps the
  -- ones nearest the top in registers.
  local function map_of(e) return vm.ring(e.version.ctx.cached) end
  -- An exit's target: its frame and the locals live there, its cache and the fresh objects it follows.
  -- An exit record is a version's exit (ctx), or a transfer to a label (ctx and the label's map).
  local function target(x)
    local c = x.ctx
    return { live = c.ip and live[c.ip] or nil, frame = c.frame, locals = c.ip and J.program.locals[c.ip],
             map = x.map or vm.ring(c.cached), objects = { refs = c.refs, objects = c.objects } }
  end
  -- A version's own exits leave the target's state as its context has it.
  local function arrival(x)
    local c = x.ctx
    return { map = vm.ring(c.cached), refs = c.refs, objects = c.objects }
  end

  -- The composed body: a residual, its exits rewritten against the region, its cells named from the
  -- label's entry. An edge to a label is a transfer; to another member, that member's residual.
  local placed = {}
  local compose
  local function transfer(e, dm, df)
    if index[e] then
      local id = #exits + 1
      exits[id] = { ctx = e.version.ctx, map = map_of(e) }
      destinations[id] = index[e]
      return { { "exit", id } }
    end
    assert(not placed[e], "a member inlined twice")
    placed[e] = true
    return compose(e.version, e.version.residual, dm, df)
  end
  -- The code for a version's exit `x` carrying `value`: a transfer when it goes to a member, a dispatch
  -- over the members a dynamic exit has gone to, the original exit otherwise.
  local function route(x, value, dm, df)
    if x.link and member[x.link] then return transfer(x.link, dm, df) end
    exits[#exits + 1] = x
    local miss = { { "exit", #exits, value } }
    if not x.links then return miss end
    local keys = {}
    for key, e in pairs(x.links) do
      if member[e] then keys[#keys + 1] = key end
    end
    if #keys == 0 then return miss end
    return dispatch(keys, value, function(key) return transfer(x.links[key], dm, df) end, miss)
  end
  compose = function(v, list, dm, df)
    local out = {}
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "exit" then
        local value = st[3] ~= nil and renamed(st[3], dm, df) or nil
        for _, n in ipairs(route(v.exits[st[2]], value, dm, df)) do out[#out + 1] = n end
      elseif op == "if" then
        out[#out + 1] = { op, renamed(st[2], dm, df), compose(v, st[3], dm, df), compose(v, st[4], dm, df),
                          after = renamed_set(st.after, dm, df), inputs = renamed_set(st.inputs, dm, df) }
      elseif op == "loop" or op == "block" then
        out[#out + 1] = { op, compose(v, st[2], dm, df), live = renamed_set(st.live, dm, df),
                          after = renamed_set(st.after, dm, df) }
      else
        local c, skip = {}, NOT_NAMES[op] or {}
        for k, x in pairs(st) do
          if type(k) == "number" and k > 1 and not skip[k] and type(x) == "string" then c[k] = renamed(x, dm, df)
          else c[k] = x end
        end
        c.inputs = renamed_set(st.inputs, dm, df)
        if st.ends then
          c.ends = {}
          for i, x in ipairs(st.ends) do c.ends[i] = renamed(x, dm, df) end
        end
        c.live, c.after = renamed_set(st.live, dm, df), renamed_set(st.after, dm, df)
        if op == "bump" then                      -- M or F moves: what follows counts from there
          if st[2] == "M" then dm = dm + st[3] else df = df + st[3] end
        end
        out[#out + 1] = c
      end
    end
    return out
  end

  for i, e in ipairs(labels) do
    local v = e.version
    placed[e] = true
    -- Placement is decided once, by the PE that produces register code: before it, every exit leaves
    -- its cells in memory.
    local in_memory = context.exits(function(id)
      local t = target(exits[id])
      return { live = t.live, frame = t.frame, locals = t.locals, map = {}, from = arrival(exits[id]),
               objects = { refs = {}, objects = {} } }
    end)
    -- the registers the label's residual reads by name: its context's cache and object words
    local held = {}
    for _, r in pairs(vm.ring(v.ctx.cached)) do held[#held + 1] = r end
    for _, o in ipairs(v.ctx.objects) do for _, w in pairs(o.words) do if w.reg then held[#held + 1] = w.reg end end end
    table.sort(held)
    local residual = pe.unit(member_state(v.ctx, vm.ring(v.ctx.cached), held), compose(v, v.residual, 0, 0),
                             in_memory)
    -- Relowered, the residual is a program again. Its cells and registers keep their names; its other
    -- variables must not meet INTERP's own. Its operand stack starts above the stack cells it names.
    local names, cells = {}, {}
    local function slot(s)
      if cell_of(s) or s:match("^r%d+$") then return s end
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
    -- The label's cached cells arrive in their registers. The residual reads its context's cache by
    -- register name: those registers hold live values until their last read.
    local read = {}
    local function reads(l)
      for _, x in ipairs(l) do if type(x) == "table" then reads(x) elseif type(x) == "string" then read[x] = true end end
    end
    reads(lir)
    local cached = {}
    for _, r in ipairs(held) do if read[r] then cached[#cached + 1] = r end end
    local to_targets = context.exits(function(id) return target(exits[id]) end)
    bodies[i] = vm.make_room(pe.unit(member_state(v.ctx, map_of(e), cached, base), body, to_targets))
  end
  for _, e in ipairs(members) do assert(placed[e], "a member of the region is not in its code") end
  J.stats.fusions = J.stats.fusions + 1
  if J.dump then
    local ids = {}
    for i, e in ipairs(labels) do ids[i] = e.version.uid end
    print(("-- fusion #%d: SCC of %d versions, labels [%s]"):format(J.stats.fusions, #members, table.concat(ids, ", ")))
  end
  -- Each label's entry from outside.
  local n = #labels
  for i, e in ipairs(labels) do
    exits[#exits + 1] = { ctx = e.version.ctx, map = map_of(e) }
    destinations[#exits] = i
    bodies[n + i] = { { "exit", #exits } }
  end
  -- Every label is entered at its new entry, by the run loop and by the jumps already linked to it. An
  -- inlined member keeps its own code for entries from outside the region.
  local entries = J.compile(bodies, destinations, exits)
  for i, e in ipairs(labels) do J.move(e, entries[n + i]) end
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
