-- Contexts and boundaries (docs/JIT.md § Data, § Memory, § Generalization).
--
-- A context is what is known at the entry of a block:
--   ip       the LIR instruction the block starts at (nil when only known at run time)
--   frame    how many cells below M belong to the running function's frame: its locals and operands
--            (nil when only known at run time)
--   map      live frame names to their block's typed register homes
--   input    exact dispatch value supplied to the resuming operation, when present
--   known    proofs over cells, virtual words and the contents of named memory places:
--            { key = "(lt cS-3 k2)", tree = ..., value = 1 }. A tree is { cell = name },
--            { const = k } or { op = op, prim = primitive, args = { trees } }.
--   places   the words known through the pointers cells hold: "S-2>-2" (word -2 of the object in S-2),
--            "S-2>@S-1" (the word at the index in S-1) -> a constant, or "=<cell>" (that cell's value)
--   consts   cells holding a constant: cell -> the constant (a promoted word, a value an arm learned)
--   green    the green cells: cell -> true. A green cell's constant is knowledge: versions of a block
--            that differ in it are never generalized into one (`promote dst x`, hir.lua).
--   equal    cells holding the same value: cell -> the first cell holding it
--   refs     cell -> the fresh object it holds (a number into `objects`)
--   objects  the fresh objects the block follows: { size, words = offset -> word }; a word is
--            { const = k }, { reg = register }, { cell = name } (that cell's value), or { object = n }
-- Cell names count from the entry fp. Facts are kept for the cells of the running
-- frame only (or the top NREGS cells when the frame is not known): never for a caller's cells, so a
-- function's versions do not depend on where it is called from, and a context stays bounded.
--
-- `enter` builds the PE state a block starts in; `leave` ends a unit at an exit: it puts the live
-- state where the target expects it and says what the target knows.
local hir = require "hir"
local vm = require "vm"
local pe = require "pe"
local alu = require "alu"

local memory = require "memory"
local cell_of = memory.of
local NREGS = vm.NREGS

local context = {}

---------------------------------------------------------------------------------------------------------
-- Keys
---------------------------------------------------------------------------------------------------------
local function word_key(w)
  return w.const ~= nil and "k" .. hir.lit(w.const) or w.reg or w.cell and "c" .. w.cell or "#" .. w.object
end
local function objects_key(refs, objects, word)
  local f = {}
  for c, n in pairs(refs) do f[#f + 1] = c .. "=#" .. n end
  for n, o in ipairs(objects) do
    local w = {}
    for off, x in pairs(o.words) do local k = word(x); if k then w[#w + 1] = off .. ":" .. k end end
    table.sort(w)
    f[#f + 1] = "#" .. n .. "[" .. o.size .. "]" .. table.concat(w, ";")
  end
  table.sort(f)
  return table.concat(f, ",")
end
local function tree_key(t, shape)
  if t.cell then
    -- An array index is a literal too. Visiting successive elements must
    -- not give the loop a different skeleton at every iteration.
    return "c" .. (shape and t.cell:gsub(">%d+$", ">k") or t.cell)
  end
  if t.const ~= nil then return shape and "k" or "k" .. hir.lit(t.const) end
  local a = {}
  for _, x in ipairs(t.args) do a[#a + 1] = tree_key(x, shape) end
  local head = t.prim and t.op .. " " .. t.prim or t.op
  return "(" .. head .. " " .. table.concat(a, " ") .. ")"
end
local offsets = require("util").sorted_keys
local function entry_key(c)
  local bank = {}
  for _, s in ipairs(offsets(c.map)) do bank[#bank + 1] = s .. "=" .. c.map[s] end
  return c.ip .. ":" .. (c.frame or "") .. ":" .. table.concat(bank, ",") .. ":"
      .. (c.input ~= nil and hir.lit(c.input) or "") .. ":"
end

-- The identity of a context: versions of a block are keyed by it.
function context.key(c)
  local f = {}
  for _, e in ipairs(c.known) do f[#f + 1] = e.key .. "=" .. hir.lit(e.value) end
  for s, x in pairs(c.places) do f[#f + 1] = s .. "=" .. (alu.is(x) and hir.lit(x) or x) end
  for s, x in pairs(c.consts) do f[#f + 1] = s .. ":=" .. hir.lit(x) end
  for s in pairs(c.green or {}) do f[#f + 1] = "green " .. s end
  for s, x in pairs(c.equal) do f[#f + 1] = s .. "==" .. x end
  table.sort(f)
  return entry_key(c) .. table.concat(f, ",") .. "|"
      .. objects_key(c.refs, c.objects, word_key)
end

-- Compare visits without incidental constants. Dispatch inputs and green values stay exact.
function context.skeleton(node, c)
  local f, seen = {}, {}
  for _, e in ipairs(c.known) do                 -- (lt k1 cS-6) and (lt k2 cS-6) are one shape of fact
    local k = tree_key(e.tree, true) .. "=" .. hir.lit(e.value)
    if not seen[k] then seen[k] = true; f[#f + 1] = k end
  end
  for x, rep in pairs(c.equal) do f[#f + 1] = x .. "==" .. rep end
  for s in pairs(c.green or {}) do                -- a green cell's constant is not generalized
    f[#f + 1] = "green " .. s .. (c.consts[s] ~= nil and ":=" .. hir.lit(c.consts[s]) or "")
  end
  -- The frame names roots. A chain growing behind one is not a new block.
  for cell, id in pairs(c.refs) do f[#f + 1] = cell .. "#[" .. c.objects[id].size .. "]" end
  table.sort(f)
  return node .. "@" .. entry_key(c) .. table.concat(f, ",")
end

---------------------------------------------------------------------------------------------------------
-- Entering a block
---------------------------------------------------------------------------------------------------------
-- Allocate identities before filling words, including shared children and cycles.
local function rebuild(S, refs, objects, cellname, word)
  local ids = {}
  for n, o in ipairs(objects) do ids[n] = pe.new_object(S, o.size) end
  for c, n in pairs(refs) do S.env[cellname(c)] = { base = ids[n], offset = 0 } end
  for n, o in ipairs(objects) do
    local h = S.heap[ids[n]]
    for _, off in ipairs(offsets(o.words)) do
      local w = o.words[off]
      h.words[off] = w.object and { base = ids[w.object], offset = 0 } or word(w, n, off)
    end
  end
end

function context.enter(c)
  local map = c.map
  local S = pe.new_state()
  S.env = { M = { base = "M", offset = 0 }, M0 = { base = "M", offset = 0 } }
  local members = {}
  for x, rep in pairs(c.equal) do members[rep] = members[rep] or { rep }; table.insert(members[rep], x) end
  local function val(name)                       -- a cell's value: one value for all equal cells
    local v = S.env[name]
    if v then return v end
    local rep = c.equal[name] or name
    local id = pe.new_value(S)
    for _, x in ipairs(members[rep] or { rep }) do
      pe.hold(S, map[x] or x, id)
      S.env[x] = { id = id }
    end
    return S.env[name]
  end
  for name in pairs(map) do if cell_of(name) then val(name) end end
  local words = {}                               -- virtual words and the contents of named places
  rebuild(S, c.refs, c.objects, function(name) return name end, function(w, n, off)
    if w.const ~= nil then return { const = w.const } end
    if w.cell then return val(w.cell) end
    local v = { id = pe.new_value(S, w.reg) }
    words["#" .. n .. ":" .. off] = v
    return v
  end)
  local function place(at, v)
    local name, o = at:match("^(.-)>(.+)$")
    local off = tonumber(o) or "@" .. val(o:sub(2)).id
    local id = val(name).id
    S.places[id] = S.places[id] or {}
    S.places[id][off] = v
  end
  for at, x in pairs(c.places) do place(at, alu.is(x) and { const = x } or val(x:sub(2))) end
  local function value(t)
    if t.const ~= nil then return { const = t.const } end
    if t.cell then
      local name = t.cell
      if words[name] then return words[name] end
      if not name:find(">", 1, true) then return val(name) end
      -- A proof names the contents, not a copy in a register or stack cell.
      local v = { id = pe.new_value(S) }
      place(name, v)
      words[name] = v
      return v
    end
    local a, b = value(t.args[1]), t.args[2] and value(t.args[2])
    return { id = pe.operation(S, t.op, t.prim, a, b) }
  end
  for _, e in ipairs(c.known) do S.learned[value(e.tree).id] = e.value end
  -- Entry constants describe the words already in the incoming layout.
  for name, k in pairs(c.consts) do S.learned[val(name).id] = k end
  for name in pairs(c.green or {}) do S.green[name] = true end
  return S
end

-- Virtual words use the word homes not occupied by block parameters.
-- A graph touching an escaped object must be materialized together.
local function place_objects(order, graph, map, escapes)
  local nextreg, regs, adjacent = 1, {}, {}
  local used, bank = {}, {}
  for _, r in pairs(map) do used[r] = true end
  for _, r in ipairs(vm.REGS) do if not used[r] then bank[#bank + 1] = r end end
  for _, id in ipairs(order) do adjacent[id], regs[id] = {}, {} end
  for _, id in ipairs(order) do
    local first = nextreg
    for _, off in ipairs(offsets(graph[id])) do
      local w = graph[id][off]
      if w.object then
        adjacent[id][w.object], adjacent[w.object][id] = true, true
      elseif w.reg then
        regs[id][off] = bank[nextreg]
        nextreg = nextreg + 1
      end
    end
    if nextreg > #bank + 1 or escapes[id] then escapes[id], nextreg = true, first end
  end
  local function escape(id)
    if not regs[id] then return end
    regs[id], escapes[id] = nil, true
    for other in pairs(adjacent[id]) do escape(other) end
  end
  for _, id in ipairs(order) do if escapes[id] then escape(id) end end
  return regs
end

local VALUE = " value"                           -- the exit's value, held like a variable while cells move

-- At an exit only the target's live state remains, where the target expects it: the cells at their
-- homes (`map`, by the target's names; chosen here when there is none), the other live cells in memory, the fresh objects
-- it follows with their words in registers, and fp moved to where the target counts its cells
-- from. `target` is { live, frame, locals, map, objects, from }:
--   frame    the target's frame depth (nil: not known, every cell below M is live), and
--   locals   how many locals its function has, and
--   live     which of them are live at the target (nil: all of them); the operands are
--   map      target cell -> register: the target's homes (nil: this exit chooses them)
--   objects  the target's { refs, objects } when it has them; otherwise a live fresh object stays fresh
--            if its words fit in the registers the cache leaves, but one, and escapes if not
--   from     where the target's state is on arrival, as a context says it, for residual code that left
--            it there
--   program  the program (its depth, locals and live at each ip), to know which callers' cells are dead
-- `value` is one more value the exit carries. Returns the statements moving fp (the last before
-- the exit), the operand for `value`, `facts(S, ip [, at])` for the target's context, and
-- `live(cell)` for the target's implicit reads in the source unit's coordinates.
function context.leave(S, target, value)
  local live_at, map, from, objects = target.live, target.map, target.from, target.objects
  local frame, locals = target.frame, target.locals
  local dm = S.env.M.offset - (S.stack_base or 0)
  local function here(tc) local _, o = cell_of(tc); return "S" .. (o + dm) end
  local function there(c)
    local b, o = cell_of(c)
    if b then return "S" .. (o - dm) end
  end
  if from then
    for tc, r in pairs(from.map) do S.env[here(tc)] = pe.read(S, r) end
    rebuild(S, from.refs, from.objects, here, function(w)
      if w.const ~= nil then return { const = w.const } end
      if w.reg then return pe.read(S, from.slot(w.reg)) end
      return pe.read(S, here(w.cell))
    end)
  end
  -- p counts from the target's M: its frame (`at`: { frame, locals, live }) is -frame .. -1, its locals
  -- first, then its operands
  local function frame_live(p, at)
    if p >= 0 then return false end              -- above the stack
    if not at.frame then return true end
    local k = p + at.frame
    if k < 0 then return not (at.dead and at.dead[p]) end   -- a caller's cell
    if k >= at.locals then return true end       -- an operand
    return not at.live or at.live[k] == true
  end
  -- The word below the callee is the caller's result slot, currently holding its return IP. When
  -- that return address is known, so is what the caller still reads: its locals not live there are dead.
  -- And so on down, while the next return address is known.
  local dead
  if target.program and frame then
    local P, base = target.program, -frame
    dead = {}
    while true do
      local r = S.env[here("S" .. (base - 1))]
      local ip = r and pe.refine(S, r).const
      local d = ip and P.depth[ip]
      if not d then break end
      base = base - d -- caller's depth includes the result slot
      for k = 0, math.min(d - 1, P.locals[ip]) - 1 do
        if not (P.live[ip] and P.live[ip][k]) then dead[base + k] = true end
      end
    end
  end
  local target_at = { frame = frame, locals = locals, live = live_at, dead = dead }
  local function live(c)
    local b, o = cell_of(c)
    return b == "S" and frame_live(o - dm, target_at)
  end

  -- The fresh objects live cells hold, numbered in the order of the cells first holding them.
  local holders = {}
  for c, v in pairs(S.env) do
    if v.base and S.heap[v.base] and S.heap[v.base].words and (live(c) or objects and objects.refs[there(c)]) then
      holders[#holders + 1] = c
    end
  end
  local function before(a, b) return there(a) < there(b) end
  table.sort(holders, before)
  local function words(id)
    local src, w = S.heap[id].words, {}
    for _, off in ipairs(offsets(src)) do w[#w + 1] = { off, pe.refine(S, src[off]) } end
    return w
  end
  local order, num = {}, {}
  local function visit(id)
    if num[id] then return end
    order[#order + 1] = id; num[id] = #order
    for _, w in ipairs(words(id)) do if w[2].base and S.heap[w[2].base] then visit(w[2].base) end end
  end
  for _, c in ipairs(holders) do visit(S.env[c].base) end
  if not map then
    map = {}
    local function assign(tc, r)
      local s = here(tc)
      if not live(s) then return end
      local v = pe.read(S, s)
      if v.base then return end
      local kind = pe.kind_of(S, v)
      map[tc] = vm.home(r, kind and kind.tag)
    end
    if target.args then
      for s, r in pairs(vm.arguments(target.args)) do assign(s, r) end
    elseif frame then
      for name, i in pairs(target.bank or {}) do
        assign("S" .. (memory.slot(name) - frame), vm.register(i))
      end
      for i = 1, math.min(vm.NTEMPS, frame - locals) do
        assign("S" .. (locals + i - 1 - frame), vm.TEMPS[i])
      end
    end
  end
  local to = {}
  for tc, r in pairs(map) do to[here(tc)] = r end
  -- a word needs a register unless it is a constant, an object, or the value of a live cell left in memory
  local function in_cell(S, v)
    local first
    for c, x in pairs(S.env) do
      if cell_of(c) and live(c) and not to[c] and S.locations[v.id][c] and pe.resolve(S, x).id == v.id
         and (not first or before(c, first)) then first = c end
    end
    return first
  end
  local escapes, regs_of = {}, {}
  if objects then                                -- as the target has them
    -- Match the target's object graph by following its roots once.
    local function match(n, v)
      local id = v.base
      if regs_of[id] then return end
      regs_of[id] = {}
      for off, w in pairs(objects.objects[n].words) do
        if w.object then match(w.object, S.heap[id].words[off])
        elseif w.reg then regs_of[id][off] = w.reg end
      end
    end
    for tc, n in pairs(objects.refs) do match(n, S.env[here(tc)]) end
    for _, id in ipairs(order) do if not regs_of[id] then escapes[id] = true end end
  else
    -- An object only callers' cells hold escapes: followed, the objects of every frame below would be
    -- in the context, one more at each level of a recursion.
    if frame then
      local reached = {}
      local function reach(id)
        if reached[id] then return end
        reached[id] = true
        for _, w in ipairs(words(id)) do if num[w[2].base] then reach(w[2].base) end end
      end
      for _, c in ipairs(holders) do
        local b, o = cell_of(c)
        if not (b == "S" and o - dm + frame < 0) then reach(S.env[c].base) end
      end
      for _, id in ipairs(order) do if not reached[id] then escapes[id] = true end end
    end
    local graph = {}
    for _, id in ipairs(order) do
      graph[id] = {}
      for _, pair in ipairs(words(id)) do
        local off, v = pair[1], pair[2]
        graph[id][off] = { object = v.base, reg = v.id and not in_cell(S, v) }
      end
    end
    regs_of = place_objects(order, graph, map, escapes)
  end

  local slots, keep = {}, {}
  for c in pairs(to) do slots[#slots + 1] = c end
  for c, v in pairs(S.env) do
    if cell_of(c) and not to[c] and not pe.holds(S, c, v) and live(c)
       and not (num[v.base] and not escapes[v.base]) then
      slots[#slots + 1] = c
    end
  end
  table.sort(slots)
  for _, s in ipairs(slots) do keep[s] = true end
  for _, c in ipairs(holders) do keep[c] = true end -- they hold fresh objects
  for s in pairs(S.env) do
    if not keep[s] and not live(s) then S.env[s] = nil end
  end
  S.env[VALUE] = value
  local pending = {}
  for _, id in ipairs(order) do
    for _, off in ipairs(offsets(regs_of[id] or {})) do
      pending[#pending + 1] = { regs_of[id][off], pe.refine(S, S.heap[id].words[off] or { const = 0 }) }
    end
  end
  for _, s in ipairs(slots) do pending[#pending + 1] = { to[s] or s, pe.read(S, s) } end
  pe.materialize(S, pending)
  local operand
  if value then
    local v = pe.refine(S, S.env[VALUE])
    operand = pe.operand(S, v)
    if v.id and cell_of(operand) then             -- memory moves with fp
      local t = hir.temp(); S.out[#S.out + 1] = { "mov", t, operand }; pe.hold(S, t, v.id); operand = t
    end
  end
  S.env[VALUE] = nil
  local moves = {}
  if dm ~= 0 then moves[#moves + 1] = { "bump", "M", dm } end

  -- Freeze just the projected values and their proofs. A dynamic return may need to name
  -- them again for a different frame, long after this evaluation has finished.
  local function facts(S, ip, at)
    local cells, objs, refs, places, proofs, defs = {}, {}, {}, {}, {}, {}
    for c, v in pairs(S.env) do
      if cell_of(c) == "S" then cells[c] = pe.refine(S, v) end
    end
    for id, observations in pairs(S.places) do
      for off, v in pairs(observations) do
        local index = type(off) == "string" and tonumber(off:sub(2)) or nil
        places[#places + 1] = { id, off, pe.refine(S, v), index }
      end
    end
    local n = {}
    for _, id in ipairs(order) do
      if S.heap[id].words then
        objs[#objs + 1] = { size = S.scope.sizes[id], words = {} }
        n[id] = #objs
      end
    end
    for _, c in ipairs(holders) do refs[there(c)] = n[S.env[c].base] end
    for _, id in ipairs(order) do
      if n[id] then
        local ws = objs[n[id]].words
        for off, word in pairs(S.heap[id].words) do
          local v = pe.refine(S, word)
          if v.base then ws[off] = { object = n[v.base] }
          elseif v.const ~= nil then ws[off] = { const = v.const }
          else
            local r = regs_of[id][off]
            ws[off] = { id = v.id, reg = r, cell = not r and there(in_cell(S, v)) or nil }
          end
        end
      end
    end
    local function capture(id)
      if defs[id] then return defs[id] end
      local d = S.scope.defs[id]
      if not d then return end
      local a, b = pe.refine(S, d.a), d.b and pe.refine(S, d.b)
      defs[id] = { op = d.op, prim = d.prim, a = a, b = b }
      if a.id then capture(a.id) end
      if b and b.id then capture(b.id) end
      return defs[id]
    end
    for _, id in pairs(S.ops) do
      if S.learned[id] ~= nil and capture(id) then proofs[id] = S.learned[id] end
    end
    local function project(ip, at)
      at = at or target_at
      local sorted, named, equal, objects, observed = {}, {}, {}, {}, {}
      for p = -(at.frame or NREGS), -1 do
        local c = here("S" .. p)
        if cells[c] and frame_live(p, at) then sorted[#sorted + 1] = c end
      end
      -- The loop already visits cells in target offset order, independent of the source M.
      for _, c in ipairs(sorted) do
        local tc, id = there(c), cells[c].id
        if id then
          if named[id] then equal[tc] = named[id] else named[id] = tc end
        end
      end
      -- A place must be addressable by live cells alone. If several places
      -- hold the same unnamed value, choose its name deterministically.
      local contents = {}
      for _, place in ipairs(places) do
        local base, off, v, index = named[place[1]], place[2], place[3], place[4]
        if index then off = named[index] and "@" .. named[index] end
        if base and off then
          local at = base .. ">" .. off
          if v.const ~= nil then observed[at] = v.const
          elseif named[v.id] then observed[at] = "=" .. named[v.id]
          elseif v.id and (not contents[v.id] or at < contents[v.id]) then contents[v.id] = at end
        end
      end
      for i, o in ipairs(objs) do
        local ws = {}
        for _, off in ipairs(offsets(o.words)) do
          local w = o.words[off]
          if w.reg then
            ws[off] = { reg = w.reg }
            named[w.id] = named[w.id] or "#" .. i .. ":" .. off
          elseif w.id then ws[off] = { cell = named[w.id] or w.cell }
          else ws[off] = w end
        end
        objects[i] = { size = o.size, words = ws }
      end
      -- Prefer cells and virtual words to memory. Only places mentioned by
      -- a surviving proof cross the boundary. Don't expand a shared unnamed
      -- expression twice: x*x repeated could grow exponentially.
      local function tree(v, root, seen)
        if v.const ~= nil then return { const = v.const }, false end
        local name = named[v.id] or contents[v.id]
        if not root and name then return { cell = name }, true end
        if seen[v.id] then return nil end
        seen[v.id] = true
        local d = defs[v.id]
        if not d then return nil end
        local a, left = tree(d.a, false, seen)
        if not a then return nil end
        local b, right
        if d.b then b, right = tree(d.b, false, seen); if not b then return nil end end
        return { op = d.op, prim = d.prim, args = { a, b } }, left or right
      end
      local known = {}
      for id, k in pairs(proofs) do
        local t, useful = tree({ id = id }, true, {})
        if useful and (t.op ~= "tag" or t.args[1].cell) then
          known[#known + 1] = { key = tree_key(t), tree = t, value = k }
        end
      end
      local consts, green = {}, {}
      for _, c in ipairs(sorted) do if S.green[c] then green[there(c)] = true end end
      for _, c in ipairs(sorted) do
        local v = cells[c]
        if v.const ~= nil then
          consts[there(c)] = v.const
          local t = { op = "tag", args = { { cell = there(c) } } }
          known[#known + 1] = { key = tree_key(t), tree = t, value = hir.tag(v.const) }
        end
      end
      table.sort(known, function(a, b) return a.key < b.key end)
      return { ip = ip, frame = at.frame, map = map, known = known, places = observed, consts = consts,
               green = green,
               equal = equal, refs = refs, objects = objects }
    end
    return project(ip, at), project
  end
  return moves, operand, facts, live
end

-- Exits for pe.unit that leave toward `target(id)` (see context.leave).
function context.exits(target, reads)
  return { leave = function(S, id, value)
    local moves, operand, _, live = context.leave(S, target(id), value)
    if reads then reads[id] = live end
    return moves, operand
  end }
end

---------------------------------------------------------------------------------------------------------
-- Generalization
---------------------------------------------------------------------------------------------------------
-- Varying constants become runtime values. Graphs whose structure changes
-- escape; the same layout rule places the remaining words as at any exit.
function context.generalize(c, old)
  local changed = false
  local g = { ip = c.ip, input = c.input, frame = c.frame, map = c.map, known = {}, places = {}, consts = {}, green = c.green, equal = c.equal,
              refs = {}, objects = {} }
  for at, x in pairs(c.places) do if old.places[at] == x then g.places[at] = x else changed = true end end
  for cl, x in pairs(c.consts) do if old.consts[cl] == x then g.consts[cl] = x else changed = true end end
  local order, graph, gone = {}, {}, {}
  for cell, id in pairs(c.refs) do
    if old.refs[cell] ~= id then gone[id] = true end
  end
  for i, o in ipairs(c.objects) do
    local prev = old.objects[i]
    order[i], graph[i] = i, {}
    if not prev or prev.size ~= o.size then gone[i] = true end
    for off, w in pairs(o.words) do
      local p = prev and prev.words[off]
      if not p or p.object ~= w.object then gone[i] = true end
      if p and (w.const ~= nil and w.const ~= p.const or w.cell and p.cell ~= w.cell) then
        graph[i][off], changed = { reg = true }, true
      else graph[i][off] = w end
    end
    if prev then
      for off in pairs(prev.words) do if not o.words[off] then gone[i] = true end end
    end
  end
  if next(gone) then changed = true end
  if not changed then return nil end
  local regs = place_objects(order, graph, c.map, gone)
  local keep, n = {}, {}
  for i, o in ipairs(c.objects) do
    if not gone[i] then
      local words = {}
      for off, w in pairs(graph[i]) do
        words[off] = w.reg and { reg = regs[i][off] } or w.object and { object = w.object } or w
      end
      keep[#keep + 1] = { size = o.size, words = words }
      n[i] = #keep
    end
  end
  for i, o in ipairs(keep) do                     -- renumbered
    for _, w in pairs(o.words) do if w.object then w.object = n[w.object] end end
    g.objects[i] = o
  end
  for cl, i in pairs(c.refs) do if n[i] then g.refs[cl] = n[i] end end
  -- what is known stays known, of the objects that stay; a generalized word keeps its tag
  local function keeps(t)
    if t.cell then
      local i, off = t.cell:match("^#(%d+):(.+)$")
      if not i then return t end
      return n[tonumber(i)] and { cell = "#" .. n[tonumber(i)] .. ":" .. off }
    elseif t.const ~= nil then return t end
    local args = {}
    for i, x in ipairs(t.args) do args[i] = keeps(x); if not args[i] then return nil end end
    return { op = t.op, prim = t.prim, args = args }
  end
  for _, e in ipairs(c.known) do
    local t = keeps(e.tree)
    if t then g.known[#g.known + 1] = { key = tree_key(t), tree = t, value = e.value } end
  end
  for i, o in ipairs(c.objects) do
    for off, w in pairs(o.words) do
      if n[i] and g.objects[n[i]].words[off] and g.objects[n[i]].words[off].reg and w.const ~= nil then
        local t = { op = "tag", args = { { cell = "#" .. n[i] .. ":" .. off } } }
        g.known[#g.known + 1] = { key = tree_key(t), tree = t, value = hir.tag(w.const) }
      end
    end
  end
  table.sort(g.known, function(a, b) return a.key < b.key end)
  return g
end

return context
