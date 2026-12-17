-- Contexts and boundaries (docs/JIT.md § Data, § Memory, § Generalization).
--
-- A context is what is known at the entry of a block:
--   ip       the LIR instruction the block starts at (nil when only known at run time)
--   frame    how many cells below M belong to the running function's frame: its locals and operands
--            (nil when only known at run time)
--   cached   how many top stack cells are in registers, always in the ring vm.ring(cached)
--   known    operations on the cells' values whose value is a constant, as trees over cells:
--            { key = "(lt cS-3 k2)", tree = ..., value = 1 }. A tree is { cell = name },
--            { const = k } or { op = head, args = { trees } }.
--   places   the words known through the pointers cells hold: "S-2>-2" (word -2 of the object in S-2),
--            "S-2>@S-1" (the word at the index in S-1) -> a constant, or "=<cell>" (that cell's value)
--   consts   cells holding a constant: cell -> the constant (a promoted word, a value an arm learned)
--   equal    cells holding the same value: cell -> the first cell holding it
--   refs     cell -> the fresh object it holds (a number into `objects`)
--   objects  the fresh objects the block follows: { size, words = offset -> word }; a word is
--            { const = k }, { reg = register }, { cell = name } (that cell's value), or { object = n }
-- Cell names count from F and M at the block's entry. Facts are kept for the cells of the running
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
local cell, cell_of, place, place_of, index_of = memory.name, memory.of, memory.place, memory.place_of, memory.index_of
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
    for off, x in pairs(o.words) do w[#w + 1] = off .. ":" .. word(x) end
    table.sort(w)
    f[#f + 1] = "#" .. n .. "[" .. o.size .. "]" .. table.concat(w, ";")
  end
  table.sort(f)
  return table.concat(f, ",")
end
local function tree_key(t)
  if t.cell then return "c" .. t.cell elseif t.const ~= nil then return "k" .. hir.lit(t.const) end
  local a = {}
  for _, x in ipairs(t.args) do a[#a + 1] = tree_key(x) end
  return "(" .. t.op .. " " .. table.concat(a, " ") .. ")"
end
local function parts(key)                        -- an operation key's head and operand tokens
  local w = {}
  for x in key:gmatch("%S+") do w[#w + 1] = x end
  if w[1] == "bin" then return "bin " .. w[2], { w[3], w[4] } end
  return w[1], { w[2] }
end

-- The identity of a context: versions of a block are keyed by it.
function context.key(c)
  local f = {}
  for _, e in ipairs(c.known) do f[#f + 1] = e.key .. "=" .. hir.lit(e.value) end
  for s, x in pairs(c.places) do f[#f + 1] = s .. "=" .. (alu.is(x) and hir.lit(x) or x) end
  for s, x in pairs(c.consts) do f[#f + 1] = s .. ":=" .. hir.lit(x) end
  for s, x in pairs(c.equal) do f[#f + 1] = s .. "==" .. x end
  table.sort(f)
  return c.ip .. ":" .. (c.frame or "") .. ":" .. c.cached .. ":" .. table.concat(f, ",") .. "|"
      .. objects_key(c.refs, c.objects, word_key)
end

-- A context without its constants (those of cells, of places, of object words): what versions of a
-- block are compared by.
function context.skeleton(node, c)
  local f, seen = {}, {}
  for _, e in ipairs(c.known) do                 -- (lt k1 cS-6) and (lt k2 cS-6) are one shape of fact
    local k = e.key:gsub("k[^%s%)]+", "k") .. "=" .. hir.lit(e.value)
    if not seen[k] then seen[k] = true; f[#f + 1] = k end
  end
  for x, rep in pairs(c.equal) do f[#f + 1] = x .. "==" .. rep end
  f[#f + 1] = objects_key(c.refs, c.objects, function(w)
    return (w.const ~= nil or w.reg) and "v" or w.cell and "c" .. w.cell or "#" .. w.object
  end)
  table.sort(f)
  return node .. "@" .. c.ip .. ":" .. (c.frame or "") .. ":" .. c.cached .. ":" .. table.concat(f, ",")
end

---------------------------------------------------------------------------------------------------------
-- Entering a block
---------------------------------------------------------------------------------------------------------
-- The fresh objects `refs` and `objects` describe, followed again: the cells `cellname(c)` names hold
-- them, and `word(w, n, off)` gives the value of a word that is not an object.
local function rebuild(S, refs, objects, cellname, word)
  local ids = {}
  for n, o in ipairs(objects) do ids[n] = pe.new_object(S, o.size) end
  for n, o in ipairs(objects) do
    for off, w in pairs(o.words) do
      S.env[cell(ids[n], off)] = w.object and { base = ids[w.object], offset = 0 } or word(w, n, off)
    end
  end
  for c, n in pairs(refs) do S.env[cellname(c)] = { base = ids[n], offset = 0 } end
end

-- The PE state at a block's entry under context c: its cells cached as `map` says, equal cells sharing
-- a value, F and M where its cells count from, what it knows of operations and places, its fresh
-- objects followed.
function context.enter(c, map)
  local S = pe.new_state()
  S.env = { ip = { const = c.ip }, M = { base = "M", offset = 0 }, M0 = { base = "M", offset = 0 },
            F = { base = "F", offset = 0 } }
  if c.frame then                                -- the frame's depth and base (vm.lua)
    S.env.D, S.env.B = { const = c.frame }, { base = "M", offset = -c.frame }
  end
  S.turn, S.cache = c.cached % NREGS, map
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
  local words = {}                               -- the object words that arrive in registers
  rebuild(S, c.refs, c.objects, function(name) return name end, function(w, n, off)
    if w.const ~= nil then return { const = w.const } end
    if w.cell then return val(w.cell) end
    local v = { id = pe.new_value(S, w.reg) }
    words["#" .. n .. ":" .. off] = v
    return v
  end)
  local function value(t)                        -- a tree's value here
    if t.cell then return words[t.cell] or val(t.cell) elseif t.const ~= nil then return { const = t.const } end
    local a = {}
    for _, x in ipairs(t.args) do a[#a + 1] = pe.value_key(value(x)) end
    return pe.op_value(S, t.op .. " " .. table.concat(a, " "))
  end
  for _, e in ipairs(c.known) do
    local a = {}
    for _, x in ipairs(e.tree.args) do a[#a + 1] = pe.value_key(value(x)) end
    S.ops[e.tree.op .. " " .. table.concat(a, " ")] = { const = e.value }
  end
  for name, k in pairs(c.consts) do S.env[name] = { const = k } end
  for at, x in pairs(c.places) do
    local name, o = at:match("^(.-)>(.+)$")
    local off = tonumber(o) or "@" .. val(o:sub(2)).id
    S.env[place(val(name).id, off)] = alu.is(x) and { const = x } or val(x:sub(2))
  end
  return S
end

-- How many top stack cells hold a value that is not in their memory: the cache the next block starts with.
function context.cached_top(S)
  -- A cell holding a fresh object ends the cache too: a register would make the object escape, and
  -- the object is worth more than the cells below it, which only go to memory.
  local dm, t = S.env.M.offset, 0
  while t < NREGS do
    local c = "S" .. (dm - t - 1)
    local v = S.env[c]
    if not v or (v.base and S.objects[v.base]) or (v.id and S.locations[v.id][c]) then break end
    t = t + 1
  end
  -- The words of the fresh objects cells hold take registers too (leave), and are worth more than the
  -- deepest cached cells, which only go to memory: the cache leaves them room, and one for a result.
  local objects, words = {}, 0
  local function count(id)
    if objects[id] then return end
    objects[id] = true
    for name, v in pairs(S.env) do
      if name:match("^" .. id .. ":") then
        if v.base and S.objects[v.base] then count(v.base)
        elseif v.const == nil and not v.base then words = words + 1 end
      end
    end
  end
  for c, v in pairs(S.env) do
    if cell_of(c) and v.base and S.objects[v.base] then count(v.base) end
  end
  return math.max(0, math.min(t, NREGS - 1 - words))
end

---------------------------------------------------------------------------------------------------------
-- Leaving a unit
---------------------------------------------------------------------------------------------------------
local VALUE = " value"                           -- the exit's value, held like a variable while cells move

-- At an exit only the target's live state remains, where the target expects it: the cells `map`
-- caches (by the target's names) in their registers, the other live cells in memory, the fresh objects
-- it follows with their words in registers, and F and M moved to where the target counts its cells
-- from. `target` is { live, frame, locals, map, objects, from }:
--   frame    the target's frame depth (nil: not known, every cell below M is live), and
--   locals   how many locals its function has, and
--   live     which of them are live at the target (nil: all of them); the operands are
--   map      target cell -> register
--   objects  the target's { refs, objects } when it has them; otherwise a live fresh object stays fresh
--            if its words fit in the registers the cache leaves, but one, and escapes if not
--   from     where the target's state is on arrival, as a context says it, for residual code that left
--            it there
-- `value` is one more value the exit carries. Returns the statements moving F and M (the last before
-- the exit), the operand for `value`, and `facts(ip, cached [, at])`: the target's context.
function context.leave(S, target, value)
  local live_at, map, from, objects = target.live, target.map, target.from, target.objects
  local frame, locals = target.frame, target.locals
  local dm, df = S.env.M.offset - (S.stack_base or 0), S.env.F.offset
  local function here(tc) local b, o = cell_of(tc); return b .. (o + (b == "S" and dm or df)) end
  local function there(c)
    local b, o = cell_of(c)
    if b == "S" then return "S" .. (o - dm) elseif b == "R" then return "R" .. (o - df) end
  end
  if from then
    for tc, r in pairs(from.map) do S.env[here(tc)] = pe.read(S, r) end
    rebuild(S, from.refs, from.objects, here, function(w)
      return w.const ~= nil and { const = w.const } or w.reg and pe.read(S, w.reg) or pe.read(S, here(w.cell))
    end)
  end
  -- p counts from the target's M: its frame (`at`: { frame, locals, live }) is -frame .. -1, its locals
  -- first, then its operands
  local function frame_live(p, at)
    if p >= 0 then return false end              -- above the stack
    if not at.frame then return true end
    local k = p + at.frame
    if k < 0 or k >= at.locals then return true end -- a caller's cell, or an operand
    return not at.live or at.live[k] == true
  end
  local target_at = { frame = frame, locals = locals, live = live_at }
  local function live(c)
    local b, o = cell_of(c)
    return (b == "S" and frame_live(o - dm, target_at)) or (b == "R" and o < df)   -- callers' return addresses
  end
  local function clean(c) local v = S.env[c]; return not v or (v.id and S.locations[v.id][c]) end
  local to = {}
  for tc, r in pairs(map) do to[here(tc)] = r end

  -- The fresh objects live cells hold, numbered in the order of the cells first holding them.
  local holders = {}
  for c, v in pairs(S.env) do
    if v.base and S.objects[v.base] and live(c) then holders[#holders + 1] = c end
  end
  table.sort(holders)
  local function words(id)
    local w = {}
    for name, v in pairs(S.env) do
      local o = name:match("^" .. id .. ":(%-?%d+)$")
      if o then w[#w + 1] = { tonumber(o), v, name } end
    end
    table.sort(w, function(a, b) return a[1] < b[1] end)
    return w
  end
  local order, num = {}, {}
  local function visit(id)
    if num[id] then return end
    order[#order + 1] = id; num[id] = #order
    for _, w in ipairs(words(id)) do if w[2].base and S.objects[w[2].base] then visit(w[2].base) end end
  end
  for _, c in ipairs(holders) do visit(S.env[c].base) end
  -- a word needs a register unless it is a constant, an object, or the value of a live cell left in memory
  local function in_cell(v)
    for c, x in pairs(S.env) do
      if x.id == v.id and cell_of(c) and live(c) and not to[c] and S.locations[v.id][c] then return c end
    end
  end
  local function plain(v) return v.const == nil and not v.base and not in_cell(v) end
  local escapes, regs_of = {}, {}
  if objects then                                -- as the target has them
    local mine = {}
    for tc, n in pairs(objects.refs) do
      local v = S.env[here(tc)]
      assert(v and v.base and S.objects[v.base], "a fresh object the target follows has escaped")
      mine[n] = v.base
    end
    -- an object only another object holds is the one in that object's word
    local more = true
    while more do
      more = false
      for n, o in pairs(objects.objects) do
        for off, w in pairs(o.words) do
          if w.object and mine[n] and not mine[w.object] then
            local v = S.env[cell(mine[n], off)]
            assert(v and v.base and S.objects[v.base], "a fresh object the target follows has escaped")
            mine[w.object], more = v.base, true
          end
        end
      end
    end
    for n, o in pairs(objects.objects) do
      for off, w in pairs(o.words) do if w.reg then regs_of[cell(mine[n], off)] = w.reg end end
    end
    local kept = {}
    for _, id in pairs(mine) do kept[id] = true end
    for _, id in ipairs(order) do if not kept[id] then escapes[id] = true end end
  else
    local used = {}
    for _, r in pairs(map) do used[r] = true end
    local free_regs = {}
    for _, r in ipairs(vm.REGS) do if not used[r] then free_regs[#free_regs + 1] = r end end
    for c in pairs(to) do local v = S.env[c]; if v and v.base and S.objects[v.base] then escapes[v.base] = true end end
    local budget = #free_regs - 1                -- one register stays free for a result
    for _, id in ipairs(order) do
      if not escapes[id] then
        local need = 0
        for _, w in ipairs(words(id)) do if plain(w[2]) then need = need + 1 end end
        if need <= budget then budget = budget - need else escapes[id] = true end
      end
    end
    -- an object that refers to an escaping one, or that one refers to, escapes with it
    local changed = true
    while changed do
      changed = false
      for _, id in ipairs(order) do
        for _, w in ipairs(words(id)) do
          local o = w[2].base
          if o and S.objects[o] and escapes[id] ~= escapes[o] then escapes[id], escapes[o], changed = true, true, true end
        end
      end
    end
    local q = 1
    for _, id in ipairs(order) do
      if not escapes[id] then
        for _, w in ipairs(words(id)) do if plain(w[2]) then regs_of[w[3]] = free_regs[q]; q = q + 1 end end
      end
    end
  end

  local slots, keep = {}, {}
  for c in pairs(to) do slots[#slots + 1] = c end
  for c, v in pairs(S.env) do
    if cell_of(c) and not to[c] and not clean(c) and live(c)
       and not (v.base and S.objects[v.base] and not escapes[v.base]) then
      slots[#slots + 1] = c
    end
  end
  for w, r in pairs(regs_of) do slots[#slots + 1] = w; to[w] = r end
  table.sort(slots)
  for _, s in ipairs(slots) do keep[s] = true end
  for _, c in ipairs(holders) do keep[c] = true end -- they hold fresh objects
  -- the rest is dead, but for the words of fresh objects and what is known of places
  for s, v in pairs(S.env) do
    if cell_of(s) and live(s) and v.id then keep[s] = true end   -- a live cell's value, for the context
    if not keep[s] and not s:match("^O%d+:") and not place_of(s) then S.env[s] = nil end
  end
  S.env[VALUE] = value
  pe.materialize(S, slots, to)
  local operand
  if value then
    local v = S.env[VALUE]
    operand = pe.operand(S, v)
    if v.id and cell_of(operand) then             -- memory moves with F and M
      local t = hir.temp(); S.out[#S.out + 1] = { "mov", t, operand }; pe.hold(S, t, v.id); operand = t
    end
  end
  S.env[VALUE] = nil
  local moves = {}
  if dm ~= 0 then moves[#moves + 1] = { "bump", "M", dm } end
  if df ~= 0 then moves[#moves + 1] = { "bump", "F", df } end

  -- The target's context, from what S knows now (an `if` arm may learn more first).
  -- `at` is the target's frame when only now known (a return, once its address is): the facts are of
  -- its cells.
  local function facts(ip, cached, at)
    at = at or target_at
    local cells = {}
    -- of the frame's cells, or, not knowing the frame, of the top of the stack as far as the cache
    -- reaches: never of a caller's
    for p = -(at.frame or NREGS), -1 do if frame_live(p, at) then cells[here("S" .. p)] = true end end
    local places, equal, refs, objs, n = {}, {}, {}, {}, {}
    local named, sorted = {}, {}                 -- a value, by the first live cell holding it
    for c in pairs(cells) do if S.env[c] and there(c) then sorted[#sorted + 1] = c end end
    table.sort(sorted)
    for _, c in ipairs(sorted) do
      local tc, v = there(c), pe.refine(S, S.env[c])
      if v.id then
        if named[v.id] then equal[tc] = named[v.id] else named[v.id] = tc end
      end
    end
    for k, v in pairs(S.env) do
      local b, o = place_of(k)
      local base = b and named[b]
      local off = base and (type(o) == "number" and o or named[index_of(o)] and "@" .. named[index_of(o)])
      local x = off and (v.const ~= nil and v.const or v.id and named[v.id] and "=" .. named[v.id])
      if x ~= nil and x ~= false then places[base .. ">" .. off] = x end
    end
    -- the fresh objects that stay fresh, numbered as they were met
    for _, id in ipairs(order) do if not escapes[id] then objs[#objs + 1] = { size = S.objects[id] }; n[id] = #objs end end
    for _, c in ipairs(holders) do
      local v, tc = S.env[c], there(c)
      if v and v.base and n[v.base] and tc then refs[tc] = n[v.base] end
    end
    for id, k in pairs(n) do
      local ws = {}
      for _, w in ipairs(words(id)) do
        local v = w[2]
        if v.base then ws[w[1]] = { object = n[v.base] }
        elseif v.const ~= nil then ws[w[1]] = { const = v.const }
        elseif regs_of[w[3]] then
          ws[w[1]] = { reg = regs_of[w[3]] }
          named[v.id] = named[v.id] or "#" .. k .. ":" .. w[1]
        else ws[w[1]] = { cell = named[v.id] or there(in_cell(v)) } end
      end
      objs[k].words = ws
    end
    -- What is known of operations on the values those cells and words hold, as constants. A kind is
    -- knowledge when it is a cell's (an operation's kind follows from its operands'), and a constant a
    -- cell holds keeps its kind.
    local function tree(id)
      if S.learned[id] ~= nil then return { const = S.learned[id] } end
      if named[id] then return { cell = named[id] } end
      local key = pe.op_of(id)
      if not key then return nil end
      local head, toks = parts(key)
      local args = {}
      for _, x in ipairs(toks) do
        local arg = x:match("^k") and { const = alu.parse(x:sub(2)) } or x:match("^v") and tree(tonumber(x:sub(2)))
        if not arg then return nil end
        args[#args + 1] = arg
      end
      return { op = head, args = args }
    end
    local known = {}
    for key, x in pairs(S.ops) do
      local v = pe.refine(S, x)
      if v.const ~= nil then
        local head, toks = parts(key)
        local args = {}
        for _, t in ipairs(toks) do
          local arg = t:match("^k") and { const = alu.parse(t:sub(2)) } or t:match("^v") and tree(tonumber(t:sub(2)))
          if not arg then args = nil; break end
          args[#args + 1] = arg
        end
        local useful = args and (head ~= "tag" or args[1].cell)
        if useful then
          local all = true
          for _, a in ipairs(args) do if a.const == nil then all = false end end
          useful = not all                       -- an operation on constants is evaluated
        end
        if useful then
          local t = { op = head, args = args }
          known[#known + 1] = { key = tree_key(t), tree = t, value = v.const }
        end
      end
    end
    local consts = {}
    for _, c in ipairs(sorted) do
      local v = pe.refine(S, S.env[c])
      if v.const ~= nil then                     -- the constant, and its kind once it is generalized
        consts[there(c)] = v.const
        local t = { op = "tag", args = { { cell = there(c) } } }
        known[#known + 1] = { key = tree_key(t), tree = t, value = hir.tag(v.const) }
      end
    end
    table.sort(known, function(a, b) return a.key < b.key end)
    return { ip = ip, frame = at.frame, cached = cached, known = known, places = places, consts = consts,
             equal = equal, refs = refs,
             objects = objs }
  end
  return moves, operand, facts
end

-- Exits for pe.unit that leave toward `target(id)` (see context.leave).
function context.exits(target)
  return { leave = function(S, id, value) return context.leave(S, target(id), value) end }
end

---------------------------------------------------------------------------------------------------------
-- Generalization
---------------------------------------------------------------------------------------------------------
-- Constants that change from one visit of a block to the next are generalized: c's object words that
-- `old` does not share become registers (or their object escapes when the registers run out), its
-- places and cell constants that `old` does not share are forgotten. Known operations stay known. Nil when nothing differs.
function context.generalize(c, old)
  local changed = false
  local g = { ip = c.ip, frame = c.frame, cached = c.cached, known = {}, places = {}, consts = {}, equal = c.equal,
              refs = {}, objects = {} }
  for at, x in pairs(c.places) do if old.places[at] == x then g.places[at] = x else changed = true end end
  for cl, x in pairs(c.consts) do if old.consts[cl] == x then g.consts[cl] = x else changed = true end end
  local used = {}
  for _, r in pairs(vm.ring(c.cached)) do used[r] = true end
  for _, o in ipairs(c.objects) do for _, w in pairs(o.words) do if w.reg then used[w.reg] = true end end end
  local free = {}
  for _, r in ipairs(vm.REGS) do if not used[r] then free[#free + 1] = r end end
  local words_of, gone = {}, {}
  for i, o in ipairs(c.objects) do
    local words = {}
    for off, w in pairs(o.words) do
      local w0 = old.objects[i] and old.objects[i].words[off]
      if w.const ~= nil and not (w0 and w0.const == w.const) then
        changed = true
        local r = table.remove(free, 1)
        if r then words[off] = { reg = r } else gone[i] = true end
      else words[off] = w.object and { object = w.object } or w end
    end
    words_of[i] = words
  end
  if not changed then return nil end
  -- An object escapes together with the objects it refers to and those that refer to it: a word that
  -- held an escaping object would otherwise read as a fresh word, zero.
  local more = true
  while more do
    more = false
    for i, o in ipairs(c.objects) do
      for _, w in pairs(o.words) do
        if w.object and gone[i] ~= gone[w.object] then gone[i], gone[w.object], more = true, true, true end
      end
    end
  end
  local keep, n = {}, {}
  for i, o in ipairs(c.objects) do
    if not gone[i] then keep[#keep + 1] = { size = o.size, words = words_of[i] }; n[i] = #keep end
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
    for _, x in ipairs(t.args) do args[#args + 1] = keeps(x); if not args[#args] then return nil end end
    return { op = t.op, args = args }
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
