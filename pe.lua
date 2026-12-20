-- The partial evaluator (docs/JIT.md § The partial evaluator).
--
-- PE runs HIR on what it knows. Each data operation runs its one meaning (hir.MEANING) through the
-- partial binding below: on known values it evaluates; on unknown values it emits the operation once,
-- as residual HIR. Known control is followed; unknown control is residualized once.
--
-- A value is one of:
--   { const = 3 }                    known: a constant
--   { base = "O1", offset = 2 }      known: an address, `offset` words past a base PE knows (M or
--                                    M0 at the unit's entry, or a fresh object)
--   { id = 12 }                      unknown, by identity: two locations holding id 12 hold the same
--
-- Forks share the evaluation's scope (immutable definitions and allocation sizes).
-- Each path owns its logical bindings, proofs, memory observations and physical copies.
local hir = require "hir"
local vm = require "vm"
local util = require "util"
local alu = require "alu"

local copy, count, only = util.copy, util.count, util.only
local memory = require "memory"
local cell, cell_of = memory.name, memory.of
local TAG, SHAPE, LEN, INT, FLOAT = hir.TAG, hir.SHAPE, hir.LEN, hir.INT, hir.FLOAT

local pe = {}

---------------------------------------------------------------------------------------------------------
-- Values and their locations
---------------------------------------------------------------------------------------------------------
function pe.new_state(static)
  return { static = static, out = {},
           scope = { next_id = 0, next_object = 0, defs = {}, sizes = {}, regions = {} },
           env = {}, ops = {}, learned = {}, heap = {}, places = {}, holder = {}, locations = {}, green = {} }
end

local function resolve(S, v)
  local o = v.base and S.heap[v.base]
  return o and o.real or v
end
local function refine(S, v)
  v = resolve(S, v)
  local k = v.id and S.learned[v.id]
  if k ~= nil then return { const = k } end
  return v
end
pe.resolve, pe.refine = resolve, refine

local function drop(S, loc)
  local id = S.holder[loc]
  if id then S.locations[id][loc] = nil; S.holder[loc] = nil end
end
local function hold(S, loc, id) drop(S, loc); S.holder[loc] = id; S.locations[id][loc] = true end

-- A logical write need not change the physical word. Compare exact guest values,
-- not numeric equality (INT 0, FLOAT 0.0 and FLOAT -0.0 are distinct).
function pe.holds(S, loc, v)
  local id = S.holder[loc]
  if not id then return false end
  v = refine(S, v)
  return id == v.id or (v.const ~= nil and S.learned[id] == v.const)
end

local function new_value(S, loc)
  local id = S.scope.next_id + 1
  S.scope.next_id = id
  S.locations[id] = {}
  if loc then hold(S, loc, id) end
  return id
end
function pe.new_object(S, size, region)
  local scope = S.scope
  scope.next_object = scope.next_object + 1
  local id = "O" .. scope.next_object
  scope.sizes[id], scope.regions[id], S.heap[id] = size, region or 0, { words = {} }
  return id
end

-- Where to read a value: a register if it is in one, else its first location by name.
local function where(S, id)
  local l = S.locations[id]
  for _, r in ipairs(vm.REGS) do if l[r] then return r end end
  for _, r in ipairs(vm.TEMPS) do if l[r] then return r end end
  for _, r in ipairs(vm.FREGS) do if l[r] then return r end end
  local best
  for x in pairs(l) do if not best or x < best then best = x end end
  return best
end
-- Virtual words keep their values alive; a cached observation of real memory does not.
local function needed(S, id, skip)
  if S.learned[id] ~= nil then return false end  -- a constant needs no surviving copy
  local seen
  local function uses(v)
    v = resolve(S, v)
    if v.id then return v.id == id end
    local o = v.base and S.heap[v.base]
    if not o then return false end
    seen = seen or {}
    if seen[o] then return false end
    seen[o] = true
    for _, w in pairs(o.words) do if uses(w) then return true end end
    return false
  end
  for k, v in pairs(S.env) do
    if not (skip and skip[k]) and uses(v) then return true end
  end
  if S.escaping then
    for _, words in ipairs(S.escaping) do
      for _, w in pairs(words) do if uses(w) then return true end end
    end
  end
  return false
end
-- 11-bit live word-register mask (bits 0..7 = r0..r7, bits 8..10 = t0..t2) for GC at `alloc`.
local function live_reg_mask(S, skip)
  local mask, bitval = 0, 1
  for _, r in ipairs(vm.ALL_REGS) do
    local id = S.holder[r]
    if id and needed(S, id, skip) then mask = mask + bitval end
    bitval = bitval * 2
  end
  return mask
end
-- Can `loc` be overwritten without losing a value?
local function free(S, loc, skip)
  local id = S.holder[loc]
  return not id or count(S.locations[id]) > 1 or not needed(S, id, skip)
end
-- `loc` is about to be overwritten. If it holds the last copy of a value still needed, the value moves
-- first: to the memory of a cell holding it (a spill), else to a temp.
local function clobber(S, loc, skip, st)
  local id = S.holder[loc]
  if id and count(S.locations[id]) == 1 and needed(S, id, skip) then
    local t
    local cells = {}
    for k, v in pairs(S.env) do if v.id == id and cell_of(k) and k ~= loc then cells[#cells + 1] = k end end
    table.sort(cells)
    -- The pending instruction already names its physical operands. Even a
    -- last use must survive the spill inserted immediately before it.
    for _, c in ipairs(cells) do
      if free(S, c, skip) then
        t = c
        if st then
          for i = 3, #st do if st[i] == c then t = nil; break end end
        end
        if t then break end
      end
    end
    t = t or hir.temp()
    S.out[#S.out + 1] = { "mov", t, loc }
    hold(S, t, id)
  end
  drop(S, loc)
end
-- The value of a variable or cell nothing has written: what is in its location (a cell's memory, a
-- parameter). It is a new unknown value.
local function bind(S, x)
  local v = S.env[x]
  if v then return v end
  assert(not S.holder[x], "a slot read after its location was reused: " .. x)
  v = { id = new_value(S, x) }
  S.env[x] = v
  return v
end
pe.new_value, pe.hold, pe.bind = new_value, hold, bind

---------------------------------------------------------------------------------------------------------
-- Knowledge is values
---------------------------------------------------------------------------------------------------------
-- Keys are opaque lookup tokens. Only the definition describes the operands.
local function token(v)
  return v.const ~= nil and "k" .. hir.lit(v.const) or v.id and "v" .. v.id or "p" .. v.base .. "+" .. v.offset
end
local function key(op, p, a, b)
  if op == "tag" then return "tag " .. token(a) end
  if op == "un" then return "un " .. p .. " " .. token(a) end
  return p .. " " .. token(a) .. " " .. token(b)
end
local function operation(S, op, p, a, b)
  local k = key(op, p, a, b)
  local id = S.ops[k]
  if not id then
    id = new_value(S)
    S.scope.defs[id] = { op = op, prim = p, a = a, b = b }
    S.ops[k] = id
  end
  return id
end
pe.operation = operation

local function fact(S, op, p, a, b)
  local id = S.ops[key(op, p, a, b)]
  return id and S.learned[id]
end
local function available(S, id)
  if S.learned[id] ~= nil then return { const = S.learned[id] } end
  if next(S.locations[id]) then return { id = id } end
end
local function set_tag(S, v, t)
  S.learned[operation(S, "tag", nil, v)] = t
end
local function tag_of(S, v)
  v = refine(S, v)
  if v.const ~= nil then return hir.tag(v.const) end
  if v.base then
    local o = S.heap[v.base]
    local t = o and o.words[TAG]
    return t and refine(S, t).const or nil
  end
  local d = S.scope.defs[v.id]
  if d and (d.op == "tag" or hir.CMP[d.prim]) then return INT end
  return fact(S, "tag", nil, v)
end

-- What PE knows of an INT's range, as an interval: read off what it already knows, never kept apart.
-- An INT is within 32 bits; a comparison PE knows the outcome of bounds it (against a constant, or
-- against another value and that one's range); the operation that made it bounds it by its operands'.
-- `depth` bounds how far it looks through other values.
local INT_MIN, INT_MAX = -0x80000000, 0x7fffffff
local ARITH = { add = function(a, b, c, d) return a + c, b + d end,
                sub = function(a, b, c, d) return a - d, b - c end,
                mul = function(a, b, c, d)
                  local p = { a * c, a * d, b * c, b * d }
                  return math.min(p[1], p[2], p[3], p[4]), math.max(p[1], p[2], p[3], p[4])
                end }
local function interval(S, v, depth)
  v = refine(S, v)
  if tag_of(S, v) ~= INT then return end
  if v.const ~= nil then return v.const, v.const end
  local lo, hi = INT_MIN, INT_MAX
  if depth == 0 then return lo, hi end
  local d = S.scope.defs[v.id]
  local arithmetic = d and ARITH[d.prim]
  if arithmetic then
    local al, ah = interval(S, d.a, depth - 1)
    local bl, bh = interval(S, d.b, depth - 1)
    if al and bl then
      local l, h = arithmetic(al, ah, bl, bh)
      lo, hi = math.max(lo, l), math.min(hi, h)
    end
  end
  for id, c in pairs(S.learned) do
    local cmp = S.scope.defs[id]
    if cmp and (cmp.prim == "lt" or cmp.prim == "le") and (cmp.a.id == v.id or cmp.b.id == v.id) then
      -- Normalize to v < other or other < v, reversing the inequality on the false edge.
      local left = cmp.a.id == v.id
      local l, h = interval(S, left and cmp.b or cmp.a, depth - 1)
      if l then
        local delta = ((cmp.prim == "lt") == (c == 1)) and 1 or 0
        if left == (c == 1) then hi = math.min(hi, h - delta)
        else lo = math.max(lo, l + delta) end
      end
    end
  end
  return lo, hi
end
-- Can + - * on two INTs a and b overflow? Not when the ranges PE knows say the result is an INT.
local function fits(S, p, a, b)
  local al, ah = interval(S, a, 2)
  local bl, bh = interval(S, b, 2)
  if not (al and bl) then return false end
  local l, h = ARITH[p](al, ah, bl, bh)
  return l >= INT_MIN and h <= INT_MAX
end

local KINDS = { hir.INT, hir.ARRAY, hir.TABLE, hir.FLOAT, hir.RAW }
local function kind_of(S, v)
  local t = tag_of(S, v)
  if t then return { tag = t } end
  local id = S.ops[key("tag", nil, v)]
  if not id then return end
  local no = {}
  for _, k in ipairs(KINDS) do
    if fact(S, "bin", "eq", { id = id }, { const = k }) == 0 then no[#no + 1] = k end
  end
  if #no > 0 then return { not_tags = no } end
end
pe.kind_of = kind_of

local function teach(S, v, kind)
  if not (kind and v.id) then return end
  if kind.tag then set_tag(S, v, kind.tag) end
  if kind.not_tags then
    local tag = { id = operation(S, "tag", nil, v) }
    for _, k in ipairs(kind.not_tags) do
      S.learned[operation(S, "bin", "eq", tag, { const = k })] = 0
    end
  end
end

function pe.learn(S, c, truth)
  if not c.id then return end
  local d = S.scope.defs[c.id]
  if not (d and hir.CMP[d.prim]) then
    if not truth and tag_of(S, c) == INT then S.learned[c.id] = 0 end
    return
  end
  S.learned[c.id] = truth and 1 or 0
  if (d.prim == "eq" and truth) or (d.prim == "ne" and not truth) then
    local a, b = d.a, d.b
    if not a.id then a, b = b, a end
    -- Numeric equality does not imply representation identity: 1 == 1.0.
    if a.id and alu.kind(b.const) == "int" and tag_of(S, a) == INT then S.learned[a.id] = b.const end
  end
end

---------------------------------------------------------------------------------------------------------
-- Emitting residual code
---------------------------------------------------------------------------------------------------------
local escape
-- An operand for residual code: a number, or the location holding the value.
local function operand(S, v)
  v = refine(S, v)
  if v.const ~= nil then return v.const end
  if v.base then return escape(S, v) end
  return (assert(where(S, v.id), "a value with no location"))
end
-- Proofs are kept at their use: a residual operation records what PE knows of its operands' kinds
-- (`inputs`), so they hold wherever the residual is composed later.
local function annotate(S, st)
  if hir.MEANING[st[1]] then
    local first = (st[1] == "bin" or st[1] == "un") and 4 or #hir.defs(st) + 2
    for i = first, #st do
      local id = S.holder[st[i]]
      local f = id and kind_of(S, { id = id })
      if f then st.inputs = st.inputs or {}; st.inputs[st[i]] = f end
    end
  end
end
local function emit(S, st) annotate(S, st); S.out[#S.out + 1] = st end
local function remember(S, id, off, v)
  local words = S.places[id] or {}
  S.places[id], words[off] = words, v
end

-- Publish the pointer before walking the graph. Every alias, including a back edge,
-- resolves through the same heap entry, even when its value predates this escape.
escape = function(S, v)
  local o = assert(S.heap[v.base], "a frame or stack address escapes")
  if o.real then return operand(S, o.real) end
  local t, words = hir.temp(), o.words
  local region = S.scope.regions[v.base] or 0
  S.out[#S.out + 1] = { "alloc", t, S.scope.sizes[v.base], region, mask = region == 0 and live_reg_mask(S) or nil }
  local ptr = { id = new_value(S, t) }
  o.real, o.words = ptr, nil
  S.escaping = S.escaping or {}
  S.escaping[#S.escaping + 1] = words
  for _, off in ipairs(util.sorted_keys(words)) do
    local x = refine(S, words[off])
    if x.const ~= 0 then
      local src = operand(S, x)
      S.out[#S.out + 1] = { "store", t, off, src }
    end
    remember(S, ptr.id, off, resolve(S, x))
    if off == TAG and x.const then set_tag(S, ptr, x.const) end
  end
  S.escaping[#S.escaping] = nil
  return t
end
pe.operand, pe.emit = operand, emit

-- Delay only the choice of destination until the write knows its home.
local function result(compute, o)
  o = o or {}
  o.compute = compute
  return o
end

-- A variable, or the cell a handler names by its place { pointer variable, offset }.
local function slot_of(S, x)
  if type(x) ~= "table" then return x end
  local p = S.env[x[1]]
  return cell(p.base, p.offset + x[2])
end

---------------------------------------------------------------------------------------------------------
-- The partial binding: the leaves of hir.MEANING on PE's values
---------------------------------------------------------------------------------------------------------
local partial = {}
function partial.lit(_, k) return { const = k } end
function partial.read(S, x)
  if alu.is(x) then return { const = x } end
  x = slot_of(S, x)
  return refine(S, bind(S, x))
end
function partial.write(S, s, v)
  s = slot_of(S, s)
  if v.compute then
    local skip = { [s] = true }
    for _, e in ipairs(S.consumed or {}) do skip[slot_of(S, e)] = true end   -- operands consumed here
    local h = (v.kind == hir.FLOAT and S.homes and S.env.fp and S.env.fp.offset == 0 and S.homes[s])
              or vm.home(s, v.kind)
    local st = v.compute(h); annotate(S, st)     -- the operands are read before `h` is overwritten
    clobber(S, h, skip, st)
    if (st[1] == "alloc" or st[1] == "ralloc") and (st[4] or 0) == 0 then st.mask = live_reg_mask(S, skip) end
    S.out[#S.out + 1] = st
    -- an operation PE only knew of is now computed: its value is the one PE knew of
    local id = v.id or new_value(S)
    hold(S, h, id)
    local value = { id = id }
    if v.kind then set_tag(S, value, v.kind) end
    if v.at then remember(S, v.at[1], v.at[2], value) end
    if v.distinct_raw then
      for _, other_id in ipairs(v.distinct_raw) do
        S.learned[operation(S, "bin", "eq", value, { id = other_id })] = 0
      end
    end
    v = value
  end
  S.env[s] = v
  S.green[s] = S.copy_green and true or nil
end
function partial.tag(S, v)
  if v.base then return refine(S, S.heap[v.base].words[TAG] or { const = 0 }) end
  local t = tag_of(S, v)
  if t then return { const = t } end
  local id = operation(S, "tag", nil, v)
  local x = available(S, id)
  if x then return x end
  local y = operand(S, v)
  return result(function(h) return { "tag", h, y } end, { id = id, kind = INT })
end
function partial.prim(S, p, a, b)
  if a.base or b.base then                       -- addresses: offsets move, identities compare
    if (p == "add" or p == "sub") and a.base and b.const ~= nil then
      return { base = a.base, offset = a.offset + (p == "add" and b.const or -b.const) }
    end
    if p == "eq" or p == "ne" then
      local same = a.base ~= nil and a.base == b.base and a.offset == b.offset
      return { const = (same == (p == "eq")) and 1 or 0 }
    end
  end
  if a.const ~= nil and b.const ~= nil then return { const = hir.PRIM[p](a.const, b.const) } end
  local ta = tag_of(S, a)
  if (p == "eq" or p == "ne") and a.id and a.id == b.id and ta and ta ~= FLOAT then   -- NaN ~= NaN
    return { const = p == "eq" and 1 or 0 }
  end
  local id = operation(S, "bin", p, a, b)
  local done = available(S, id)
  if done then return done end
  -- The partial semantics: what the result's tag is, given its operands'. A comparison gives an int,
  -- `/` a float, `%` an int, and a number meeting a float a float. + - * on two ints give an int when
  -- the ranges PE knows of them say the result is one; otherwise an int or a float, known only when it
  -- is tested. (A primitive's operands are numbers: the library tests them first.)
  local kind
  local tb = tag_of(S, b)
  if hir.CMP[p] then kind = INT
  elseif p == "div" then kind = FLOAT
  elseif p == "mod" then kind = INT
  elseif ta == FLOAT or tb == FLOAT then kind = FLOAT
  elseif ta == INT and tb == INT and fits(S, p, a, b) then kind = INT end
  local x, y = operand(S, a), operand(S, b)
  return result(function(h) return { "bin", p, h, x, y, kind = kind } end, { id = id, kind = kind })
end
function partial.un(S, p, a)
  if a.const ~= nil then return { const = hir.UN[p](a.const) } end
  local id = operation(S, "un", p, a)
  local done = available(S, id)
  if done then return done end
  local x = operand(S, a)
  return result(function(h) return { "un", p, h, x, kind = FLOAT } end, { id = id, kind = FLOAT })
end
function partial.kget(S, name, i, j)
  if i.const == nil or (j and j.const == nil) then          -- a shape not promoted yet: left for later
    local x, y = operand(S, i), j and operand(S, j)
    return result(function(h) return { "kget", h, name, x, y } end)
  end
  local row = hir.SHAPES[name][i.const]
  return { const = j and row[j.const] or row }
end
-- An allocation of known size is an object PE follows; it only exists in memory if it escapes.
local function concrete_region(S, region)
  if S.static then return region or 0 end
  local d = S.env.dest and refine(S, S.env.dest).const or 0
  return hir.resolve_dest(d, region or 0)
end
function partial.alloc(S, n, region)
  local r = concrete_region(S, region)
  if n.const ~= nil and not S.static then return { base = pe.new_object(S, n.const, r), offset = 0 } end
  local x = operand(S, n)
  return result(function(h) return { "alloc", h, x, r } end)
end
-- A word at a known offset, or at an index PE has a value for, is a place, whatever the base.
-- A place can retain its identity and proofs after its last physical copy
-- is gone. Reload into that identity; only a store can change the word.
local function pointer(S, o)
  if o.base then escape(S, o) end
  return resolve(S, o)
end
function partial.load(S, o, i, op)
  if o.base and i.const ~= nil then
    local off = o.offset + i.const
    local object = S.heap[o.base]
    if not object then return partial.read(S, cell(o.base, off)) end
    return refine(S, object.words[off] or { const = 0 })
  end
  o = pointer(S, o)
  local off = i.const or "@" .. i.id
  local words = o.id and S.places[o.id]
  local v = words and words[off]
  if v then
    v = refine(S, v)
    if v.const ~= nil or where(S, v.id) then return v end
  end
  local x, y = operand(S, o), operand(S, i)
  local to = tag_of(S, o)
  local k = (i.const == SHAPE
             or (i.const == LEN and to ~= hir.TABLE)
             or (i.const == hir.GROW_CAP and to == hir.GROW)) and INT or nil
  if not k and i.const == hir.GROW_BUF and to == hir.GROW and o.id then
    local gk = S.places[o.id] and S.places[o.id][hir.KIND]
    gk = gk and refine(S, gk).const
    if gk == hir.G_U8 or gk == hir.G_I32 or gk == hir.G_F64 then k = hir.RAW end
  end
  if not k and to == hir.TABLE and type(i.const) == "number" and i.const >= 0 and i.const < hir.INLINE_SLOTS and o.id then
    local sh = S.places[o.id] and S.places[o.id][SHAPE]
    sh = sh and refine(S, sh).const
    local fk = sh and hir.SHAPES.fkind[sh] and hir.SHAPES.fkind[sh][i.const]
    if fk and fk ~= 0 then k = fk end
  end
  return result(function(h) return { op or "load", h, x, y } end, {
    id = v and v.id, kind = k, at = o.id and { o.id, off } or nil })
end
-- Where nothing is promoted, a promotion is the load.
-- Promoting a value: at run time, the value itself (lbbv.lua has made it known); compiled ahead of
-- time, the statement stays, for the run to promote.
function partial.promote(S, o, i)
  if i ~= nil then return partial.load(S, o, i, "promote") end
  if not S.static then return o end
  local x = operand(S, o)
  return result(function(h) return { "promote", h, x } end, { kind = tag_of(S, o) })
end
-- A variable made green: its register or frame cell, from now on (context.lua carries it across boundaries).
function partial.green(S, s)
  if S.static then return end
  S.green[slot_of(S, s)] = true
end
-- Peek whether a promote statement already has a known constant value in `S`, without mutating `S`.
function pe.promoted(S, st)
  local x, off = partial.read(S, st[3]), st[4]
  local v = off ~= nil and partial.load(S, x, { const = off }) or x
  if not v.compute and not v.id and v.const ~= nil then return v.const end
end
-- An incremental step either executes the statement or requests its missing
-- input. A promoted word uses ordinary load forwarding, including virtual words.
function pe.step(S, st, input)
  if st[1] == "promote" then
    local x, off = partial.read(S, st[3]), st[4]
    if input ~= nil then
      if off == nil then if x.id then S.learned[x.id] = input end
      elseif x.base then
        local o = S.heap[x.base]
        if o then o.words[x.offset + off] = { const = input }
        else S.env[cell(x.base, x.offset + off)] = { const = input } end
      else remember(S, x.id, off, { const = input }) end
    else
      local v = off ~= nil and partial.load(S, x, { const = off }) or x
      if v.compute then
        local t = hir.temp()
        partial.write(S, t, v)
        return S.env[t]
      end
      if v.id then return v end
    end
  end
  pe.data(S, st)
end
-- A store through a pointer PE did not allocate is written through. Another such pointer may be the
-- same object, and two offsets that are not both numbers may be the same word: what PE knows of such
-- words no longer holds. An index known not to be negative is not a header word.
local function is_raw_key(k) return type(k) == "string" and k:sub(1, 2) == "r:" end
local function clear_raw_places(S)
  for _, words in pairs(S.places) do
    for k in pairs(words) do if is_raw_key(k) then words[k] = nil end end
  end
end
local function disjoint(S, a, b)
  if is_raw_key(a) or is_raw_key(b) then return is_raw_key(a) ~= is_raw_key(b) end
  if type(a) ~= "number" then a, b = b, a end
  if type(a) ~= "number" then return false end
  if type(b) == "number" then return a ~= b end
  return a < 0 and fact(S, "bin", "le", { const = 0 }, { id = tonumber(b:sub(2)) }) == 1
end
local function raw_disjoint(off1, sz1, k)
  if not is_raw_key(k) then return true end
  if type(off1) ~= "number" then return false end
  local t2, rest = k:match("^r:([^:]+):(.+)$")
  local off2 = tonumber(rest)
  if not off2 then return false end
  local sz2 = hir.ctype(t2).size
  return off1 + sz1 <= off2 or off2 + sz2 <= off1
end
function partial.store(S, o, i, v)
  if o.base and i.const ~= nil then
    local off = o.offset + i.const
    local object = S.heap[o.base]
    if not object then S.env[cell(o.base, off)] = v; return end
    object.words[off] = v
    return
  end
  o = pointer(S, o)
  local off = i.const or "@" .. i.id
  emit(S, { "store", operand(S, o), operand(S, i), operand(S, v) })
  for _, words in pairs(S.places) do
    for k in pairs(words) do if not disjoint(S, off, k) then words[k] = nil end end
  end
  if o.id then
    remember(S, o.id, off, resolve(S, v))
    if off == TAG then set_tag(S, o, v.const) end
  end
end
function partial.fref(_, name) return result(function(h) return { "fref", h, name } end) end
-- C is residual: it acts on the world, and keeps its place among the rest. What a C call or a load
-- gives is of the kind its C type says. C memory is not the VM's: PE knows nothing of it, and C never
-- reaches the VM's memory (nothing gives it an address there).
-- A C integer type whose values all fit an INT gives one; a wider one (u32, i64, u64, ptr, cstr) gives
-- an INT or a FLOAT, known when it is tested.
local NARROW = { i8 = true, u8 = true, i16 = true, u16 = true, i32 = true, bool = true }
local function c_kind(t)
  if t == "void" or NARROW[t] then return INT end
  if hir.ctype(t).class == "f" then return FLOAT end
end
function partial.ffi(S, name, sig, args)
  local _, r = hir.signature(sig)
  local ops = {}
  for i, v in ipairs(args) do ops[i] = operand(S, v) end
  clear_raw_places(S)
  return result(function(h) return { "ffi", h, name, sig, table.unpack(ops) } end, { kind = c_kind(r) })
end
function partial.ralloc(S, n, region)
  local x, r = operand(S, n), concrete_region(S, region)
  local prev
  if not S.static then
    prev = {}
    for id, words in pairs(S.places) do
      for k in pairs(words) do if is_raw_key(k) then prev[#prev + 1] = id; break end end
    end
  end
  return result(function(h) return { "ralloc", h, x, r } end, { kind = hir.RAW, distinct_raw = prev })
end
function partial.rload(S, t, base, off)
  base, off = resolve(S, base), refine(S, off)
  local raw_id = (not S.static and base.id and tag_of(S, base) == hir.RAW) and base.id or nil
  local rkey
  if raw_id and (off.const ~= nil or off.id) then
    rkey = "r:" .. t .. ":" .. (off.const ~= nil and off.const or ("@" .. off.id))
    local words = S.places[raw_id]
    local v = words and words[rkey]
    if v then
      v = refine(S, v)
      if v.const ~= nil or where(S, v.id) then return v end
    end
  end
  local x, y = operand(S, base), operand(S, off)
  local prev = raw_id and rkey and S.places[raw_id] and S.places[raw_id][rkey]
  return result(function(h) return { "rload", h, t, x, y } end, {
    id = prev and prev.id, kind = c_kind(t), at = raw_id and rkey and { raw_id, rkey } or nil })
end
function partial.rstore(S, t, base, off, v)
  base, off = resolve(S, base), refine(S, off)
  emit(S, { "rstore", t, operand(S, base), operand(S, off), operand(S, v) })
  if S.static then return end
  if base.id and tag_of(S, base) == hir.RAW then
    local sz = hir.ctype(t).size
    local off_c = off.const
    for id, words in pairs(S.places) do
      if id == base.id or (fact(S, "bin", "eq", base, { id = id }) ~= 0 and fact(S, "bin", "eq", { id = id }, base) ~= 0) then
        for k in pairs(words) do if not raw_disjoint(off_c, sz, k) then words[k] = nil end end
      end
    end
    if off_c ~= nil or off.id then
      local rv = refine(S, v)
      local exact = (t == "i32" and tag_of(S, rv) == INT)
                 or (t == "f64" and tag_of(S, rv) == FLOAT)
                 or (t == "u8" and alu.kind(rv.const) == "int" and rv.const >= 0 and rv.const <= 255)
      if exact then
        local rkey = "r:" .. t .. ":" .. (off_c ~= nil and off_c or ("@" .. off.id))
        remember(S, base.id, rkey, resolve(S, rv))
      end
    end
  else
    clear_raw_places(S)
  end
end
function partial.addr(S, x)
  local y = operand(S, x)
  return result(function(h) return { "addr", h, y } end)
end
function partial.smark(S, sidx)
  if S.static then return result(function(h) return { "smark", h } end) end
  local d = S.env.dest and refine(S, S.env.dest).const or 0
  local idx = sidx ~= nil and sidx or (d == 1 and 1 or 0)
  return result(function(h) return { "smark", h, idx } end)
end
function partial.sreset(S, mark, sidx)
  if S.static then emit(S, { "sreset", operand(S, mark) }); return end
  local d = S.env.dest and refine(S, S.env.dest).const or 0
  local idx = sidx ~= nil and sidx or (d == 1 and 1 or 0)
  emit(S, { "sreset", operand(S, mark), idx })
end
-- a C string's address is only known where the program runs: the backend asks the runtime for it
function partial.cstr(_, text) return result(function(h) return { "cstr", h, text } end, { kind = INT }) end
pe.read = partial.read

-- The binding `h` hir.MEANING runs against, for state S.
local function binding(S)
  if not S.h then
    S.h = {}
    for name, f in pairs(partial) do S.h[name] = function(...) return f(S, ...) end end
  end
  return S.h
end
-- Run one data statement.
function pe.data(S, st)
  local op = st[1]
  local copy_green = false
  if op == "mov" and not alu.is(st[3]) then
    copy_green = S.green[slot_of(S, st[3])] == true
  elseif op == "load" and type(st[3]) == "string" and S.env[st[3]] and S.env[st[3]].base == "fp" and type(st[4]) == "number" then
    copy_green = S.green[cell("fp", S.env[st[3]].offset + st[4])] == true
  elseif op == "store" and type(st[2]) == "string" and S.env[st[2]] and S.env[st[2]].base == "fp" and type(st[3]) == "number" then
    local dst_cell = cell("fp", S.env[st[2]].offset + st[3])
    S.green[dst_cell] = (not alu.is(st[4]) and S.green[slot_of(S, st[4])]) and true or nil
  end
  S.consumed, S.copy_green = st.ends, copy_green
  hir.MEANING[op](binding(S), st)
  S.consumed, S.copy_green = nil, nil
end

-- Know again the operand kinds a residual statement recorded.
function pe.bind_inputs(S, inputs)
  for s, kind in pairs(inputs) do teach(S, partial.read(S, s), kind) end
end

---------------------------------------------------------------------------------------------------------
-- Materialization
---------------------------------------------------------------------------------------------------------
-- Resolve all sources before scheduling the parallel move. Break cycles with a temp.
function pe.materialize(S, moves)
  local pend = {}
  for _, move in ipairs(moves) do
    local dst, v = move[1], resolve(S, move[2])
    if v.base then v = pointer(S, v) end
    if not pe.holds(S, dst, v) then pend[#pend + 1] = { dst, refine(S, v) } end
  end
  local function waiting(loc)                    -- a pending move still reads the value only `loc` has
    local id = S.holder[loc]
    if not id or count(S.locations[id]) > 1 then return false end
    for _, p in ipairs(pend) do if p[2].id == id then return true end end
    return needed(S, id)
  end
  while #pend > 0 do
    local ready
    for q, p in ipairs(pend) do if not waiting(p[1]) then ready = q; break end end
    if ready then
      local dst, v = table.unpack(table.remove(pend, ready))
      if v.const ~= nil then
        S.out[#S.out + 1] = { "const", dst, v.const }
        S.learned[new_value(S, dst)] = v.const
      else
        S.out[#S.out + 1] = { "mov", dst, where(S, v.id) }
        hold(S, dst, v.id)
      end
    else                                         -- a cycle: one value goes to a temp
      local loc, t = pend[1][1], hir.temp()
      local id = S.holder[loc]
      drop(S, t)
      S.out[#S.out + 1] = { "mov", t, loc }
      hold(S, t, id)
    end
  end
end

---------------------------------------------------------------------------------------------------------
-- Structured PE
---------------------------------------------------------------------------------------------------------
local function copy_rows(rows)
  local t = {}
  for id, row in pairs(rows) do t[id] = copy(row) end
  return t
end

function pe.fork(S)
  local heap = {}
  for id, o in pairs(S.heap) do
    heap[id] = o.real and o or { words = copy(o.words) }
  end
  return { scope = S.scope, env = copy(S.env), ops = copy(S.ops), learned = copy(S.learned),
           heap = heap, places = copy_rows(S.places), holder = copy(S.holder), locations = copy_rows(S.locations),
           green = copy(S.green), homes = S.homes,
           out = {}, static = S.static }
end
local function same(a, b)
  return (a.const ~= nil and a.const == b.const) or (a.id ~= nil and a.id == b.id)
      or (a.base ~= nil and a.base == b.base and a.offset == b.offset)
end

local function put(S, slots)
  local moves = {}
  for _, s in ipairs(slots) do moves[#moves + 1] = { s, bind(S, s) } end
  pe.materialize(S, moves)
end

-- A surviving binding needs the same value AND somewhere to read it on every edge.
local function shared(paths, v)
  if not v.id then return true end
  for loc in pairs(paths[1].locations[v.id]) do
    local common = true
    for _, p in ipairs(paths) do
      -- A pending assignment to this name can destroy an otherwise common copy.
      local assigned = p.env[loc]
      if p.holder[loc] ~= v.id or (assigned and resolve(p, assigned).id ~= v.id) then
        common = false; break
      end
    end
    if common then return true end
  end
  return false
end

local function escape_roots(S)
  for _, s in ipairs(util.sorted_keys(S.env)) do
    local v = resolve(S, S.env[s])
    S.env[s] = v.base and S.heap[v.base] and pointer(S, v) or v
  end
end

-- A virtual graph can cross a join unchanged, never as the intersection of its words:
-- an absent word means zero. Compare nodes by identity, not recursively by contents.
local function same_heap(paths, names)
  local first, seen = paths[1], {}
  local function agrees(id)
    if seen[id] then return true end
    seen[id] = true
    local words = first.heap[id].words
    for i = 2, #paths do
      local o = paths[i].heap[id]
      if not o or not o.words or count(words) ~= count(o.words) then return false end
      for k, v in pairs(words) do
        local w = o.words[k]
        if not w or not same(resolve(first, v), resolve(paths[i], w)) then return false end
      end
    end
    for _, word in pairs(words) do
      local v = resolve(first, word)
      if v.base and not agrees(v.base) or not shared(paths, v) then return false end
    end
    return true
  end
  for s in pairs(names) do
    local v = first.env[s]
    for _, p in ipairs(paths) do
      local w = p.env[s]
      if w and p.heap[w.base] and (not v or not same(v, w) or not agrees(w.base)) then return false end
      if v and first.heap[v.base] and (not w or not same(v, w)) then return false end
    end
  end
  return true
end

-- Meet a predecessor into the first one's state, after all incoming moves have been emitted.
local function intersect(a, b)
  for s, v in pairs(a.env) do if not b.env[s] or not same(v, b.env[s]) then a.env[s] = nil end end
  for k, id in pairs(a.ops) do
    local other = b.ops[k]
    if other ~= id and (not other or a.learned[id] == nil or a.learned[id] ~= b.learned[other]) then
      a.ops[k] = nil
    end
  end
  for id, c in pairs(a.learned) do
    if b.learned[id] ~= c then
      local d = a.scope.defs[id]
      if not d or fact(b, d.op, d.prim, d.a, d.b) ~= c then a.learned[id] = nil end
    end
  end
  for id, row in pairs(a.places) do
    local other = b.places[id]
    if not other then a.places[id] = nil
    else
      for off, v in pairs(row) do if not other[off] or not same(v, other[off]) then row[off] = nil end end
    end
  end
  for loc, id in pairs(a.holder) do if b.holder[loc] ~= id then drop(a, loc) end end
end

-- The paths here are exactly the predecessors of this point. Their output lists
-- are still open, so reconciliation runs on the incoming edges, not after the join.
local function join(S, paths, live)
  if #paths == 0 then return true end
  local a = paths[1]
  if #paths > 1 then
    local names, diff, tags = {}, {}, {}
    for _, p in ipairs(paths) do
      for s, v in pairs(p.env) do p.env[s], names[s] = resolve(p, v), true end
    end
    if not same_heap(paths, names) then for _, p in ipairs(paths) do escape_roots(p) end end
    for _, s in ipairs(only(util.sorted_keys(names), live)) do
      local v = a.env[s]
      local common = v and shared(paths, v)
      local tag = v and tag_of(a, v)
      for i = 2, #paths do
        local p = paths[i]
        local w = p.env[s]
        if not v or not w or not same(v, w) then common = false end
        if tag and (not w or tag_of(p, w) ~= tag) then tag = nil end
      end
      if not common then diff[#diff + 1], tags[s] = s, tag end
    end
    for _, p in ipairs(paths) do put(p, diff) end
    for i = 2, #paths do intersect(a, paths[i]) end
    for _, s in ipairs(diff) do
      a.env[s] = { id = new_value(a, s) }
      if tags[s] then set_tag(a, a.env[s], tags[s]) end
    end
  end
  local green = {}                               -- green on every path
  for s in pairs(a.green) do
    local all = true
    for i = 2, #paths do all = all and paths[i].green[s] == true end
    if all then green[s] = true end
  end
  S.env, S.ops, S.learned, S.green = a.env, a.ops, a.learned, green
  S.heap, S.places, S.locations, S.holder = a.heap, a.places, a.locations, a.holder
  return false
end

local run
local function branch(S, st, loops)
  local c = partial.read(S, st[2])
  if c.const ~= nil or c.base then
    return run(S, (c.base or alu.truth(c.const)) and st[3] or st[4], loops)
  end
  local cond, kind = operand(S, c), kind_of(S, c)
  local arms, paths = {}, {}
  for i = 3, 4 do
    local arm = pe.fork(S)
    pe.learn(arm, c, i == 3)
    if not run(arm, st[i], loops) then paths[#paths + 1] = arm end
    arms[i] = arm.out
  end
  emit(S, { "if", cond, arms[3], arms[4], after = st.after, inputs = kind and { [cond] = kind } })
  return join(S, paths, st.after)
end

local function structured(S, st, loops)
  local loop = st[1] == "loop"
  local assigned = hir.assigned(st[2])
  local names = util.sorted_keys(assigned)
  local L = { assigned = names, head = only(names, st.live), paths = {} }
  if loop then
    -- Backedges target this layout. A previous iteration may have mutated any reachable object.
    escape_roots(S)
    put(S, L.head)
    S.places = {}
    for _, s in ipairs(names) do clobber(S, s, assigned) end
    for _, s in ipairs(names) do S.env[s] = { id = new_value(S, s) } end
  end
  local body = pe.fork(S)
  loops[#loops + 1] = L
  if not run(body, st[2], loops) then
    if loop then put(body, L.head) else L.paths[#L.paths + 1] = body end
  end
  loops[#loops] = nil
  emit(S, { st[1], body.out, live = st.live, after = st.after })
  local term = join(S, L.paths, st.after)
  for _, p in ipairs(L.paths) do if p.transfer then emit(p, p.transfer) end end
  return term
end

-- True means there is no fallthrough from this list.
run = function(S, list, loops)
  for _, st in ipairs(list) do
    local op = st[1]
    if st.inputs then pe.bind_inputs(S, st.inputs) end
    if hir.MEANING[op] then pe.data(S, st)
    elseif op == "if" then
      if branch(S, st, loops) then return true end
    elseif op == "loop" or op == "block" then
      if structured(S, st, loops) then return true end
    elseif op == "break" or op == "cont" then
      local L = loops[#loops - (st[2] or 0)]
      local transfer = { op, st[2] or 0, live = st.live }
      if op == "cont" then
        put(S, st.live and only(L.assigned, st.live) or L.head)
        emit(S, transfer)
      else
        -- The target, possibly an enclosing scope, appends the break after edge moves.
        S.transfer = transfer
        L.paths[#L.paths + 1] = S
      end
      return true
    elseif op == "halt" or op == "ret" then emit(S, { op, operand(S, partial.read(S, st[2])) }); return true
    elseif op == "call" or op == "calli" then
      local a = {}
      for i, x in ipairs(st[4]) do a[i] = operand(S, partial.read(S, x)) end
      local f = op == "calli" and operand(S, partial.read(S, st[3])) or st[3]
      S.places = {}  -- the callee may store anywhere
      partial.write(S, st[2], result(function(h) return { op, h, f, a, dest = st.dest } end))
    elseif op == "tail" then
      local a = {}
      for i, x in ipairs(st[3]) do a[i] = operand(S, partial.read(S, x)) end
      emit(S, { "tail", st[2], a, dest = st.dest })
      return true
    elseif op == "taili" then
      local a = {}
      for i, x in ipairs(st[3]) do a[i] = operand(S, partial.read(S, x)) end
      emit(S, { "taili", operand(S, partial.read(S, st[2])), a })
      return true
    else error("pe: " .. op) end
  end
  return false
end

-- PE a structured list under state S. Returns the residual list.
function pe.unit(S, list)
  run(S, list, {})
  return S.out
end

return pe
