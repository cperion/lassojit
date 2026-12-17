-- The partial evaluator (docs/JIT.md § The partial evaluator).
--
-- PE runs HIR on what it knows. Each data operation runs its one meaning (hir.MEANING) through the
-- partial binding below: on known values it evaluates; on unknown values it emits the operation once,
-- as residual HIR. Known control is followed; unknown control is residualized once.
--
-- A value is one of:
--   { const = 3 }                    known: a constant
--   { base = "O1", offset = 2 }      known: an address, `offset` words past a base PE knows (F, M or
--                                    M0 at the unit's entry, or a fresh object)
--   { id = 12 }                      unknown, by identity: two locations holding id 12 hold the same
--
-- The PE state S (one per point of the program being evaluated):
--   env        variable or cell name -> value
--   locations  value id -> set of the locations (registers, cells, temps) that hold it
--   holder     location -> the value id it holds
--   ops        operation key -> its value. A key is the operation on its operands' values:
--              "tag v3", "bin lt v5 k2". The same operation on the same values is the same value.
--   learned    value id -> the constant an `if` arm learned it is
--   out        the residual HIR emitted so far
--   objects    fresh object -> its size in words (shared by every arm)
--   turn       how far the register ring is turned: stack cell S<j> lives in r((j + turn) mod NREGS)
--   cache      cell -> the register it is cached in (frame cells a fused region keeps in registers)
--   stack_base where the unit's own operand stack starts above M
--   consumed   while a statement runs: the operands it consumes (they do not outlive it)
local hir = require "hir"
local vm = require "vm"
local util = require "util"
local alu = require "alu"

local copy, count, only = util.copy, util.count, util.only
local memory = require "memory"
local cell, cell_of, place, place_of, index_of = memory.name, memory.of, memory.place, memory.place_of, memory.index_of
local TAG, SHAPE, LEN, INT, FLOAT = hir.TAG, hir.SHAPE, hir.LEN, hir.INT, hir.FLOAT

local pe = {}

---------------------------------------------------------------------------------------------------------
-- Values and their locations
---------------------------------------------------------------------------------------------------------
-- Value ids and fresh object names are unique across every PE state.
local next_value, next_object = 0, 0
local OP_OF = {}                                 -- value id -> the key of the operation that made it
function pe.op_of(id) return OP_OF[id] end

local function drop(S, loc)                      -- `loc` no longer holds what it held
  local id = S.holder[loc]
  if id then S.locations[id][loc] = nil; S.holder[loc] = nil end
end
local function hold(S, loc, id) drop(S, loc); S.holder[loc] = id; S.locations[id][loc] = true end
local function new_value(S, loc)                 -- a new value, held in `loc` if given
  next_value = next_value + 1
  S.locations[next_value] = {}
  if loc then hold(S, loc, next_value) end
  return next_value
end
function pe.new_object(S, size)
  next_object = next_object + 1
  local id = "O" .. next_object
  S.objects[id] = size
  return id
end

-- Where to read a value: a register if it is in one, else its first location by name.
local function where(S, id)
  local l = S.locations[id]
  for _, r in ipairs(vm.REGS) do if l[r] then return r end end
  local best
  for x in pairs(l) do if not best or x < best then best = x end end
  return best
end
-- Does a variable or cell (other than those in `skip`) still refer to value `id`? A place only
-- remembers a value, it does not keep it.
local function needed(S, id, skip)
  for k, v in pairs(S.env) do
    if v.id == id and not (skip and skip[k]) and not place_of(k) then return true end
  end
  return false
end
-- Can `loc` be overwritten without losing a value?
local function free(S, loc, skip)
  local id = S.holder[loc]
  return not id or count(S.locations[id]) > 1 or not needed(S, id, skip)
end
-- `loc` is about to be overwritten. If it holds the last copy of a value still needed, the value moves
-- first: to the memory of a cell holding it (a spill), else to a temp.
local function clobber(S, loc, skip)
  local id = S.holder[loc]
  if id and count(S.locations[id]) == 1 and needed(S, id, skip) then
    local t
    local cells = {}
    for k, v in pairs(S.env) do if v.id == id and cell_of(k) and k ~= loc then cells[#cells + 1] = k end end
    table.sort(cells)
    for _, c in ipairs(cells) do if free(S, c, skip) then t = c; break end end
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
pe.new_value, pe.hold, pe.drop, pe.where, pe.bind = new_value, hold, drop, where, bind

---------------------------------------------------------------------------------------------------------
-- Knowledge is values
---------------------------------------------------------------------------------------------------------
-- A value as an operand of an operation key: "k3", "v12", or "pO1+2".
local function value_key(v)
  return v.const ~= nil and "k" .. hir.lit(v.const) or v.id and "v" .. v.id or "p" .. v.base .. "+" .. v.offset
end
-- What an arm has learned replaces the unknown.
local function refine(S, v)
  if v.id and S.learned[v.id] ~= nil then return { const = S.learned[v.id] } end
  return v
end
local function known(S, key) local x = S.ops[key]; return x and refine(S, x) end
-- The value of an operation, if PE can use it: known, or computed and still somewhere.
local function computed(S, key)
  local x = known(S, key)
  if x and (x.const ~= nil or next(S.locations[x.id])) then return x end
end
-- The tag of a value, if PE knows it.
local function tag_of(S, v)
  if v.const ~= nil then return hir.tag(v.const) end
  if v.base then local t = S.env[cell(v.base, TAG)]; return t and t.const end
  local t = known(S, "tag " .. value_key(v))
  if t then return t.const end
  local op, p = (OP_OF[v.id] or ""):match("^(%S+) (%S+)")   -- a tag or a comparison is an integer
  if op == "tag" or (op == "bin" and hir.CMP[p]) then return INT end
end
local function number(S, v) local t = tag_of(S, v); return t == INT or t == FLOAT end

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
local interval
local function bound(S, x, depth)            -- the interval of an operand key: "k5" or "v12"
  local k = x:match("^k(%-?%d+)$")
  if k then k = math.tointeger(tonumber(k)); return k, k end
  local id = tonumber(x:match("^v(%d+)$"))
  if id and depth > 0 then return interval(S, { id = id }, depth - 1) end
  return INT_MIN, INT_MAX
end
interval = function(S, v, depth)
  v = refine(S, v)
  if v.const ~= nil then
    if math.type(v.const) == "integer" then return v.const, v.const end
    return nil
  end
  if not v.id or tag_of(S, v) ~= INT then return nil end
  local lo, hi = INT_MIN, INT_MAX
  local me = "v" .. v.id
  local op, p, a, b = (OP_OF[v.id] or ""):match("^(%S+) (%S+) (%S+) (%S+)$")
  if op == "bin" and ARITH[p] and depth > 0 then        -- what made it
    local al, ah = bound(S, a, depth - 1)
    local bl, bh = bound(S, b, depth - 1)
    if al and bl then
      local l, h = ARITH[p](al, ah, bl, bh)
      lo, hi = math.max(lo, l), math.min(hi, h)
    end
  end
  for key, x in pairs(S.ops) do                         -- what it was compared with
    local c = refine(S, x).const
    if c ~= nil then
      local cp, l, r = key:match("^bin (l[te]) (%S+) (%S+)$")
      if cp and (l == me or r == me) then
        local strict = cp == "lt"
        local ol, oh = bound(S, l == me and r or l, depth)
        if ol then
          if l == me then                               -- me < other, or me >= other
            if c == 1 then hi = math.min(hi, strict and oh - 1 or oh) else lo = math.max(lo, strict and ol or ol + 1) end
          else                                          -- other < me, or other >= me
            if c == 1 then lo = math.max(lo, strict and ol + 1 or ol) else hi = math.min(hi, strict and oh or oh - 1) end
          end
        end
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
-- An operation PE knows of without having computed it: a value of its own, until it is computed.
local function op_value(S, key)
  local x = S.ops[key]
  if x then return x end
  x = { id = new_value(S) }
  S.ops[key], OP_OF[x.id] = x, key
  return x
end
-- What PE knows of a value's kind, as it travels with an operand: { tag = t }, or the tags it is not
-- ({ not_tags = { ... } }).
local KINDS = { hir.INT, hir.ARRAY, hir.TABLE, hir.FLOAT }
local function kind_of(S, v)
  local t = tag_of(S, v)
  if t then return { tag = t } end
  local tv = v.id and known(S, "tag " .. value_key(v))
  if not (tv and tv.id) then return nil end
  local no = {}
  for _, k in ipairs(KINDS) do
    local e = known(S, "bin eq " .. value_key(tv) .. " k" .. k)
    if e and e.const == 0 then no[#no + 1] = k end
  end
  if #no > 0 then return { not_tags = no } end
end
-- Know again what a kind says of a value.
local function teach(S, v, kind)
  if not (kind and v.id) then return end
  if kind.tag then S.ops["tag " .. value_key(v)] = { const = kind.tag } end
  for _, k in ipairs(kind.not_tags or {}) do
    S.ops["bin eq " .. value_key(op_value(S, "tag " .. value_key(v))) .. " k" .. k] = { const = 0 }
  end
end
pe.value_key, pe.refine, pe.op_value, pe.kind_of = value_key, refine, op_value, kind_of

-- What the arm of an `if` on `c` learns: the value of c (a comparison is 0 or 1; anything else is only
-- known not to be 0), and if c is x == k (or x ~= k, false), that x is k.
function pe.learn(S, c, truth)
  if not c.id then return end
  local key = OP_OF[c.id]
  local op, p, a, b = (key or ""):match("^(%S+) (%S+) (%S+) (%S+)$")
  if op == "bin" and hir.CMP[p] then S.learned[c.id] = truth and 1 or 0
  elseif not truth and tag_of(S, c) == INT then S.learned[c.id] = 0 end   -- else it may be 0.0
  if op == "bin" and ((p == "eq" and truth) or (p == "ne" and not truth)) then
    local x, k = a:match("^v(%d+)$"), b:match("^k(.+)$")
    if not x then x, k = b:match("^v(%d+)$"), a:match("^k(.+)$") end
    x = tonumber(x)
    -- 1 == 1.0: equality gives the value only between integers
    if x and k and k:match("^%-?%d+$") and tag_of(S, { id = x }) == INT then S.learned[x] = alu.parse(k) end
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
    local first = st[1] == "bin" and 4 or #hir.defs(st) + 2
    for i = first, #st do
      local id = S.holder[st[i]]
      local f = id and kind_of(S, { id = id })
      if f then st.inputs = st.inputs or {}; st.inputs[st[i]] = f end
    end
  end
end
local function emit(S, st) annotate(S, st); S.out[#S.out + 1] = st end
-- A fresh object escapes when something PE does not follow needs it: it is allocated then, with the
-- words PE knows of it, and every reference to it becomes the real object.
escape = function(S, v)
  local id = v.base
  local size = assert(S.objects[id], "a frame or stack address escapes")
  local t = hir.temp()
  clobber(S, t)
  S.out[#S.out + 1] = { "alloc", t, size }
  local obj = new_value(S, t)
  local words = {}
  for name, x in pairs(S.env) do
    local o = name:match("^" .. id .. ":(%-?%d+)$")
    if o then words[#words + 1] = { tonumber(o), x, name } end
  end
  table.sort(words, function(a, b) return a[1] < b[1] end)
  for _, w in ipairs(words) do S.env[w[3]] = nil end
  for k, x in pairs(S.env) do if x.base == id then S.env[k] = { id = obj } end end
  for _, w in ipairs(words) do
    local x = w[2].base == id and { id = obj } or refine(S, w[2])
    local o = x.base and escape(S, x) or x.const or where(S, x.id)   -- a fresh object it holds escapes first
    if x.const ~= 0 then S.out[#S.out + 1] = { "store", t, w[1], o } end
    S.env[place(obj, w[1])] = x.base and { id = S.holder[o] } or x   -- PE still knows its words
    if w[1] == TAG and x.const then S.ops["tag v" .. obj] = { const = x.const } end
  end
  return t
end
pe.operand, pe.emit, pe.escape = operand, emit, escape

-- A residual operation is named when it is written: `compute(h)` builds it with destination `h`.
-- `key` is the operation, by value; `kind` the tag its result has; a load through a pointer names the
-- place { base id, offset } it read, which then holds the value.
local function result(compute, o)
  o = o or {}
  return { compute = compute, key = o.key, kind = o.kind, at = o.at }
end

-- A variable, or the cell a handler names by its place { pointer variable, offset }.
local function slot_of(S, x)
  if type(x) ~= "table" then return x end
  local p = S.env[x[1]]
  return cell(p.base, p.offset + x[2])
end
-- Where a value written to a slot is computed: a stack cell's register in the ring, a frame cell's
-- register if the unit caches it, else the slot itself.
local function home(S, s)
  local b, o = cell_of(s)
  if b == "S" and S.turn then return "r" .. (o + S.turn) % vm.NREGS end
  return S.cache and S.cache[s] or s
end

---------------------------------------------------------------------------------------------------------
-- The partial binding: the leaves of hir.MEANING on PE's values
---------------------------------------------------------------------------------------------------------
local partial = {}
function partial.lit(_, k) return { const = k } end
function partial.read(S, x)
  if alu.is(x) then return { const = x } end
  x = slot_of(S, x)
  if x:match("^O%d+:") then return refine(S, S.env[x] or { const = 0 }) end   -- fresh words start at zero
  return refine(S, bind(S, x))
end
function partial.write(S, s, v)
  s = slot_of(S, s)
  if v.compute then
    local skip = { [s] = true }
    for _, e in ipairs(S.consumed or {}) do skip[slot_of(S, e)] = true end   -- operands consumed here
    local h = home(S, s)
    local st = v.compute(h); annotate(S, st)     -- the operands are read before `h` is overwritten
    clobber(S, h, skip)
    S.out[#S.out + 1] = st
    -- an operation PE only knew of is now computed: its value is the one PE knew of
    local old = v.key and S.ops[v.key]
    local id = old and old.id and not next(S.locations[old.id]) and old.id or new_value(S)
    hold(S, h, id)
    if v.key then S.ops[v.key] = { id = id }; OP_OF[id] = v.key end
    if v.kind then S.ops["tag v" .. id] = { const = v.kind } end
    if v.at then S.env[place(v.at[1], v.at[2])] = { id = id } end
    v = { id = id }
  end
  S.env[s] = v
end
function partial.tag(S, v)
  if v.base then return S.env[cell(v.base, TAG)] or { const = 0 } end
  if v.const ~= nil then return { const = hir.tag(v.const) } end
  local key = "tag " .. value_key(v)
  local x = computed(S, key)
  if x then return x end
  local y = operand(S, v)
  return result(function(h) return { "tag", h, y } end, { key = key, kind = INT })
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
  local key = "bin " .. p .. " " .. value_key(a) .. " " .. value_key(b)
  local done = computed(S, key)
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
  return result(function(h) return { "bin", p, h, x, y } end, { key = key, kind = kind })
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
function partial.alloc(S, n)
  if n.const ~= nil and not S.static then return { base = pe.new_object(S, n.const), offset = 0 } end
  local x = operand(S, n)
  return result(function(h) return { "alloc", h, x } end)
end
-- A word at a known offset, or at an index PE has a value for, is a place, whatever the base.
-- What a place holds, when PE can still give it: a constant, an object PE follows, or a value with a
-- location. A value whose every location was reused is gone: the place is forgotten, to be loaded again.
local function known_place(S, id, off)
  local name = place(id, off)
  local v = S.env[name]
  if not v then return nil end
  v = refine(S, v)
  if v.const ~= nil or v.base or where(S, v.id) then return v end
  S.env[name] = nil
end
function partial.load(S, o, i, op)
  if o.base and i.const ~= nil then return partial.read(S, cell(o.base, o.offset + i.const)) end
  local off = i.const ~= nil and i.const or i.id and "@" .. i.id
  local known = o.id and off and known_place(S, o.id, off)
  if known then return known end
  local x, y = operand(S, o), operand(S, i)
  return result(function(h) return { op or "load", h, x, y } end, {
    kind = (i.const == SHAPE or i.const == LEN) and INT or nil, at = o.id and off and { o.id, off } or nil })
end
-- Where nothing is promoted, a promotion is the load.
function partial.promote(S, o, i) return partial.load(S, o, i, "promote") end
-- The object whose word a `promote` statement asks for, when the word is not yet known: the version
-- must end there (lbbv.lua). Nil when it is known, or in an object PE follows.
function pe.promotion(S, st)
  local x = partial.read(S, st[3])
  if x.base or (x.id and known_place(S, x.id, st[4])) then return nil end
  return x
end
-- A store through a pointer PE did not allocate is written through. Another such pointer may be the
-- same object, and two offsets that are not both numbers may be the same word: what PE knows of such
-- words no longer holds. An index known not to be negative is not a header word.
function partial.store(S, o, i, v)
  if o.base and i.const ~= nil then S.env[cell(o.base, o.offset + i.const)] = v; return end
  local x, y, z = operand(S, o), operand(S, i), operand(S, v)
  emit(S, { "store", x, y, z })
  if v.base then v = { id = S.holder[z] } end    -- it escaped into the store
  if not o.id then return end
  local off = i.const ~= nil and i.const or "@" .. i.id
  local function apart(o1, o2)
    local n, y2 = type(o1) == "number" and o1 or o2, index_of(type(o1) == "number" and o2 or o1)
    local nonneg = known(S, "bin le k0 v" .. tostring(y2))
    return type(n) == "number" and n < 0 and nonneg and nonneg.const == 1
  end
  local stale = {}
  for k in pairs(S.env) do
    local b, o2 = place_of(k)
    if b and not (b == o.id and o2 == off) then
      local numbers = type(o2) == "number" and type(off) == "number"
      if (numbers and o2 == off and b ~= o.id) or (not numbers and not apart(off, o2)) then stale[#stale + 1] = k end
    end
  end
  for _, k in ipairs(stale) do S.env[k] = nil end
  S.env[place(o.id, off)] = v
  if i.const == TAG then S.ops["tag v" .. o.id] = v end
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
  return result(function(h) return { "ffi", h, name, sig, table.unpack(ops) } end, { kind = c_kind(r) })
end
function partial.cload(S, t, p, off)
  local x = operand(S, p)
  return result(function(h) return { "cload", h, t, x, off } end, { kind = c_kind(t) })
end
function partial.cstore(S, t, p, off, v)
  emit(S, { "cstore", t, operand(S, p), off, operand(S, v) })
end
-- a C string's address is only known where the program runs: the backend asks the runtime for it
function partial.cstr(_, text) return result(function(h) return { "cstr", h, text } end, { kind = INT }) end
pe.read, pe.write = partial.read, partial.write

-- The binding `h` hir.MEANING runs against, for state S.
function pe.binding(S)
  if not S.h then
    S.h = {}
    for name, f in pairs(partial) do S.h[name] = function(...) return f(S, ...) end end
  end
  return S.h
end
-- Run one data statement.
function pe.data(S, st)
  S.consumed = st.ends
  hir.MEANING[st[1]](pe.binding(S), st)
  S.consumed = nil
end

-- Know again the operand kinds a residual statement recorded. "@j" is the j-th value from the top of
-- the operand stack; a key may also be a place { pointer variable, offset } (a local, vm.lua).
function pe.bind_inputs(S, inputs)
  for s, kind in pairs(inputs) do
    local j = type(s) == "string" and tonumber(s:match("^@(%d+)$"))
    if j then local sp = S.env.M; s = cell(sp.base, sp.offset - j) end
    teach(S, partial.read(S, s), kind)
  end
end

---------------------------------------------------------------------------------------------------------
-- Materialization
---------------------------------------------------------------------------------------------------------
-- Put the values of `slots` where `to` says, or each in its own location. This is a parallel move: a
-- location already holding its value is left alone, a location is overwritten once nothing needs the
-- last copy it holds, and a cycle goes through a temp. A fresh object put anywhere escapes.
function pe.materialize(S, slots, to)
  local pend, dsts = {}, {}
  for _, s in ipairs(slots) do
    local raw = S.env[s] or bind(S, s)
    local dst = to and to[s] or s
    dsts[dst] = true
    if not (raw.id and S.locations[raw.id][dst]) then
      local v = refine(S, raw)
      if v.base then escape(S, v); v = S.env[s] end
      pend[#pend + 1] = { dst, v }
    end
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
      drop(S, dst)
      if v.const ~= nil then S.out[#S.out + 1] = { "const", dst, v.const }
      else S.out[#S.out + 1] = { "mov", dst, where(S, v.id) }; hold(S, dst, v.id) end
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
-- `static`: PE of source code, before it is lowered. Its objects are not followed: what an object's words
-- hold at a join is for the versions of the VM to know (context.lua), not for this PE.
function pe.new_state(static)
  return { static = static, env = {}, locations = {}, holder = {}, ops = {}, learned = {}, out = {}, objects = {}, stack_base = 0 }
end
-- A copy of S for one arm of an `if`.
local function copy_state(S)
  local locations = {}
  for id, l in pairs(S.locations) do locations[id] = copy(l) end
  return { env = copy(S.env), locations = locations, holder = copy(S.holder), ops = copy(S.ops),
           learned = copy(S.learned), out = {}, objects = S.objects, turn = S.turn, cache = S.cache,
           stack_base = S.stack_base, static = S.static }
end
local function same(a, b)
  return (a.const ~= nil and a.const == b.const) or (a.id ~= nil and a.id == b.id)
      or (a.base ~= nil and a.base == b.base and a.offset == b.offset)
end

-- Liveness is a fact of the context: a loop or block carries `live` (at its head) and `after` (after
-- it), a `cont` may carry `live` (at its target), an `if` carries `after` (after its join). Without
-- them every assigned variable is live.
-- `exits.leave(S, id, value)` makes exit `id` leave the state as its target expects; it returns the
-- statements that move F and M, and the operand for `value`. Returns true when the list terminated.
local function run(S, list, loops, exits)
  for _, st in ipairs(list) do
    local op = st[1]
    if st.inputs then pe.bind_inputs(S, st.inputs) end
    if hir.MEANING[op] then pe.data(S, st)
    elseif op == "if" then
      local c = partial.read(S, st[2])
      if c.const ~= nil or c.base then           -- an address is never zero
        if run(S, (c.base or alu.truth(c.const)) and st[3] or st[4], loops, exits) then return true end
      else
        local cond = operand(S, c)
        local arms = {}
        for i = 3, 4 do
          local arm = copy_state(S)
          pe.learn(arm, c, i == 3)
          arm.term = run(arm, st[i], loops, exits)
          arms[i] = arm
        end
        local kind = kind_of(S, c)
        S.out[#S.out + 1] = { "if", cond, arms[3].out, arms[4].out, after = st.after,
                              inputs = kind and { [cond] = kind } }
        local live = {}
        for i = 3, 4 do if not arms[i].term then live[#live + 1] = arms[i] end end
        if #live == 0 then return true end
        if #live == 1 then
          local a = live[1]
          S.env, S.locations, S.holder, S.ops, S.learned = a.env, a.locations, a.holder, a.ops, a.learned
        else
          -- At the join, a variable whose value differs between the arms gets a new value, in its own
          -- location; a value both arms have stays where both have it.
          local a, b = live[1], live[2]
          local keys = {}
          for _, x in ipairs(live) do for s in pairs(x.env) do keys[s] = true end end
          local diff = {}
          for s in pairs(keys) do
            if not place_of(s) and not s:match("^O%d+:")
               and not same(a.env[s] or { d = s }, b.env[s] or { d = s }) then
              diff[#diff + 1] = s
            end
          end
          table.sort(diff)
          diff = only(diff, st.after)
          local kinds = {}                       -- a tag both arms know is known after the join
          for _, s in ipairs(diff) do
            local ta = a.env[s] and tag_of(a, refine(a, a.env[s]))
            local tb = b.env[s] and tag_of(b, refine(b, b.env[s]))
            if ta and ta == tb then kinds[s] = ta end
          end
          for _, x in ipairs(live) do pe.materialize(x, diff) end
          S.env, S.locations, S.holder, S.ops, S.learned = {}, {}, {}, {}, {}
          for k, x in pairs(a.ops) do
            local y = b.ops[k]
            if y and same(refine(a, x), refine(b, y)) then S.ops[k] = refine(a, x) end
          end
          for id, k in pairs(a.learned) do if b.learned[id] == k then S.learned[id] = k end end
          for s, v in pairs(a.env) do
            local w = b.env[s]
            if w and same(v, w) then S.env[s] = v end
          end
          for id, l in pairs(a.locations) do
            if b.locations[id] then
              S.locations[id] = {}
              for x in pairs(l) do
                if b.locations[id][x] and b.holder[x] == id then S.locations[id][x] = true; S.holder[x] = id end
              end
            end
          end
          for _, s in ipairs(diff) do
            local id = new_value(S, s)
            S.env[s] = { id = id }
            if kinds[s] then S.ops["tag v" .. id] = { const = kinds[s] } end
          end
        end
      end
    elseif op == "loop" or op == "block" then
      -- what the body assigns; of it, what is live at the head and after the loop; and whether a
      -- `break` leaves it
      local as = util.sorted_keys(hir.assigned(st[2]))
      local L = { assigned = as, head = only(as, st.live), after = only(as, st.after), broken = false }
      local out0 = S.out
      for k in pairs(S.env) do if place_of(k) then S.env[k] = nil end end   -- its body stores who knows what
      if op == "loop" then
        pe.materialize(S, L.head)
        -- What the body writes changes from one iteration to the next: a value only in a location the
        -- body overwrites moves out before the loop, and the head's variables hold new values.
        local skip = {}
        for _, s in ipairs(as) do skip[s] = true end
        for _, s in ipairs(as) do clobber(S, s, skip) end
        for _, s in ipairs(as) do S.env[s] = { id = new_value(S, s) } end
      end
      S.out = {}
      loops[#loops + 1] = L
      local term = run(S, st[2], loops, exits)
      if not term then
        if op == "loop" then pe.materialize(S, L.head)
        else pe.materialize(S, L.after); L.broken = true end
      end
      loops[#loops] = nil
      out0[#out0 + 1] = { op, S.out, live = st.live, after = st.after }
      S.out = out0
      if not L.broken then return true end        -- nothing leaves it: what follows is unreachable
      for _, s in ipairs(as) do
        clobber(S, s, { [s] = true })
        S.env[s] = { id = new_value(S, s) }
      end
      for k in pairs(S.env) do if place_of(k) then S.env[k] = nil end end
    elseif op == "break" or op == "cont" then
      local L = loops[#loops - (st[2] or 0)]
      if op == "cont" then
        pe.materialize(S, st.live and only(L.assigned, st.live) or L.head)
      else
        pe.materialize(S, L.after)
        L.broken = true
      end
      emit(S, { op, st[2] or 0, live = st.live })
      return true
    elseif op == "exit" then
      local moves, value = exits.leave(S, st[2], st[3] and partial.read(S, st[3]))
      for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
      emit(S, { "exit", st[2], value })
      return true
    elseif op == "halt" or op == "ret" then emit(S, { op, operand(S, partial.read(S, st[2])) }); return true
    elseif op == "call" or op == "calli" then
      local a = {}
      for i, x in ipairs(st[4]) do a[i] = operand(S, partial.read(S, x)) end
      local f = op == "calli" and operand(S, partial.read(S, st[3])) or st[3]
      for k in pairs(S.env) do if place_of(k) then S.env[k] = nil end end   -- the callee may store anywhere
      partial.write(S, st[2], result(function(h) return { op, h, f, a } end))
    elseif op == "tail" then
      local a = {}
      for i, x in ipairs(st[3]) do a[i] = operand(S, partial.read(S, x)) end
      emit(S, { "tail", st[2], a })
      return true
    else error("pe: " .. op) end
  end
  return false
end

-- PE a structured list under state S. Returns the residual list.
function pe.unit(S, list, exits)
  run(S, list, {}, exits)
  return S.out
end

return pe
