-- The library: the high-level operations of HIR, written once in HIR over the primitives.
--
-- A program may use arrays and tables (`anew alen aget aset`, `tnew tmeta tsetmeta tget tset`) and C
-- (`ccall cget cput`: their arguments checked, then the primitives), and the arithmetic primitives carry
-- the checks of the language: on the kinds of their operands, `+`'s hook, `%`'s divisor. None of the
-- library's operations is an operation of the IR: each is replaced, before anything else sees the program, by the HIR that
-- gives it its meaning (checks that halt with an error code, loads and stores of header words, a
-- shape promoted so that a field's slot is a constant). The reference interpreter, the partial
-- evaluator, lowering and the VM all run these same statements.
--
-- The scratch variables begin with `_`; an expansion leaves them dead, so they share their names.
local hir = require "hir"
local alu = require "alu"

local expand = {}

local TAG, SHAPE, META, LEN = hir.TAG, hir.SHAPE, hir.META, hir.LEN

-- if tag(x) == tag then `rest` else halt with a type error
local function is(x, tag, rest)
  return { { "tag", "_c", x }, { "bin", "eq", "_c", "_c", tag }, { "if", "_c", rest, { { "halt", hir.ERR_TYPE } } } }
end
-- if 0 <= i < length(a) then `rest` else halt with a bounds error
local function in_bounds(a, i, rest)
  local bad = { { "halt", hir.ERR_BOUNDS } }
  return { { "load", "_n", a, LEN }, { "bin", "lt", "_c", i, "_n" },
           { "if", "_c", { { "bin", "le", "_c", 0, i }, { "if", "_c", rest, bad } }, bad } }
end
-- the slot of field `sym` in the shape of table t, in `_x`: the table's shape is promoted, so that
-- `_x` is a constant in what follows
local function slot(t, sym)
  return { { "promote", "_s", t, SHAPE }, { "kget", "_x", "slots", "_s", sym } }
end
local function cat(...)
  local l = {}
  for _, x in ipairs { ... } do for _, s in ipairs(x) do l[#l + 1] = s end end
  return l
end

-- The kinds of a primitive's operands. `kinds(x, rest, other)`: `rest()` when x is an int, `rest()` again
-- when it is a float, so that each copy knows which, and `other` when it is neither. A test on a kind
-- PE knows folds away; on one it does not, the arms continue knowing it.
local function kinds(x, rest, other)
  return { { "tag", "_k", x }, { "bin", "eq", "_c", "_k", hir.INT },
           { "if", "_c", rest(), { { "bin", "eq", "_c", "_k", hir.FLOAT }, { "if", "_c", rest(), other } } } }
end
local function copy(st) return { table.unpack(st) } end

-- a op b on two numbers (+ - * / < <=): anything else is a type error, but a table on the left of `+`,
-- which calls its metatable's @add hook with both operands: its result is the sum
local function arith(st)
  local dst, a, b = st[3], st[4], st[5]
  local bad = { { "halt", hir.ERR_TYPE } }
  local other = bad
  if st[2] == "add" then
    local hook = cat({ { "load", "_m", a, META } },
      is("_m", hir.TABLE, cat(slot("_m", hir.SYM_ADD), { { "bin", "le", "_c", 0, "_x" },
        { "if", "_c", { { "load", "_f", "_m", "_x" }, { "calli", dst, "_f", { a, b } } }, bad } })))
    other = { { "tag", "_c", a }, { "bin", "eq", "_c", "_c", hir.TABLE }, { "if", "_c", hook, bad } }
  end
  return kinds(a, function() return kinds(b, function() return { copy(st) } end, bad) end, other)
end
-- a == b, a ~= b: numbers compare as numbers, anything else by identity
local function equality(st)
  local a, b = st[4], st[5]
  return kinds(a, function() return kinds(b, function() return { copy(st) } end, { copy(st) }) end, { copy(st) })
end
-- a % b: two integers, and a divisor that is not zero
local function mod(st)
  local a, b = st[4], st[5]
  return is(a, hir.INT, is(b, hir.INT, { { "bin", "ne", "_c", b, 0 },
    { "if", "_c", { st }, { { "halt", hir.ERR_ZERO } } } }))
end
local prims = { add = arith, sub = arith, mul = arith, div = arith, lt = arith, le = arith,
                eq = equality, ne = equality, mod = mod }

-- `build()` if x is a number, knowing which kind; else halt with a type error. (A C value is a number:
-- an integer type's beyond an INT, a pointer, is a FLOAT.)
local function numeric(x, build) return kinds(x, build, { { "halt", hir.ERR_TYPE } }) end
-- the statements `f(q, k)` for C memory at p + off: k a constant offset, q the pointer it is from
local function at(p, off, f)
  if alu.is(off) then return f(p, off) end
  return is(off, hir.INT, cat({ { "bin", "add", "_a", p, off } }, f("_a", 0)))
end

local library = {
  anew = function(st)                            -- anew dst n
    local dst, n = st[2], st[3]
    return is(n, hir.INT, { { "alloc", "_o", n }, { "store", "_o", TAG, hir.ARRAY }, { "store", "_o", LEN, n },
                            { "mov", dst, "_o" } })
  end,
  alen = function(st) return is(st[3], hir.ARRAY, { { "load", st[2], st[3], LEN } }) end,
  aget = function(st)                            -- aget dst a i
    local dst, a, i = st[2], st[3], st[4]
    return is(a, hir.ARRAY, is(i, hir.INT, in_bounds(a, i, { { "load", dst, a, i } })))
  end,
  aset = function(st)                            -- aset a i v
    local a, i, v = st[2], st[3], st[4]
    return is(a, hir.ARRAY, is(i, hir.INT, in_bounds(a, i, { { "store", a, i, v } })))
  end,
  tnew = function(st)                            -- tnew dst
    return { { "alloc", "_o", 0 }, { "store", "_o", TAG, hir.TABLE }, { "store", "_o", META, 0 },
             { "store", "_o", SHAPE, 0 }, { "mov", st[2], "_o" } }
  end,
  tmeta = function(st) return is(st[3], hir.TABLE, { { "load", st[2], st[3], META } }) end,
  tsetmeta = function(st) return is(st[2], hir.TABLE, { { "store", st[2], META, st[3] } }) end,
  tget = function(st)                            -- tget dst t name: 0 when the field is absent
    local dst, t = st[2], st[3]
    return is(t, hir.TABLE, cat(slot(t, hir.symbol(st[4])), { { "bin", "le", "_c", 0, "_x" },
      { "if", "_c", { { "load", dst, t, "_x" } }, { { "const", dst, 0 } } } }))
  end,
  -- ccall dst name signature args...: each argument checked for its kind, then the C call
  ccall = function(st)
    local args = hir.signature(st[4])
    local function from(j)                        -- the arguments from j on checked, then the call
      if j > #args then return { { "ffi", table.unpack(st, 2) } } end
      return numeric(st[4 + j], function() return from(j + 1) end)
    end
    return from(1)
  end,
  -- cget dst type p off, cput type p off v: C memory at pointer p, a number, plus the offset off
  cget = function(st)
    local dst, t, p, off = st[2], st[3], st[4], st[5]
    hir.ctype(t)
    return numeric(p, function() return at(p, off, function(q, k) return { { "cload", dst, t, q, k } } end) end)
  end,
  cput = function(st)
    local t, p, off, v = st[2], st[3], st[4], st[5]
    hir.ctype(t)
    return numeric(p, function()
      return numeric(v, function() return at(p, off, function(q, k) return { { "cstore", t, q, k, v } } end) end)
    end)
  end,

  tset = function(st)                            -- tset t name v: a new field moves the table to the next shape
    local t, sym, v = st[2], hir.symbol(st[3]), st[4]
    return is(t, hir.TABLE, cat(slot(t, sym), { { "bin", "le", "_c", 0, "_x" },
      { "if", "_c", { { "store", t, "_x", v } },
        { { "kget", "_x", "count", "_s" }, { "kget", "_y", "successor", "_s", sym },
          { "store", t, "_x", v }, { "store", t, SHAPE, "_y" } } } }))
  end,
}

-- A list of statements with every library operation replaced by its HIR, at any depth.
function expand.list(list)
  local out = {}
  for _, st in ipairs(list) do
    local op = st[1]
    if library[op] then
      for _, s in ipairs(library[op](st)) do out[#out + 1] = s end
    elseif op == "bin" and prims[st[2]] then
      for _, s in ipairs(prims[st[2]](st)) do out[#out + 1] = s end
    elseif op == "if" then
      local copy = { op, st[2], expand.list(st[3]), expand.list(st[4]) }
      for k, v in pairs(st) do if type(k) ~= "number" then copy[k] = v end end
      out[#out + 1] = copy
    elseif op == "loop" or op == "block" then
      local copy = { op, expand.list(st[2]) }
      for k, v in pairs(st) do if type(k) ~= "number" then copy[k] = v end end
      out[#out + 1] = copy
    else out[#out + 1] = st end
  end
  return out
end

return expand
