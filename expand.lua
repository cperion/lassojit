-- The library: the high-level operations of HIR, written once in HIR over the primitives.
--
-- A program may use arrays and tables (`anew alen aget aset`, `tnew tmeta tsetmeta tget tset`), C functions
-- (`ccall`: its arguments checked, then the primitive `ffi`), and
-- `+` and `%` carry the checks and the hook of the language. None of them is an operation of the IR: each is replaced, before anything else sees the program, by the HIR that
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

-- a + b: a table on the left calls its metatable's @add hook with both operands; its result is the sum
local function add(st)
  local dst, a, b = st[3], st[4], st[5]
  local bad = { { "halt", hir.ERR_TYPE } }
  local hook = cat({ { "load", "_m", a, META } },
    is("_m", hir.TABLE, cat(slot("_m", hir.SYM_ADD), { { "bin", "le", "_c", 0, "_x" },
      { "if", "_c", { { "load", "_f", "_m", "_x" }, { "calli", dst, "_f", { a, b } } }, bad } })))
  return { { "tag", "_c", a }, { "bin", "eq", "_c", "_c", hir.TABLE }, { "if", "_c", hook, { st } } }
end
-- a % b: two integers, and a divisor that is not zero
local function mod(st)
  local dst, a, b = st[3], st[4], st[5]
  return is(a, hir.INT, is(b, hir.INT, { { "bin", "ne", "_c", b, 0 },
    { "if", "_c", { st }, { { "halt", hir.ERR_ZERO } } } }))
end
local prims = { add = add, mod = mod }

-- if x is a number (an int or a float) then `rest` else halt with a type error
local function numeric(x, rest)
  return { { "tag", "_c", x }, { "bin", "eq", "_n", "_c", hir.INT }, { "bin", "eq", "_c", "_c", hir.FLOAT },
           { "bin", "add", "_c", "_c", "_n" }, { "if", "_c", rest, { { "halt", hir.ERR_TYPE } } } }
end

-- if x has the kind C type t's values have (an int, or a number) then `rest` else halt with a type error
local function check(t, x, rest)
  return hir.ctype(t).class == "i" and is(x, hir.INT, rest) or numeric(x, rest)
end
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
    local body = { { "ffi", table.unpack(st, 2) } }
    for j = #args, 1, -1 do body = check(args[j], st[4 + j], body) end
    return body
  end,
  -- cget dst type p off, cput type p off v: C memory at pointer p, an int, plus the offset off
  cget = function(st)
    local dst, t, p, off = st[2], st[3], st[4], st[5]
    hir.ctype(t)
    return is(p, hir.INT, at(p, off, function(q, k) return { { "cload", dst, t, q, k } } end))
  end,
  cput = function(st)
    local t, p, off, v = st[2], st[3], st[4], st[5]
    hir.ctype(t)
    return is(p, hir.INT, check(t, v, at(p, off, function(q, k) return { { "cstore", t, q, k, v } } end)))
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
