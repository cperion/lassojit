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
local KIND, EXT = hir.KIND, hir.EXT
local INLINE, GROW_CAP, GROW_BUF = hir.INLINE_SLOTS, hir.GROW_CAP, hir.GROW_BUF
local GROW = hir.GROW
local G_EMPTY, G_U8, G_I32, G_F64, G_VAL = hir.G_EMPTY, hir.G_U8, hir.G_I32, hir.G_F64, hir.G_VAL

-- if tag(x) == tag then `rest` else halt with a type error
local function is(x, tag, rest)
  return { { "tag", "_c", x }, { "bin", "eq", "_c", "_c", tag }, { "if", "_c", rest, { { "halt", hir.ERR_TYPE } } } }
end
-- if tag(x) == TABLE or tag(x) == GROW then `rest` else halt with a type error
local function is_aggregate(x, rest)
  return { { "tag", "_k", x }, { "bin", "eq", "_c", "_k", hir.TABLE },
           { "if", "_c", rest, { { "bin", "eq", "_c", "_k", GROW }, { "if", "_c", rest, { { "halt", hir.ERR_TYPE } } } } } }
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
-- read / write a known slot `x` (>= 0) of table `t`: inline for 0..7, overflow val-grow EXT for >= 8
local function tslot_get(dst, t, x)
  return {
    { "bin", "lt", "_c", x, INLINE },
    { "if", "_c",
      { { "load", dst, t, x } },
      { { "load", "_e", t, EXT }, { "load", "_b", "_e", GROW_BUF },
        { "bin", "sub", "_i", x, INLINE }, { "load", dst, "_b", "_i" } } }
  }
end
local function tslot_set(t, s, x, v)
  return {
    { "bin", "lt", "_c", x, INLINE },
    { "if", "_c",
      { { "kget", "_fk", "fkind", s, x },
        { "bin", "eq", "_c", "_fk", 0 },
        { "if", "_c",
          { { "store", t, x, v } },
          { { "tag", "_tv", v },
            { "bin", "eq", "_c", "_tv", "_fk" },
            { "if", "_c",
              { { "store", t, x, v } },
              { { "kget", "_w", "widen", s, x },
                { "store", t, x, v },
                { "store", t, SHAPE, "_w" } } } } } },
      { { "load", "_e", t, EXT }, { "load", "_b", "_e", GROW_BUF },
        { "bin", "sub", "_i", x, INLINE }, { "store", "_b", "_i", v } } }
  }
end
local function cat(...)
  local l = {}
  for _, x in ipairs { ... } do for _, s in ipairs(x) do l[#l + 1] = s end end
  return l
end

-- Create a grow header object in `dst` with kind `k`, length `len`, capacity `cap`, buffer `buf`.
local function grow_header(dst, k, len, cap, buf)
  return { { "alloc", dst, 2 }, { "store", dst, TAG, GROW }, { "store", dst, KIND, k },
           { "store", dst, META, 0 }, { "store", dst, LEN, len },
           { "store", dst, GROW_CAP, cap }, { "store", dst, GROW_BUF, buf } }
end

-- Byte offset of element index `idx` for element size `sz` (1, 4, or 8).
local function byte_off(dst, idx, sz)
  if sz == 1 then return {}, idx end
  return { { "bin", "mul", dst, idx, sz } }, dst
end

-- Widen a scalar grow `g` (of `ctype` / `sz` bytes) in place to `G_VAL`.
-- If `for_push` is true, ensures capacity >= len + 1.
local function widen_to_val(g, ctype, sz, for_push)
  local off_code, off_v = byte_off("_o", "_j", sz)
  local cap_code
  if for_push then
    cap_code = {
      { "bin", "eq", "_c", "_l", "_p" },
      { "if", "_c", {
          { "bin", "eq", "_c", "_p", 0 },
          { "if", "_c", { { "const", "_nc", 8 } }, { { "bin", "mul", "_nc", "_p", 2 } } } },
        { { "mov", "_nc", "_p" } } }
    }
  else
    cap_code = { { "mov", "_nc", "_p" } }
  end
  return cat(
    { { "load", "_l", g, LEN }, { "load", "_p", g, GROW_CAP }, { "load", "_b", g, GROW_BUF } },
    cap_code,
    { { "alloc", "_nb", "_nc" },
      { "const", "_j", 0 },
      { "loop", {
          { "bin", "lt", "_c", "_j", "_l" },
          { "if", "_c", cat(off_code, {
              { "rload", "_w", ctype, "_b", off_v },
              { "store", "_nb", "_j", "_w" },
              { "bin", "add", "_j", "_j", 1 },
              { "tag", "_c", "_j" }, { "bin", "eq", "_c", "_c", hir.INT },
              { "if", "_c", {}, { { "halt", hir.ERR_TYPE } } }
            }), { { "break" } } } } },
      { "store", g, GROW_CAP, "_nc" }, { "store", g, GROW_BUF, "_nb" }, { "store", g, KIND, G_VAL } })
end

-- Push `v` onto a `G_VAL` grow `g` (which PE knows has TAG == GROW).
local function val_grow_push(g, v)
  return {
    { "load", "_l", g, LEN }, { "load", "_p", g, GROW_CAP }, { "load", "_b", g, GROW_BUF },
    { "bin", "eq", "_c", "_l", "_p" },
    { "if", "_c", {
        { "bin", "eq", "_c", "_p", 0 },
        { "if", "_c", { { "const", "_nc", 8 } }, { { "bin", "mul", "_nc", "_p", 2 } } },
        { "alloc", "_nb", "_nc" },
        { "const", "_j", 0 },
        { "loop", {
            { "bin", "lt", "_c", "_j", "_l" },
            { "if", "_c", {
                { "load", "_w", "_b", "_j" }, { "store", "_nb", "_j", "_w" },
                { "bin", "add", "_j", "_j", 1 },
                { "tag", "_c", "_j" }, { "bin", "eq", "_c", "_c", hir.INT },
                { "if", "_c", {}, { { "halt", hir.ERR_TYPE } } }
              }, { { "break" } } } } },
        { "store", g, GROW_CAP, "_nc" }, { "store", g, GROW_BUF, "_nb" },
        { "mov", "_b", "_nb" } }, {} },
    { "store", "_b", "_l", v },
    { "bin", "add", "_l", "_l", 1 },
    { "store", g, LEN, "_l" }
  }
end

-- Push a matching scalar `v` onto a scalar grow `g` (`ctype`, `sz` bytes).
local function scalar_grow_push(g, v, ctype, sz)
  local off_code, off_v = byte_off("_o", "_l", sz)
  local copy_len_code, copy_len_v = byte_off("_bl", "_l", sz)
  local alloc_new = {
    { "bin", "eq", "_c", "_p", 0 },
    { "if", "_c",
      { { "const", "_nc", 8 }, { "ralloc", "_nb", 8 * sz } },
      cat({ { "bin", "mul", "_nc", "_p", 2 } },
        is("_nc", hir.INT, cat(
          sz == 1 and { { "mov", "_bs", "_nc" } } or { { "bin", "mul", "_bs", "_nc", sz } },
          { { "ralloc", "_nb", "_bs" } }))) }
  }
  return cat(
    { { "load", "_l", g, LEN }, { "load", "_p", g, GROW_CAP }, { "load", "_b", g, GROW_BUF },
      { "bin", "eq", "_c", "_l", "_p" },
      { "if", "_c", cat(alloc_new, {
          { "bin", "lt", "_c", 0, "_l" },
          { "if", "_c", cat(copy_len_code, {
              { "addr", "_da", "_nb" }, { "addr", "_sa", "_b" },
              { "ffi", "_r", "memcpy", "ptr,ptr,u64>ptr", "_da", "_sa", copy_len_v } }), {} },
          { "store", g, GROW_CAP, "_nc" }, { "store", g, GROW_BUF, "_nb" },
          { "mov", "_b", "_nb" } }), {} } },
    off_code,
    { { "rstore", ctype, "_b", off_v, v },
      { "bin", "add", "_l", "_l", 1 },
      { "store", g, LEN, "_l" } })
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
        { "if", "_c", cat(tslot_get("_f", "_m", "_x"), { { "calli", dst, "_f", { a, b } } }), bad } })))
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

local GROW_KINDS = { empty = G_EMPTY, u8 = G_U8, i32 = G_I32, f64 = G_F64, val = G_VAL }

local function grow_get(dst, g, i)
  local body = {
    { "promote", "_k", g, KIND },
    { "bin", "eq", "_c", "_k", G_I32 },
    { "if", "_c",
      { { "load", "_b", g, GROW_BUF }, { "bin", "mul", "_o", i, 4 }, { "rload", dst, "i32", "_b", "_o" } },
      { { "bin", "eq", "_c", "_k", G_F64 },
        { "if", "_c",
          { { "load", "_b", g, GROW_BUF }, { "bin", "mul", "_o", i, 8 }, { "rload", dst, "f64", "_b", "_o" } },
          { { "bin", "eq", "_c", "_k", G_U8 },
            { "if", "_c",
              { { "load", "_b", g, GROW_BUF }, { "rload", dst, "u8", "_b", i } },
              { { "load", "_b", g, GROW_BUF }, { "load", dst, "_b", i } } } } } } }
  }
  return is(g, GROW, is(i, hir.INT, in_bounds(g, i, body)))
end

local function grow_set(g, i, v)
  local function set_scalar(ctype, sz, req_tag)
    local off_code, off_v = byte_off("_o", i, sz)
    return {
      { "tag", "_t", v }, { "bin", "eq", "_c", "_t", req_tag },
      { "if", "_c",
        cat({ { "load", "_b", g, GROW_BUF } }, off_code, { { "rstore", ctype, "_b", off_v, v } }),
        cat(widen_to_val(g, ctype, sz, false), { { "load", "_b", g, GROW_BUF }, { "store", "_b", i, v } }) }
    }
  end
  local body = {
    { "promote", "_k", g, KIND },
    { "bin", "eq", "_c", "_k", G_I32 },
    { "if", "_c", set_scalar("i32", 4, hir.INT),
      { { "bin", "eq", "_c", "_k", G_F64 },
        { "if", "_c", set_scalar("f64", 8, hir.FLOAT),
          { { "bin", "eq", "_c", "_k", G_U8 },
            { "if", "_c", set_scalar("u8", 1, hir.INT),
              { { "load", "_b", g, GROW_BUF }, { "store", "_b", i, v } } } } } } }
  }
  return is(g, GROW, is(i, hir.INT, in_bounds(g, i, body)))
end

local function grow_push(g, v)
  local function push_scalar(ctype, sz, req_tag)
    return {
      { "tag", "_t", v }, { "bin", "eq", "_c", "_t", req_tag },
      { "if", "_c",
        scalar_grow_push(g, v, ctype, sz),
        cat(widen_to_val(g, ctype, sz, true),
            { { "load", "_l", g, LEN }, { "load", "_b", g, GROW_BUF },
              { "store", "_b", "_l", v }, { "bin", "add", "_l", "_l", 1 }, { "store", g, LEN, "_l" } }) }
    }
  end
  local from_empty = {
    { "tag", "_t", v }, { "bin", "eq", "_c", "_t", hir.INT },
    { "if", "_c",
      { { "ralloc", "_b", 8 * 4 }, { "rstore", "i32", "_b", 0, v },
        { "store", g, KIND, G_I32 }, { "store", g, GROW_CAP, 8 }, { "store", g, GROW_BUF, "_b" }, { "store", g, LEN, 1 } },
      { { "bin", "eq", "_c", "_t", hir.FLOAT },
        { "if", "_c",
          { { "ralloc", "_b", 8 * 8 }, { "rstore", "f64", "_b", 0, v },
            { "store", g, KIND, G_F64 }, { "store", g, GROW_CAP, 8 }, { "store", g, GROW_BUF, "_b" }, { "store", g, LEN, 1 } },
          { { "alloc", "_b", 8 }, { "store", "_b", 0, v },
            { "store", g, KIND, G_VAL }, { "store", g, GROW_CAP, 8 }, { "store", g, GROW_BUF, "_b" }, { "store", g, LEN, 1 } } } } }
  }
  local body = {
    { "promote", "_k", g, KIND },
    { "bin", "eq", "_c", "_k", G_I32 },
    { "if", "_c", push_scalar("i32", 4, hir.INT),
      { { "bin", "eq", "_c", "_k", G_F64 },
        { "if", "_c", push_scalar("f64", 8, hir.FLOAT),
          { { "bin", "eq", "_c", "_k", G_U8 },
            { "if", "_c", push_scalar("u8", 1, hir.INT),
              { { "bin", "eq", "_c", "_k", G_VAL },
                { "if", "_c", val_grow_push(g, v), from_empty } } } } } } }
  }
  return is(g, GROW, body)
end

local library = {
  -- Arrays expand to typed grows: `anew n` starts as an `i32` grow (all 0s) and widens to `val` on non-INT.
  anew = function(st)                            -- anew dst n
    local dst, n = st[2], st[3]
    return is(n, hir.INT, cat(
      { { "bin", "mul", "_bs", n, 4 }, { "ralloc", "_b", "_bs" } },
      grow_header("_o", G_I32, n, n, "_b"),
      { { "mov", dst, "_o" } }))
  end,
  alen = function(st) return is(st[3], GROW, { { "load", st[2], st[3], LEN } }) end,
  aget = function(st) return grow_get(st[2], st[3], st[4]) end,
  aset = function(st) return grow_set(st[2], st[3], st[4]) end,
  -- Typed grows (`empty`, `u8`, `i32`, `f64`, `val`)
  gnew = function(st)                            -- gnew dst [kind]
    local k = GROW_KINDS[st[3] or "empty"]
    assert(k ~= nil, "unknown grow kind: " .. tostring(st[3]))
    return cat(grow_header("_o", k, 0, 0, 0), { { "mov", st[2], "_o" } })
  end,
  glen = function(st) return is(st[3], GROW, { { "load", st[2], st[3], LEN } }) end,
  gget = function(st) return grow_get(st[2], st[3], st[4]) end,
  gset = function(st) return grow_set(st[2], st[3], st[4]) end,
  gpush = function(st) return grow_push(st[2], st[3]) end,
  -- String literal as a `u8` grow with a trailing zero byte past LEN.
  snew = function(st)                            -- snew dst text
    local dst, text = st[2], st[3]
    local n = #text
    local init = n > 0 and {
      { "cstr", "_s", text }, { "addr", "_da", "_b" },
      { "ffi", "_r", "memcpy", "ptr,ptr,u64>ptr", "_da", "_s", n }
    } or {}
    return cat({ { "ralloc", "_b", n + 1 } }, init, grow_header("_o", G_U8, n, n + 1, "_b"), { { "mov", dst, "_o" } })
  end,
  -- Inline-8 records (tables) with `val`-grow overflow extension EXT
  tnew = function(st)                            -- tnew dst
    return { { "alloc", "_o", INLINE }, { "store", "_o", TAG, hir.TABLE }, { "store", "_o", META, 0 },
             { "store", "_o", SHAPE, 0 }, { "store", "_o", EXT, 0 }, { "mov", st[2], "_o" } }
  end,
  tmeta = function(st) return is_aggregate(st[3], { { "load", st[2], st[3], META } }) end,
  tsetmeta = function(st) return is_aggregate(st[2], { { "store", st[2], META, st[3] } }) end,
  tget = function(st)                            -- tget dst t name: 0 when the field is absent
    local dst, t = st[2], st[3]
    return is(t, hir.TABLE, cat(slot(t, hir.symbol(st[4])), { { "bin", "le", "_c", 0, "_x" },
      { "if", "_c", tslot_get(dst, t, "_x"), { { "const", dst, 0 } } } }))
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
    return numeric(p, function() return at(p, off, function(q, k) return { { "rload", dst, t, q, k } } end) end)
  end,
  cput = function(st)
    local t, p, off, v = st[2], st[3], st[4], st[5]
    hir.ctype(t)
    return numeric(p, function()
      return numeric(v, function() return at(p, off, function(q, k) return { { "rstore", t, q, k, v } } end) end)
    end)
  end,

  tset = function(st)                            -- tset t name v: a new field moves the table to the next shape
    local t, sym, v = st[2], hir.symbol(st[3]), st[4]
    local add_ext = cat(
      { { "kget", "_y", "successor", "_s", sym },
        { "bin", "eq", "_c", "_x", INLINE },
        { "if", "_c",
          cat({ { "alloc", "_nb", 8 } }, grow_header("_e", G_VAL, 0, 8, "_nb"), { { "store", t, EXT, "_e" } }),
          { { "load", "_e", t, EXT } } } },
      is("_e", GROW, val_grow_push("_e", v)),
      { { "store", t, SHAPE, "_y" } })
    local add_inline = {
      { "tag", "_tv", v },
      { "bin", "eq", "_c", "_tv", hir.INT },
      { "if", "_c",
        { { "kget", "_y", "successor_i", "_s", sym }, { "store", t, "_x", v }, { "store", t, SHAPE, "_y" } },
        { { "bin", "eq", "_c", "_tv", hir.FLOAT },
          { "if", "_c",
            { { "kget", "_y", "successor_f", "_s", sym }, { "store", t, "_x", v }, { "store", t, SHAPE, "_y" } },
            { { "bin", "eq", "_c", "_tv", GROW },
              { "if", "_c",
                { { "kget", "_y", "successor_g", "_s", sym }, { "store", t, "_x", v }, { "store", t, SHAPE, "_y" } },
                { { "kget", "_y", "successor", "_s", sym }, { "store", t, "_x", v }, { "store", t, SHAPE, "_y" } } } } } } }
    }
    return is(t, hir.TABLE, cat(slot(t, sym), { { "bin", "le", "_c", 0, "_x" },
      { "if", "_c", tslot_set(t, "_s", "_x", v),
        { { "kget", "_x", "count", "_s" },
          { "bin", "lt", "_c", "_x", INLINE },
          { "if", "_c", add_inline, add_ext } } } }))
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
    elseif op == "un" and hir.UN[st[2]] then
      for _, s in ipairs(numeric(st[4], function() return { copy(st) } end)) do out[#out + 1] = s end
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
