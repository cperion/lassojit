-- The ALU: the guest's numbers and their arithmetic. One definition, used by the partial evaluator
-- (constant folding), by the reference interpreter and by the tests; native/rt.c and the stencils
-- implement the same rules on words.
--
-- There are two kinds of number, and the language is HIR alone, so the rules are chosen to be cheap
-- and exact on both sides:
--
--   INT    a signed 63-bit integer. + - * wrap around at 63 bits.
--   FLOAT  an IEEE double.
--
--   a + b, a - b, a * b   INT and INT give an INT; otherwise a FLOAT (an INT converts to its nearest double)
--   a / b                 always a FLOAT
--   a % b                 INT and INT only, b not zero: the result has the sign of b (floored)
--   a < b, <=, ==, ~=     1 or 0; INT against INT is exact; otherwise both are doubles (NaN is never equal)
--
-- A number is a Lua value: an INT is a Lua number when it is exact there (up to 2^53) and otherwise a
-- `big`; a FLOAT is a `float`. Equal numbers are the same Lua value, so `==` on them is identity, and
-- 0.0, -0.0 and each NaN are different constants.
local ffi = require "ffi"
local bit = require "bit"

local alu = {}

local I64 = ffi.typeof("int64_t")
local SAFE = 2 ^ 53

local floats, bigs = {}, {}                      -- interned: by the double's bytes, by the integer's text
local buffer = ffi.new("double[1]")

-- The FLOAT x.
function alu.float(x)
  buffer[0] = x
  local key = ffi.string(buffer, 8)
  local f = floats[key]
  if not f then f = { float = x }; floats[key] = f end
  return f
end

-- An int64 as an INT, wrapped to 63 bits.
local function wrapped(i)
  i = I64(bit.arshift(bit.lshift(i, 1), 1))
  if i >= -SAFE and i <= SAFE then return tonumber(i) end
  local key = tostring(i)
  local b = bigs[key]
  if not b then b = { big = i }; bigs[key] = b end
  return b
end

-- The INT of a Lua number (an integer value) or of an int64.
function alu.int(n)
  if type(n) == "number" then
    if n >= -SAFE and n <= SAFE then return n + 0 end      -- n + 0: no -0
    return wrapped(I64(n))
  end
  return wrapped(n)
end

-- What a Lua value is as a number: "int", "float", or nil.
function alu.kind(v)
  local t = type(v)
  if t == "number" then return "int" end
  if t == "table" then
    if v.float ~= nil then return "float" end
    if v.big ~= nil then return "int" end
  end
end
function alu.is(v) return alu.kind(v) ~= nil end

-- An INT as an int64, a number as a double.
function alu.i64(v) if type(v) == "number" then return I64(v) end return v.big end
function alu.double(v)
  if type(v) == "number" then return v end
  if v.float ~= nil then return v.float end
  return tonumber(v.big)
end

-- Is a number a true condition? Anything but 0 and 0.0 (and -0.0).
function alu.truth(v)
  if type(v) == "number" then return v ~= 0 end
  return not (v.float ~= nil and v.float == 0)
end

-- Exact text of a number, by kind: "12", "0x1.8p+1"; and back.
function alu.lit(v)
  if type(v) == "number" then return ("%d"):format(v) end
  if v.float ~= nil then
    local x = v.float
    if x ~= x then return "nan" elseif x == math.huge then return "inf" elseif x == -math.huge then return "-inf" end
    return ("%a"):format(x)
  end
  return (tostring(v.big):gsub("LL$", ""))
end
function alu.parse(s)
  if s == "nan" then return alu.float(0 / 0) elseif s == "inf" then return alu.float(math.huge)
  elseif s == "-inf" then return alu.float(-math.huge) end
  if s:match("^%-?%d+$") then return alu.int(assert(loadstring("return " .. s .. "LL"))()) end
  return alu.float(tonumber(s))
end

-- For people: an INT as digits, a FLOAT with a point (or exponent), as Lua 5.4 prints them.
function alu.show(v)
  local k = alu.kind(v)
  if k == "int" then return alu.lit(v) end
  if k ~= "float" then return tostring(v) end
  local s = ("%.14g"):format(v.float)
  if s:match("^%-?%d+$") then s = s .. ".0" end
  return s
end

---------------------------------------------------------------------------------------------------------
-- The primitives of HIR's `bin`
---------------------------------------------------------------------------------------------------------
local kind, double, int = alu.kind, alu.double, alu.int
local function both_int(a, b) return kind(a) == "int" and kind(b) == "int" end

local function arith(small, big, float)
  return function(a, b)
    if type(a) == "number" and type(b) == "number" then
      local r = small(a, b)
      if r > -SAFE and r < SAFE then return r end          -- exact: a rounded result of this size is true
    end
    if both_int(a, b) then return wrapped(big(alu.i64(a), alu.i64(b))) end
    return alu.float(float(double(a), double(b)))
  end
end

-- Comparisons give 1 or 0. Numbers that are not both INT compare as doubles; anything else (an
-- object) is equal only to itself.
local function compare(int_cmp, float_cmp)
  return function(a, b)
    local ka, kb = kind(a), kind(b)
    if ka and kb then
      if ka == "int" and kb == "int" then
        if type(a) == "number" and type(b) == "number" then return int_cmp(a, b) and 1 or 0 end
        return int_cmp(alu.i64(a), alu.i64(b)) and 1 or 0
      end
      return float_cmp(double(a), double(b)) and 1 or 0
    end
    return float_cmp(a, b) and 1 or 0
  end
end

alu.prim = {
  add = arith(function(a, b) return a + b end, function(a, b) return a + b end, function(a, b) return a + b end),
  sub = arith(function(a, b) return a - b end, function(a, b) return a - b end, function(a, b) return a - b end),
  mul = arith(function(a, b) return a * b end, function(a, b) return a * b end, function(a, b) return a * b end),
  div = function(a, b) return alu.float(double(a) / double(b)) end,
  mod = function(a, b)
    assert(both_int(a, b), "mod: integers only")
    local x, y = alu.i64(a), alu.i64(b)
    assert(y ~= 0, "mod: division by zero")
    if y == -1 then return 0 end
    local m = x % y
    if m ~= 0 and bit.bxor(m, y) < 0 then m = m + y end
    return wrapped(m)
  end,
  lt = compare(function(a, b) return a < b end, function(a, b) return a < b end),
  le = compare(function(a, b) return a <= b end, function(a, b) return a <= b end),
  eq = compare(function(a, b) return a == b end, function(a, b) return a == b end),
  ne = compare(function(a, b) return a ~= b end, function(a, b) return a ~= b end),
}

return alu
