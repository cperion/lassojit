-- The ALU: the guest's numbers and their arithmetic. One definition, used by the partial evaluator
-- (constant folding), by the reference interpreter and by the tests; native/rt.c and the stencils
-- implement the same rules on words.
--
-- There are two kinds of number, and the language is HIR alone, so the rules are chosen to be cheap
-- and exact on both sides:
--
--   INT    a signed 32-bit integer.
--   FLOAT  an IEEE double.
--
--   a + b, a - b, a * b   INT and INT give an INT when the result is one, else the result as a FLOAT (the
--                         nearest double: exact for + and -); otherwise a FLOAT (an INT converts exactly)
--   a / b                 always a FLOAT
--   a % b                 INT and INT only, b not zero: the result has the sign of b (floored)
--   a < b, <=, ==, ~=     1 or 0; INT against INT is exact; otherwise both are doubles (NaN is never equal)
--
-- An integer that is not an INT (a literal, a C value) is the FLOAT nearest it: exact up to 2^53.
--
-- An INT is a plain Lua number (integral, within signed 32 bits); a FLOAT is an interned
-- `{ float = x }`. Equal numbers are the same Lua value, so `==` on them is identity, and 0.0, -0.0
-- and each NaN are different constants.
local ffi = require "ffi"
local alu = {}

-- The image and the intern pool both use little-endian IEEE double bytes.
local buf = ffi.new("double[1]")
local le = ffi.abi("le")
function alu.pack(x)
  buf[0] = x
  local s = ffi.string(buf, 8)
  return le and s or s:reverse()
end
function alu.unpack(s)
  assert(#s == 8, "truncated double")
  ffi.copy(buf, le and s or s:reverse(), 8)
  return buf[0]
end

local floats = {}                                -- interned, by the double's bytes

-- The FLOAT x.
function alu.float(x)
  local key = alu.pack(x)
  local f = floats[key]
  if not f then f = { float = x }; floats[key] = f end
  return f
end

-- The number an integer is: an INT if it is one, else the nearest FLOAT.
local function number(i)
  if i == 0 then return 0 end                     -- integer multiplication can produce -0 on LuaJIT
  if i >= -0x80000000 and i <= 0x7fffffff then return i end
  return alu.float(i)
end

-- Like math.tointeger for numbers: return an integral Lua number in signed 64-bit range,
-- or nil. The upper bound is exclusive: 2^63 - 1 rounds to 2^63 as a double.
function alu.integer(n)
  if type(n) == "number" and n >= -2^63 and n < 2^63 and n == math.floor(n) then
    return n == 0 and 0 or n
  end
end

function alu.int(n) return number(alu.integer(n) or error("not an integer: " .. tostring(n))) end

-- What a Lua value is as a number: "int", "float", or nil.
function alu.kind(v)
  if type(v) == "number" and v >= -0x80000000 and v <= 0x7fffffff and v == math.floor(v) then return "int" end
  if type(v) == "table" and v.float ~= nil then return "float" end
end
function alu.is(v) return alu.kind(v) ~= nil end

-- An INT as a Lua integer, a number as a double.
function alu.i64(v) return v end
function alu.double(v)
  if type(v) == "table" then return v.float end
  return v + 0.0
end

-- Is a number a true condition? Anything but 0 and 0.0 (and -0.0).
function alu.truth(v)
  if type(v) == "table" then return v.float ~= 0 end
  return v ~= 0
end

-- Exact text of a number, by kind: "12", "0x1.8p+1"; and back.
function alu.lit(v)
  if type(v) ~= "table" then return ("%d"):format(v) end
  local x = v.float
  if x ~= x then return "nan" elseif x == math.huge then return "inf" elseif x == -math.huge then return "-inf" end
  return ("%a"):format(x)
end
function alu.parse(s)
  if s == "nan" then return alu.float(0 / 0) elseif s == "inf" then return alu.float(math.huge)
  elseif s == "-inf" then return alu.float(-math.huge) end
  local x = assert(tonumber(s), s)
  if s:match("^%-?%d+$") then return alu.int(x) end
  return alu.float(x)
end

-- For people: an INT as digits, a FLOAT with a point (or exponent), as Lua 5.4 prints them.
function alu.show(v)
  if alu.kind(v) == "int" then return alu.lit(v) end
  if alu.kind(v) ~= "float" then return tostring(v) end
  local s = ("%.14g"):format(v.float)
  if s:match("^%-?%d+$") then s = s .. ".0" end
  return s
end

---------------------------------------------------------------------------------------------------------
-- The primitives of HIR's `bin`
---------------------------------------------------------------------------------------------------------
local double = alu.double

local function arith(op)
  return function(a, b)
    if type(a) == "number" and type(b) == "number" then return number(op(a, b)) end
    return alu.float(op(double(a), double(b)))
  end
end

-- Comparisons give 1 or 0. Numbers that are not both INT compare as doubles; anything else (an
-- object) is equal only to itself.
local function compare(cmp)
  return function(a, b)
    if type(a) == "number" and type(b) == "number" then return cmp(a, b) and 1 or 0 end
    if alu.is(a) and alu.is(b) then return cmp(double(a), double(b)) and 1 or 0 end
    return cmp(a, b) and 1 or 0
  end
end

alu.prim = {
  add = arith(function(a, b) return a + b end),
  sub = arith(function(a, b) return a - b end),
  mul = arith(function(a, b) return a * b end),
  div = function(a, b) return alu.float(double(a) / double(b)) end,
  mod = function(a, b)
    assert(alu.kind(a) == "int" and alu.kind(b) == "int", "mod: integers only")
    assert(b ~= 0, "mod: division by zero")
    return a % b
  end,
  lt = compare(function(a, b) return a < b end),
  le = compare(function(a, b) return a <= b end),
  eq = compare(function(a, b) return a == b end),
  ne = compare(function(a, b) return a ~= b end),
}

return alu
