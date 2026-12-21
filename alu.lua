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
local alu = {}

-- The image and the intern pool both use little-endian IEEE double bytes.
function alu.pack(x) return string.pack("<d", x) end
function alu.unpack(s)
  assert(#s == 8, "truncated double")
  return (string.unpack("<d", s))
end

local floats = {}                                -- interned, by the double's bytes

-- The FLOAT x.
function alu.float(x)
  if math.type and math.type(x) == "integer" then x = x + 0.0 end
  local key = alu.pack(x)
  local f = floats[key]
  if not f then f = { float = x }; floats[key] = f end
  return f
end

local tointeger = math.tointeger or function(n)
  if type(n) == "number" and n == math.floor(n) and n > -9007199254740992 and n < 9007199254740992 then
    return n
  end
end

-- The number an integer is: an INT if it is one, else the nearest FLOAT.
local function number(i)
  if i == 0 then return 0 end
  if i >= -0x80000000 and i <= 0x7fffffff then return tointeger(i) end
  return alu.float(i + 0.0)
end

-- Return an integral Lua integer in signed 64-bit range, or nil.
function alu.integer(n)
  if type(n) == "number" then return tointeger(n) end
end

function alu.int(n) return number(alu.integer(n) or error("not an integer: " .. tostring(n))) end

-- The NIL and BOOL sentinel values (never raw Lua nil/false, which collide with "unknown" in PE).
alu.NIL   = { nil_val = true }
alu.FALSE = { bool = false }
alu.TRUE  = { bool = true }
function alu.bool(b) return b and alu.TRUE or alu.FALSE end

-- What a Lua value is as a scalar: "int", "float", "nil", "bool", or nil.
function alu.kind(v)
  if type(v) == "number" and v >= -0x80000000 and v <= 0x7fffffff and v == math.floor(v) then return "int" end
  if type(v) == "table" and v.float ~= nil then return "float" end
  if v == alu.NIL then return "nil" end
  if v == alu.TRUE or v == alu.FALSE then return "bool" end
end
function alu.is_number(v) local k = alu.kind(v); return k == "int" or k == "float" end
function alu.is(v) return alu.kind(v) ~= nil end

-- A number as a double.
function alu.double(v)
  if type(v) == "table" then return v.float end
  return v + 0.0
end

-- Is a value a true condition? HIR keeps 0, 0.0, -0.0, NIL, and FALSE falsy.
function alu.truth(v)
  if v == alu.NIL or v == alu.FALSE then return false end
  if v == alu.TRUE then return true end
  if type(v) == "table" and v.float ~= nil then return v.float ~= 0 end
  return v ~= 0
end

-- Exact text of a scalar constant, by kind: "12", "0x1.8p+1", "nil", "true", "false"; and back.
function alu.lit(v)
  if v == alu.NIL then return "nil" end
  if v == alu.TRUE then return "true" end
  if v == alu.FALSE then return "false" end
  if type(v) ~= "table" then return ("%d"):format(tointeger(v)) end
  local x = v.float
  if x ~= x then return "nan" elseif x == math.huge then return "inf" elseif x == -math.huge then return "-inf" end
  return ("%a"):format(x)
end
function alu.parse(s)
  if s == "nil" then return alu.NIL
  elseif s == "true" then return alu.TRUE
  elseif s == "false" then return alu.FALSE
  elseif s == "nan" then return alu.float(0 / 0) elseif s == "inf" then return alu.float(math.huge)
  elseif s == "-inf" then return alu.float(-math.huge) end
  local x = assert(tonumber(s), s)
  if s:match("^%-?%d+$") then return alu.int(x) end
  return alu.float(x)
end

-- For people: an INT as digits, a FLOAT with a point (or exponent), as Lua 5.4 prints them.
function alu.show(v)
  local k = alu.kind(v)
  if k == "nil" or k == "bool" or k == "int" then return alu.lit(v) end
  if k ~= "float" then return tostring(v) end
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
    if alu.is_number(a) and alu.is_number(b) then return cmp(double(a), double(b)) and 1 or 0 end
    return cmp(a, b) and 1 or 0
  end
end

-- Signed 32-bit wrap helper and Lua 5.4 range-safe 32-bit shifts (no UB, logical >>).
local function i32(x)
  x = x & 0xffffffff
  if x >= 0x80000000 then return tointeger(x - 0x100000000) end
  return tointeger(x)
end
local function bit_shl(a, b)
  if b >= 32 or b <= -32 then return 0 end
  local u = a & 0xffffffff
  if b >= 0 then return i32(u << b) end
  return i32(u >> (-b))
end
local function bit_shr(a, b)
  if b >= 32 or b <= -32 then return 0 end
  local u = a & 0xffffffff
  if b >= 0 then return i32(u >> b) end
  return i32(u << (-b))
end
local function bitop(fn)
  return function(a, b)
    assert(alu.kind(a) == "int" and alu.kind(b) == "int", "bitwise: integers only")
    return fn(a, b)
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
  band = bitop(function(a, b) return i32(a & b) end),
  bor  = bitop(function(a, b) return i32(a | b) end),
  bxor = bitop(function(a, b) return i32(a ~ b) end),
  shl  = bitop(bit_shl),
  shr  = bitop(bit_shr),
  lt = compare(function(a, b) return a < b end),
  le = compare(function(a, b) return a <= b end),
  eq = compare(function(a, b) return a == b end),
  ne = compare(function(a, b) return a ~= b end),
}

alu.un = {
  sqrt  = function(a) return alu.float(math.sqrt(double(a))) end,
  abs   = function(a) return alu.float(math.abs(double(a))) end,
  floor = function(a) return alu.float(math.floor(double(a))) end,
  ceil  = function(a) return alu.float(math.ceil(double(a))) end,
}

return alu
