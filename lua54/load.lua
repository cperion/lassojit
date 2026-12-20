-- A Lua 5.4 binary chunk (luac's output: lundump.c, ldump.c) as Lua tables: load(bytes) -> the main
-- function's proto. A proto is { params, vararg, maxstack, code, k, upvalues, protos }:
--   code      { op, a, b, c, k } per instruction, decoded (OPS gives the formats): b is Bx, sBx, sJ or
--             Ax for the formats that have one, and the signed fields are already signed
--   k         the constants: numbers as Lua numbers ({ int = n } for an integer), strings as
--             { str = s }, and NIL, FALSE, TRUE
--   upvalues  { instack, idx } each
local bit = require "bit"
local band, rshift = bit.band, bit.rshift

local load = {}
load.NIL, load.FALSE, load.TRUE = { "nil" }, { "false" }, { "true" }

-- The opcodes of Lua 5.4 (lopcodes.h), in order, with how each one's fields are read:
-- ABC (sB, sC: B, C signed), ABx, AsBx, Ax, sJ.
load.OPS = {
  "MOVE ABC", "LOADI AsBx", "LOADF AsBx", "LOADK ABx", "LOADKX ABx", "LOADFALSE ABC", "LFALSESKIP ABC",
  "LOADTRUE ABC", "LOADNIL ABC", "GETUPVAL ABC", "SETUPVAL ABC", "GETTABUP ABC", "GETTABLE ABC",
  "GETI ABC", "GETFIELD ABC", "SETTABUP ABC", "SETTABLE ABC", "SETI ABC", "SETFIELD ABC",
  "NEWTABLE ABC", "SELF ABC", "ADDI sC", "ADDK ABC", "SUBK ABC", "MULK ABC", "MODK ABC", "POWK ABC",
  "DIVK ABC", "IDIVK ABC", "BANDK ABC", "BORK ABC", "BXORK ABC", "SHRI sC", "SHLI sC", "ADD ABC",
  "SUB ABC", "MUL ABC", "MOD ABC", "POW ABC", "DIV ABC", "IDIV ABC", "BAND ABC", "BOR ABC", "BXOR ABC",
  "SHL ABC", "SHR ABC", "MMBIN ABC", "MMBINI sB", "MMBINK ABC", "UNM ABC", "BNOT ABC", "NOT ABC",
  "LEN ABC", "CONCAT ABC", "CLOSE ABC", "TBC ABC", "JMP sJ", "EQ ABC", "LT ABC", "LE ABC", "EQK ABC",
  "EQI sB", "LTI sB", "LEI sB", "GTI sB", "GEI sB", "TEST ABC", "TESTSET ABC", "CALL ABC",
  "TAILCALL ABC", "RETURN ABC", "RETURN0 ABC", "RETURN1 ABC", "FORLOOP ABx", "FORPREP ABx",
  "TFORPREP ABx", "TFORCALL ABC", "TFORLOOP ABx", "SETLIST ABC", "CLOSURE ABx", "VARARG ABC",
  "VARARGPREP ABC", "EXTRAARG Ax",
}
load.OP = {}                                     -- name -> opcode
for i, s in ipairs(load.OPS) do load.OP[s:match("^%S+")] = i - 1 end

local function decode(w)
  local op = band(w, 0x7f)
  local fmt = load.OPS[op + 1]:match("%S+$")
  local a, k = band(rshift(w, 7), 0xff), band(rshift(w, 15), 1)
  local b, c = band(rshift(w, 16), 0xff), band(rshift(w, 24), 0xff)
  if fmt == "ABx" then b = rshift(w, 15)
  elseif fmt == "AsBx" then b = rshift(w, 15) - 65535
  elseif fmt == "Ax" then b = rshift(w, 7)
  elseif fmt == "sJ" then b = rshift(w, 7) - 16777215
  elseif fmt == "sB" then b = b - 127
  elseif fmt == "sC" then c = c - 127 end
  return { op, a, b, c, k }
end

function load.load(s)
  local pos = 1
  local function byte() pos = pos + 1; return s:byte(pos - 1) end
  local function bytes(n) pos = pos + n; return s:sub(pos - n, pos - 1) end
  local function size()                          -- MSB first, 7 bits a byte, the last one has 0x80
    local x = 0
    repeat local b = byte(); x = x * 128 + band(b, 0x7f) until b >= 0x80
    return x
  end
  local function u32() local a, b, c, d = s:byte(pos, pos + 3); pos = pos + 4; return a + b * 256 + c * 65536 + d * 16777216 end
  local function int64()
    local lo, hi = u32(), u32()
    if hi >= 0x80000000 then hi = hi - 0x100000000 end
    return hi * 4294967296 + lo                  -- exact up to 2^53
  end
  local function float64()
    local ffi = require "ffi"
    local d = ffi.new("double[1]")
    ffi.copy(d, bytes(8), 8)
    return d[0]
  end
  local function str()
    local n = size()
    if n == 0 then return nil end
    return bytes(n - 1)
  end

  assert(bytes(4) == "\27Lua", "not a Lua chunk")
  assert(byte() == 0x54 and byte() == 0, "not a Lua 5.4 chunk")
  assert(bytes(6) == "\x19\x93\r\n\x1a\n", "a corrupt chunk")
  assert(byte() == 4 and byte() == 8 and byte() == 8, "a chunk for another machine")
  assert(int64() == 0x5678 and float64() == 370.5, "a chunk for another machine")
  byte()                                         -- the main closure's upvalue count

  local function proto()
    local f = {}
    str(); size(); size()                        -- source, lines
    f.params, f.vararg, f.maxstack = byte(), byte(), byte()
    f.code = {}
    for i = 1, size() do f.code[i] = decode(u32()) end
    f.k = {}
    for i = 1, size() do
      local t = byte()
      if t == 0x00 then f.k[i] = load.NIL
      elseif t == 0x01 then f.k[i] = load.FALSE
      elseif t == 0x11 then f.k[i] = load.TRUE
      elseif t == 0x03 then f.k[i] = { int = int64() }
      elseif t == 0x13 then f.k[i] = float64()
      elseif t == 0x04 or t == 0x14 then f.k[i] = { str = str() }
      else error("a constant of type " .. t) end
    end
    f.upvalues = {}
    for i = 1, size() do f.upvalues[i] = { instack = byte(), idx = byte() }; byte() end
    f.protos = {}
    for i = 1, size() do f.protos[i] = proto() end
    bytes(size())                                -- debug: line info,
    for _ = 1, size() do size(); size() end      -- absolute line info,
    for _ = 1, size() do str(); size(); size() end   -- local names,
    for _ = 1, size() do str() end               -- upvalue names
    return f
  end
  return proto()
end

return load
