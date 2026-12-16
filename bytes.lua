-- Little-endian fields of a byte string, for LuaJIT (which has no string.pack). Values stay below 2^53.
local bytes = {}

-- the unsigned n-byte field at 1-based `pos`
function bytes.u(s, pos, n)
  local v, scale = 0, 1
  for i = 0, n - 1 do v = v + s:byte(pos + i) * scale; scale = scale * 256 end
  return v
end

-- the signed n-byte field (n <= 8: the top four bytes of a wider field are the signed part)
function bytes.i(s, pos, n)
  if n > 4 then return bytes.i(s, pos + 4, n - 4) * 4294967296 + bytes.u(s, pos, 4) end
  local v = bytes.u(s, pos, n)
  if v >= 2 ^ (8 * n - 1) then v = v - 2 ^ (8 * n) end
  return v
end

-- the NUL-terminated string at `pos`
function bytes.z(s, pos) return s:sub(pos, s:find("\0", pos, true) - 1) end

-- a 32-bit field, signed or not
function bytes.pack32(v)
  v = v % 4294967296
  return string.char(v % 256, math.floor(v / 256) % 256, math.floor(v / 65536) % 256, math.floor(v / 16777216))
end

return bytes
