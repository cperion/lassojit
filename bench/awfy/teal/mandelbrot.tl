-- AWFY Mandelbrot in strict Teal: exact checksum of size x size bitmap (size=500 -> 3233055).
local function pow2(k: integer): integer
  local r: integer = 1
  for i = 1, k do
    r = r * 2
  end
  return r
end

local function mandelbrot(size: integer): integer
  local sum: integer = 0
  local byte_acc: integer = 0
  local bit_num: integer = 0
  local y: integer = 0
  local fsize: number = size as number
  while y < size do
    local ci: number = (2.0 * (y as number) / fsize) - 1.0
    local x: integer = 0
    while x < size do
      local zrzr: number = 0.0
      local zizi: number = 0.0
      local zi: number = 0.0
      local cr: number = (2.0 * (x as number) / fsize) - 1.5
      local z: integer = 0
      local not_done: boolean = true
      local escape: integer = 0
      while not_done and z < 50 do
        local zr: number = zrzr - zizi + cr
        zi = 2.0 * zr * zi + ci
        zrzr = zr * zr
        zizi = zi * zi
        if zrzr + zizi > 4.0 then
          not_done = false
          escape = 1
        end
        z = z + 1
      end
      byte_acc = byte_acc * 2 + escape
      bit_num = bit_num + 1
      if bit_num == 8 then
        sum = sum + byte_acc
        byte_acc = 0
        bit_num = 0
      elseif x == size - 1 then
        byte_acc = byte_acc * pow2(8 - bit_num)
        sum = sum + byte_acc
        byte_acc = 0
        bit_num = 0
      end
      x = x + 1
    end
    y = y + 1
  end
  return sum
end

local function main(size: integer): integer
  return mandelbrot(size)
end

return main
