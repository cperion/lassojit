-- AWFY Queens in strict Teal: 8-queens solved 10 times per iteration (count 1130, checksum 20884).
local record Queens
  free_rows: {boolean}
  free_maxs: {boolean}
  free_mins: {boolean}
  queen_rows: {integer}
  count: integer
  checksum: integer
end

function Queens:get_rc(r: integer, c: integer): boolean
  return self.free_rows[r] and self.free_maxs[c + r] and self.free_mins[c - r + 8]
end

function Queens:set_rc(r: integer, c: integer, v: boolean)
  self.free_rows[r] = v
  self.free_maxs[c + r] = v
  self.free_mins[c - r + 8] = v
end

function Queens:place_queen(c: integer): boolean
  self.count = self.count + 1
  local r: integer = 1
  local found: boolean = false
  while r <= 8 and not found do
    if self:get_rc(r, c) then
      self.queen_rows[r] = c
      self:set_rc(r, c, false)
      if c == 8 then
        found = true
      elseif self:place_queen(c + 1) then
        found = true
      else
        self:set_rc(r, c, true)
      end
    end
    r = r + 1
  end
  return found
end

function Queens:queens_once(): boolean
  local fr: {boolean} = table.create(9, true)
  local fmax: {boolean} = table.create(17, true)
  local fmin: {boolean} = table.create(17, true)
  local qr: {integer} = table.create(9, -1)
  self.free_rows = fr
  self.free_maxs = fmax
  self.free_mins = fmin
  self.queen_rows = qr
  local res: boolean = self:place_queen(1)
  self.checksum = (((self.checksum * 31) + (qr[1] - 1)) * 31 + (qr[8] - 1)) % 65536
  return res
end

local function run_one(): boolean
  local q: Queens = { count = 0, checksum = 0 }
  local res: boolean = true
  for i = 1, 10 do
    if not q:queens_once() then
      res = false
    end
  end
  return res and q.count == 1130 and q.checksum == 20884
end

local function main(n: integer): integer
  local ok: integer = 1
  for i = 1, n do
    if not run_one() then
      ok = 0
    end
  end
  return ok
end

return main
