local function safe(cols, row, col)
  local good, r = 1, 0
  while good ~= 0 and r < row do
    local c = cols[r]
    if c == col or c - col == row - r or col - c == row - r then good = 0 end
    r = r + 1
  end
  return good
end
local function place(cols, row, n)
  if row == n then return 1 end
  local total = 0
  for col = 0, n - 1 do
    if safe(cols, row, col) ~= 0 then cols[row] = col; total = total + place(cols, row + 1, n) end
  end
  return total
end
return function(n) return place({}, 0, n) end
