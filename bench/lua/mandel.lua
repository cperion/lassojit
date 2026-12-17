return function(n)
  local count = 0
  for py = 0, n - 1 do for px = 0, n - 1 do
    local x0, y0 = px * 3.0 / n - 2.0, py * 2.0 / n - 1.0
    local x, y, i = 0.0, 0.0, 0
    while i < 50 and x * x + y * y <= 4.0 do local xt = x * x - y * y + x0; y = 2.0 * x * y + y0; x = xt; i = i + 1 end
    if i == 50 then count = count + 1 end
  end end
  return count
end
