local function random(seed) return (seed * 75 + 74) % 65537 end
return function(n)
  local a, seed = {}, 42
  for i = 0, n - 1 do seed = random(seed); a[i] = seed % 1000 end
  for i = 1, n - 1 do
    local x, j = a[i], i - 1
    while j >= 0 and a[j] > x do a[j + 1] = a[j]; j = j - 1 end
    a[j + 1] = x
  end
  local s = 0
  for i = 0, n - 1 do s = (s * 31 + a[i]) % 65521 end
  return s
end
