-- AWFY Sieve in strict Teal: count primes up to 5000 (verifies 669), `n` inner iterations.
local function sieve(flags: {boolean}, size: integer): integer
  local prime_count: integer = 0
  for i = 2, size do
    if flags[i - 1] then
      prime_count = prime_count + 1
      local k: integer = i + i
      while k <= size do
        flags[k - 1] = false
        k = k + i
      end
    end
  end
  return prime_count
end

local function run_one(size: integer): integer
  local flags: {boolean} = table.create(size, true)
  return sieve(flags, size)
end

local function main(n: integer, size: integer): integer
  local ok: integer = 1
  for i = 1, n do
    if run_one(size) ~= 669 then
      ok = 0
    end
  end
  return ok
end

return main
