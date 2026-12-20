-- Are We Fast Yet (AWFY) micro-benchmark suite: PUC Lua vs LassoJIT vs LuaJIT.
--
--   lua bench/awfy/run.lua [benchmark ...]
--
-- PUC Lua and LuaJIT run the official AWFY Lua sources (bench/awfy/lua/, from smarr/are-we-fast-yet);
-- LassoJIT runs faithful lassolisp ports (bench/awfy/lisp/) with identical algorithms and verification.
local root = arg[0]:match("^(.*/)bench/awfy/") or "./"
local SUITE = {                                  -- name, inner_iterations, reps, expected, extra_arg
  { "sieve",      500,    5, "1",                  5000 },
  { "permute",    50,     5, "1",                  7 },
  { "queens",     50,     5, "1" },
  { "towers",     50,     5, "1",                  13 },
  { "bounce",     50,     5, "1",                  100 },
  { "list",       50,     5, "1",                  15 },
  { "storage",    50,     5, "1",                  7 },
  { "mandelbrot", 500,    5, "3233055" },
  { "nbody",      250000, 3, "-0.16908598899093" },
}

local wanted = {}
for _, a in ipairs(arg) do wanted[a] = true end

local function run_one(engine, name, inner, reps, extra)
  local host = engine == "luajit" and "luajit" or "lua"
  local cmd = ("%s %sbench/awfy/one.lua %s %s %d %d %s 2>&1"):format(
    host, root, engine, name, inner, reps, extra and tostring(extra) or "")
  local p = assert(io.popen(cmd))
  local out = p:read("*a")
  p:close()
  local fields = {}
  for k, v in out:gmatch("(%w+)=(%S+)") do fields[k] = v end
  assert(fields.steady, cmd .. "\n" .. out)
  fields.steady  = tonumber(fields.steady)
  fields.worst   = tonumber(fields.worst or fields.steady)
  fields.compile = tonumber(fields.compile or "0")
  return fields
end

local function fmt_ms(s)
  local ms = s * 1000
  if ms >= 100 then return ("%7.1f ms"):format(ms) end
  if ms >= 10  then return ("%7.2f ms"):format(ms) end
  return ("%7.3f ms"):format(ms)
end

local function fmt_ratio(a, b)
  local r = a / b
  if r < 1 then return ("%5.2fx faster"):format(1 / r) end
  return ("%5.2fx slower"):format(r)
end

print("Are We Fast Yet (AWFY) — steady-state execution (warmup + best/worst of reps, interleaved)")
print()
print(("%-11s %7s  %10s  %10s  %10s  %7s  %13s  %13s  %9s  %7s"):format(
  "benchmark", "inner", "PUC Lua", "LassoJIT", "LuaJIT", "vs PUC", "best vs LJ", "worst vs LJ", "compile", "ver/fus"))
print(string.rep("-", 113))

local sum_log_puc, sum_log_lj, sum_log_wlj, count = 0, 0, 0, 0
for _, item in ipairs(SUITE) do
  local name, inner, reps, expect, extra = item[1], item[2], item[3], item[4], item[5]
  if next(wanted) == nil or wanted[name] then
    local lasso = run_one("lassojit", name, inner, reps, extra)
    assert(lasso.result == expect, name .. ": expected " .. expect .. ", got " .. tostring(lasso.result))
    local lj  = run_one("luajit", name, inner, reps)
    local puc = run_one("puc", name, inner, math.min(reps, 2))
    print(("%-11s %7d  %10s  %10s  %10s  %6.1fx  %13s  %13s  %9s  %3s/%-3s"):format(
      name, inner, fmt_ms(puc.steady), fmt_ms(lasso.steady), fmt_ms(lj.steady),
      puc.steady / lasso.steady, fmt_ratio(lasso.steady, lj.steady), fmt_ratio(lasso.worst, lj.worst),
      fmt_ms(lasso.compile), lasso.versions, lasso.fusions))
    io.stdout:flush()
    sum_log_puc = sum_log_puc + math.log(puc.steady / lasso.steady)
    sum_log_lj  = sum_log_lj  + math.log(lasso.steady / lj.steady)
    sum_log_wlj = sum_log_wlj + math.log(lasso.worst / lj.worst)
    count = count + 1
  end
end

if count > 1 then
  print(string.rep("-", 113))
  print(("%-11s %7s  %10s  %10s  %10s  %6.1fx  %13s  %13s"):format(
    "geomean", "", "", "", "", math.exp(sum_log_puc / count),
    fmt_ratio(math.exp(sum_log_lj / count), 1), fmt_ratio(math.exp(sum_log_wlj / count), 1)))
end
