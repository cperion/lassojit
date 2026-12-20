-- Benchmark suite: steady-state native execution time and compile time for lassojit vs PUC Lua and LuaJIT.
--
--   lua bench/run.lua [program ...] [--full]
--
-- Runs each benchmark interleaved across PUC Lua, LassoJIT, and LuaJIT (each in its own process with
-- warmup + steady-state repetitions, taking the best steady-state time) so CPU boost drift doesn't
-- skew comparisons and compile time is cleanly separated from steady-state native speed.
-- `--full` also measures `lassojit off` (fusion disabled) and `lua on` (Lua frontend through lassojit).
local root = arg[0]:match("^(.*/)bench/") or "./"
local SUITE = {                                  -- program, input n, steady-state reps
  { "sieve",    10000000, 3 },
  { "sort",     30000,    3 },
  { "mandel",   950,      5 },
  { "queens",   9,        20 },
  { "bodies",   2000000,  5 },
  { "fib",      33,       5 },
}

local full, wanted = false, {}
for _, a in ipairs(arg) do
  if a == "--full" then full = true else wanted[a] = true end
end

local function run_one(engine, name, n, reps, fuse)
  local host = engine == "luajit" and "luajit" or "lua"
  local cmd = ("%s %sbench/one.lua %s %s %d %d %s 2>&1"):format(
    host, root, engine, name, n, reps, fuse or "")
  local p = assert(io.popen(cmd))
  local out = p:read("*a")
  p:close()
  local fields = {}
  for k, v in out:gmatch("(%w+)=(%S+)") do fields[k] = v end
  assert(fields.steady, cmd .. "\n" .. out)
  fields.steady  = tonumber(fields.steady)
  fields.worst   = tonumber(fields.worst or fields.steady)
  fields.compile = tonumber(fields.compile or "0")
  fields.setup   = tonumber(fields.setup or "0")
  return fields
end

local function fmt_ms(s)
  local ms = s * 1000
  if ms >= 100 then return ("%7.1f ms"):format(ms) end
  if ms >= 10  then return ("%7.2f ms"):format(ms) end
  return ("%7.3f ms"):format(ms)
end

local function fmt_ratio(a, b)
  if b <= 0 then return "      -" end
  local r = a / b
  if r < 1 then return ("%5.2fx faster"):format(1 / r) end
  return ("%5.2fx slower"):format(r)
end

local function fmt_speedup(base, fast)
  if fast <= 0 then return "      -" end
  return ("%6.1fx"):format(base / fast)
end

print("Steady-state execution (warmup + best/worst of reps, interleaved per benchmark)")
print()
print(("%-9s %9s  %10s  %10s  %10s  %7s  %13s  %13s  %9s  %7s"):format(
  "program", "n", "PUC Lua", "LassoJIT", "LuaJIT", "vs PUC", "best vs LJ", "worst vs LJ", "compile", "ver/fus"))
print(string.rep("-", 113))

local sum_log_puc, sum_log_lj, sum_log_wlj, count = 0, 0, 0, 0
local extras = {}

for _, item in ipairs(SUITE) do
  local name, n, reps = item[1], item[2], item[3]
  if next(wanted) == nil or wanted[name] then
    -- Interleave: LassoJIT, LuaJIT, PUC Lua (with smaller reps for slow PUC runs).
    local lj_r = run_one("lassojit", name, n, reps, "on")
    local luajit_r = run_one("luajit", name, n, reps)
    local puc_reps = (name == "sieve" or name == "sort" or name == "bodies") and 1 or math.min(reps, 3)
    local puc_r = run_one("puc", name, n, puc_reps)

    print(("%-9s %9d  %10s  %10s  %10s  %7s  %13s  %13s  %9s  %3s/%-3s"):format(
      name, n, fmt_ms(puc_r.steady), fmt_ms(lj_r.steady), fmt_ms(luajit_r.steady),
      fmt_speedup(puc_r.steady, lj_r.steady), fmt_ratio(lj_r.steady, luajit_r.steady),
      fmt_ratio(lj_r.worst, luajit_r.worst),
      fmt_ms(lj_r.compile), lj_r.versions, lj_r.fusions))

    sum_log_puc = sum_log_puc + math.log(puc_r.steady / lj_r.steady)
    sum_log_lj  = sum_log_lj  + math.log(lj_r.steady / luajit_r.steady)
    sum_log_wlj = sum_log_wlj + math.log(lj_r.worst / luajit_r.worst)
    count = count + 1

    if full then
      local off_r = run_one("lassojit", name, n, math.min(reps, 2), "off")
      local lua_r = run_one("lua", name, n, math.min(reps, 3), "on")
      extras[#extras + 1] = { name = name, on = lj_r, off = off_r, lua = lua_r, lj = luajit_r }
    end
  end
end

if count > 1 then
  print(string.rep("-", 113))
  local gm_puc = math.exp(sum_log_puc / count)
  local gm_lj  = math.exp(sum_log_lj / count)
  local gm_wlj = math.exp(sum_log_wlj / count)
  print(("%-9s %9s  %10s  %10s  %10s  %7s  %13s  %13s"):format(
    "geomean", "", "", "", "", ("%6.1fx"):format(gm_puc), fmt_ratio(gm_lj, 1), fmt_ratio(gm_wlj, 1)))
end

if full and #extras > 0 then
  print()
  print("Extra: fusion on vs off, and Lua frontend (lua.lua)")
  print(("%-9s  %10s  %10s  %8s  %10s  %13s"):format(
    "program", "fuse on", "fuse off", "speedup", "lua.lua", "lua.lua vs LJ"))
  print(string.rep("-", 72))
  for _, e in ipairs(extras) do
    print(("%-9s  %10s  %10s  %8s  %10s  %13s"):format(
      e.name, fmt_ms(e.on.steady), fmt_ms(e.off.steady),
      fmt_speedup(e.off.steady, e.on.steady), fmt_ms(e.lua.steady),
      fmt_ratio(e.lua.steady, e.lj.steady)))
  end
end
