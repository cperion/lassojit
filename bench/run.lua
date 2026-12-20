-- The benchmarks: lassojit (fusion on and off) on the programs of lisp/, lassojit on the same programs in Lua
-- (bench/lua/, through lua.lua), and LuaJIT on those, each at two sizes.
--
--   lua bench/run.lua [program ...]
--
-- Each configuration runs 3 times, each in its own process (bench/one.lua); the best time counts. The
-- figure compared is the **slope**: the time the larger input adds over the smaller one. It leaves out
-- what does not grow with the input (starting up, compiling the image, and in lassojit the versions and
-- regions compiled once), so it measures the code that runs.
local root = arg[0]:match("^(.*/)bench/") or "./"
local SIZES = {                                  -- program, smaller input, larger input
  { "sieve", 1000000, 10000000 }, { "sort", 10000, 30000 }, { "mandel", 300, 950 },
  { "queens", 8, 9 }, { "bodies", 200000, 2000000 }, { "interp", 100000, 1000000 }, { "threaded", 100000, 1000000 },
  { "fib", 30, 33 },
}
local wanted = {}
for _, a in ipairs(arg) do wanted[a] = true end

local function measure(engine, ...)
  local host = engine == "luajit" and "luajit" or "lua"
  local best, line
  for _ = 1, 3 do
    local p = io.popen(("%s %sbench/one.lua %s %s 2>&1"):format(host, root, engine, table.concat({ ... }, " ")))
    local out = p:read("*a")
    p:close()
    local t = tonumber(out:match("run=([%d.]+)"))
    assert(t, out)
    if not best or t < best then best, line = t, out end
  end
  local fields = {}
  for k, v in line:gmatch("(%w+)=(%S+)") do fields[k] = v end
  return best, fields
end

print("program  engine         slope   small   large  versions fusions transfers  setup  result")
for _, s in ipairs(SIZES) do
  local name, a, b = s[1], s[2], s[3]
  if next(wanted) == nil or wanted[name] then
    for _, e in ipairs { { "lassojit", "on" }, { "lassojit", "off" }, { "lua", "on" }, { "luajit" } } do
      local ta = measure(e[1], name, a, e[2])
      local tb, fb = measure(e[1], name, b, e[2])
      local label = e[2] and (e[1] .. " " .. e[2]) or e[1]
      print(("%-8s %-13s %6.3f  %6.3f  %6.3f  %8s %7s %9s %6s  %s"):format(name, label, tb - ta, ta, tb,
        fb.versions or "", fb.fusions or "", fb.transfers or "", fb.setup or "", fb.result or ""))
    end
  end
end
