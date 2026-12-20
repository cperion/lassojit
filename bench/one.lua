-- One benchmark measurement, in its own process:
--
--   lua    bench/one.lua lassojit <program> <n> [reps] [on|off]
--   lua    bench/one.lua lua      <program> <n> [reps] [on|off]
--   lua    bench/one.lua puc      <program> <n> [reps]
--   luajit bench/one.lua luajit   <program> <n> [reps]
--
-- Runs 1 warmup call (which compiles versions/fusions in lassojit or traces in LuaJIT), then `reps`
-- steady-state calls on the compiled code, reporting the best steady-state time and compile overhead.
local root = arg[0]:match("^(.*/)bench/") or "./"
package.path = root .. "?.lua;" .. package.path
local engine, name, n = arg[1], arg[2], tonumber(arg[3])
local reps = tonumber(arg[4]) or 5

if engine == "luajit" or engine == "puc" then
  local main = dofile(root .. "bench/lua/" .. name .. ".lua")
  local t0 = os.clock()
  local r = main(n)
  local first = os.clock() - t0
  local best, worst = math.huge, 0
  for _ = 1, reps do
    local ts = os.clock()
    r = main(n)
    local dt = os.clock() - ts
    if dt < best then best = dt end
    if dt > worst then worst = dt end
  end
  print(("steady=%.6f worst=%.6f first=%.6f result=%s"):format(best, worst, first, tostring(r)))
  return
end

local hir, vm, image, lbbv, alu = require "hir", require "vm", require "image", require "lbbv", require "alu"
local t0 = os.clock()
local prog, order
if engine == "lua" or engine == "luai" then
  local f = assert(io.open(root .. "bench/lua/" .. name .. ".lua", "rb"))
  prog, order = require("lua")[engine == "lua" and "program" or "interpreted"](f:read("*a"))
  f:close()
else
  local f = assert(io.open(root .. "lisp/" .. name .. ".lisp", "rb"))
  prog, order = require("lisp").program(f:read("*a"))
  f:close()
end
local loaded = image.load(image.encode(image.compile(prog, order), order))
local program = vm.instantiate(loaded)
local input = { alu.int(n) }
local be = (require "native.backend" (false))(#hir.symbol_names(), input)
local J = lbbv.new(program, be, { fuse = arg[5] ~= "off" })
local setup = os.clock() - t0

-- Warmup run (compiles versions + fusions).
local t1 = os.clock()
local r = lbbv.run(J, loaded.entry.main, input)
local first = os.clock() - t1

-- Steady-state runs on the already-compiled native code.
local best, worst = math.huge, 0
for _ = 1, reps do
  be.reset(input)
  local ts = os.clock()
  r = lbbv.run(J, loaded.entry.main, input)
  local dt = os.clock() - ts
  if dt < best then best = dt end
  if dt > worst then worst = dt end
end
local compile = math.max(0, first - best)
print(("steady=%.6f worst=%.6f compile=%.6f setup=%.6f versions=%d fusions=%d transfers=%d result=%s"):format(
  best, worst, compile, setup, J.stats.versions, J.stats.fusions, J.stats.transfers, alu.show(r)))
