-- One AWFY benchmark measurement, in its own process:
--
--   lua    bench/awfy/one.lua lassojit <name> <inner> [reps]
--   lua    bench/awfy/one.lua puc      <name> <inner> [reps]
--   luajit bench/awfy/one.lua luajit   <name> <inner> [reps]
local root = arg[0]:match("^(.*/)bench/awfy/") or "./"
package.path = root .. "?.lua;" .. root .. "bench/awfy/lua/?.lua;" .. package.path
local engine, name, inner = arg[1], arg[2], tonumber(arg[3])
local reps = tonumber(arg[4]) or 5
local extra = arg[5] and tonumber(arg[5]) or nil

if engine == "luajit" or engine == "puc" then
  local bench = require(name)
  local t0 = os.clock()
  assert(bench:inner_benchmark_loop(inner), name .. " verification failed")
  local first = os.clock() - t0
  local best, worst = math.huge, 0
  for _ = 1, reps do
    local ts = os.clock()
    assert(bench:inner_benchmark_loop(inner), name .. " verification failed")
    local dt = os.clock() - ts
    if dt < best then best = dt end
    if dt > worst then worst = dt end
  end
  print(("steady=%.6f worst=%.6f first=%.6f ok=1"):format(best, worst, first))
  return
end

local hir, vm, image, lbbv, alu = require "hir", require "vm", require "image", require "lbbv", require "alu"
local t0 = os.clock()
local prog, order
if engine == "teal" then
  local f = assert(io.open(root .. "bench/awfy/teal/" .. name .. ".tl", "rb"))
  prog, order = require("teal").program(f:read("*a"), name .. ".tl")
  f:close()
else
  local f = assert(io.open(root .. "bench/awfy/lisp/" .. name .. ".lisp", "rb"))
  prog, order = require("lisp").program(f:read("*a"))
  f:close()
end
local loaded = image.load(image.encode(image.compile(prog, order), order))
local program = vm.instantiate(loaded)
local input = extra and { alu.int(inner), alu.int(extra) } or { alu.int(inner) }
local be = (require "native.backend" (false))(#hir.symbol_names(), input)
local J = lbbv.new(program, be, { fuse = true })
local setup = os.clock() - t0

local t1 = os.clock()
local r = lbbv.run(J, loaded.entry.main, input)
local first = os.clock() - t1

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
print(("steady=%.6f worst=%.6f compile=%.6f setup=%.6f versions=%d fusions=%d result=%s"):format(
  best, worst, compile, setup, J.stats.versions, J.stats.fusions, alu.show(r)))
