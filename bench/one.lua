-- One measurement, in a process of its own:
--
--   luajit bench/one.lua lassojit <program> <n> <fuse: on|off>
--   luajit bench/one.lua luajit   <program> <n>
--
-- lassojit runs lisp/<program>.lisp on n; LuaJIT runs bench/lua/<program>.lua, the same program in Lua.
-- Prints one line: `key=value` pairs. `run` is the time of the run alone, in seconds: for lassojit,
-- from the first instruction to the result, compiling versions and regions included; compiling the
-- image and loading the backend are `setup`.
local root = arg[0]:match("^(.*/)bench/") or "./"
package.path = root .. "?.lua;" .. package.path
local engine, name, n = arg[1], arg[2], tonumber(arg[3])

if engine == "luajit" then
  local main = dofile(root .. "bench/lua/" .. name .. ".lua")
  local t = os.clock()
  local r = main(n)
  print(("run=%.4f result=%s"):format(os.clock() - t, tostring(r)))
  return
end

jit.off()                                        -- as lassojit.lua: its compiler runs interpreted
local hir, vm, image, lbbv, alu = require "hir", require "vm", require "image", require "lbbv", require "alu"
local t0 = os.clock()
local f = assert(io.open(root .. "lisp/" .. name .. ".lisp", "rb"))
local prog, order = require("lisp").program(f:read("*a"))
f:close()
local loaded = image.load(image.encode(image.compile(prog, order), order))
local program = vm.instantiate(loaded)
program.live = image.liveness(loaded.code)
local input = { alu.int(n) }
local J = lbbv.new(program, (require "native.backend" (false))(vm.W, #hir.symbol_names(), input),
                   { fuse = arg[4] ~= "off" })
local t1 = os.clock()
local r = lbbv.run(J, loaded.entry.main, input)
local t2 = os.clock()
print(("run=%.4f setup=%.4f versions=%d fusions=%d transfers=%d result=%s"):format(
  t2 - t1, t1 - t0, J.stats.versions, J.stats.fusions, J.stats.transfers, alu.show(r)))
