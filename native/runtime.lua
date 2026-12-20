-- The C runtime, Lua binding, and stencil data are linked together, in rt.so here and
-- in the executable for bundle.lua --exe.
local dir = require("native.build").ensure(require "native.files")
local loader = assert(package.loadlib(dir .. "rt.so", "luaopen_lassojit_rt"))

return require "native.api"(loader())
