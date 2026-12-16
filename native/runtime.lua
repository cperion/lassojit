-- The native backend's two built parts: the C runtime (rt.c, luart.c) as a Lua C module, and the stencil
-- table (extract.lua), through native/api.lua.
--
-- Here they are built on first use (native/build.lua). The executable has both built in: bundle.lua
-- --exe replaces this module with one that links the runtime in and carries the stencils.
local dir = require("native.build").ensure(require "native.files")

return require "native.api"(assert(package.loadlib(dir .. "rt.so", "luaopen_native"))(), dofile(dir .. "stencils.lua"))
