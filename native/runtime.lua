-- The native backend's two built parts: `lib`, the C runtime (native.c) as a Lua C module, and
-- `stencils`, the stencil table (extract.lua).
--
-- Here they are built on first use (native/build.lua). The executable has both built in: bundle.lua
-- --exe replaces this module with one that returns them.
local dir = require("native.build").ensure(require "native.files")

return {
  lib = assert(package.loadlib(dir .. "native.so", "luaopen_native"))(),
  stencils = dofile(dir .. "stencils.lua"),
}
