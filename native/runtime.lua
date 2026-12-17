-- The native backend's two built parts: the C runtime (rt.c) as a shared library LuaJIT's FFI loads, and
-- the stencil table (extract.lua), through native/api.lua.
--
-- Here they are built on first use (native/build.lua). The executable has both built in: bundle.lua
-- --exe replaces this module with one that binds the runtime linked into it (ffi.C) and carries the
-- stencils.
local ffi = require "ffi"
local dir = require("native.build").ensure(require "native.files")

return require "native.api"(ffi.load(dir .. "rt.so"), dofile(dir .. "stencils.lua"))
