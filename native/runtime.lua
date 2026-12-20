-- The C runtime and stencil data are linked together, in rt.so here and
-- in the executable for bundle.lua --exe.
local ffi = require "ffi"
local dir = require("native.build").ensure(require "native.files")

return require "native.api"(ffi.load(dir .. "rt.so"))
