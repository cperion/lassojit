-- The native backend's sources, and where they are built (native/build.lua).
--
-- Here they are read from this directory and built into build/. In the bundle (bundle.lua)
-- this module is replaced by the sources' text and a build directory in the user's cache.
local dir = debug.getinfo(1, "S").source:match("^@(.*[/])") or "./"

local sources = {}
for _, name in ipairs { "abi.h", "rt.c", "lua_rt.c", "main.c", "generate.lua", "extract.lua", "stencils.s" } do
  local f = assert(io.open(dir .. name, "rb"))
  sources[name] = f:read("*a")
  f:close()
end

return { sources = sources, dir = dir .. "../build/" }
