-- Write lassojit as one self-contained Lua file, or as an executable.
--
--   lua poc/bundle.lua [output]          default output: build/lassojit/lassojit.lua
--   lua poc/bundle.lua --exe [output]    default output: build/lassojit/lassojit
--
-- Starting from lassojit.lua, it follows every `require "name"` to the module's source and embeds it as
-- package.preload[name]; lassojit.lua itself runs last. A required name with no Lua source is a C
-- module (`native`, linked into the executable).
--
-- Both carry the native backend's sources (C included) in place of native/files.lua. The Lua file builds
-- them on its first run with the user's GCC into ~/.cache/lassojit/<hash>/ (see native/build.lua). The
-- executable has them built: native/runtime.lua is replaced by the stencils, and the C runtime is linked
-- in (native/main.c).
local root = arg[0]:match("^(.*[/])") or "./"
package.path = root .. "?.lua;" .. package.path
local exe = arg[1] == "--exe"
local output = arg[exe and 2 or 1] or root .. "../build/lassojit/lassojit" .. (exe and "" or ".lua")
local util = require "util"
local build = require "native.build"
local files = require "native.files"

local function read(file)
  local f = assert(io.open(file, "rb"))
  local s = f:read("a")
  f:close()
  return s
end

-- Modules whose bundled source differs from their file.
local replaced = {}
do -- the native sources, and a build directory in the user's cache keyed by their hash
  local l = { "local cache = os.getenv(\"XDG_CACHE_HOME\") or (os.getenv(\"HOME\") or \".\") .. \"/.cache\"\n",
              ("return { dir = cache .. %q, sources = {\n"):format("/lassojit/" .. build.key(files.sources) .. "/") }
  for _, name in ipairs(util.sorted_keys(files.sources)) do
    l[#l + 1] = ("[%q] = %q,\n"):format(name, files.sources[name])
  end
  l[#l + 1] = "} }"
  replaced["native.files"] = table.concat(l)
end
if exe then -- the runtime is linked in, the stencils are built now
  local dir = build.ensure(files)
  replaced["native.runtime"] = "return { lib = require \"native\", stencils = (function()\n"
    .. read(dir .. "stencils.lua") .. "\nend)() }"
end

-- Modules after the modules they require.
local order, sources = {}, {}
local function visit(name, source)
  if sources[name] then return end
  sources[name] = source
  for dep in source:gmatch('require%s*%(?%s*"([%w_%.]+)"') do
    local file = package.searchpath(dep, package.path)
    if replaced[dep] then visit(dep, replaced[dep])
    elseif file then visit(dep, read(file)) end       -- else a C module
  end
  order[#order + 1] = name
end
visit("lassojit", read(root .. "lassojit.lua"))

local out = { "-- lassojit, bundled from poc/ by poc/bundle.lua. Commands: see lassojit.lua at the end.\n"
           .. (exe and "" or "-- The first run builds the native backend (GCC, objdump, pkg-config, the Lua headers).\n") }
for _, name in ipairs(order) do
  if name ~= "lassojit" then
    out[#out + 1] = ("package.preload[%q] = function(...)\n%s\nend\n"):format(name, sources[name])
  end
end
out[#out + 1] = sources.lassojit
local bundle = table.concat(out)
assert(load(bundle, "=" .. output))            -- it parses
if exe then build.executable(files, bundle, output)
else
  local f = assert(io.open(output, "wb"))
  f:write(bundle)
  f:close()
end
io.stderr:write(("%s: %d modules, %d bytes of Lua\n"):format(output, #order, #bundle))
