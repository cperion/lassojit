-- Building the native backend with the user's compiler (docs/JIT.md § The backends).
--
-- From the sources native/files.lua gives, into its directory:
--   stencils.c    generate.lua: every operation, for every combination of operand kinds
--   stencils.o    compiled with $CC (default gcc; the stencils need GCC)
--   stencils.lua  extract.lua: each stencil's bytes and holes (uses $OBJDUMP, default objdump)
--   rt.so         rt.c and luart.c, the runtime as a Lua C module, against the Lua headers pkg-config finds for $LUA_PC
--                 (default lua; use lua5.4 where the module is named so)
-- and, for the executable (build.executable): main.c, rt.c, luart.c and the bundle, linked with Lua.
-- A stamp records what was built; a build whose sources and settings did not change is not redone.
local build = {}

local CFLAGS = "-O2 -Wall -Wextra -std=gnu11"
local STENCIL_FLAGS = "-fno-pic -fno-pie -ffunction-sections -fno-ipa-icf -fno-stack-protector "
  .. "-fno-reorder-blocks-and-partition -fno-asynchronous-unwind-tables -fcf-protection=none"

-- A hash of the sources (FNV-1a, 64 bits), as hex.
function build.key(sources)
  local h = 0xcbf29ce484222325
  local names = {}
  for name in pairs(sources) do names[#names + 1] = name end
  table.sort(names)
  for _, name in ipairs(names) do
    for _, s in ipairs { name, "\0", sources[name], "\0" } do
      for i = 1, #s do h = (h ~ s:byte(i)) * 0x100000001b3 end
    end
  end
  return ("%016x"):format(h)
end

local function quote(s) return "'" .. s:gsub("'", "'\\''") .. "'" end
local function run(cmd)
  if not os.execute(cmd) then error("lassojit: build step failed: " .. cmd, 0) end
end
local function read(path)
  local f = io.open(path, "rb")
  if not f then return nil end
  local s = f:read("a")
  f:close()
  return s
end
local function write(path, s)
  local f = assert(io.open(path, "wb"))
  f:write(s)
  f:close()
end

-- Build `files` ({ sources, dir }) unless its directory already holds this build. Returns the directory.
function build.ensure(files)
  local dir, src = files.dir, files.sources
  local cc, pc = os.getenv("CC") or "gcc", os.getenv("LUA_PC") or "lua"
  local stamp = build.key(src) .. " " .. cc .. " " .. pc
  if read(dir .. "stamp") == stamp then return dir end
  io.stderr:write("lassojit: building the native backend in " .. dir .. "\n")
  run("mkdir -p " .. quote(dir))
  write(dir .. "abi.h", src["abi.h"])
  write(dir .. "rt.c", src["rt.c"])
  write(dir .. "luart.c", src["luart.c"])
  write(dir .. "stencils.c", assert(load(src["generate.lua"], "=generate.lua"))())
  run(("%s %s %s -I%s -c %s -o %s"):format(cc, CFLAGS, STENCIL_FLAGS, quote(dir), quote(dir .. "stencils.c"),
    quote(dir .. "stencils.o")))
  write(dir .. "stencils.lua", assert(load(src["extract.lua"], "=extract.lua"))(dir .. "stencils.o"))
  run(("%s %s -fPIC -shared %s $(pkg-config --cflags --libs %s) -o %s"):format(cc, CFLAGS,
    quote(dir .. "rt.c") .. " " .. quote(dir .. "luart.c"), quote(pc), quote(dir .. "rt.so")))
  write(dir .. "stamp", stamp)
  return dir
end

-- Link the executable `out`: main.c, the runtime, and `bundle` (lassojit's Lua code with its stencils
-- built in, from bundle.lua --exe) as a byte array.
function build.executable(files, bundle, out)
  local dir, src = build.ensure(files), files.sources
  local cc, pc = os.getenv("CC") or "gcc", os.getenv("LUA_PC") or "lua"
  write(dir .. "main.c", src["main.c"])
  local c = { "#include <stddef.h>\nconst unsigned char lassojit_bundle[] = {\n" }
  for i = 1, #bundle, 24 do
    c[#c + 1] = table.concat({ bundle:byte(i, math.min(i + 23, #bundle)) }, ",") .. ",\n"
  end
  c[#c + 1] = ("};\nconst size_t lassojit_bundle_size = %d;\n"):format(#bundle)
  write(dir .. "bundle.c", table.concat(c))
  run(("%s %s -I%s %s %s %s $(pkg-config --cflags --libs %s) -o %s"):format(cc, CFLAGS, quote(dir),
    quote(dir .. "main.c"), quote(dir .. "rt.c") .. " " .. quote(dir .. "luart.c"), quote(dir .. "bundle.c"), quote(pc), quote(out)))
end

return build
