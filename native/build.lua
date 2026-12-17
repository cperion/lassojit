-- Building the native backend with the user's compiler (docs/JIT.md § The backends).
--
-- From the sources native/files.lua gives, into its directory:
--   stencils<k>.c   generate.lua: every operation, for every combination of operand kinds, in one part
--                   per processor ($JOBS, default nproc)
--   stencils<k>.o   compiled with $CC (default clang; the handlers need Clang's preserve_none, abi.h),
--                   and disassembled by $OBJDUMP (default objdump), all parts at once
--   stencils.lua    extract.lua: each stencil's bytes and holes
--   rt.so         rt.c and luart.c, the runtime as a Lua C module, against the Lua headers pkg-config finds for $LUA_PC
--                 (default lua; use lua5.4 where the module is named so)
-- and, for the executable (build.executable): main.c, rt.c, luart.c and the bundle, linked with Lua.
-- A stamp records what was built; a build whose sources and settings did not change is not redone.
local build = {}

local CFLAGS = "-O2 -Wall -Wextra -std=gnu11"
local STENCIL_FLAGS = "-fno-pic -fno-pie -ffunction-sections -fno-stack-protector -fno-jump-tables -Wno-self-assign -Wno-unused-parameter "
  .. "-fno-asynchronous-unwind-tables -fcf-protection=none"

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
local function nproc()
  local p = io.popen("nproc 2>/dev/null")
  local n = p and math.tointeger(tonumber(p:read("l") or ""))
  if p then p:close() end
  return n or 1
end

-- Build `files` ({ sources, dir }) unless its directory already holds this build. Returns the directory.
function build.ensure(files)
  local dir, src = files.dir, files.sources
  local cc, pc = os.getenv("CC") or "clang", os.getenv("LUA_PC") or "lua"
  local stamp = build.key(src) .. " " .. cc .. " " .. pc .. " " .. build.key({ cflags = CFLAGS, stencils = STENCIL_FLAGS })
  if read(dir .. "stamp") == stamp then return dir end
  io.stderr:write("lassojit: building the native backend in " .. dir .. "\n")
  run("mkdir -p " .. quote(dir))
  write(dir .. "abi.h", src["abi.h"])
  write(dir .. "rt.c", src["rt.c"])
  write(dir .. "luart.c", src["luart.c"])
  -- The stencils, in as many parts as there are processors: each part is compiled and disassembled by
  -- its own process, all at once; then each object's stencils are extracted.
  local header, functions = assert(load(src["generate.lua"], "=generate.lua"))()
  local jobs = math.tointeger(tonumber(os.getenv("JOBS") or "")) or nproc()
  local parts, script = {}, { "set -e", "pids=" }
  for k = 1, jobs do parts[k] = { header } end
  for i, f in ipairs(functions) do table.insert(parts[(i - 1) % jobs + 1], f) end
  for k = 1, jobs do
    local base = dir .. "stencils" .. k
    write(base .. ".c", table.concat(parts[k], "\n") .. "\n")
    script[#script + 1] = ("( %s %s %s -I%s -c %s -o %s && %s -d -w -z %s > %s ) & pids=\"$pids $!\""):format(
      cc, CFLAGS, STENCIL_FLAGS, quote(dir), quote(base .. ".c"), quote(base .. ".o"),
      os.getenv("OBJDUMP") or "objdump", quote(base .. ".o"), quote(base .. ".dis"))
  end
  script[#script + 1] = "for p in $pids; do wait $p; done"
  write(dir .. "stencils.sh", table.concat(script, "\n") .. "\n")
  run("sh " .. quote(dir .. "stencils.sh"))
  local extract = assert(load(src["extract.lua"], "=extract.lua"))
  local entries, total, stripped = { "return {\n" }, 0, 0
  for k = 1, jobs do
    local base = dir .. "stencils" .. k
    local text, n, s = extract(base .. ".o", base .. ".dis")
    entries[#entries + 1], total, stripped = text, total + n, stripped + s
  end
  assert(total > 0)
  entries[#entries + 1] = "}\n"
  io.stderr:write(("%d stencils in %d parts; %d fallthroughs\n"):format(total, jobs, stripped))
  write(dir .. "stencils.lua", table.concat(entries))
  run(("%s %s -fPIC -shared %s $(pkg-config --cflags --libs %s) -o %s"):format(cc, CFLAGS,
    quote(dir .. "rt.c") .. " " .. quote(dir .. "luart.c"), quote(pc), quote(dir .. "rt.so")))
  write(dir .. "stamp", stamp)
  return dir
end

-- Link the executable `out`: main.c, the runtime, and `bundle` (lassojit's Lua code with its stencils
-- built in, from bundle.lua --exe) as a byte array.
function build.executable(files, bundle, out)
  local dir, src = build.ensure(files), files.sources
  local cc, pc = os.getenv("CC") or "clang", os.getenv("LUA_PC") or "lua"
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
