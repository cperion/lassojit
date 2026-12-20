-- lassojit: a small, complete implementation of docs/JIT.md.
--
--   programs.lua   HIR programs
--      │  image.compile: PE each function on what is known statically (pe.lua), lower to LIR (lower.lua)
--      ▼
--   image          the LIR as bytecode (image.lua): the only artifact
--      │  image.load, vm.instantiate: INTERP (vm.lua), the VM written in HIR, over the loaded code
--      ▼
--   lbbv.run       versions: PE of INTERP's blocks under contexts (lbbv.lua, context.lua), compiled
--                  to native code (native/), linked lazily as exits are taken; cycles of versions
--                  are fused into native regions (fusion.lua)
--
--   lua lassojit.lua [program ...] [--dump]      compile and run the examples, fusion off and on,
--                                                    checked against the reference interpreter
--   lua lassojit.lua compile <program> <file>    write an example's image
--   lua lassojit.lua run <file> [input ...] [--dump]   run an image (fusion on); `main` gets the inputs
--   lua lassojit.lua build                       build the native backend (the first run does too)
--   lua lassojit.lua lisp <file> [input ...]     run a lassolisp program (lisp.lua) like the examples:
--                                                    fusion off and on, checked against the reference
--   lua lassojit.lua lisp <file> [input ...] --run   run it once, compiled (fusion on), and print its
--                                                    result: for programs with output (lib/io.lisp)
--   lua lassojit.lua lua <file> [input ...] [--run]  the same for a Lua program (lua.lua): its chunk
--                                                    returns a function, which gets the input
-- --hot N fuses a cycle of versions once it has run N times (default lbbv.HOT); --dump prints the code.
--
-- bundle.lua writes all of it as one Lua file, or as an executable taking the same commands.
local root = arg and arg[0] and arg[0]:match("^(.*[/])") or "./"
package.path = root .. "?.lua;" .. package.path

-- LuaJIT runs lassojit's compiler (PE, contexts, fusion) as interpreted Lua: its JIT traces that code
-- badly and makes it about twice as slow. The code lassojit generates is native, and not affected.
jit.off()

local alu = require "alu"
local hir = require "hir"
local vm = require "vm"
local image = require "image"
local lbbv = require "lbbv"
local reference = require "reference"
local programs = require "programs"

local dump, hot, once, words = false, nil, false, {}
local i = 1
while arg[i] do
  local a = arg[i]
  if a == "--dump" then dump = true
  elseif a == "--run" then once = true
  elseif a == "--hot" then i = i + 1; hot = assert(alu.integer(tonumber(arg[i])), "--hot N: a count")
  else words[#words + 1] = a end
  i = i + 1
end
local command = words[1]

-- An example program and its image.
local function example(name)
  assert(programs.mains[name], "no program " .. name)
  local prog = programs.program(name)
  return prog, image.encode(image.compile(prog, programs.order), programs.order)
end

-- Run an image's `main` on `input`. Returns the result and the run's stats.
local function run(bytes, input, fuse)
  local loaded = image.load(bytes)
  assert(#input == loaded.params.main, ("main takes %d inputs, got %d"):format(loaded.params.main, #input))
  local program = vm.instantiate(loaded)
  program.live = image.liveness(loaded.code)
  local new_backend = require "native.backend" (dump)
  local J = lbbv.new(program, new_backend(vm.W, #hir.symbol_names(), input), { fuse = fuse, dump = dump, hot = hot })
  local t0 = os.clock()
  local got = lbbv.run(J, loaded.entry.main, input)
  J.stats.time = os.clock() - t0
  return got, J.stats
end

-- A program in a source language: its HIR and the order of its functions.
local function source(language, text, file)
  if language == "lua" then return require("lua").program(text) end
  if language == "luai" then return require("lua").interpreted(text) end
  return require("lisp").program(text, file:match("^(.*/)"))
end

if command == "build" then
  require("native.build").ensure(require "native.files")

elseif command == "compile" then
  local name, file = assert(words[2], "compile <program> <file>"), assert(words[3], "compile <program> <file>")
  local _, bytes = example(name)
  local f = assert(io.open(file, "wb"))
  f:write(bytes)
  f:close()

elseif command == "run" or (command == "lisp" or command == "lua" or command == "luai") and once then
  local file = assert(words[2], command .. " <file> [input ...]")
  local f = assert(io.open(file, "rb"))
  local bytes = f:read("*a")
  f:close()
  if command ~= "run" then
    local prog, order = source(command, bytes, file)
    bytes = image.encode(image.compile(prog, order), order)
  end
  local input = {}
  for i = 3, #words do input[#input + 1] = alu.parse(assert(tonumber(words[i]) and words[i], "not a number: " .. words[i])) end
  local got, stats = run(bytes, input, true)
  io.stdout:flush()                              -- the program's C output first
  print(alu.show(got))
  io.stderr:write(("versions %d  fusions %d  transfers %d  %.3fs\n"):format(
    stats.versions, stats.fusions, stats.transfers, stats.time))

else
  -- Run `prog` on `input` with fusion off and on, checked against the reference. Returns whether both agree.
  local function check(name, prog, bytes, input)
    local t0 = os.clock()
    local expect, halted = reference.call(prog, "main", input)
    local tref = os.clock() - t0
    local ok_all = true
    for _, fuse in ipairs { false, true } do
      local got, stats = run(bytes, input, fuse)
      local ok = got == expect
      ok_all = ok_all and ok
      local result = alu.show(got) .. (ok and " ok" or " WRONG, expected " .. alu.show(expect))
      print(("%-10s %5s  %-10s  %-20s  versions %-3d fusions %-3d transfers %-7d %.3fs%s"):format(
        fuse and "" or name, fuse and "" or #bytes .. " B", fuse and "fusion on" or "fusion off", result,
        stats.versions, stats.fusions, stats.transfers, stats.time,
        fuse and "" or ("   (reference %.3fs%s)"):format(tref, halted and ", halted" or "")))
    end
    return ok_all
  end
  local failed = false
  if command == "lisp" or command == "lua" or command == "luai" then
    local file = assert(words[2], command .. " <file> [input ...]")
    local f = assert(io.open(file, "rb"))
    local prog, order = source(command, f:read("*a"), file)
    f:close()
    local input = {}
    for i = 3, #words do input[#input + 1] = alu.parse(assert(tonumber(words[i]) and words[i], "not a number: " .. words[i])) end
    local bytes = image.encode(image.compile(prog, order), order)
    failed = not check(file:match("([^/]*)%.%w+$") or file, prog, bytes, input)
  else
    for _, name in ipairs(#words > 0 and words or programs.runs) do
      local prog, bytes = example(name)
      failed = not check(name, prog, bytes, programs.input) or failed
    end
  end
  if failed then os.exit(1) end
end
