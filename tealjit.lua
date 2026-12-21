-- TealJIT CLI: strict Teal typecheck, Gradual Lua mode, TurboLua (.tul), AOT LIR image build (.lj), and native JIT execution.
--
--   lua tealjit.lua check   <file.tl|file.tul> [--path dir] [--lua]
--   lua tealjit.lua build   <file.tl|file.lua|file.tul> [-o out.lj] [--path dir] [--lua]
--   lua tealjit.lua run     <file.tl|file.lua|file.tul|file.lj> [arg ...] [--dump] [--no-fuse] [--stats] [--path dir] [--lua]
--   lua tealjit.lua inspect <file.tl|file.lua|file.tul> [--path dir] [--lua]
--   lua tealjit.lua lsp
--   lua tealjit.lua dap
--
-- Running a precompiled `.lj` image never loads `teal.lua` or `third_party/tl.lua`.
local root = arg and arg[0] and arg[0]:match("^(.*[/])") or "./"
package.path = root .. "?.lua;" .. package.path

local alu = require "alu"
local hir = require "hir"
local vm = require "vm"
local image = require "image"
local lbbv = require "lbbv"

local function usage()
  io.stderr:write([[
usage:
  lua tealjit.lua check   <file.tl|file.tul> [--path dir] [--lua]
  lua tealjit.lua build   <file.tl|file.lua|file.tul> [-o out.lj] [--path dir] [--lua]
  lua tealjit.lua run     <file.tl|file.lua|file.tul|file.lj> [arg ...] [--dump] [--no-fuse] [--stats] [--path dir] [--lua]
  lua tealjit.lua inspect <file.tl|file.lua|file.tul> [--path dir] [--lua]
  lua tealjit.lua lsp
  lua tealjit.lua dap
]])
  os.exit(2)
end

local cmd = arg[1]
if not cmd or cmd == "-h" or cmd == "--help" then usage() end

local out_path, dump, fuse, stats, force_lua, search_dirs, pos = nil, false, true, false, false, {}, {}
local i = 2
while arg[i] do
  local a = arg[i]
  if a == "-o" then
    i = i + 1; out_path = assert(arg[i], "missing argument for -o")
  elseif a == "--path" then
    i = i + 1; search_dirs[#search_dirs + 1] = assert(arg[i], "missing argument for --path")
  elseif a == "--dump" then dump = true
  elseif a == "--no-fuse" then fuse = false
  elseif a == "--stats" then stats = true
  elseif a == "--lua" then force_lua = true
  else pos[#pos + 1] = a end
  i = i + 1
end

local file = pos[1]
if cmd == "lsp" then
  require("lsp").run_stdio(#search_dirs > 0 and { search_dirs = search_dirs } or nil)
  os.exit(0)
elseif cmd == "dap" then
  require("dap").run_stdio(#search_dirs > 0 and { search_dirs = search_dirs } or nil)
  os.exit(0)
end
if not file then usage() end

local function make_opts()
  if #search_dirs == 0 and not force_lua then return nil end
  local opts = {}
  if #search_dirs > 0 then opts.search_dirs = search_dirs end
  if force_lua then opts.lua = true end
  return opts
end

local function compile_tl(path)
  local teal = require "teal"
  local prog, order = teal.file(path, make_opts())
  return image.encode(image.compile(prog, order), order)
end

local function parse_arg(s)
  if s == "true" then return alu.TRUE end
  if s == "false" then return alu.FALSE end
  if s == "nil" then return alu.NIL end
  local n = tonumber(s)
  if n then return alu.parse(s) end
  error("tealjit: unsupported CLI argument: " .. s, 0)
end

if cmd == "check" then
  local teal = require "teal"
  teal.file(file, make_opts())
  os.exit(0)

elseif cmd == "inspect" then
  local f = assert(io.open(file, "rb"))
  local src = f:read("*a"); f:close()
  local opts = make_opts() or {}
  if not opts.search_dirs then
    local dir = file:match("^(.*/)")
    if dir then opts.search_dirs = { dir } end
  end
  local a = require("inspect").analyze(src, file, opts)
  io.write(a:format_report())
  os.exit(a.ok and 0 or 1)

elseif cmd == "build" then
  local bytes = compile_tl(file)
  local target = out_path or (file:gsub("%.tul$", ""):gsub("%.tl$", ""):gsub("%.lua$", "") .. ".lj")
  if target == file then target = file .. ".lj" end
  local f = assert(io.open(target, "wb"))
  f:write(bytes)
  f:close()
  if stats then io.stderr:write(("wrote %s (%d bytes)\n"):format(target, #bytes)) end

elseif cmd == "run" then
  local f = assert(io.open(file, "rb"))
  local raw = f:read("*a")
  f:close()
  local is_image = file:match("%.lj$") ~= nil or raw:sub(1, 2) == "LJ"
  local bytes = is_image and raw or compile_tl(file)
  local loaded = image.load(bytes)
  local input = {}
  for k = 2, #pos do input[#input + 1] = parse_arg(pos[k]) end
  assert(#input == loaded.params.main,
    ("main takes %d arguments, got %d"):format(loaded.params.main, #input))
  local program = vm.instantiate(loaded)
  local new_backend = require "native.backend" (dump)
  local J = lbbv.new(program, new_backend(#hir.symbol_names(), input), { fuse = fuse, dump = dump })
  local t0 = os.clock()
  local got = lbbv.run(J, loaded.entry.main, input)
  local dt = os.clock() - t0
  io.stdout:flush()
  if got ~= nil and got ~= alu.NIL then print(alu.show(got)) end
  if stats then
    io.stderr:write(("versions %d  fusions %d  transfers %d  %.3fs\n"):format(
      J.stats.versions, J.stats.fusions, J.stats.transfers, dt))
  end

else
  usage()
end
