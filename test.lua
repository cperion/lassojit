-- Regression tests: small HIR programs whose result, type included, must match the reference.
--
--   lua test.lua
local root = arg[0]:match("^(.*[/])") or "./"
package.path = root .. "?.lua;" .. package.path

local hir = require "hir"
local vm = require "vm"
local image = require "image"
local lbbv = require "lbbv"
local reference = require "reference"
local backend = require "native.backend" (false)

local function jit(prog, input, fuse)
  local loaded = image.load(image.encode(image.compile(prog, { "main" }), { "main" }))
  local program = vm.instantiate(loaded.functions, loaded.order)
  program.live = image.liveness(loaded.code)
  local J = lbbv.new(program, backend(vm.W, #hir.symbol_names(), input), { fuse = fuse })
  return lbbv.run(J, loaded.entry.main, input)
end

-- The same number: same type, same value; NaN is NaN, and 0.0 is not -0.0.
local function same(a, b)
  return math.type(a) == math.type(b) and (a == b and (a ~= 0 or 1 / a == 1 / b) or (a ~= a and b ~= b))
end

local inf = math.huge
local tests = {                                  -- name, inputs (n, f, k), body of main
  -- a condition an arm reads again is still live (lower.lua)
  { "if n: return n", { 42, 0, 0 }, { { "if", "n", { { "ret", "n" } }, { { "ret", 7 } } } } },
  { "if n: return n + 1", { 42, 0, 0 },
    { { "if", "n", { { "bin", "add", "r", "n", 1 }, { "ret", "r" } }, { { "ret", 7 } } } } },
  -- what an arm learns: 1.0 == 1, and 0.0 is false (pe.lua)
  { "x == 1, x = 1.0", { 0, 1.0, 0 },
    { { "bin", "eq", "c", "f", 1 }, { "if", "c", { { "ret", "f" } }, { { "ret", 7 } } } } },
  { "x == 1, x = 1", { 0, 1, 0 },
    { { "bin", "eq", "c", "f", 1 }, { "if", "c", { { "ret", "f" } }, { { "ret", 7 } } } } },
  { "if 0.0: else return it", { 0, 0.0, 0 }, { { "if", "f", { { "ret", 7 } }, { { "ret", "f" } } } } },
  -- constants differ by type and by every bit (hir.lit)
  { "join of 0 and 0.0", { 0, 0, 0 },
    { { "if", "n", { { "const", "x", 0 } }, { { "const", "x", 0.0 } } }, { "ret", "x" } } },
  { "join of 0.0 and -0.0", { 0, 0, 0 },
    { { "if", "n", { { "const", "x", 0.0 } }, { { "const", "x", -0.0 } } }, { "ret", "x" } } },
  { "0.3 and 0.1 + 0.2", { 0, 0.3, 0 },
    { { "bin", "lt", "a", "f", 0.3 }, { "bin", "lt", "b", "f", 0.1 + 0.2 }, { "bin", "mul", "b", "b", 10 },
      { "bin", "add", "r", "a", "b" }, { "ret", "r" } } },
  { "0.0 in an escaping table", { 0, 0, 0 },
    { { "tnew", "t" }, { "tset", "t", "x", 0.0 }, { "anew", "a", 1 }, { "aset", "a", 0, "t" },
      { "aget", "u", "a", 0 }, { "tget", "x", "u", "x" }, { "ret", "x" } } },
  -- x == x is false for NaN
  { "NaN == NaN", { 0, inf, 0 }, { { "bin", "sub", "x", "f", "f" }, { "bin", "eq", "c", "x", "x" }, { "ret", "c" } } },
  { "NaN ~= NaN", { 0, inf, 0 }, { { "bin", "sub", "x", "f", "f" }, { "bin", "ne", "c", "x", "x" }, { "ret", "c" } } },
  { "x < inf", { 0, 1.5, 0 }, { { "bin", "lt", "c", "f", inf }, { "ret", "c" } } },
  -- integers around the unboxed range
  { "int64 wraparound", { 1 << 40, 0, 5 },
    { { "bin", "mul", "x", "n", "n" }, { "bin", "add", "x", "x", "k" }, { "ret", "x" } } },
  { "2^62 boundary", { (1 << 62) - 1, 0, 0 },
    { { "bin", "add", "x", "n", 1 }, { "bin", "sub", "x", "x", 1 }, { "ret", "x" } } },
}

local failed = 0
for _, t in ipairs(tests) do
  local name, input, body = table.unpack(t)
  local prog = { main = { params = { "n", "f", "k" }, body = body } }
  local expect = reference.call(prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got = pcall(jit, prog, input, fuse)
    if not (ok and same(got, expect)) then
      failed = failed + 1
      print(("FAIL %s (fusion %s): expected %s, got %s"):format(name, fuse and "on" or "off", expect, got))
    end
  end
end
print(("%d tests, %d failures"):format(2 * #tests, failed))
os.exit(failed == 0)
