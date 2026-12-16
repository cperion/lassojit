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

-- Loops that cross the boundaries of the inline floats (about 2^-255 and 2^257), in both directions.
local function scale(op, from, by)
  return { op .. " " .. by .. " from " .. from, { 1100, from, 0 },
    { { "const", "i", 0 }, { "mov", "x", "f" },
      { "loop", { { "bin", "lt", "c", "i", "n" },
        { "if", "c", { { "bin", op, "x", "x", by }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
      { "ret", "x" } } }
end
table.insert(tests, scale("mul", 1.0, 2.0))
table.insert(tests, scale("mul", -1.5, 2.0))
table.insert(tests, scale("mul", 1.0, 2))          -- by an integer
table.insert(tests, scale("div", 1.0, 2.0))        -- down through the small end, into denormals and 0.0
table.insert(tests, scale("div", -3.0, 2))
table.insert(tests, scale("mul", 1.0, 0.5))
table.insert(tests, scale("add", 1.0, 1e290))      -- up to infinity
table.insert(tests, scale("sub", -1.0, 1e290))
table.insert(tests, scale("mul", 3, 1.5))          -- an integer that becomes a float
table.insert(tests, { "float sums", { 100000, 0.1, 0 },
  { { "const", "s", 0.0 }, { "const", "i", 0 },
    { "loop", { { "bin", "lt", "c", "i", "n" },
      { "if", "c", { { "bin", "add", "s", "s", "f" }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
    { "ret", "s" } } })
table.insert(tests, { "floats in an array and a table", { 0, 0.1, 0 },
  { { "anew", "a", 3 }, { "aset", "a", 0, "f" }, { "bin", "mul", "g", "f", 3.0 }, { "aset", "a", 1, "g" },
    { "aset", "a", 2, -0.0 }, { "tnew", "t" }, { "tset", "t", "x", "g" }, { "tset", "t", "y", 1e300 },
    { "aget", "p", "a", 0 }, { "aget", "q", "a", 1 }, { "aget", "z", "a", 2 }, { "tget", "u", "t", "x" },
    { "tget", "w", "t", "y" }, { "bin", "add", "r", "p", "q" }, { "bin", "add", "r", "r", "u" },
    { "bin", "add", "r", "r", "w" }, { "bin", "div", "z", "z", 1 }, { "bin", "div", "r", "r", "z" }, { "ret", "r" } } })


-- Every operation on every pair of edge values: integers (63-bit and beyond), floats inside the inline
-- range, at its edges and outside it, and the floats that are never inline.
local matrix
local values = {
  0, 1, -1, 2, 3, 7, -7, 1 << 53, (1 << 53) + 1, -(1 << 53), -(1 << 53) - 1, (1 << 62) - 1, -(1 << 62), 1 << 62,
  math.maxinteger, math.mininteger,
  0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.0, 0.1, 0.3, 0.1 + 0.2, 3.0, 1e15, 2.0 ^ 53, 2.0 ^ 53 + 2, -(2.0 ^ 53),
  2.0 ^ 63, 2.0 ^ 62, -(2.0 ^ 62), 1e300, -1e300, 1e308, 2.0 ^ 256, 2.0 ^ 257, 2.0 ^ 256 * 1.5, 2.0 ^ 255, -(2.0 ^ 256),
  2.0 ^ -255, 2.0 ^ -255 * (1 + 2.0 ^ -52), 2.0 ^ -254, 2.0 ^ -256, 1.72723e-77, 1e-300, 1e-320, 5e-324, 2.2250738585072014e-308,
  inf, -inf, inf - inf, math.pi, 123456789.123, 1 / 3,
}
function matrix()
  local failed, runs = 0, 0
  for _, op in ipairs { "add", "sub", "mul", "div", "mod", "lt", "le", "eq", "ne" } do
    local prog = { main = { params = { "n", "f", "k" }, body = { { "bin", op, "r", "n", "f" }, { "ret", "r" } } } }
    local bytes = image.encode(image.compile(prog, { "main" }), { "main" })
    for _, a in ipairs(values) do
      for _, b in ipairs(values) do
        -- the VM's `mod` is defined on integers and a divisor that is not zero (vm.lua: ERR_TYPE, ERR_ZERO)
        local skip = op == "mod" and not (math.type(a) == "integer" and math.type(b) == "integer" and b ~= 0)
        local ok, expect = pcall(hir.PRIM[op], a, b)
        local input = { a, b, 0 }
        local run, got = pcall(function()
          local loaded = image.load(bytes)
          local program = vm.instantiate(loaded.functions, loaded.order)
          program.live = image.liveness(loaded.code)
          local J = lbbv.new(program, backend(vm.W, #hir.symbol_names(), input), { fuse = false })
          return lbbv.run(J, loaded.entry.main, input)
        end)
        runs = runs + (skip and 0 or 1)
        if not skip and not (ok == run and (not ok or same(got, expect))) then
          failed = failed + 1
          if failed <= 20 then
            print(("FAIL %s %s %s: expected %s, got %s"):format(op, hir.lit(a), hir.lit(b), ok and hir.lit(expect) or "error",
              run and hir.lit(got) or "error"))
          end
        end
      end
    end
  end
  -- what an `if` does with each value, what `tag` says, and what comes back out
  for _, a in ipairs(values) do
    for name, body in pairs {
      truth = { { "if", "n", { { "ret", 1 } }, { { "ret", 0 } } } },
      tag = { { "tag", "t", "n" }, { "ret", "t" } },
      id = { { "ret", "n" } },
    } do
      local prog = { main = { params = { "n", "f", "k" }, body = body } }
      local expect = reference.call(prog, "main", { a, 0, 0 })
      local ok, got = pcall(jit, prog, { a, 0, 0 }, false)
      runs = runs + 1
      if not (ok and same(got, expect)) then
        failed = failed + 1
        print(("FAIL %s %s: expected %s, got %s"):format(name, hir.lit(a), hir.lit(expect), ok and hir.lit(got) or got))
      end
    end
  end
  return failed, runs
end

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
local mfailed, mruns = matrix()
failed = failed + mfailed
print(("%d tests and %d operand pairs, %d failures"):format(2 * #tests, mruns, failed))
os.exit(failed == 0)
