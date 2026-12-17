-- Regression tests:  lua test.lua
--
-- 1. alu.lua against test/golden.lua: every operation on every pair of edge values, computed
--    independently with Lua 5.4 (tools/golden.lua).
-- 2. Small HIR programs whose result, type included, must match the reference, and lassolisp
--    programs: the ones in lisp/ on small inputs, and the shapes that found bugs.
-- 3. The same operations on the same pairs through the JIT: the stencils and the runtime's helpers.
local root = arg[0]:match("^(.*[/])") or "./"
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
local lisp = require "lisp"
local backend = require "native.backend" (false)
local F = alu.float

local function jit(prog, input, fuse, order)
  order = order or { "main" }
  local loaded = image.load(image.encode(image.compile(prog, order), order))
  local program = vm.instantiate(loaded)
  program.live = image.liveness(loaded.code)
  -- a cycle is fused at once, so that small inputs exercise fusion too
  local J = lbbv.new(program, backend(vm.W, #hir.symbol_names(), input), { fuse = fuse, hot = 1 })
  return lbbv.run(J, loaded.entry.main, input)
end

-- The same number: same kind, same bits; any NaN is any NaN.
local function same(a, b)
  if a == b then return true end
  return alu.kind(a) == "float" and alu.kind(b) == "float" and a.float ~= a.float and b.float ~= b.float
end
local function show(v) return v == nil and "nothing" or alu.show(v) end

local inf = math.huge
local big = 2147483647                            -- 2^31 - 1, the largest INT
local tests = {                                  -- name, inputs (n, f, k), body of main
  { "both breaks reach the loop exit", { 1, 0, 0 },
    { { "bin", "eq", "c", "n", 1 }, { "loop", { { "if", "c", { { "break" } }, {} }, { "break" } } },
      { "ret", "c" } } },
  { "dynamic indices into shared children", { 0, 0, 1 },
    { { "anew", "a", 2 }, { "anew", "b", 1 }, { "aset", "a", 0, "b" }, { "aset", "a", 1, "b" },
      { "aget", "x", "a", "n" }, { "aset", "x", 0, 42 }, { "aget", "y", "a", "k" },
      { "aget", "z", "y", 0 }, { "ret", "z" } } },
  { "both arms overwrite the last copy of an alias", { 7, 1, 0 },
    { { "mov", "x", "n" }, { "if", "f", { { "const", "n", 1 } }, { { "const", "n", 2 } } },
      { "ret", "x" } } },
  -- n*f - (f*k - (k*n - (n-f))): left first it needs 5 stack cells, in Sethi–Ullman order 3 (lower.lua).
  -- (`+` would not do: the check for its hook reads each operand twice, so no tree goes through it.)
  { "a right-deep expression", { 3, 5, 7 },
    { { "bin", "mul", "t1", "n", "f" }, { "bin", "mul", "t2", "f", "k" }, { "bin", "mul", "t3", "k", "n" },
      { "bin", "sub", "t4", "n", "f" }, { "bin", "sub", "t5", "t3", "t4" }, { "bin", "sub", "t6", "t2", "t5" },
      { "bin", "sub", "t7", "t1", "t6" }, { "ret", "t7" } } },
  -- a condition an arm reads again is still live (lower.lua)
  { "if n: return n", { 42, 0, 0 }, { { "if", "n", { { "ret", "n" } }, { { "ret", 7 } } } } },
  { "if n: return n + 1", { 42, 0, 0 },
    { { "if", "n", { { "bin", "add", "r", "n", 1 }, { "ret", "r" } }, { { "ret", 7 } } } } },
  -- what an arm learns: 1.0 == 1, and 0.0 is false (pe.lua)
  { "x == 1, x = 1.0", { 0, F(1.0), 0 },
    { { "bin", "eq", "c", "f", 1 }, { "if", "c", { { "ret", "f" } }, { { "ret", 7 } } } } },
  { "x == 1, x = 1", { 0, 1, 0 },
    { { "bin", "eq", "c", "f", 1 }, { "if", "c", { { "ret", "f" } }, { { "ret", 7 } } } } },
  { "if 0.0: else return it", { 0, F(0.0), 0 }, { { "if", "f", { { "ret", 7 } }, { { "ret", "f" } } } } },
  -- constants differ by kind and by every bit (alu.lit)
  { "join of 0 and 0.0", { 0, 0, 0 },
    { { "if", "n", { { "const", "x", 0 } }, { { "const", "x", F(0.0) } } }, { "ret", "x" } } },
  { "join of 0.0 and -0.0", { 0, 0, 0 },
    { { "if", "n", { { "const", "x", F(0.0) } }, { { "const", "x", F(-0.0) } } }, { "ret", "x" } } },
  { "0.3 and 0.1 + 0.2", { 0, F(0.3), 0 },
    { { "bin", "lt", "a", "f", F(0.3) }, { "bin", "lt", "b", "f", F(0.1 + 0.2) }, { "bin", "mul", "b", "b", 10 },
      { "bin", "add", "r", "a", "b" }, { "ret", "r" } } },
  { "0.0 in an escaping table", { 0, 0, 0 },
    { { "tnew", "t" }, { "tset", "t", "x", F(0.0) }, { "anew", "a", 1 }, { "aset", "a", 0, "t" },
      { "aget", "u", "a", 0 }, { "tget", "x", "u", "x" }, { "ret", "x" } } },
  -- x == x is false for NaN
  { "NaN == NaN", { 0, F(inf), 0 }, { { "bin", "sub", "x", "f", "f" }, { "bin", "eq", "c", "x", "x" }, { "ret", "c" } } },
  { "NaN ~= NaN", { 0, F(inf), 0 }, { { "bin", "sub", "x", "f", "f" }, { "bin", "ne", "c", "x", "x" }, { "ret", "c" } } },
  { "x < inf", { 0, F(1.5), 0 }, { { "bin", "lt", "c", "f", F(inf) }, { "ret", "c" } } },
  -- INTs are 32 bits, and a result beyond is a FLOAT
  -- an INT is 32 bits: a result beyond is the exact result as a FLOAT (alu.lua)
  { "int32 overflow into a float", { 65536, 0, 5 },
    { { "bin", "mul", "x", "n", "n" }, { "bin", "add", "x", "x", "k" }, { "ret", "x" } } },
  { "2^31 boundary", { big, 0, 0 },
    { { "bin", "add", "x", "n", 1 }, { "bin", "sub", "x", "x", 1 }, { "ret", "x" } } },
  { "2^62 - 1 + 1 < 0", { big, 0, 0 }, { { "bin", "add", "x", "n", 1 }, { "bin", "lt", "c", "x", 0 }, { "ret", "c" } } },
  { "-7 % 3", { -7, 0, 3 }, { { "bin", "mod", "x", "n", "k" }, { "ret", "x" } } },
  { "7 % -3", { 7, 0, -3 }, { { "bin", "mod", "x", "n", "k" }, { "ret", "x" } } },
  { "x % -1", { big, 0, -1 }, { { "bin", "mod", "x", "n", "k" }, { "ret", "x" } } },
  { "7 / 2 is a float", { 7, 0, 2 }, { { "bin", "div", "x", "n", "k" }, { "ret", "x" } } },
  { "int against float", { 3, F(3.0), 0 }, { { "bin", "eq", "c", "n", "f" }, { "ret", "c" } } },
}

-- Loops that cross the boundaries of the inline floats (about 2^-255 and 2^257), in both directions.
local function scale(op, from, by)
  return { op .. " " .. alu.show(by) .. " from " .. alu.show(from), { 1100, from, 0 },
    { { "const", "i", 0 }, { "mov", "x", "f" },
      { "loop", { { "bin", "lt", "c", "i", "n" },
        { "if", "c", { { "bin", op, "x", "x", by }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
      { "ret", "x" } } }
end
table.insert(tests, scale("mul", F(1.0), F(2.0)))
table.insert(tests, scale("mul", F(-1.5), F(2.0)))
table.insert(tests, scale("mul", F(1.0), 2))          -- by an integer
table.insert(tests, scale("div", F(1.0), F(2.0)))     -- down through the small end, into denormals and 0.0
table.insert(tests, scale("div", F(-3.0), 2))
table.insert(tests, scale("mul", F(1.0), F(0.5)))
table.insert(tests, scale("add", F(1.0), F(1e290)))   -- up to infinity
table.insert(tests, scale("sub", F(-1.0), F(1e290)))
table.insert(tests, scale("mul", 3, F(1.5)))          -- an integer that becomes a float
table.insert(tests, scale("mul", 3, 3))               -- an integer that becomes a float
table.insert(tests, { "float sums", { 100000, F(0.1), 0 },
  { { "const", "s", F(0.0) }, { "const", "i", 0 },
    { "loop", { { "bin", "lt", "c", "i", "n" },
      { "if", "c", { { "bin", "add", "s", "s", "f" }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
    { "ret", "s" } } })
-- A dynamic index forces the fresh array into native memory.
for i = 0, 1 do
  table.insert(tests, { "integer and float zero in array slot " .. i, { i, 0, 0 },
    { { "anew", "a", 2 }, { "aset", "a", 1, F(0.0) }, { "aget", "x", "a", "n" }, { "ret", "x" } } })
end
table.insert(tests, { "floats in an array and a table", { 0, F(0.1), 0 },
  { { "anew", "a", 3 }, { "aset", "a", 0, "f" }, { "bin", "mul", "g", "f", F(3.0) }, { "aset", "a", 1, "g" },
    { "aset", "a", 2, F(-0.0) }, { "tnew", "t" }, { "tset", "t", "x", "g" }, { "tset", "t", "y", F(1e300) },
    { "aget", "p", "a", 0 }, { "aget", "q", "a", 1 }, { "aget", "z", "a", 2 }, { "tget", "u", "t", "x" },
    { "tget", "w", "t", "y" }, { "bin", "add", "r", "p", "q" }, { "bin", "add", "r", "r", "u" },
    { "bin", "add", "r", "r", "w" }, { "bin", "div", "z", "z", 1 }, { "bin", "div", "r", "r", "z" }, { "ret", "r" } } })

local failed, runs = 0, 0
local function fail(...) failed = failed + 1; if failed <= 30 then print(...) end end

-- 1. the ALU
local golden = dofile(root .. "test/golden.lua")
local values = {}
for i, tok in ipairs(golden.values) do values[i] = alu.parse(tok:sub(2)) end
local OPS = { "add", "sub", "mul", "div", "mod", "lt", "le", "eq", "ne" }
for _, op in ipairs(OPS) do
  local row, k = golden.results[op], 0
  for i, a in ipairs(values) do
    for j, b in ipairs(values) do
      k = k + 1
      local ok, got = pcall(alu.prim[op], a, b)
      runs = runs + 1
      local tok = row[k]
      if tok == "-" then
        if ok then fail("ALU", op, golden.values[i], golden.values[j], "expected an error, got", show(got)) end
      elseif not (ok and same(got, alu.parse(tok:sub(2)))) then
        fail("ALU", op, golden.values[i], golden.values[j], "expected", tok, "got", ok and show(got) or got)
      end
    end
  end
end
local alu_runs = runs

-- An incoming constant is already in its home. Only changes of representation need writes.
do
  local context, pe = require "context", require "pe"
  local c = { cached = 1, equal = {}, refs = {}, objects = {}, places = {}, known = {},
              consts = { ["S-1"] = 0, ["S-2"] = 0 } }
  local S = context.enter(c, vm.ring(1))
  for _, k in ipairs { 0, F(0.0), F(0.0), F(-0.0) } do
    pe.materialize(S, { { "r0", { const = k } }, { "S-2", { const = 0 } } })
  end
  assert(#S.out == 2 and S.out[1][3] == F(0.0) and S.out[2][3] == F(-0.0))
end

-- 2. programs
for _, t in ipairs(tests) do
  local name, input, body = unpack(t)
  local prog = { main = { params = { "n", "f", "k" }, body = body } }
  local ok0, expect = pcall(reference.call, prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got = pcall(jit, prog, input, fuse)
    runs = runs + 1
    if not (ok0 == ok and (not ok or same(got, expect))) then
      fail(("FAIL %s (fusion %s): expected %s, got %s"):format(name, fuse and "on" or "off",
        ok0 and show(expect) or "an error", ok and show(got) or got))
    end
  end
end

-- lassolisp: name, source (or a file in lisp/), input
local lisp_tests = {
  { "sieve", "sieve.lisp", 100 }, { "sort", "sort.lisp", 30 }, { "mandel", "mandel.lisp", 10 },
  { "queens", "queens.lisp", 5 }, { "bodies", "bodies.lisp", 10 }, { "interp", "interp.lisp", 20 },
  { "ffi", "ffi.lisp", 7 },
  -- C calls: doubles and int64s in mixed order, and an argument of the wrong kind (lisp.lua, expand.lua)
  { "ccall", [[
      (define (main n)
        (let ((s 0.0) (k 0))
          (for (i 0 n)
            (set! s (+ s (ccall cos f64>f64 (* i 0.001))))
            (set! s (+ s (ccall ldexp f64,i32>f64 1.5 (mod i 4))))
            (set! k (+ k (ccall labs i64>i64 (- 0 i)))))
          (+ s k)))]], 50 },
  { "ccall with a float for an int", "(define (main n) (ccall labs i64>i64 1.5))", 1 },
  -- main has no caller: its tail call is a call (image.lua)
  { "a tail call out of main", "(define (twice x) (* 2 x)) (define (main n) (twice n))", 10 },
  -- a generalized context follows a fresh table only a fresh array holds (context.leave)
  { "a table in a fresh array", [[
      (define (mk) (let ((b (table))) (put! b 'x 1.0) b))
      (define (main n)
        (let ((a (array 1)))
          (aset! a 0 (mk))
          (for (s 0 n) (let ((b (aref a 0))) (put! b 'x (+ (get b 'x) 1.0))))
          (get (aref a 0) 'x)))]], 10 },
  -- an `if`'s arms read `good` only through their exits: it is not dead after the test (lower.lua)
  { "a cell the exits read", [[
      (define (main n)
        (let ((t 0))
          (for (row 0 n)
            (for (col 0 n)
              (let ((good 1) (r 0))
                (while (and good (< r row))
                  (when (= r col) (set! good 0))
                  (set! r (+ r 1)))
                (set! t (+ t good)))))
          t))]], 4 },
}
for _, t in ipairs(lisp_tests) do
  local name, src, n = unpack(t)
  if src:match("%.lisp$") then
    local f = assert(io.open(root .. "lisp/" .. src, "rb"))
    src = f:read("*a")
    f:close()
  end
  local prog, order = lisp.program(src)
  local input = { n }
  local ok0, expect = pcall(reference.call, prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got = pcall(jit, prog, input, fuse, order)
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL lisp %s (fusion %s): expected %s, got %s"):format(name, fuse and "on" or "off",
        ok0 and show(expect) or expect, ok and show(got) or got))
    end
  end
end
local program_runs = runs - alu_runs

-- 3. the JIT on the same pairs: stencils for what is inline, the helpers for the rest
for _, op in ipairs(OPS) do
  local prog = { main = { params = { "n", "f", "k" }, body = { { "bin", op, "r", "n", "f" }, { "ret", "r" } } } }
  local bytes = image.encode(image.compile(prog, { "main" }), { "main" })
  local row, k = golden.results[op], 0
  for i, a in ipairs(values) do
    for j, b in ipairs(values) do
      k = k + 1
      local input = { a, b, 0 }
      local ok, got = pcall(function()
        local loaded = image.load(bytes)
        local program = vm.instantiate(loaded)
        program.live = image.liveness(loaded.code)
        local J = lbbv.new(program, backend(vm.W, #hir.symbol_names(), input), { fuse = false })
        return lbbv.run(J, loaded.entry.main, input)
      end)
      runs = runs + 1
      local tok = row[k]
      if tok == "-" then
        -- the VM reports a guest error as its result (vm.lua): ERR_TYPE, or ERR_ZERO for a zero divisor
        local code = (alu.kind(a) == "int" and alu.kind(b) == "int") and -3 or -1
        if not (op == "mod" and ok and got == code) then
          fail("JIT", op, golden.values[i], golden.values[j], "expected the error", code, "got", ok and show(got) or got)
        end
      elseif not (ok and same(got, alu.parse(tok:sub(2)))) then
        fail("JIT", op, golden.values[i], golden.values[j], "expected", tok, "got", ok and show(got) or got)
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
      fail(("FAIL %s %s: expected %s, got %s"):format(name, alu.lit(a), show(expect), ok and show(got) or got))
    end
  end
end

print(("%d ALU results, %d programs, %d JIT results: %d failures"):format(alu_runs, program_runs,
  runs - alu_runs - program_runs, failed))
os.exit(failed == 0 and 0 or 1)
