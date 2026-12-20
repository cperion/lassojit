-- Regression tests:  lua test.lua
--
-- 1. alu.lua against test/golden.lua: every operation on every pair of edge values, computed
--    independently with Lua 5.4 (tools/golden.lua).
-- 2. Small HIR programs whose result, type included, must match the reference, and lassolisp
--    programs: the ones in lisp/ on small inputs, and the shapes that found bugs.
-- 3. The same operations on the same pairs through the JIT: the stencils and the runtime's helpers.
local root = arg[0]:match("^(.*[/])") or "./"
package.path = root .. "?.lua;" .. package.path

local alu = require "alu"
local hir = require "hir"
local vm = require "vm"
local image = require "image"
local lbbv = require "lbbv"
local reference = require "reference"
local lisp = require "lisp"
local backend = require "native.backend" (false)
local F = alu.float

local function jit(prog, input, fuse, order, gc)
  order = order or { "main" }
  local loaded = image.load(image.encode(image.compile(prog, order), order))
  local program = vm.instantiate(loaded)
  local b = backend(#hir.symbol_names(), input)
  if gc then b.gc_config(gc.audit, gc.stress) end
  local J = lbbv.new(program, b, { fuse = fuse })
  local r = lbbv.run(J, loaded.entry.main, input)
  if gc then
    local col, used = b.gc_stats()
    return r, col, used
  end
  return r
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
  { "a changing promoted word", { 12, 0, 0 },
    { { "alloc", "a", "n" }, { "const", "i", 0 },
      { "loop", { { "store", "a", "k", "i" }, { "promote", "v", "a", 0 },
        { "bin", "add", "i", "i", 1 }, { "bin", "lt", "c", "i", "n" },
        { "if", "c", {}, { { "break" } } } } }, { "ret", "v" } } },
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

-- Scalar reference cases for a future width-4 loop specialization. Exercise every tail length,
-- including shifted in-place writes where later iterations must observe earlier stores.
local function elementwise(shifted)
  local source = shifted and "a" or "b"
  local out_index = shifted and "j" or "i"
  return {
    { "anew", "a", 12 }, { "anew", "b", 12 }, { "const", "i", 0 },
    { "loop", { { "bin", "lt", "c", "i", 12 },
      { "if", "c", { { "bin", "add", "x", "i", "f" }, { "aset", "a", "i", "x" },
        { "bin", "mul", "y", "x", F(2.0) }, { "aset", "b", "i", "y" },
        { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
    { "const", "i", 0 },
    { "loop", { { "bin", "lt", "c", "i", "n" },
      { "if", "c", { { "bin", "add", "j", "i", 1 }, { "aget", "x", source, "i" },
        { "bin", "add", "x", "x", F(1.0) }, { "aset", "a", out_index, "x" },
        { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
    { "const", "i", 0 }, { "const", "sum", F(0.0) },
    { "loop", { { "bin", "lt", "c", "i", 12 },
      { "if", "c", { { "aget", "x", "a", "i" }, { "bin", "add", "weight", "i", 1 },
        { "bin", "mul", "x", "x", "weight" }, { "bin", "add", "sum", "sum", "x" },
        { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
    { "ret", "sum" },
  }
end
for n = 0, 9 do
  for _, shifted in ipairs { false, true } do
    table.insert(tests, { (shifted and "shifted alias " or "elementwise ") .. n,
      { n, F(0.25), 0 }, elementwise(shifted) })
  end
end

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

-- Architectural and expression homes share no XMM lanes.
do
  local args = vm.arguments(10)
  assert(args.r0 and args.r7 and not args.r8)
  assert(vm.home("r4", hir.FLOAT) == "f4" and vm.home("r5", hir.FLOAT) == "r5")
  assert(vm.home("t0", hir.FLOAT) == "f5" and vm.home("t1", hir.FLOAT) == "f6" and vm.home("t2", hir.FLOAT) == "f7")
  local params, values = {}, {}
  for i = 1, 10 do params[i], values[i] = "a" .. i, i end
  local body = { { "bin", "add", "x", "a8", "a10" }, { "ret", "x" } }
  assert(jit({ main = { params = params, body = body } }, values, true) == 18)
end

-- Function register allocation assigns parameters in order and keeps loop variables in the bank.
do
  local lower = require "lower"
  local body = { { "loop", { { "bin", "sub", "i", "i", 1 },
                             { "if", "i", { { "cont", 0 } }, { { "break", 0 } } } } },
                 { "ret", "outer" } }
  local code = lower.code(body, function(s) return s end, { "outer", "i" })
  assert(code.bank.outer == 1 and code.bank.i == 2)
end

-- Losing a word's alias does not change the virtual graph.
do
  local function ctx(w)
    return { ip = 1, regs = { r0 = "r0" }, known = {}, places = {}, consts = {}, equal = {},
             refs = { r2 = 1 }, objects = { { size = 1, words = { [0] = w } } } }
  end
  local g = require("context").generalize(ctx({ cell = "S0" }), ctx({ reg = "r1" }))
  assert(g.refs.r2 == 1 and g.objects[1].words[0].reg == "r2")
end

-- A direct type branch still owes both the tag and Boolean to an exit
-- that reads them only through its register convention.
for _, x in ipairs { 7, F(7) } do
  local b = backend(0, { x })
  local body = { { "tag", "t1", "r0" },
                 { "bin", "eq", "t0", "t1", hir.INT, inputs = { t1 = { tag = hir.INT } } },
                 { "if", "t0", { { "exit", 1 } }, { { "exit", 2 } } } }
  local at = b.compile({ body, { { "halt", "t0" } }, { { "halt", "t1" } } }, {},
    function(id) return id end, nil, function(_, live) live.t0, live.t1 = true, true end)
  local is_int = hir.tag(x) == hir.INT
  assert(b.enter(at[1]) == (is_int and 1 or 2))
  assert(select(2, b.enter(at[2])) == (is_int and 1 or 0))
  assert(select(2, b.enter(at[3])) == hir.tag(x))
end

-- An incoming constant is already in its home. Only changes of representation need writes.
do
  local context, pe = require "context", require "pe"
  local c = { regs = { r0 = "r0" }, equal = {}, refs = {}, objects = {}, places = {}, known = {},
              consts = { r0 = 0, S0 = 0 } }
  local S = context.enter(c)
  for _, k in ipairs { 0, F(0.0), F(0.0), F(-0.0) } do
    pe.materialize(S, { { "r0", { const = k } }, { "S0", { const = 0 } } })
  end
  assert(#S.out == 2 and S.out[1][3] == F(0.0) and S.out[2][3] == F(-0.0))
end

-- A memory proof survives projection without a physical copy. A store through
-- another pointer may alias the word, but a different constant offset cannot.
do
  local context, pe = require "context", require "pe"
  local function at(index)
    local S = pe.new_state()
    S.env.fp = { base = "fp", offset = 0 }
    pe.data(S, { "load", "x", "S0", index })
    pe.bind_inputs(S, { x = { tag = hir.INT } })
    local _, _, facts = context.leave(S, { locals = 2 })
    return facts(S, 1)
  end
  local c, d = at(0), at(1)
  assert(context.key(c) ~= context.key(d) and context.skeleton(1, c) == context.skeleton(1, d))
  for off = 0, 1 do
    local S = context.enter(c)
    pe.data(S, { "store", "S1", off, 1 })
    pe.data(S, { "load", "x", "S0", 0 })
    assert(S.out[2][1] == "load")
    pe.data(S, { "tag", "t", "x" })
    assert((S.env.t.const == hir.INT) == (off == 1))
  end
end

-- The old S-1 still feeds the multiply, even though its logical value is now r3.
do
  local pe = require "pe"
  local S = pe.new_state()
  pe.data(S, { "mov", "x", "S-1" })
  pe.data(S, { "mov", "S-1", "r3" })
  pe.data(S, { "bin", "mul", "r3", "x", "x", ends = { "x" } })
  assert(S.out[1][1] == "mov" and S.out[1][2] ~= "S-1")
  assert(S.out[2][1] == "bin" and S.out[2][4] == "S-1")
end

-- 2. programs
for _, t in ipairs(tests) do
  local name, input, body = table.unpack(t)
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
  { "ffi", "ffi.lisp", 7 }, { "threaded", "threaded.lisp", 20 },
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
  -- include (each file once), a C function under another name, the kind predicates (lisp.lua)
  { "include, aliases, kinds", [[
      (include "lib/io.lisp") (include "lib/io.lisp")
      (extern ((absval labs) i64 -> i64))
      (define (main n)
        (let ((k 0))
          (for (i 0 n) (set! k (+ k (absval (- 0 i)) (int? i) (* 10 (float? (* i 0.5))) (int? 0.5))))
          (+ k (flush))))]], 20 },
  -- The promoted input must survive until the tail-called interpreter resumes.
  { "a promoted argument", [[
      (define (step pc acc n)
        (promote! pc)
        (if (< acc n) (step (+ (mod (+ pc 1) 3) (ccall labs i64>i64 0)) (+ acc pc) n) acc))
      (define (main n) (step 0 0 n))]], 50 },
  -- closures (lisp.lua): a counter assigning what it captured (a box), closures as values and in a
  -- table, nested lambdas, two closures sharing a box, a named function as a closure (fn)
  { "closures", [[
      (define (counter start)
        (let ((n start))
          (lambda (step) (set! n (+ n step)) n)))
      (define (compose f g) (lambda (x) (funcall f (funcall g x))))
      (define (adder k) (lambda (x) (+ x k)))
      (define (twice x) (* 2 x))
      (define (fold f acc n)
        (if (= n 0) acc (fold f (funcall f acc n) (- n 1))))
      (define (main n)
        (let ((c (counter 10))
              (h (compose (adder 3) (fn twice)))
              (t (table))
              (total 0))
          (put! t 'f (lambda (a b) (+ a (* b b))))
          (for (i 0 n) (funcall c i))
          (let ((shared 0))
            (let ((inc (lambda () (set! shared (+ shared 1)) shared))
                  (get (lambda () shared)))
              (funcall inc) (funcall inc)
              (set! total (+ (funcall c 0) (funcall h n) (fold (get t 'f) 0 n)
                             (* 1000 (funcall get))
                             (funcall (funcall (lambda (a) (lambda (b) (- a b))) 100) 1)))))
          total))]], 10 },
  -- a metatable hook is a raw function reference (code), not a closure
  { "a hook", [[
      (define (vadd a b) (+ (get a 'x) b))
      (define (main n)
        (let ((t (table)) (mt (table)))
          (put! t 'x 5) (put! mt '@add (code vadd)) (setmeta! t mt)
          (+ t n)))]], 10 },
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
  local name, src, n = table.unpack(t)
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

-- Lua (lua.lua): the programs of bench/lua/ on small inputs, and the shapes of the language. Each
-- result must be the reference's, and the number LuaJIT gives running the same source.
local lua_tests = {
  { "sieve", "sieve.lua", 100 }, { "sort", "sort.lua", 30 }, { "mandel", "mandel.lua", 10 },
  { "queens", "queens.lua", 5 }, { "bodies", "bodies.lua", 10 }, { "interp", "interp.lua", 20 },
  { "threaded", "threaded.lua", 20 }, { "fib", "fib.lua", 15 },
  -- truth: 0 is true, nil and false are not; and/or give values; not
  { "truth", [[return function(n)
      local s, z, none, no = 0, 0, nil, false
      if z then s = s + 1 end
      if none then s = s + 10 end
      if no then s = s + 100 end
      if not none and not no then s = s + 1000 end
      local a = none or n
      local b = n and 7
      local c = no or none
      if c == nil then s = s + 10000 end
      return s + a * 100000 + b * 1000000
    end]], 3 },
  -- closures: a counter assigning what it captured (a box), closures as values, a local function its
  -- own closure captures, a call with the closure as an argument
  { "closures", [[
      local function counter()
        local c = 0
        return function() c = c + 1; return c end
      end
      local function apply(f, x) return f(x) end
      local function fact(n) if n <= 1 then return 1 end return n * fact(n - 1) end
      local function me() return me end
      return function(n)
        local a, b = counter(), counter()
        a(); a()
        local s = a() * 100 + b()
        if me() == me then s = s + 1000 end
        local k = 5
        s = s + apply(function(x) return x + k end, n) * 10000
        return s + apply(fact, n) * 1000000
      end]], 4 },
  -- loops: repeat with a local in until, a negative and a float step, break out of a nested loop,
  -- ipairs, and the loop's variable assigned in its body
  { "loops", [[return function(n)
      local s, i = 0, 0
      repeat local j = i * 2; s = s + j; i = i + 1 until j >= n
      for k = n, 1, -1 do s = s + k * 10 end
      for x = 0, 1.75, 0.25 do s = s + x end  -- sum 7; the final loop must be able to reach an even integer
      for a = 1, 10 do
        for b = 1, 10 do if b > a then break end s = s + 1 end
        if a == n then break end
      end
      for k, v in ipairs { 10, 20, 30 } do s = s + k * v end
      for k = 1, 3 do k = k * 2; s = s + k end
      while true do s = s + 1; if s % 2 == 0 then break end end
      return s
    end]], 6 },
  -- tables: an array part from 0 and from 1, keys a hash part holds (negative, fractional, a table),
  -- a float key that is an integer, fields, methods, #, nil stored, swapping by multiple assignment
  { "tables", [[return function(n)
      local t, u, key = {}, { 5, 6, 7, x = 1 }, {}
      for i = 0, n do t[i] = i * i end
      t[-3] = 9; t[0.5] = 2; t[key] = 40; t[2.0] = 100
      local s = t[n] + t[-3] + t[0.5] + t[key] + t[2] + #u + u.x + (u.y == nil and 1000 or 0)
      u[#u + 1] = 8
      u[2] = nil
      local obj = { v = 3 }
      function obj:add(k) self.v = self.v + k; return self.v end
      obj:add(4)
      local p, q = 1, 2
      p, q = q, p
      return s + #t * 10000 + u[4] * 100000 + obj.v * 1000000 + (p * 10 + q) * 100000000
    end]], 5 },
  -- arithmetic: % on ints and floats (Lua's floored), / always a float, unary minus, ^
  { "numbers", [[return function(n)
      local a = (7 % 3) + (-7 % 3) * 10 + (7 % -3) * 100 + (5.5 % 2) * 1000
      local b = 7 / 2 + -n + 2 ^ 10
      return a + b
    end]], 3 },
  -- a linked list, built and walked until nil
  { "list", [[return function(n)
      local head = nil
      for i = 1, n do head = { value = i, next = head } end
      local s, node = 0, head
      while node do s = s + node.value; node = node.next end
      return s
    end]], 50 },
}
local lua = require "lua"
for _, t in ipairs(lua_tests) do
  local name, src, n = table.unpack(t)
  if src:match("%.lua$") then
    local f = assert(io.open(root .. "bench/lua/" .. src, "rb"))
    src = f:read("*a")
    f:close()
  end
  local truth = assert(load(src))()(n)             -- Lua's answer
  local okp, prog, order = pcall(lua.program, src)
  local input = { n }
  local ok0, expect = false, prog
  if okp then ok0, expect = pcall(reference.call, prog, "main", input) end
  if not (ok0 and alu.is(expect) and alu.double(expect) == truth) then
    fail(("FAIL lua %s (reference): expected %s, got %s"):format(name, tostring(truth), ok0 and show(expect) or expect))
  end
  for _, fuse in ipairs { false, true } do
    local ok, got = false, prog
    if okp then ok, got = pcall(jit, prog, input, fuse, order) end
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL lua %s (fusion %s): expected %s, got %s"):format(name, fuse and "on" or "off",
        ok0 and show(expect) or expect, ok and show(got) or got))
    end
  end
end
local program_runs = runs - alu_runs

-- 2b. Immix GC: audit + stress mode (collect on every allocation, poison swept lines & freed large objects).
local gc_tests = {
  -- small, medium (overflow block), and large (> 8 KiB) churn with live roots in regs, frames, tables & arrays
  { "gc churn small/medium/large", [[
      (define (id x) x)
      (define (make-pair a b)
        (let ((t (table)))
          (put! t 'a a)
          (put! t 'b b)
          t))
      (define (main n)
        (let ((f (fn id))
              (keep (funcall f (array (+ 4 (mod n 2)))))
              (ring (funcall f (array (+ 4 (mod n 2)))))
              (s 0))
          (aset! keep 0 (make-pair 1 2))
          (aset! keep 1 (funcall f (array (+ 40 (mod n 2)))))     ; medium (overflow block: > 128 B)
          (aset! keep 2 (funcall f (array (+ 1200 (mod n 2)))))   ; large (> 8 KiB)
          (aset! (aref keep 1) 39 77)
          (aset! (aref keep 2) 1199 88)
          (for (i 0 n)
            (let ((tmp1 (funcall f (make-pair i (+ i 1))))
                  (tmp2 (funcall f (array (+ 30 (mod i 2)))))
                  (tmp3 (funcall f (array (+ 1100 (mod i 2))))))
              (aset! ring (mod i 4) tmp1)
              (aset! tmp2 5 (get (aref ring (mod i 4)) 'a))
              (aset! tmp3 500 (get tmp1 'b))
              (set! s (+ s (aref tmp2 5) (aref tmp3 500)))))
          (+ s (get (aref keep 0) 'a) (get (aref keep 0) 'b)
               (aref (aref keep 1) 39) (aref (aref keep 2) 1199))))]], 30, 1 },
  -- metatable pointers in header word META must be traced
  { "gc metatable root", [[
      (define (vadd a b) (+ (get a 'v) (get b 'v)))
      (define (mk x)
        (let ((mt (table)) (o (table)))
          (put! mt '@add (code vadd))
          (put! o 'v x)
          (setmeta! o mt)
          o))
      (define (main n)
        (let ((a (mk 10)) (ring (array (+ 2 (mod n 2)))) (s 0))
          (aset! ring 0 a)
          (for (i 0 n)
            (let ((b (mk i)))
              (aset! ring 1 b)
              (set! s (+ s (+ (aref ring 0) (aref ring 1))))))
          s))]], 25, 1 },
  -- natural collection threshold (> 1 MiB of heap garbage reclaimed, heap stays bounded)
  -- (indirect call escapes `a` to the heap so escape analysis keeps it on the Immix heap)
  { "gc threshold reclaim", [[
      (define (id x) x)
      (define (main n)
        (let ((s 0) (f (fn id)))
          (for (i 0 n)
            (let ((a (funcall f (array (+ 64 (mod i 2))))))
              (aset! a 0 i)
              (set! s (+ s (aref a 0)))))
          s))]], 5000, 0 },
  -- Step 2: inline-8 records overflowing into EXT (> 16 fields, forcing EXT grow)
  { "record inline-8 and overflow ext", [[
      (define (main n)
        (let ((t (table)) (keep (array (+ 1 (mod n 2)))) (s 0))
          (aset! keep 0 t)
          (put! t 'f0 1) (put! t 'f1 2) (put! t 'f2 3) (put! t 'f3 4)
          (put! t 'f4 5) (put! t 'f5 6) (put! t 'f6 7) (put! t 'f7 8)
          (put! t 'f8 9) (put! t 'f9 10) (put! t 'f10 11) (put! t 'f11 12)
          (put! t 'f12 13) (put! t 'f13 14) (put! t 'f14 15) (put! t 'f15 16)
          (put! t 'f16 17) (put! t 'f17 18)
          (for (i 0 n)
            (let ((r (aref keep 0)))
              (put! r 'f0 (+ (get r 'f0) 1))
              (put! r 'f8 (+ (get r 'f8) 2))
              (put! r 'f17 (+ (get r 'f17) 3))
              (set! s (+ s (get r 'f0) (get r 'f7) (get r 'f8) (get r 'f16) (get r 'f17)))))
          s))]], 20, 1 },
  -- Step 2: typed grows (empty->i32->val, f64 with growth, u8 strings with metatable)
  { "typed grows and widening", [[
      (define (main n)
        (let ((gi (grow))
              (gf (grow 'f64))
              (st (str "hello"))
              (mt (table))
              (s 0.0))
          (put! mt 'tag 99)
          (setmeta! st mt)
          (for (i 0 n)
            (push! gi i)
            (push! gf (* i 0.5)))
          ; widen gi from i32 to val by pushing a float and a table
          (let ((p (table)))
            (put! p 'v 42)
            (push! gi 1.5)
            (push! gi p))
          ; widen anew (i32) to val via aset!
          (let ((a (array (+ 4 (mod n 2)))))
            (aset! a 0 10)
            (aset! a 1 2.25)
            (set! s (+ s (aref a 0) (aref a 1))))
          (for (i 0 n)
            (set! s (+ s (aref gi i) (aref gf i))))
          (+ s (aref gi n) (get (aref gi (+ n 1)) 'v)
               (len st) (aref st 0) (aref st 4) (get (meta st) 'tag))))]], 20, 1, true },
  -- Step 3: scope stacks S0/S1 — zero heap allocations, audit-poisoned every iteration
  { "scope loop zero-gc", [[
      (define (main n)
        (let ((s 0))
          (for (i 0 n)
            (let ((a (array (+ 64 (mod i 2)))))
              (aset! a 0 i)
              (set! s (+ s (aref a 0)))))
          s))]], 2000, 1, true },
  -- Step 3: destination-passing across calls (caller T=S0, callee D=S0 & T=S1), zero heap allocs
  { "scope dest-passing S0/S1", [[
      (define (make-pair a b)
        (let ((scratch (array (+ 16 (mod a 2))))
              (t (table)))
          (aset! scratch 0 (+ a b))
          (put! t 'sum (aref scratch 0))
          (put! t 'arr (array (+ 8 (mod b 2))))
          (aset! (get t 'arr) 0 a)
          t))
      (define (main n)
        (let ((s 0))
          (for (i 0 n)
            (let ((p (make-pair i (+ i 1))))
              (set! s (+ s (get p 'sum) (aref (get p 'arr) 0)))))
          s))]], 500, 1, true },
  -- Step 3: scope object on S0 holding a heap object as root during stress=1 GC + audit poisoning
  { "scope root traces heap", [[
      (define (id x) x)
      (define (main n)
        (let ((f (fn id)) (s 0))
          (for (i 0 n)
            (let ((heap-obj (funcall f (array (+ 8 (mod i 2)))))
                  (scoped (table)))
              (aset! heap-obj 0 (+ i 7))
              (put! scoped 'h heap-obj)
              ; force a heap allocation & stress=1 GC while `heap-obj` is only referenced via `scoped` on S0
              (let ((churn (funcall f (array (+ 32 (mod i 2))))))
                (aset! churn 0 i)
                (set! s (+ s (aref (get scoped 'h) 0) (aref churn 0))))))
          s))]], 40, 1 },
}
for _, t in ipairs(gc_tests) do
  local name, src, n, stress, expect_zero_gc = table.unpack(t)
  local prog, order = lisp.program(src)
  local input = { n }
  local ok0, expect = pcall(reference.call, prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got, col, used = pcall(jit, prog, input, fuse, order, { audit = true, stress = stress })
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL %s (fusion %s): expected %s, got %s"):format(name, fuse and "on" or "off",
        ok0 and show(expect) or expect, ok and show(got) or got))
    elseif expect_zero_gc then
      if col ~= 0 or used ~= 0 then
        fail(("FAIL %s (fusion %s): expected 0 heap/GC (scope-allocated), got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    elseif col == 0 then
      fail(("FAIL %s (fusion %s): expected GC collections > 0, got 0"):format(name, fuse and "on" or "off"))
    elseif stress == 0 and used > 2 * 1024 * 1024 then
      fail(("FAIL %s (fusion %s): heap did not reclaim garbage (used=%d)"):format(name, fuse and "on" or "off", used))
    end
  end
end
-- Run allocating lisp & lua programs under audit + stress=1 (GC every allocation).
for _, name in ipairs { "bodies", "sort", "queens", "sieve", "interp" } do
  local f = assert(io.open(root .. "lisp/" .. name .. ".lisp", "rb"))
  local src = f:read("*a"); f:close()
  local prog, order = lisp.program(src)
  local input = { name == "queens" and 5 or 10 }
  local ok0, expect = pcall(reference.call, prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got = pcall(jit, prog, input, fuse, order, { audit = true, stress = 1 })
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL gc stress lisp %s (fusion %s): expected %s, got %s"):format(name, fuse and "on" or "off",
        ok0 and show(expect) or expect, ok and show(got) or got))
    end
  end
end
program_runs = runs - alu_runs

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
        local J = lbbv.new(program, backend(#hir.symbol_names(), input), { fuse = false })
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
