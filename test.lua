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
    pe.materialize(S, { { "r0", pe.const(k) }, { "S0", pe.const(0) } })
  end
  assert(#S.out == 2 and S.out[1][3] == F(0.0) and S.out[2][3] == F(-0.0))
end

-- A memory proof survives projection without a physical copy. A store through
-- another pointer may alias the word, but a different constant offset cannot.
do
  local context, pe = require "context", require "pe"
  local function at(index)
    local S = pe.new_state()
    S.env.fp = pe.addr("fp", 0)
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
  -- multiple return values across t0..t2, r1..r7 + r0 (nret): ints, unboxed floats, padding, tail, dynamic
  { "mret_loop", [[
      local function step(x, y, z) return x + 0.5, y + 1.5, z + 2.0 end
      local function ten(x) return x+1, x+2, x+3, x+4, x+5, x+6, x+7, x+8, x+9, x+10 end
      local function wrap(x) return ten(x) end
      local function one(x) return x + 1 end
      return function(n)
        local x, y, z = 0.0, 0.0, 0.0
        for i = 1, n do x, y, z = step(x, y, z) end
        local a, b, c, d, e, f, g, h, ii, j = wrap(n)
        local p, q = one(n)
        local r, s = (step(1.0, 2.0, 3.0))
        local u = (q == nil and 1 or 0) + (s == nil and 2 or 0)
        return x + y + z + a + b + c + d + e + f + g + h + ii + j + p + r + u
      end
    ]], 20 },
  { "mret_dynamic", [[
      local function f1(x) return x + 1 end
      local function f2(x) return x + 1, x + 2, x + 3 end
      return function(n)
        local s = 0
        for i = 1, n do
          local fn = (i % 2 == 0) and f2 or f1
          local a, b, c = fn(i)
          s = s + a + (b or 0) + (c or 0)
        end
        return s
      end
    ]], 30 },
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

-- mret scope-stack reset regression: a multi-return function with a local R_T allocation must emit sreset.
do
  local prog = {
    pair_sum = {
      params = { "n" },
      body = {
        { "bin", "mod", "m", "n", 2 },
        { "bin", "add", "sz", "m", 8 },
        { "anew", "a", "sz" },
        { "aset", "a", 0, "n" },
        { "aget", "x", "a", 0 },
        { "bin", "add", "y", "x", 1 },
        { "mret", { "x", "y" } },
      },
    },
    main = {
      params = { "n" },
      body = {
        { "const", "i", 0 },
        { "const", "s", 0 },
        { "loop", {
          { "bin", "lt", "c", "i", "n" },
          { "if", "c", {
            { "mcall", nil, { "x", "y" }, "pair_sum", { "i" } },
            { "bin", "add", "s", "s", "x" },
            { "bin", "add", "s", "s", "y" },
            { "bin", "add", "i", "i", 1 },
          }, { { "break" } } },
        } },
        { "ret", "s" },
      },
    },
  }
  local input = { 200 }
  local ok0, expect = pcall(reference.call, prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got, col, used = pcall(jit, prog, input, fuse, { "pair_sum", "main" }, { audit = true, stress = 1 })
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL mret scope reset (fusion %s): expected %s, got %s"):format(
        fuse and "on" or "off", ok0 and show(expect) or expect, ok and show(got) or got))
    elseif col ~= 0 or used ~= 0 then
      fail(("FAIL mret scope reset (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
        fuse and "on" or "off", col, used))
    end
  end
end

-- Vectorization regression tests (f64 dot+saxpy with non-multiple-of-4 tail, i32 overflow bailouts,
-- prefix-sum reading a reducer accumulator, and store-before-overflowing-reduction).
local vec_tests = {
  { "vec f64 dot and saxpy", [[
      (define (main n)
        (let ((a (grow 'f64)) (b (grow 'f64)) (c (grow 'f64)))
          (for (i 0 n)
            (push! a (+ (* i 0.5) 1.0))
            (push! b (+ (* i 0.25) 2.0))
            (push! c 0.0))
          (let ((dot 0.0) (k 2.5))
            (for (i 0 n)
              (let ((ai (aref a i)) (bi (aref b i)))
                (set! dot (+ dot (* ai bi)))
                (aset! c i (+ (* k ai) bi))))
            (+ dot (aref c 0) (aref c (- n 1))))))]], 37 },
  { "vec i32 v4i29ok reduction overflow", [[
      (define (main n)
        (let ((a (grow 'i32)) (s 0))
          (for (i 0 n) (push! a 200000000))
          (for (i 0 n) (set! s (+ s (aref a i))))
          s))]], 37 },
  { "vec i32 v4i32ok elementwise overflow", [[
      (define (main n)
        (let ((a (grow 'i32)) (b (grow 'i32)) (c (grow 'i32)))
          (for (i 0 n)
            (push! a 1500000000)
            (push! b (if (< i 20) 100 1500000000))
            (push! c 0))
          (for (i 0 n)
            (aset! c i (+ (aref a i) (aref b i))))
          (+ (aref c 0) (aref c (- n 1)))))]], 37 },
  { "vec prefix sum reducer read", [[
      (define (main n)
        (let ((a (grow 'f64)) (b (grow 'f64)) (s 0.0))
          (for (i 0 n)
            (push! a (+ (* i 1.0) 1.0))
            (push! b 0.0))
          (for (i 0 n)
            (set! s (+ s (aref a i)))
            (aset! b i s))
          (+ s (aref b 0) (aref b (- n 1)))))]], 37 },
  { "vec store before overflowing reduction", [[
      (define (main n)
        (let ((a (grow 'i32)) (b (grow 'i32)) (s 0))
          (for (i 0 n)
            (push! a 200000000)
            (push! b 0))
          (for (i 0 n)
            (let ((v (aref a i)))
              (aset! b i v)
              (set! s (+ s v))))
          (+ s (aref b 0) (aref b (- n 1)))))]], 37 },
}
for _, t in ipairs(vec_tests) do
  local name, src, n = table.unpack(t)
  local prog, order = lisp.program(src)
  local input = { n }
  local ok0, expect = pcall(reference.call, prog, "main", input)
  for _, fuse in ipairs { false, true } do
    local ok, got = pcall(jit, prog, input, fuse, order)
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
        name, fuse and "on" or "off", ok0 and show(expect) or expect, ok and show(got) or got))
    end
  end
end
-- Teal frontend regression tests (strict Teal-first: typed grows, records, methods, zero-GC S0/S1).
do
  local teal = require "teal"
  -- Type errors must be rejected.
  local bad_ok = pcall(teal.program, [[
    local function f(x: integer): integer
      return x + "nope"
    end
    return f
  ]], "bad.tl")
  runs = runs + 1
  if bad_ok then fail("FAIL teal type error was accepted") end

  -- Language feature coverage: records, methods, typed arrays, table.insert, #, as, math.*, repeat/while/for/break.
  local feat_src = [[
    local record Acc
      x: number
      n: integer
      ok: boolean
    end
    function Acc.new(x: number): Acc
      return { x = x, n = 0, ok = true }
    end
    function Acc:step(dt: number): number
      self.x = self.x + dt
      self.n = self.n + 1
      return self.x
    end
    local function run(n: integer): number
      local b: Acc = Acc.new(1.0)
      local a: {number} = { 2.0 }
      local iv: {integer} = {}
      local bv: {boolean} = { true, false }
      table.insert(a, 3.5)
      iv[1] = 10
      local s: number = 0.0
      for i = 1, n, 2 do
        if not b.ok or not bv[1] then break end
        s = s + b:step(-0.5) + (i as number) + math.sqrt(a[2] + 0.5) + math.abs(-1.25) + math.floor(1.9) + math.ceil(1.1)
      end
      local k: integer = n
      repeat
        k = k - 1
      until k <= 0
      return s + (iv[1] as number) + ((#a) as number)
    end
    return run
  ]]
  local fprog, forder = teal.program(feat_src, "feat.tl")
  local ok0, expect = pcall(reference.call, fprog, "main", { 10 })
  for _, fuse in ipairs { false, true } do
    local ok, got = pcall(jit, fprog, { 10 }, fuse, forder)
    runs = runs + 1
    if not (ok0 and ok and same(got, expect)) then
      fail(("FAIL teal features (fusion %s): expected %s, got %s"):format(
        fuse and "on" or "off", ok0 and show(expect) or expect, ok and show(got) or got))
    end
  end

  -- Zero-GC S0/S1 scope-stack allocation in Teal under audit + stress=1.
  local scope_src = [[
    local record Body
      x: number
      vx: number
    end
    function Body.new(x: number, vx: number): Body
      return { x = x, vx = vx }
    end
    function Body:step(dt: number)
      self.x = self.x + self.vx * dt
    end
    local function run(n: integer): number
      local s: number = 0.0
      for i = 1, n do
        local b: Body = Body.new(i as number, 0.5)
        local buf: {number} = {}
        table.insert(buf, 1.5)
        table.insert(buf, 2.5)
        b:step(0.25)
        s = s + b.x + buf[1] + buf[2]
      end
      return s
    end
    return run
  ]]
  local sprog, sorder = teal.program(scope_src, "scope.tl")
  local sok0, sexpect = pcall(reference.call, sprog, "main", { 200 })
  for _, fuse in ipairs { false, true } do
    local ok, got, col, used = pcall(jit, sprog, { 200 }, fuse, sorder, { audit = true, stress = 1 })
    runs = runs + 1
    if not (sok0 and ok and same(got, sexpect)) then
      fail(("FAIL teal zero-gc scope (fusion %s): expected %s, got %s"):format(
        fuse and "on" or "off", sok0 and show(sexpect) or sexpect, ok and show(got) or got))
    elseif col ~= 0 or used ~= 0 then
      fail(("FAIL teal zero-gc scope (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
        fuse and "on" or "off", col, used))
    end
  end

  -- Zero-GC S0/S1 checks on sieve.tl, queens.tl, and nbody.tl.
  for _, item in ipairs {
    { "sieve",  { 5, 5000 } },
    { "queens", { 2 } },
    { "nbody",  { 100 } },
  } do
    local name, input = item[1], item[2]
    local f = assert(io.open(root .. "bench/awfy/teal/" .. name .. ".tl", "rb"))
    local src = f:read("*a"); f:close()
    local prog, order = teal.program(src, name .. ".tl")
    local ok_r, exp = pcall(reference.call, prog, "main", input)
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, input, fuse, order, { audit = true, stress = 1 })
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL teal %s zero-gc (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif col ~= 0 or used ~= 0 then
        fail(("FAIL teal %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
  end

  -- table.create across u8, f64, i32, and record (val) grows.
  do
    local tc_src = [[
      local record Pt
        x: number
      end
      local function run(n: integer): number
        local b: {boolean} = table.create(n, true)
        local f0: {number} = table.create(n, 0.0)
        local f: {number} = table.create(n, 2.5)
        local iv: {integer} = table.create(n, -1)
        local p0: Pt = { x = 3.0 }
        local ps: {Pt} = table.create(n, p0)
        b[2] = false
        return (b[1] and 1.0 or 0.0) + (b[2] and 1.0 or 0.0) + f0[n] + f[n] + (iv[n] as number) + ps[n].x
      end
      return run
    ]]
    local prog, order = teal.program(tc_src, "tc.tl")
    local ok_r, exp = pcall(reference.call, prog, "main", { 10 })
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, { 10 }, fuse, order)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL teal table.create (fusion %s): expected %s, got %s"):format(
          fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      end
    end
  end

  -- Teal f64 dot-product + SAXPY (non-multiple-of-4 tail, vectorizable).
  do
    local dot_src = [[
      local function run(n: integer): number
        local a: {number} = {}
        local b: {number} = {}
        local c: {number} = {}
        for i = 1, n do
          table.insert(a, ((i - 1) as number) * 0.5 + 1.0)
          table.insert(b, ((i - 1) as number) * 0.25 + 2.0)
          table.insert(c, 0.0)
        end
        local dot: number = 0.0
        local k: number = 2.5
        for i = 1, n do
          local ai: number = a[i]
          local bi: number = b[i]
          dot = dot + ai * bi
          c[i] = k * ai + bi
        end
        return dot + c[1] + c[n]
      end
      return run
    ]]
    local prog, order = teal.program(dot_src, "dot.tl")
    local ok_r, exp = pcall(reference.call, prog, "main", { 37 })
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, { 37 }, fuse, order)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL teal vec f64 dot (fusion %s): expected %s, got %s"):format(
          fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      end
    end
  end

  -- Teal f64 dot-product + SAXPY with table.create (zero-GC S0/S1 + vectorizable).
  do
    local dot_tc_src = [[
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        local b: {number} = table.create(n, 0.0)
        local c: {number} = table.create(n, 0.0)
        for i = 1, n do
          a[i] = ((i - 1) as number) * 0.5 + 1.0
          b[i] = ((i - 1) as number) * 0.25 + 2.0
        end
        local dot: number = 0.0
        local k: number = 2.5
        for i = 1, n do
          local ai: number = a[i]
          local bi: number = b[i]
          dot = dot + ai * bi
          c[i] = k * ai + bi
        end
        return dot + c[1] + c[n]
      end
      return run
    ]]
    local prog, order = teal.program(dot_tc_src, "dot_tc.tl")
    local ok_r, exp = pcall(reference.call, prog, "main", { 37 })
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, { 37 }, fuse, order, { audit = true, stress = 1 })
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL teal vec f64 dot table.create (fusion %s): expected %s, got %s"):format(
          fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif col ~= 0 or used ~= 0 then
        fail(("FAIL teal vec f64 dot table.create zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          fuse and "on" or "off", col, used))
      end
    end
  end

  -- Teal f64 prefix-sum & read-before-update (backedge fmov hazard checks).
  for _, item in ipairs {
    { "teal vec f64 prefix read-before-update", [[
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        local c: {number} = table.create(n, 0.0)
        for i = 1, n do a[i] = (i as number) * 0.5 end
        local dot: number = 0.0
        for i = 1, n do
          local ai: number = a[i]
          c[i] = dot + ai
          dot = dot + ai
        end
        return dot + c[1] + c[n]
      end
      return run
    ]] },
    { "teal vec f64 prefix read-after-update", [[
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        local c: {number} = table.create(n, 0.0)
        for i = 1, n do a[i] = (i as number) * 0.5 end
        local dot: number = 0.0
        for i = 1, n do
          local ai: number = a[i]
          dot = dot + ai
          c[i] = dot
        end
        return dot + c[1] + c[n]
      end
      return run
    ]] },
  } do
    local name, src = item[1], item[2]
    local prog, order = teal.program(src, "prefix.tl")
    local ok_r, exp = pcall(reference.call, prog, "main", { 37 })
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, { 37 }, fuse, order)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      end
    end
  end

  -- Teal i32 reductions: safe sum and v4i29ok overflow bailout.
  for _, item in ipairs {
    { "teal vec i32 safe sum", 100 },
    { "teal vec i32 v4i29ok overflow", 200000000 },
  } do
    local name, val = item[1], item[2]
    local src = ([[
      local function run(n: integer): integer
        local a: {integer} = table.create(n, %d)
        local s: integer = 0
        for i = 1, n do
          s = s + a[i]
        end
        return s
      end
      return run
    ]]):format(val)
    local prog, order = teal.program(src, "isum.tl")
    local ok_r, exp = pcall(reference.call, prog, "main", { 37 })
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, { 37 }, fuse, order)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      end
    end
  end

  -- 1. Parameter-array vectorization (dot_param.tl, zero-GC S0/S1).
  -- 2. Inlined leaf helper in vectorized loop (dot_fma.tl).
  -- 3. Scalar field load + non-inlined scalar-returning helper escape analysis (escape_scalar.tl, zero-GC S0/S1).
  -- 4. TBAA distinct records + mixed {integer}/{number} loop (tbaa.tl).
  -- 5. Outlined raw a[i] = v append across {number}/{integer}/{boolean} (grow_set.tl, zero-GC S0/S1).
  for _, item in ipairs {
    { "teal param-array vec dot", "dot_param.tl", true, [[
      local function dot_saxpy(a: {number}, b: {number}, c: {number}, n: integer): number
        local dot: number = 0.0
        local k: number = 2.5
        for i = 1, n do
          local ai: number = a[i]
          local bi: number = b[i]
          dot = dot + ai * bi
          c[i] = k * ai + bi
        end
        return dot + c[1] + c[n]
      end
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        local b: {number} = table.create(n, 0.0)
        local c: {number} = table.create(n, 0.0)
        for i = 1, n do
          a[i] = ((i - 1) as number) * 0.5 + 1.0
          b[i] = ((i - 1) as number) * 0.25 + 2.0
        end
        return dot_saxpy(a, b, c, n)
      end
      return run
    ]] },
    { "teal param-array vec dot repeated", "dot_param_loop.tl", true, [[
      local function dot_saxpy(a: {number}, b: {number}, c: {number}, n: integer): number
        local dot: number = 0.0
        local k: number = 2.5
        for i = 1, n do
          local ai: number = a[i]
          local bi: number = b[i]
          dot = dot + ai * bi
          c[i] = k * ai + bi
        end
        return dot + c[1] + c[n]
      end
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        local b: {number} = table.create(n, 0.0)
        local c: {number} = table.create(n, 0.0)
        for i = 1, n do
          a[i] = ((i - 1) as number) * 0.5 + 1.0
          b[i] = ((i - 1) as number) * 0.25 + 2.0
        end
        local s: number = 0.0
        for r = 1, 5 do
          s = s + dot_saxpy(a, b, c, n)
        end
        return s
      end
      return run
    ]] },
    { "teal inlined leaf fma vec dot", "dot_fma.tl", true, [[
      local function fma(k: number, a: number, b: number): number
        return k * a + b
      end
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        local b: {number} = table.create(n, 0.0)
        local c: {number} = table.create(n, 0.0)
        for i = 1, n do
          a[i] = ((i - 1) as number) * 0.5 + 1.0
          b[i] = ((i - 1) as number) * 0.25 + 2.0
        end
        local dot: number = 0.0
        local k: number = 2.5
        for i = 1, n do
          local ai: number = a[i]
          local bi: number = b[i]
          dot = dot + ai * bi
          c[i] = fma(k, ai, bi)
        end
        return dot + c[1] + c[n]
      end
      return run
    ]] },
    { "teal escape scalar field and return", "escape_scalar.tl", true, [[
      local record Box
        x: number
        data: {number}
      end
      local function sum_buf(b: {number}, n: integer): number
        local s: number = 0.0
        for i = 1, n do
          s = s + b[i]
        end
        return s
      end
      local function run(n: integer): number
        local total: number = 0.0
        for i = 1, n do
          local d: {number} = table.create(4, i as number)
          local r: Box = { x = 1.5, data = d }
          local vx: number = r.x
          total = total + vx + sum_buf(r.data, 4)
        end
        return total
      end
      return run
    ]] },
    { "teal tbaa records and mixed raw arrays", "tbaa.tl", false, [[
      local record A
        x: number
      end
      local record B
        x: number
      end
      local function run(n: integer): number
        local ra: A = { x = 1.0 }
        local rb: B = { x = 2.0 }
        local iv: {integer} = table.create(n, 3)
        local fv: {number} = table.create(n, 0.0)
        local s: number = 0.0
        for i = 1, n do
          local ax: number = ra.x
          rb.x = rb.x + 1.0
          ra.x = ax + rb.x
          local v: integer = iv[i]
          fv[i] = (v as number) + ax
          s = s + fv[i]
        end
        return s + ra.x + rb.x
      end
      return run
    ]] },
    { "teal outlined raw append grow_set", "grow_set.tl", true, [[
      local function run(n: integer): number
        local fv: {number} = {}
        local iv: {integer} = {}
        local bv: {boolean} = {}
        for i = 1, n do
          fv[i] = (i as number) * 0.5
          iv[i] = i * 2
          bv[i] = (i % 2) == 0
        end
        local s: number = 0.0
        for i = 1, n do
          s = s + fv[i] + (iv[i] as number) + (bv[i] and 1.0 or 0.0)
        end
        return s
      end
      return run
    ]] },
  } do
    local name, fname, zero_gc, src = item[1], item[2], item[3], item[4]
    local prog, order = teal.program(src, fname)
    local ok_r, exp = pcall(reference.call, prog, "main", { 37 })
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, { 37 }, fuse, order, zero_gc and { audit = true, stress = 1 } or nil)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif zero_gc and (col ~= 0 or used ~= 0) then
        fail(("FAIL %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
  end

  -- 6. P1 verification suite: unions & truthiness, bitwise ops, G_STR vs G_U8 type(),
  --    multi-return zero-GC S0/S1, tuples & enum, ipairs zero-GC S0/S1 + AVX2,
  --    record metamethods zero-GC S0/S1, interfaces & multiple inheritance zero-GC S0/S1.
  for _, item in ipairs {
    { "teal p1 truthiness and optionals", "p1_opt.tl", true, [[
      local function check_opt(u: integer | nil, b: boolean | nil): integer
        local s: integer = 0
        if u then s = s + 1 end
        if u ~= nil then s = s + 2 + u end
        if u is nil then s = s + 100 end
        if u is integer then s = s + 1000 end
        if b then s = s + 10 end
        if b ~= nil then s = s + 20 end
        if b is boolean then s = s + 2000 end
        if b is nil then s = s + 200 end
        return s
      end
      local function run(n: integer): integer
        local a: integer = check_opt(0, false)
        local b: integer = check_opt(nil, nil)
        local c: integer = check_opt(5, true)
        local d: integer = check_opt(0, nil)
        local z: any = 0
        local zt: integer = z and 7 or 99
        local f: any = false
        local ft: integer = f and 7 or 11
        local nl: any = nil
        local nt: integer = nl and 7 or 13
        local o0: integer = (0 or 9) as integer
        local a0: integer = (0 and 5) as integer
        return a + b * 2 + c * 3 + d * 5 + zt + ft + nt + o0 + a0 + n
      end
      return run
    ]] },
    { "teal p1 bitwise ops", "p1_bit.tl", true, [[
      local function run(n: integer): integer
        local a: integer = n & 0xff
        local b: integer = n | 0x100
        local c: integer = n ~ 0x55
        local d: integer = ~n
        local e: integer = n << 3
        local f: integer = (0 - 1) >> 28
        local g: integer = n << 35
        local h: integer = n >> -2
        return a + b + c + (d & 0xff) + e + f + g + h
      end
      return run
    ]] },
    { "teal p1 string g_str vs bool array type", "p1_str.tl", false, [[
      local enum Color
        "red"
        "blue"
      end
      local function is_str(u: string | {boolean}): boolean
        return u is string
      end
      local function run(n: integer): integer
        local s: string = "hello"
        local c: Color = "red"
        local bs: {boolean} = { true, false, true }
        local r: integer = 0
        if type(s) == "string" then r = r + 1 end
        if type(bs) == "table" then r = r + 2 end
        if s == "hello" then r = r + 4 end
        if s ~= "world" then r = r + 8 end
        if c == "red" then r = r + 16 end
        if #s == 5 then r = r + 32 end
        if bs[1] and (not bs[2]) and bs[3] then r = r + 64 end
        if is_str(s) then r = r + 128 end
        if not is_str(bs) then r = r + 256 end
        return r + n
      end
      return run
    ]] },
    { "teal p1 multi-return zero-gc", "p1_mret.tl", true, [[
      local record Pair
        a: number
        b: number
      end
      local function make_and_sum(x: number, y: number): Pair, number
        local p: Pair = { a = x, b = y }
        return p, x + y
      end
      local function fwd(x: number, y: number): Pair, number
        return make_and_sum(x, y)
      end
      local function run(n: integer): number
        local total: number = 0.0
        for i = 1, n do
          local p, s = fwd(i as number, (i * 2) as number)
          total = total + p.a + p.b + s
        end
        return total
      end
      return run
    ]] },
    { "teal p1 tuples and ipairs vec zero-gc", "p1_ipairs.tl", true, [[
      local function run(n: integer): number
        local a: {number} = table.create(n, 0.0)
        for i = 1, n do
          a[i] = (i as number) * 0.5
        end
        local s: number = 0.0
        for _, v in ipairs(a) do
          s = s + v
        end
        local t: integer = 0
        for i, v in ipairs(a) do
          if v > 5.0 then t = t + i end
        end
        local tp: {integer, number} = { t, s }
        return (tp[1] as number) + tp[2]
      end
      return run
    ]] },
    { "teal p1 record metamethods zero-gc", "p1_meta.tl", true, [[
      local record Vec
        x: number
        y: number
        metamethod __add: function(Vec, Vec): Vec
        metamethod __sub: function(Vec, Vec): Vec
        metamethod __unm: function(Vec): Vec
        metamethod __eq: function(Vec, Vec): boolean
        metamethod __lt: function(Vec, Vec): boolean
        metamethod __len: function(Vec): integer
        metamethod __call: function(Vec, number): number
        metamethod __index: function(Vec, integer): number
      end
      function Vec.__add(a: Vec, b: Vec): Vec return { x = a.x + b.x, y = a.y + b.y } end
      function Vec.__sub(a: Vec, b: Vec): Vec return { x = a.x - b.x, y = a.y - b.y } end
      function Vec.__unm(a: Vec): Vec return { x = -a.x, y = -a.y } end
      function Vec.__eq(a: Vec, b: Vec): boolean return a.x == b.x and a.y == b.y end
      function Vec.__lt(a: Vec, b: Vec): boolean return (a.x + a.y) < (b.x + b.y) end
      function Vec.__len(a: Vec): integer return 2 end
      function Vec.__call(a: Vec, k: number): number return a.x * k + a.y end
      function Vec.__index(a: Vec, i: integer): number return i == 1 and a.x or a.y end
      local function run(n: integer): number
        local acc: number = 0.0
        for i = 1, n do
          local v1: Vec = { x = i as number, y = 1.0 }
          local v2: Vec = { x = 2.0, y = i as number }
          local v3: Vec = (v1 + v2) - (-v1)
          if v1 == v1 then acc = acc + 1.0 end
          if v3 > v1 then acc = acc + 2.0 end
          acc = acc + ((#v3) as number) + v3(0.5) + v3[1] + v3[2]
        end
        return acc
      end
      return run
    ]] },
    { "teal p1 interface and multiple inheritance zero-gc", "p1_iface.tl", true, [[
      local interface Base
        x: number
        eval: function(self): number
      end
      local interface Named
        tag: integer
      end
      local interface Sub is Base
        y: number
      end
      local record Circle is Sub, Named
        x: number
        y: number
        r: number
        tag: integer
      end
      local record Square is Base, Named
        x: number
        s: number
        tag: integer
      end
      function Circle:eval(): number return self.x + self.y + self.r * self.r end
      function Square:eval(): number return self.x + self.s * self.s end
      local function score(b: Base): number
        return b:eval() + b.x
      end
      local function run(n: integer): number
        local c: Circle = { x = 1.0, y = 2.0, r = 3.0, tag = 1 }
        local q: Square = { x = 2.0, s = 4.0, tag = 2 }
        local s: number = 0.0
        for i = 1, n do
          local b: Base
          if (i % 2) == 0 then b = c else b = q end
          s = s + score(b)
        end
        return s
      end
      return run
    ]] },
  } do
    local name, fname, zero_gc, src = item[1], item[2], item[3], item[4]
    local prog, order = teal.program(src, fname)
    local ok_r, exp = pcall(reference.call, prog, "main", { 37 })
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, { 37 }, fuse, order, zero_gc and { audit = true, stress = 1 } or nil)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif zero_gc and (col ~= 0 or used ~= 0) then
        fail(("FAIL %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
  end

  -- 7. P2 verification suite: closures (non-escaping zero-GC S0/S1 & escaping ref cells),
  --    open-addressed {K:V} maps + pairs() (zero-GC S0/S1), varargs (zero-GC S0/S1),
  --    and multi-file require + mutable module state compiled into one image.
  for _, item in ipairs {
    { "teal p2 closures non-escaping zero-gc", "p2_clo_s0.tl", true, { 10 }, [[
      local function inc(x: integer): integer
        return x + 1
      end
      local function apply(f: function(integer): integer, x: integer): integer
        return f(x)
      end
      local function fold(a: {integer}, init: integer, f: function(integer, integer): integer): integer
        local acc: integer = init
        for i = 1, #a do
          acc = f(acc, a[i])
        end
        return acc
      end
      local function run(n: integer): integer
        local a: {integer} = table.create(n, 0)
        for i = 1, n do a[i] = i end
        local scale: integer = 2
        local calls: integer = 0
        local function comb(acc: integer, v: integer): integer
          calls = calls + 1
          return acc + v * scale
        end
        local g: function(integer): integer = inc
        local s1: integer = fold(a, 0, comb)
        local s2: integer = apply(function(x: integer): integer return x * scale + 3 end, n)
        local s3: integer = apply(g, 10)
        return s1 + s2 + s3 + calls
      end
      return run
    ]] },
    { "teal p2 closures escaping mutable ref cell", "p2_clo_esc.tl", false, { 7 }, [[
      local function make_counter(start: integer): function(integer): integer
        local count: integer = start
        return function(delta: integer): integer
          count = count + delta
          return count
        end
      end
      local function run(n: integer): integer
        local c1 = make_counter(10)
        local c2 = make_counter(100)
        local r: integer = c1(5) + c1(2) + c2(n) + c2(1)
        local function fact(k: integer): integer
          if k <= 1 then return 1 end
          return k * fact(k - 1)
        end
        return r + fact(6)
      end
      return run
    ]] },
    { "teal p2 maps and pairs zero-gc", "p2_maps.tl", true, { 25 }, [[
      local function run(n: integer): number
        local total: number = 0.0
        for r = 1, 3 do
          local mi: {integer:integer} = { [1] = 10, [2] = 20 }
          for i = 1, n do mi[i] = i * 3 end
          mi[5] = nil
          mi[6] = nil
          mi[5] = 500
          for k, v in pairs(mi) do
            total = total + ((k + v) as number)
          end
          local miss_i: integer = mi[999] or 7
          total = total + (miss_i as number)

          local ms: {string:number} = { alpha = 1.5, beta = 2.5 }
          ms["gamma"] = 3.0
          local mv: number = ms["alpha"] or 0.0
          local mm: number = ms["none"] or 4.0
          total = total + mv + mm
          for k, v in pairs(ms) do
            total = total + v + ((#k) as number)
          end

          local mf: {number:integer} = {}
          mf[-0.0] = 42
          total = total + ((mf[0.0] or 0) as number)

          local mb: {string:boolean} = { t = true, f = false }
          local bf = mb["f"]
          if bf == nil then total = total + 1000.0 end
          if bf == false then total = total + 1.0 end
          if mb["missing"] == nil then total = total + 2.0 end
        end
        return total
      end
      return run
    ]] },
    { "teal p2 varargs zero-gc", "p2_varargs.tl", true, { 5 }, [[
      local function sum_va(init: integer, ...: integer): integer
        local s: integer = init
        local args: {integer} = { ... }
        for i = 1, #args do s = s + args[i] end
        return s + select("#", ...)
      end
      local function fwd(a: integer, ...: integer): integer
        return sum_va(a, ...)
      end
      local function run(n: integer): integer
        return fwd(n) + fwd(1, 2) + fwd(1, 2, 3, 4) + sum_va(10, 20, 30, 40, 50)
      end
      return run
    ]] },
  } do
    local name, fname, zero_gc, input, src = item[1], item[2], item[3], item[4], item[5]
    local prog, order = teal.program(src, fname)
    local ok_r, exp = pcall(reference.call, prog, "main", input)
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, input, fuse, order, zero_gc and { audit = true, stress = 1 } or nil)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif zero_gc and (col ~= 0 or used ~= 0) then
        fail(("FAIL %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
  end

  -- Multi-file require + mutable module state compiled into one image.
  do
    local tmp = "/tmp/lassojit_p2_mod_test"
    os.execute("rm -rf " .. tmp .. " && mkdir -p " .. tmp)
    local function wf(path, content)
      local f = assert(io.open(path, "wb")); f:write(content); f:close()
    end
    wf(tmp .. "/math_mod.tl", [[
      local record M
        SCALE: integer
        mul: function(integer, integer): integer
      end
      M.SCALE = 3
      function M.mul(a: integer, b: integer): integer
        return a * b
      end
      return M
    ]])
    wf(tmp .. "/state_mod.tl", [[
      local record S
        bump: function(integer): integer
        get: function(): integer
      end
      local counter: integer = 10
      function S.bump(d: integer): integer
        counter = counter + d
        return counter
      end
      function S.get(): integer
        return counter
      end
      return S
    ]])
    wf(tmp .. "/app.tl", [[
      local M = require("math_mod")
      local S = require("state_mod")
      local function main(n: integer): integer
        local a: integer = S.bump(n)
        local b: integer = S.bump(2)
        return M.mul(a, M.SCALE) + b + S.get()
      end
      return main
    ]])
    local prog, order = teal.file(tmp .. "/app.tl")
    os.execute("rm -rf " .. tmp)
    local mul_name
    for _, nm in ipairs(order) do if nm:find("mul") then mul_name = nm end end
    if not (mul_name and #prog[mul_name].params == 2) then
      fail("FAIL teal p2 modules: expected stateless M.mul with 2 params")
    end
    local ok_r, exp = pcall(reference.call, prog, "main", { 5 })
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, { 5 }, fuse, order)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp) and got == 79) then
        fail(("FAIL teal p2 modules (fusion %s): expected 79, got %s"):format(
          fuse and "on" or "off", ok and show(got) or got))
      end
    end
  end

  -- 8. P3 verification suite: macroexp + where (zero-GC), pcall/error guest handler stack
  --    (audit + stress=1), 3-layer math/string/tostring/tonumber (zero-GC), table ops (zero-GC),
  --    and os/io file round-trip (zero-GC).
  for _, item in ipairs {
    { "teal p3 macroexp and where", "p3_macro.tl", true, true, { 5 }, [[
      local macroexp inc_mul(x: integer, k: integer): integer
        return (x + 1) * k
      end
      local record Vec2
        x: number
        y: number
        scale_x: function(Vec2, number): number = macroexp(a: Vec2, s: number): number
          return a.x * s
        end
      end
      local interface Shape
        kind: integer
      end
      local record Circle is Shape
        where self.kind == 1
        r: number
      end
      local record Box is Shape
        where self.kind == 2
        w: number
      end
      local function run(n: integer): number
        local k: integer = inc_mul(n, 3)
        local v: Vec2 = { x = 1.5, y = 2.5 }
        local d: number = v:scale_x(4.0)
        local c: Circle = { kind = 1, r = 5.0 }
        local s: Shape = c
        local extra: number = 0.0
        if s is Circle then extra = s.r
        elseif s is Box then extra = s.w end
        return d + extra + (k as number)
      end
      return run
    ]] },
    { "teal p3 pcall and error", "p3_pcall.tl", false, true, { 7 }, [[
      local function pair(x: integer): (integer, integer)
        return x * 2, x + 3
      end
      local function boom_str(x: integer): integer
        local scratch: {integer} = table.create(16, x)
        if scratch[1] > 0 then error("boom!") end
        return scratch[1]
      end
      local function boom_int(x: integer): integer
        error((x + 100) as any)
        return 0
      end
      local function check_assert(x: integer): integer
        assert(x < 0, "must be neg")
        return x
      end
      local function inner_wrap(x: integer): integer
        local ok, _ = pcall(boom_str, x)
        if not ok then error("outer!") end
        return 1
      end
      local function run(n: integer): integer
        local outer: {integer} = table.create(8, 0)
        outer[1] = 42
        local acc: integer = 0
        local ok1, a, b = pcall(pair, n)
        if ok1 then acc = acc + a + b end
        local ok2, e2 = pcall(boom_str, n)
        if not ok2 then
          local s2 = e2 as any
          if s2 is string and s2 == "boom!" then acc = acc + 10 end
        end
        local ok3, e3 = pcall(boom_int, n)
        if not ok3 then
          local s3 = e3 as any
          if s3 is integer then acc = acc + s3 end
        end
        local ok4, e4 = pcall(check_assert, n)
        if not ok4 then
          local s4 = e4 as any
          if s4 is string and s4 == "must be neg" then acc = acc + 20 end
        end
        local ok5, e5 = pcall(inner_wrap, n)
        if not ok5 then
          local s5 = e5 as any
          if s5 is string and s5 == "outer!" then acc = acc + 30 end
        end
        return acc + outer[1]
      end
      return run
    ]] },
    { "teal p3 math and string", "p3_math_str.tl", true, true, { 4 }, [[
      local record Tag
        v: integer
        metamethod __tostring: function(Tag): string
      end
      function Tag.__tostring(self: Tag): string
        return "Tag(" .. tostring(self.v) .. ")"
      end
      local function run(n: integer): number
        local acc: number = 0.0
        acc = acc + (2.0 ^ 3.0) + math.pow(3.0, 2.0) + math.fmod(7.5, 2.0)
        acc = acc + math.sin(0.0) + math.cos(0.0) + math.tan(0.0)
        acc = acc + math.asin(0.0) + math.acos(1.0) + math.atan(0.0) + math.atan(0.0, 1.0)
        acc = acc + math.exp(0.0) + math.log(1.0) + math.log(8.0, 2.0)
        acc = acc + math.sinh(0.0) + math.cosh(0.0) + math.tanh(0.0)
        acc = acc + (math.min(9, 3, 5) as number) + (math.max(1, n, 2) as number)
        if math.deg(math.pi) > 179.9 and math.rad(180.0) > 3.14 then acc = acc + 1.0 end
        if math.tointeger(5.0) == 5 and math.tointeger(5.5) == nil then acc = acc + 1.0 end
        if math.type(n) == "integer" and math.type(1.5) == "float" then acc = acc + 1.0 end
        math.randomseed(123)
        local rv: number = math.random()
        if rv >= 0.0 and rv < 1.0 then acc = acc + 1.0 end
        local ri: integer = math.random(1, 10)
        if ri >= 1 and ri <= 10 then acc = acc + 1.0 end
        local s: string = "Hello" .. " " .. "World"
        if string.sub(s, 1, 5) == "Hello" and s:sub(-5) == "World" then acc = acc + 1.0 end
        if string.rep("ab", 3, "-") == "ab-ab-ab" then acc = acc + 1.0 end
        if string.char(65, 66, 67) == "ABC" then acc = acc + 1.0 end
        if s:lower() == "hello world" and s:upper() == "HELLO WORLD" then acc = acc + 1.0 end
        if string.reverse("abcd") == "dcba" then acc = acc + 1.0 end
        if string.byte("ABC", 2) == 66 and string.byte("ABC", -1) == 67 then acc = acc + 1.0 end
        local f1, f2 = string.find("abc 123 def", "%d+")
        if f1 == 5 and f2 == 7 then acc = acc + 1.0 end
        local m1 = string.match("foo=42;bar", "%d+")
        if m1 == "42" then acc = acc + 1.0 end
        local pf1, pf2 = string.find("a.b.c", ".b.", 1, true)
        if pf1 == 2 and pf2 == 4 then acc = acc + 1.0 end
        local fm: string = string.format("n=%02d x=%.1f s=%s %%", n, 2.5, "ok")
        if fm == "n=04 x=2.5 s=ok %" then acc = acc + 1.0 end
        local t: Tag = { v = 9 }
        if tostring(t) == "Tag(9)" then acc = acc + 1.0 end
        local tn1: number = tonumber("3.5")
        local tn2: integer = tonumber("ff", 16) as integer
        if tn1 == 3.5 and tn2 == 255 then acc = acc + 1.0 end
        if tonumber("nope") == nil then acc = acc + 1.0 end
        return acc
      end
      return run
    ]] },
    { "teal p3 table helpers", "p3_table.tl", true, true, { 5 }, [[
      local function run(n: integer): number
        local a: {integer} = { 5, 2, 8, 1, 9 }
        table.insert(a, 2, 7)
        local rem: integer = table.remove(a, 3)
        local b: {integer} = table.create(5, 0)
        table.move(a, 1, 5, 1, b)
        table.sort(a)
        table.sort(b, function(x: integer, y: integer): boolean return x > y end)
        local u1, u2 = table.unpack(a, 1, 2)
        local cat: string = table.concat(a, ",")
        local acc: number = (rem + u1 + u2 + b[1] + b[5] + n) as number
        if cat == "1,5,7,8,9" then acc = acc + 100.0 end
        local fs: {number} = { 3.5, 1.5, 2.5 }
        table.sort(fs)
        acc = acc + fs[1] + fs[2] + fs[3]
        local ss: {string} = { "go", "teal", "jit" }
        if table.concat(ss, "-") == "go-teal-jit" then acc = acc + 50.0 end
        return acc
      end
      return run
    ]] },
    { "teal p3 io and os", "p3_io_os.tl", true, false, { 1 }, [[
      local function run(n: integer): integer
        local acc: integer = n
        local c: number = os.clock()
        if c >= 0.0 then acc = acc + 1 end
        local t: integer = os.time()
        if t > 0 then acc = acc + 1 end
        local p: string = os.getenv("PATH")
        if p and #p > 0 then acc = acc + 1 end
        local f = io.open("/tmp/lassojit_p3_io.txt", "w")
        if f then
          f:write("line1\n", "line2\n")
          f:flush()
          f:close()
          acc = acc + 1
        end
        local f2 = io.open("/tmp/lassojit_p3_io.txt", "r")
        if f2 then
          local l1 = f2:read("*l")
          local l2 = f2:read("*l")
          local l3 = f2:read("*l")
          f2:close()
          if l1 == "line1" and l2 == "line2" and l3 == nil then acc = acc + 10 end
        end
        local f3 = io.open("/tmp/lassojit_p3_io.txt", "r")
        if f3 then
          local all = f3:read("*a")
          f3:close()
          if all == "line1\nline2\n" then acc = acc + 100 end
        end
        return acc
      end
      return run
    ]] },
  } do
    local name, fname, zero_gc, check_ref, input, src = item[1], item[2], item[3], item[4], item[5], item[6]
    local prog, order = teal.program(src, fname)
    local ok_r, exp = true, 115
    if check_ref then ok_r, exp = pcall(reference.call, prog, "main", input) end
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, input, fuse, order, { audit = true, stress = 1 })
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif zero_gc and (col ~= 0 or used ~= 0) then
        fail(("FAIL %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
    if fname == "p3_io_os.tl" then os.remove("/tmp/lassojit_p3_io.txt") end
  end

  -- Phase 4: Typed C FFI (Layout(raw) CStruct, Ptr<T>, ffi.load/bind/data, noescape, zlib, sqlite3).
  for _, item in ipairs {
    { "p4_ffi_struct", "p4_ffi_struct.tl", true, true, {}, [[
      local record Particle is CStruct
        tag: ffi.u8
        val: ffi.f64
        code: ffi.i16
        active: ffi.cbool
        id: ffi.i32
        wt: ffi.f32
      end
      local record Pair is CStruct
        a: Particle
        b: Particle
      end
      local function run(): number
        local sz_p = ffi.sizeof(Particle)
        local sz_pair = ffi.sizeof(Pair)
        local off_val = ffi.offsetof(Particle, "val")
        local off_code = ffi.offsetof(Particle, "code")
        local off_active = ffi.offsetof(Particle, "active")
        local off_id = ffi.offsetof(Particle, "id")
        local off_wt = ffi.offsetof(Particle, "wt")
        local off_b = ffi.offsetof(Pair, "b")
        local p = ffi.new(Particle)
        p.tag = 7
        p.val = 12.5
        p.code = -300
        p.active = true
        p.id = 42
        p.wt = 2.5
        local pair: Pair = { a = p, b = p }
        pair.b.id = 100
        pair.b.active = false
        pair.b.wt = 1.5
        local raw = ffi.malloc(sz_p * 2) as Ptr<Particle>
        local is_null = (raw == ffi.null)
        ffi.fill(raw, 0, sz_p * 2)
        ffi.copy(raw, ffi.addr(pair), sz_p * 2)
        local r1 = ffi.ptr_add(raw, 1)
        local r0 = ffi.cast(raw, Particle)
        local acc = sz_p + sz_pair + off_val + off_code + off_active + off_id + off_wt + off_b
          + p.tag + p.val + p.code + (p.active and 1 or 0) + p.id + p.wt
          + pair.a.id + pair.b.id + (pair.b.active and 1000 or 0) + pair.b.wt
          + raw[0].id + raw[1].id + r1[0].id + r0.tag
          + (is_null and 10000 or 0)
        ffi.free(raw)
        return acc
      end
      return run
    ]] },
    { "p4_ffi_zlib", "p4_ffi_zlib.tl", true, true, {}, [[
      local record ULongBox is CStruct
        n: ffi.u64
      end
      local libz = ffi.load("libz.so.1")
      local z_crc32 = ffi.bind(libz, "crc32", "u64,ptr,u32>u64", { noescape = true })
        as function(integer, CPtr, integer): integer
      local z_compress = ffi.bind(libz, "compress2", "ptr,ptr,ptr,u64,i32>i32", { noescape = true })
        as function(CPtr, CPtr, CPtr, integer, integer): integer
      local z_uncompress = ffi.bind(libz, "uncompress", "ptr,ptr,ptr,u64>i32", { noescape = true })
        as function(CPtr, CPtr, CPtr, integer): integer
      local function run(): number
        local msg = "TealJIT zero-copy zlib compression test!"
        local crc_msg = z_crc32(0, ffi.data(msg), #msg)
        local arr: {integer} = { 10, 20, 30, 40 }
        local crc_arr = z_crc32(0, ffi.data(arr), 16)
        local cbuf = table.create(128, false)
        local cbox: ULongBox = { n = 128 }
        local rc1 = z_compress(ffi.data(cbuf), ffi.addr(cbox), ffi.data(msg), #msg, 6)
        local obuf = table.create(128, false)
        local obox: ULongBox = { n = 128 }
        local rc2 = z_uncompress(ffi.data(obuf), ffi.addr(obox), ffi.data(cbuf), cbox.n)
        local roundtrip = ffi.string(ffi.data(obuf), obox.n)
        local ok = (roundtrip == msg) and (rc1 == 0) and (rc2 == 0) and (obox.n == #msg)
        return (ok and 1 or 0) + (crc_msg % 1000) + (crc_arr % 1000)
      end
      return run
    ]] },
    { "p4_ffi_sqlite", "p4_ffi_sqlite.tl", false, false, {}, [[
      local record PtrBox is CStruct
        p: ffi.cptr
      end
      local libsq = ffi.load("libsqlite3.so.0")
      local sq_open = ffi.bind(libsq, "sqlite3_open", "cstr,ptr>i32", { noescape = true })
        as function(string, CPtr): integer
      local sq_exec = ffi.bind(libsq, "sqlite3_exec", "ptr,cstr,ptr,ptr,ptr>i32", { noescape = true })
        as function(CPtr, string, CPtr, CPtr, CPtr): integer
      local sq_prep = ffi.bind(libsq, "sqlite3_prepare_v2", "ptr,cstr,i32,ptr,ptr>i32", { noescape = true })
        as function(CPtr, string, integer, CPtr, CPtr): integer
      local sq_step = ffi.bind(libsq, "sqlite3_step", "ptr>i32", { noescape = true })
        as function(CPtr): integer
      local sq_col_int = ffi.bind(libsq, "sqlite3_column_int", "ptr,i32>i32", { noescape = true })
        as function(CPtr, integer): integer
      local sq_col_txt = ffi.bind(libsq, "sqlite3_column_text", "ptr,i32>ptr", { noescape = true })
        as function(CPtr, integer): CPtr
      local sq_fin = ffi.bind(libsq, "sqlite3_finalize", "ptr>i32", { noescape = true })
        as function(CPtr): integer
      local sq_close = ffi.bind(libsq, "sqlite3_close", "ptr>i32", { noescape = true })
        as function(CPtr): integer
      local function run(): number
        local db_box = ffi.new(PtrBox)
        local rc = sq_open(":memory:", ffi.addr(db_box))
        local db = db_box.p
        local rc2 = sq_exec(db, "CREATE TABLE t(id INT, name TEXT); INSERT INTO t VALUES(42, 'teal');", ffi.null, ffi.null, ffi.null)
        local stmt_box = ffi.new(PtrBox)
        local rc3 = sq_prep(db, "SELECT id, name FROM t;", -1, ffi.addr(stmt_box), ffi.null)
        local stmt = stmt_box.p
        local st = sq_step(stmt)
        local id = sq_col_int(stmt, 0)
        local name = ffi.string(sq_col_txt(stmt, 1))
        sq_fin(stmt)
        sq_close(db)
        local ok = (rc == 0) and (rc2 == 0) and (rc3 == 0) and (st == 100) and (name == "teal")
        return (ok and 1000 or 0) + id
      end
      return run
    ]] },
  } do
    local name, fname, zero_gc, check_ref, input, src = item[1], item[2], item[3], item[4], item[5], item[6]
    local prog, order = teal.program(src, fname)
    local ok_r, exp = true, 1042
    if check_ref then ok_r, exp = pcall(reference.call, prog, "main", input) end
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, input, fuse, order, { audit = true, stress = 1 })
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif zero_gc and (col ~= 0 or used ~= 0) then
        fail(("FAIL %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
  end

  -- p4_ffi_escape: default ffi.bind (noescape=false) lifts passed buffer to HEAP; noescape=true keeps it on S0/S1.
  do
    local function mk_src(opts_str)
      return ([[
        local libz = ffi.load("libz.so.1")
        local z_crc32 = ffi.bind(libz, "crc32", "u64,ptr,u32>u64"%s)
          as function(integer, CPtr, integer): integer
        local function work(): integer
          local arr: {integer} = { 1, 2, 3, 4, 5, 6, 7, 8 }
          return z_crc32(0, ffi.data(arr), 32)
        end
        local function run(): number
          local acc = 0.0
          for i = 1, 10 do
            local c = work() as number
            acc = acc + (c - math.floor(c / 100.0) * 100.0)
          end
          return acc
        end
        return run
      ]]):format(opts_str)
    end
    local p_no, o_no = teal.program(mk_src(", { noescape = true }"), "p4_ffi_noescape.tl")
    local p_esc, o_esc = teal.program(mk_src(""), "p4_ffi_escape.tl")
    local ok_r, exp = pcall(reference.call, p_no, "main", {})
    local ok_no, got_no, col_no, used_no = pcall(jit, p_no, {}, true, o_no, { audit = true, stress = 1 })
    local ok_es, got_es, col_es, used_es = pcall(jit, p_esc, {}, true, o_esc, { audit = true, stress = 1 })
    runs = runs + 2
    if not (ok_r and ok_no and same(got_no, exp) and col_no == 0 and used_no == 0) then
      fail(("FAIL p4_ffi_escape (noescape=true): exp=%s got=%s col=%s used=%s"):format(
        show(exp), ok_no and show(got_no) or got_no, tostring(col_no), tostring(used_no)))
    end
    if not (ok_r and ok_es and same(got_es, exp) and used_es > 0) then
      fail(("FAIL p4_ffi_escape (default heap lift): exp=%s got=%s col=%s used=%s"):format(
        show(exp), ok_es and show(got_es) or got_es, tostring(col_es), tostring(used_es)))
    end
  end

  -- Phase 5: Representation-based generics, PE-native BCE/range-proven INT, flat {PrimRec} SoA arrays.
  do
    local gen_src = [[
      local interface Ord
        metamethod __lt: function(Ord, Ord): boolean
      end
      local record Item is Ord
        v: integer
      end
      function Item.__lt(a: Item, b: Item): boolean
        return a.v < b.v
      end
      local record Node is Ord
        k: integer
      end
      function Node.__lt(a: Node, b: Node): boolean
        return a.k < b.k
      end
      local record Box<T>
        val: T
      end
      function Box:get(): T
        return self.val
      end
      local function sort_cmp<T>(a: {T}, lt: function(T, T): boolean)
        local n = #a
        for i = 1, n do
          for j = i + 1, n do
            if lt(a[j], a[i]) then
              local tmp = a[i]
              a[i] = a[j]
              a[j] = tmp
            end
          end
        end
      end
      local function sort_ord<T is Ord>(a: {T})
        local n = #a
        for i = 1, n do
          for j = i + 1, n do
            if a[j] < a[i] then
              local tmp = a[i]
              a[i] = a[j]
              a[j] = tmp
            end
          end
        end
      end
      local function qsort<T>(a: {T}, lo: integer, hi: integer, lt: function(T, T): boolean)
        if lo >= hi then return end
        local pivot = a[hi]
        local i = lo
        for j = lo, hi - 1 do
          if lt(a[j], pivot) then
            local t = a[i]; a[i] = a[j]; a[j] = t
            i = i + 1
          end
        end
        local t = a[i]; a[i] = a[hi]; a[hi] = t
        qsort(a, lo, i - 1, lt)
        qsort(a, i + 1, hi, lt)
      end
      local function run(): number
        local nums: {number} = { 3.5, 1.5, 4.5, 2.5 }
        sort_cmp(nums, function(a: number, b: number): boolean return a < b end)
        local ints: {integer} = { 30, 10, 40, 20 }
        sort_cmp(ints, function(a: integer, b: integer): boolean return a < b end)
        local items: {Item} = { { v = 3 }, { v = 1 }, { v = 2 } }
        sort_cmp(items, function(a: Item, b: Item): boolean return a.v < b.v end)
        local nodes: {Node} = { { k = 9 }, { k = 5 }, { k = 7 } }
        sort_cmp(nodes, function(a: Node, b: Node): boolean return a.k < b.k end)
        local items2: {Item} = { { v = 6 }, { v = 2 }, { v = 4 } }
        local nodes2: {Node} = { { k = 8 }, { k = 1 }, { k = 3 } }
        sort_ord(items2)
        sort_ord(nodes2)
        local qs: {integer} = { 5, 1, 4, 2, 3 }
        qsort(qs, 1, #qs, function(a: integer, b: integer): boolean return a < b end)
        local bn: Box<number> = { val = 4.5 }
        local bi: Box<integer> = { val = 7 }
        local bit: Box<Item> = { val = { v = 11 } }
        return nums[1] + nums[4] + ints[1] + ints[4]
          + items[1].v + nodes[1].k + items2[1].v + nodes2[1].k
          + qs[1] + qs[5] + bn:get() + bi:get() + bit:get().v
      end
      return run
    ]]
    local prog, order = teal.program(gen_src, "p5_generics.tl")
    if not (prog.sort_cmp__f64 and prog.sort_cmp__i32 and prog.sort_cmp__val
            and not prog.sort_cmp__Item and not prog.sort_cmp__Node
            and prog.sort_ord__val and prog.qsort__i32
            and prog.Box__get__f64 and prog.Box__get__i32 and prog.Box__get__val) then
      fail("FAIL p5_generics: expected representation-based specializations (f64/i32/val)")
    end
    local ok_r, exp = pcall(reference.call, prog, "main", {})
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, {}, fuse, order, { audit = true, stress = 1 })
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL p5_generics (fusion %s): expected %s, got %s"):format(
          fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif col ~= 0 or used ~= 0 then
        fail(("FAIL p5_generics zero-gc (fusion %s): col=%d used=%d"):format(
          fuse and "on" or "off", col, used))
      end
    end
  end

  for _, item in ipairs {
    { "p5_bce_range", "p5_bce_range.tl", true, true, { 16 }, [[
      local function run(n: integer): integer
        local a: {integer} = table.create(n, 0)
        for i = 1, #a do
          a[i] = ((i * 7) % 13) + (i & 3)
        end
        local s = 0
        for i = 2, n do
          s = s + a[i - 1]
          local k = i + i
          while k <= n do
            a[k - 1] = a[k - 1] + 1
            k = k + i
          end
        end
        local flags = table.create(n, true)
        for i = 2, n do
          if flags[i - 1] then s = s + 1 end
        end
        return s
      end
      return run
    ]] },
    { "p5_bce_oob", "p5_bce_oob.tl", true, true, { 4 }, [[
      local function run(n: integer): integer
        local a: {integer} = table.create(n, 1)
        return a[n + 1]
      end
      return run
    ]] },
    { "p5_flat_soa", "p5_flat_soa.tl", true, true, {}, [[
      local record Rec
        x: number
        tag: integer
        ok: boolean
      end
      local function run(): number
        local arr: {Rec} = {
          { x = 1.5, tag = 10, ok = true },
          { x = 2.5, tag = 20, ok = false },
        }
        arr[3] = { x = 3.5, tag = 30, ok = true }
        for i = 1, #arr do
          local r: Rec = arr[i]
          r.x = r.x + 1.0
          r.tag = r.tag + i
        end
        arr[2].ok = true
        local acc = 0.0
        for i, r in ipairs(arr) do
          if r.ok then acc = acc + r.x + r.tag end
        end
        local arr2 = table.create(4, { x = 2.0, tag = 1, ok = true })
        for i = 1, #arr2 do
          acc = acc + arr2[i].x + arr2[i].tag
        end
        return acc
      end
      return run
    ]] },
    { "p5_flat_soa_vec", "p5_flat_soa_vec.tl", true, true, { 128 }, [[
      local record Vec2
        x: number
        y: number
      end
      local function update(a: {Vec2}, n: integer, dt: number)
        for i = 1, n do
          local v: Vec2 = a[i]
          v.x = v.x + v.y * dt
        end
      end
      local function run(n: integer): number
        local a: {Vec2} = table.create(n, { x = 1.5, y = 2.0 })
        for i = 1, n do
          a[i].x = a[i].x + a[i].y * 0.5
        end
        update(a, n, 0.5)
        local s = 0.0
        for i, v in ipairs(a) do
          s = s + v.x
        end
        return s
      end
      return run
    ]] },
  } do
    local name, fname, zero_gc, check_ref, input, src = item[1], item[2], item[3], item[4], item[5], item[6]
    local prog, order = teal.program(src, fname)
    local ok_r, exp = pcall(reference.call, prog, "main", input)
    for _, fuse in ipairs { false, true } do
      local ok, got, col, used = pcall(jit, prog, input, fuse, order, { audit = true, stress = 1 })
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      elseif zero_gc and (col ~= 0 or used ~= 0) then
        fail(("FAIL %s zero-gc (fusion %s): expected 0 heap/GC, got col=%d used=%d"):format(
          name, fuse and "on" or "off", col, used))
      end
    end
  end

  -- Phase G1: Gradual Lua (.lua mode via tl.parse, DynTable, Lua 5.4 dynamic semantics)
  for _, item in ipairs {
    { "g1_dyn_ops", "g1_dyn_ops.lua", {}, alu.TRUE, [[
      local s = 0
      s = s + 10
      s = s + 0.5
      local str_sum = "10" + 5 + "2.5" + tonumber("0x10")
      local bm = (6.0 & 3) == 2 and (1 << 4) == 16 and (~0) == -1
      local mo = (-7 % 3) == 2 and (-7.5 % 3) == 1.5 and (7 // 2) == 3 and (-7 // 2) == -4
      local eq = (1 == 1.0) and not (1 ~= 1.0) and ("abc" == ("a" .. "bc"))
      local cmp = ("apple" < "banana") and ("a" <= "a") and not ("z" < "a")
      local ms = math.sqrt("9") == 3.0 and math.sqrt(16) == 4.0
      local ty = type(nil) == "nil" and type(true) == "boolean" and type(1) == "number"
                 and type(1.5) == "number" and type("hi") == "string" and type({}) == "table"
                 and type(function() end) == "function"
      local ok1 = pcall(function() local x = nil; return x + 1 end)
      local ok2 = pcall(function() return 1 // 0 end)
      local ok3 = pcall(function() return 1 % 0 end)
      local ok4 = pcall(function() local x = 42; return x.foo end)
      local errs = (not ok1) and (not ok2) and (not ok3) and (not ok4)
      return s == 10.5 and str_sum == 33.5 and bm and mo and eq and cmp and ms and ty and errs
    ]] },
    { "g1_dyn_table", "g1_dyn_table.lua", {}, alu.TRUE, [[
      local t = { x = 10, y = 20.5 }
      t["z"] = 30
      local k = "x"
      t[k] = t[k] + 5
      local fsum = t.x + t.y + t.z
      t.x = "widened"
      local widened = type(t.x) == "string" and t.x == "widened"
      local big = { a=1, b=2, c=3, d=4, e=5, f=6, g=7, h=8, i=9, j=10 }
      local bsum = big.a + big.h + big.i + big.j
      local a = {}
      for i = 1, 10 do a[i] = i * 2 end
      a[1.0] = 100
      local asum = 0
      for i = 1, #a do asum = asum + a[i] end
      local isum = 0
      for i, v in ipairs({ 10, 20, 30, 40 }) do isum = isum + i * v end
      local pt = { 10, 20, x = 3, y = 4 }
      pt[99] = 100
      local psum = 0
      for _, v in pairs(pt) do psum = psum + v end
      local s = { 30, 10, 20 }
      table.insert(s, 40)
      table.sort(s)
      local rem = table.remove(s, 2)
      local cat = table.concat(s, ",")
      local pop = { 1, 2, 3 }
      pop[3] = nil
      local function mk(v) return { a = v } end
      local arr_tbl = { mk(1), mk(2), mk(3), mk(4), mk(5) }
      local t1_ok = type(arr_tbl[1]) == "table" and arr_tbl[1].a == 1
      for _ = 1, 10 do arr_tbl[1].a = arr_tbl[1].a + arr_tbl[2].a end
      return fsum == 65.5 and widened and bsum == 28 and asum == 208
             and isum == 300 and psum == 137 and rem == 20 and cat == "10,30,40" and #pop == 2
             and t1_ok and arr_tbl[1].a == 21
    ]] },
    { "g1_lua_mode", "g1_lua_mode.lua", {}, alu.int(120), [[
      local M = {}
      function M.make(x) return { v = x } end
      function M:add(y) self.v = self.v + y; return self.v end
      local function fact(n)
        if n <= 1 then return 1 end
        return n * fact(n - 1)
      end
      local o = M.make(10)
      local r1 = M.add(o, 5)
      o.add = M.add
      local r2 = o:add(5)
      local bad_call = pcall(function() return o:missing() end)
      if r1 == 15 and r2 == 20 and not bad_call then return fact(5) end
      return 0
    ]] },
    { "g1_lua_entry", "g1_lua_entry.lua", { alu.int(7) }, alu.int(56), [[
      local function solve(n)
        local a = {}
        for i = 1, n do a[i] = i * 2 end
        local s = 0
        for i = 1, #a do s = s + a[i] end
        return s
      end
      return solve
    ]] },
    { "g2_metatables", "g2_metatables.lua", {}, alu.TRUE, [[
      -- setmetatable / getmetatable / __metatable protection
      local base = {}
      local mt_prot = { __metatable = "locked" }
      setmetatable(base, mt_prot)
      local prot_ok = getmetatable(base) == "locked"
      local set_err = not pcall(function() setmetatable(base, {}) end)

      -- 3-level __index chain + function __index
      local l3 = { deep = 99 }
      local l2 = setmetatable({}, { __index = l3 })
      local l1 = setmetatable({ own = 1 }, { __index = l2 })
      local chain_ok = l1.own == 1 and l1.deep == 99 and l1.missing == nil
      local fn_idx = setmetatable({}, { __index = function(t, k) return k .. "!" end })
      local fn_idx_ok = fn_idx.hello == "hello!" and fn_idx["yo"] == "yo!"

      -- __newindex (table and function) + rawget/rawset/rawequal/rawlen
      local sink = {}
      local ni_tbl = setmetatable({ existing = 10 }, { __newindex = sink })
      ni_tbl.existing = 20
      ni_tbl.added = 30
      local ni_tbl_ok = ni_tbl.existing == 20 and rawget(ni_tbl, "added") == nil and sink.added == 30
      local ni_log = 0
      local ni_fn = setmetatable({}, { __newindex = function(t, k, v) ni_log = ni_log + v; rawset(t, k, v * 2) end })
      ni_fn.a = 5
      local ni_fn_ok = ni_log == 5 and ni_fn.a == 10 and rawget(ni_fn, "a") == 10

      -- Arithmetic, unary, bitwise, cmp (incl. <= fallback via __lt), __eq, __len, __concat, __tostring, __call, __pairs
      local vec_mt = {}
      vec_mt.__add = function(a, b) return setmetatable({ v = a.v + b.v }, vec_mt) end
      vec_mt.__sub = function(a, b) return setmetatable({ v = a.v - b.v }, vec_mt) end
      vec_mt.__mul = function(a, b) return setmetatable({ v = a.v * b.v }, vec_mt) end
      vec_mt.__div = function(a, b) return setmetatable({ v = a.v / b.v }, vec_mt) end
      vec_mt.__idiv = function(a, b) return setmetatable({ v = a.v // b.v }, vec_mt) end
      vec_mt.__mod = function(a, b) return setmetatable({ v = a.v % b.v }, vec_mt) end
      vec_mt.__pow = function(a, b) return setmetatable({ v = a.v ^ b.v }, vec_mt) end
      vec_mt.__unm = function(a) return setmetatable({ v = -a.v }, vec_mt) end
      vec_mt.__band = function(a, b) return a.v & b.v end
      vec_mt.__bor = function(a, b) return a.v | b.v end
      vec_mt.__bxor = function(a, b) return a.v ~ b.v end
      vec_mt.__shl = function(a, b) return a.v << b.v end
      vec_mt.__shr = function(a, b) return a.v >> b.v end
      vec_mt.__bnot = function(a) return ~a.v end
      vec_mt.__eq = function(a, b) return a.v == b.v end
      vec_mt.__lt = function(a, b) return a.v < b.v end
      vec_mt.__len = function(a) return a.v * 10 end
      vec_mt.__concat = function(a, b) return tostring(a) .. ":" .. tostring(b) end
      vec_mt.__tostring = function(a) return "V(" .. tostring(a.v) .. ")" end
      local function V(x) return setmetatable({ v = x }, vec_mt) end

      local a, b, c = V(6), V(2), V(6)
      local arith_ok = (a + b).v == 8 and (a - b).v == 4 and (a * b).v == 12
                       and (a / b).v == 3.0 and (a // b).v == 3 and (a % b).v == 0
                       and (b ^ V(3)).v == 8.0 and (-b).v == -2
      local bit_ok = (a & b) == 2 and (a | b) == 6 and (a ~ b) == 4
                     and (b << V(3)) == 16 and (V(16) >> b) == 4 and (~b) == -3
      local cmp_ok = (a == c) and not rawequal(a, c) and (b < a) and (b <= a) and (a <= c) and not (a <= b)
      local le_only_mt = { __le = function(x, y) return x.v <= y.v end }
      local x1 = setmetatable({ v = 3 }, le_only_mt)
      local x2 = setmetatable({ v = 3 }, le_only_mt)
      local le_ok = x1 <= x2
      local misc_ok = #a == 60 and rawlen({ 1, 2, 3 }) == 3
                      and (a .. b) == "V(6):V(2)" and tostring(a) == "V(6)"

      -- __call (direct and chained; Lua 5.4 passes (inner, outer, arg) on chained __call)
      local inner_c = setmetatable({ mult = 3 }, { __call = function(self, a, b) return self.mult * (b or a) end })
      local outer_c = setmetatable({}, { __call = inner_c })
      local call_ok = inner_c(7) == 21 and outer_c(5) == 15

      -- __pairs
      local p_obj = setmetatable({ n = 3 }, {
        __pairs = function(self)
          local function it(s, i)
            i = i + 1
            if i <= s.n then return i, i * 10 end
          end
          return it, self, 0
        end
      })
      local ps = 0
      for k, v in pairs(p_obj) do ps = ps + k + v end
      local pairs_ok = ps == (1 + 10 + 2 + 20 + 3 + 30)

      return prot_ok and set_err and chain_ok and fn_idx_ok and ni_tbl_ok and ni_fn_ok
             and arith_ok and bit_ok and cmp_ok and le_ok and misc_ok and call_ok and pairs_ok
    ]] },
    { "g2_closures_varargs", "g2_closures_varargs.lua", {}, alu.TRUE, [[
      -- Indirect arity padding & trimming (with side effect on discarded arg)
      local side = 0
      local function bump(x) side = side + x; return x end
      local function add2(a, b)
        if b == nil then return a + 100 end
        return a + b
      end
      local f = add2
      local ar_ok = f(5) == 105 and f(5, 7, bump(42)) == 12 and side == 42

      -- Dynamic varargs: select("#", ...), select(i, ...), { a, ... }, forwarding, return ...
      local function var_info(a, ...)
        local cnt = select("#", ...)
        local s2 = select(2, ...)
        local sn = select(-1, ...)
        local s2a, s2b = select(2, ...)
        local arr = { a, ... }
        local sum = 0
        for i = 1, #arr do sum = sum + arr[i] end
        return cnt, s2, sn, s2a, s2b, sum
      end
      local cnt, s2, sn, s2a, s2b, sum = var_info(1, 10, 20, 30)
      local va_ok = cnt == 3 and s2 == 20 and sn == 30 and s2a == 20 and s2b == 30 and sum == 61

      local function fwd(a, ...)
        local function take(x, y, z) return (x or 0) + (y or 0) + (z or 0) end
        return take(a, ...)
      end
      local fwd_ok = fwd(1, 2, 3) == 6 and fwd(10, 20) == 30

      local function ret_va(...) return ... end
      local rv1, rv2, rv3 = ret_va(7, 8)
      local function ret_pre(a, ...) return a, ... end
      local rp1, rp2, rp3, rp4 = ret_pre(1, 2, 3)
      local ret_va_ok = rv1 == 7 and rv2 == 8 and rv3 == nil
                        and rp1 == 1 and rp2 == 2 and rp3 == 3 and rp4 == nil

      -- Multi-return padding
      local function pair() return 11, 22 end
      local p1, p2, p3 = pair()
      local mret_ok = p1 == 11 and p2 == 22 and p3 == nil

      -- pcall with arity mismatch, non-callable, and __call table
      local pc_ok1, pc_r1 = pcall(f, 3)
      local pc_ok2 = not pcall(42, 1)
      local callable = setmetatable({}, { __call = function(self, x) return x * 4 end })
      local pc_ok3, pc_r3 = pcall(callable, 5)
      local pcall_ok = pc_ok1 and pc_r1 == 103 and pc_ok2 and pc_ok3 and pc_r3 == 20

      return ar_ok and va_ok and fwd_ok and ret_va_ok and mret_ok and pcall_ok
    ]] },
    { "g2_globals_iterators", "g2_globals_iterators.lua", {}, alu.TRUE, [[
      -- Lazy _G globals across functions & closures
      gx = 10
      local function set_g(v) gy = v; return gx + gy end
      local function make_g_inc(d)
        return function()
          gx = gx + d
          return gx
        end
      end
      local inc = make_g_inc(5)
      local g1 = set_g(20)
      local g2 = inc()
      local g_ok = _G._G == _G and _G["gx"] == 15 and _G["gy"] == 20 and g1 == 30 and g2 == 15

      -- next iterator
      local nt = { a = 1, b = 2, c = 3 }
      local ns = 0
      for k, v in next, nt do
        ns = ns + v
      end
      local next_fn = next
      local nk1, nv1 = next_fn(nt, nil)
      local next_ok = ns == 6 and nk1 ~= nil and nv1 == nt[nk1]

      -- Custom 3-value iterator
      local function range(a, b)
        local function iter(lim, cur)
          cur = cur + 1
          if cur <= lim then return cur end
        end
        return iter, b, a - 1
      end
      local rs = 0
      for x in range(1, 5) do rs = rs + x end
      local range_ok = rs == 15

      -- table.unpack & bare unpack on DynTable
      local ut = { 10, 20, 30, 40 }
      local u1, u2, u3 = table.unpack(ut, 2, 3)
      local b1, b2 = unpack(ut)
      local unp_ok = u1 == 20 and u2 == 30 and u3 == nil and b1 == 10 and b2 == 20

      return g_ok and next_ok and range_ok and unp_ok
    ]] },
  } do
    local name, fname, input, exp, src = item[1], item[2], item[3], item[4], item[5]
    local prog, order = teal.program(src, fname)
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, input, fuse, order)
      runs = runs + 1
      if not (ok and same(got, exp)) then
        fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", show(exp), ok and show(got) or got))
      end
    end
  end

  -- Phase G3: Mixed .tl <-> .lua transitive require + zero-copy Teal interop + .d.tl boundaries
  do
    local tmp = "/tmp/tealjit_g3_test"
    os.execute("rm -rf " .. tmp .. " && mkdir -p " .. tmp)
    local function wf(name, s)
      local f = assert(io.open(tmp .. "/" .. name, "wb"))
      f:write(s); f:close()
    end

    -- 1. g3_tl_req_dtl_lua: strict .tl -> .d.tl + .lua
    wf("typed_mod.d.tl", [[
      local record M
        base: integer
        add: function(integer, integer): integer
        half: function(integer): number
        bump_arr: function({integer})
      end
      return M
    ]])
    wf("typed_mod.lua", [[
      local M = { base = 10 }
      function M.add(a, b) return a + b + M.base end
      function M.half(x) return x / 2 end
      function M.bump_arr(a)
        for i = 1, #a do a[i] = a[i] + 10 end
        table.insert(a, 99)
      end
      return M
    ]])
    wf("g3_t1.tl", [[
      local tm = require("typed_mod")
      local function main(): boolean
        local s = tm.add(3, 4)
        local h = tm.half(5)
        local arr: {integer} = { 1, 2, 3 }
        tm.bump_arr(arr)
        local arr_ok = #arr == 4 and arr[1] == 11 and arr[3] == 13 and arr[4] == 99
        local b_ok = tm.base == 10
        local bad = not pcall(function(): integer return tm.add("nope" as any as integer, 1) end)
        return s == 17 and h == 2.5 and arr_ok and b_ok and bad
      end
      return main
    ]])

    -- 2. g3_tl_req_plain_lua: strict .tl -> plain .lua (no .d.tl, typed any)
    wf("plain_mod.lua", [[
      local M = { k = 7 }
      function M.mul(a, b) return a * b end
      return M
    ]])
    wf("fn_mod.lua", [[
      return function(x) return x * 3 + 1 end
    ]])
    wf("g3_t2.tl", [[
      local pm = require("plain_mod")
      local fm = require("fn_mod")
      local function main(): boolean
        local f = fm as function(integer): integer
        return type(pm) == "table" and f(6) == 19
      end
      return main
    ]])

    -- 3. g3_lua_req_tl_zerocopy: .lua -> strict vec_mod.tl
    wf("vec_mod.tl", [[
      local record Vec
        x: number
        y: number
      end
      function Vec.new(x: number, y: number): Vec
        return { x = x, y = y }
      end
      function Vec:len2(): number
        return self.x * self.x + self.y * self.y
      end
      local record Mod
        count: integer
      end
      local count: integer = 0
      function Mod.new_vec(x: number, y: number): Vec
        count = count + 1
        return Vec.new(x, y)
      end
      function Mod.get_count(): integer
        return count
      end
      function Mod.new_ints(): {integer}
        return { 1, 2, 3 }
      end
      function Mod.new_map(): {string:integer}
        return { a = 10, b = 20 }
      end
      function Mod.new_tup(): {integer, string}
        return { 42, "ok" }
      end
      Mod.count = 0
      return Mod
    ]])
    wf("g3_t3.lua", [[
      local vm = require("vec_mod")
      local v = vm.new_vec(3, 4)
      local l1 = v:len2()
      v.x = 6
      local l2 = v:len2()
      local gc = vm.get_count()
      local c1 = vm.count
      vm.count = 99
      local c2 = vm.count
      local vs = 0
      for k, val in pairs(v) do
        if k == "x" or k == "y" then vs = vs + val end
      end
      local arr = vm.new_ints()
      arr[1] = 10
      table.insert(arr, 40)
      local bad_arr = not pcall(function() arr[1] = "str" end)
      local mp = vm.new_map()
      mp.c = 30
      mp["a"] = 15
      local ms = 0
      for k, val in pairs(mp) do ms = ms + val end
      local tp = vm.new_tup()
      local t_ok = #tp == 2 and tp[1] == 42 and tp[2] == "ok"
      tp[1] = 77
      local ts = 0
      for i, val in pairs(tp) do if i == 1 then ts = val end end
      return l1 == 25.0 and l2 == 52.0 and gc == 1 and c1 == 0 and c2 == 99 and vs == 10.0
             and #arr == 4 and arr[1] == 10 and arr[4] == 40 and bad_arr
             and ms == 65 and t_ok and tp[1] == 77 and ts == 77
    ]])

    -- 4. g3_transitive_mixed: 3-hop .tl -> .lua -> .tl and .lua -> .tl -> .lua
    wf("leaf_tl.tl", [[
      local record L end
      function L.inc(x: integer): integer return x + 10 end
      return L
    ]])
    wf("mid_lua.d.tl", [[
      local record M f: function(integer): integer end
      return M
    ]])
    wf("mid_lua.lua", [[
      local leaf = require("leaf_tl")
      local M = {}
      function M.f(x) return leaf.inc(x) * 2 end
      return M
    ]])
    wf("g3_t4_tl.tl", [[
      local mid = require("mid_lua")
      local function main(): integer return mid.f(5) end
      return main
    ]])
    wf("leaf_lua.d.tl", [[
      local record L dbl: function(integer): integer end
      return L
    ]])
    wf("leaf_lua.lua", [[
      local M = {}
      function M.dbl(x) return x * 2 end
      return M
    ]])
    wf("mid_tl.tl", [[
      local leaf = require("leaf_lua")
      local record M end
      function M.step(x: integer): integer return leaf.dbl(x) + 3 end
      return M
    ]])
    wf("g3_t4_lua.lua", [[
      local mid = require("mid_tl")
      return mid.step(10)
    ]])

    for _, item in ipairs {
      { "g3_tl_req_dtl_lua",    "g3_t1.tl",     {}, alu.TRUE },
      { "g3_tl_req_plain_lua",  "g3_t2.tl",     {}, alu.TRUE },
      { "g3_lua_req_tl_zerocopy", "g3_t3.lua",  {}, alu.TRUE },
      { "g3_trans_tl_lua_tl",   "g3_t4_tl.tl",  {}, alu.int(30) },
      { "g3_trans_lua_tl_lua",  "g3_t4_lua.lua", {}, alu.int(23) },
    } do
      local name, entry_f, input, exp = item[1], item[2], item[3], item[4]
      local prog, order = teal.file(tmp .. "/" .. entry_f)
      for _, fuse in ipairs { false, true } do
        local ok, got = pcall(jit, prog, input, fuse, order)
        runs = runs + 1
        if not (ok and same(got, exp)) then
          fail(("FAIL %s (fusion %s): expected %s, got %s"):format(
            name, fuse and "on" or "off", show(exp), ok and show(got) or got))
        end
      end
    end

    -- Standalone AOT build (.lj) + run check on mixed 3-hop entrypoint
    local lj_path = tmp .. "/g3_t4_tl.lj"
    local ok_b = os.execute(("lua %stealjit.lua build %s/g3_t4_tl.tl -o %s"):format(root, tmp, lj_path))
    local p = assert(io.popen(("lua %stealjit.lua run %s"):format(root, lj_path)))
    local out = (p:read("*a") or ""):match("^%s*(.-)%s*$")
    p:close()
    runs = runs + 1
    if not (ok_b and out == "30") then
      fail(("FAIL g3_cli_lj: expected '30', got '%s' (build=%s)"):format(out, tostring(ok_b)))
    end
    os.execute("rm -rf " .. tmp)
  end

  -- TurboLua (.tul): Ruby-class DSL, define, whitespace calls, do [params], macros, lexical _ENV, defer/<close>
  do
    local rtl_src = [[
      macro clamp x lo hi
        return math.min (math.max x lo) hi
      end
      macro double x
        return x + x
      end
      macro each list body
        for _i = 1, #list do
          body list[_i]
        end
      end
      macro with target body
        body target
      end
      class Vec2
        x: number = 0.0
        y: number = 0.0
        define length2: number
          return x * x + y * y
        end
        define move dx: number, dy: number
          x = x + dx
          y = y + dy
        end
      end
      define add a: integer, b: integer : integer
        return a + b
      end
      define greet : integer
        return 7
      end
      define main : boolean
        local v = Vec2.new 3.0 4.0
        local l1 = v:length2 ()
        with v do
          x = x + 1.0
          y = y + 2.0
        end
        v:move 2.0 1.0
        local l2 = v:length2 ()
        local side = 0
        define bump: integer
          side = side + 5
          return 3
        end
        local d = double (bump ())
        local c = clamp 15 0 10
        local vs: {Vec2} = { Vec2.new 1.0 2.0, Vec2.new 3.0 4.0 }
        local sum_x = 0.0
        each vs do
          sum_x = sum_x + x
        end
        local sum_y = 0.0
        each vs do item
          sum_y = sum_y + item.y
        end
        local w = add 1 2 == 3 and greet () == 7
        return l1 == 25.0 and l2 == 85.0 and side == 5 and d == 6 and c == 10
               and sum_x == 4.0 and sum_y == 6.0 and w
      end
      return main
    ]]
    local rlua_src = [[
      --!lua
      define open_env obj outer
        return setmetatable {} {
          __index = function(_, k)
            local v = obj[k]
            if v ~= nil then return v end
            return outer[k]
          end,
          __newindex = obj,
        }
      end
      define route prefix body
        local r = { prefix = prefix, routes = {} }
        define r.get path handler
          table.insert r.routes { path = prefix .. path, handler = handler }
        end
        body (open_env r _ENV)
        return r
      end
      macro with target body
        body target
      end
      macro each list body
        for _i = 1, #list do
          body list[_i]
        end
      end
      class Counter
        n = 0
        define inc d
          n = n + d
          return n
        end
      end
      local route api "/v1" do
        get "/ping" do req
          return "pong:" .. req
        end
        get "/hi" do req
          return "hi:" .. req
        end
      end
      local c = Counter.new ()
      local r1 = c:inc 5
      with c do
        n = n + 10
      end
      local r2 = c:inc 2
      local out = ""
      each api.routes do
        out = out .. path .. "=" .. (handler "ok") .. ";"
      end
      return r1 == 5 and r2 == 17 and out == "/v1/ping=pong:ok;/v1/hi=hi:ok;"
    ]]
    local rtl_defer_src = [[
      local K <const>: integer = 7
      local seq: integer = 0
      class Guard
        id: integer = 0
        define close
          seq = seq * 10 + id
        end
      end
      macro with_guard id body
        local g <close> = Guard.new id
        body g
      end
      macro with_defer tag body
        defer seq = seq * 10 + tag
        body ()
      end
      define early_ret : integer
        local x: integer = 10
        defer x = 99
        defer seq = seq * 10 + 3
        return x
      end
      define multi_ret : integer, integer
        with_guard 4 do _g1
          with_guard 5 do _g2
            local a: integer = 11
            local b: integer = 22
            return a, b
          end
        end
        return 0, 0
      end
      define outer_brk
        for i = 1, 5 do
          with_guard 6 do _g1
            with_guard 7 do _g2
              if i == 1 then break end
            end
          end
        end
      end
      define inner_brk
        with_guard 8 do _g1
          for i = 1, 3 do
            if i == 1 then break end
          end
          seq = seq * 10 + 9
        end
      end
      define main : boolean
        seq = 0
        with_guard 1 do _g1
          with_guard 2 do _g2
          end
        end
        local s1 = seq
        seq = 0
        local r1 = early_ret ()
        local s2 = seq
        seq = 0
        local a, b = multi_ret ()
        local s3 = seq
        seq = 0
        outer_brk ()
        local s4 = seq
        seq = 0
        inner_brk ()
        local s5 = seq
        seq = 0
        local i: integer = 0
        repeat
          i = i + 1
          local g <close>: Guard = Guard.new i
        until i == 2
        local s6 = seq
        seq = 0
        local ng <close>: Guard = nil
        local s7 = seq
        seq = 0
        do
          local g <close> = Guard.new 1
          defer seq = seq * 10 + 2
        end
        local s8 = seq
        seq = 0
        do
          defer seq = seq * 10 + 1
          local g <close> = Guard.new 2
        end
        local s9 = seq
        seq = 0
        do
          defer do
            seq = seq * 10 + 4
            seq = seq * 10 + 5
          end
        end
        local s10 = seq
        seq = 0
        with_defer 6 do
          seq = seq * 10 + 3
        end
        local s11 = seq
        return K == 7 and s1 == 21 and r1 == 10 and s2 == 3
               and a == 11 and b == 22 and s3 == 54
               and s4 == 76 and s5 == 98 and s6 == 12 and s7 == 0
               and s8 == 21 and s9 == 21 and s10 == 45 and s11 == 36
      end
      return main
    ]]
    local rlua_defer_src = [[
      --!lua
      local K <const> = 42
      local log = ""
      local saw_nil_err = false
      define make_guard id
        return setmetatable { id = id } {
          __close = function(self, err)
            if err == nil then saw_nil_err = true end
            log = log .. "c" .. tostring self.id .. (err ~= nil and "!" or "") .. ";"
          end
        }
      end
      class Res
        id = 0
        define close
          log = log .. "r" .. tostring id .. ";"
        end
      end
      macro with_guard id body
        local g <close> = make_guard id
        body g
      end
      define early_ret
        local x = 10
        defer x = 99
        local g <close> = make_guard 1
        defer log = log .. "d2;"
        return x
      end
      define multi_ret
        with_guard 4 do _g1
          with_guard 5 do _g2
            return 11, 22
          end
        end
      end
      define loop_brk
        for i = 1, 5 do
          with_guard 6 do _g1
            for j = 1, 3 do
              if j == 1 then break end
            end
            if i == 1 then break end
          end
        end
      end
      define boom_nested
        with_guard 1 do _g1
          with_guard 2 do _g2
            error "boom"
          end
        end
      end
      define init_fail
        error "init_boom"
      end
      define boom_init
        local g1 <close> = make_guard 1
        local g2 <close> = init_fail ()
        return g2
      end
      log = ""
      saw_nil_err = false
      do
        local g <close> = make_guard 1
        defer log = log .. "d2;"
      end
      local l1 = log
      local ok_nil = saw_nil_err
      log = ""
      do
        defer log = log .. "d1;"
        local g <close> = make_guard 2
      end
      local l2 = log
      log = ""
      local er = early_ret ()
      local l3 = log
      log = ""
      local a, b = multi_ret ()
      local l4 = log
      log = ""
      loop_brk ()
      local l5 = log
      log = ""
      local ok1, e1 = pcall boom_nested
      local l6 = log
      log = ""
      local ok2, e2 = pcall boom_init
      local l7 = log
      log = ""
      do
        local r <close> = Res.new 9
        local n <close> = nil
      end
      local l8 = log
      return K == 42 and ok_nil and l1 == "d2;c1;" and l2 == "c2;d1;"
             and er == 10 and l3 == "d2;c1;"
             and a == 11 and b == 22 and l4 == "c5;c4;"
             and l5 == "c6;"
             and (not ok1) and l6 == "c2!;c1!;"
             and (not ok2) and l7 == "c1!;"
             and l8 == "r9;"
    ]]
    local phil_tl_src = [[
      class Doc
        length: integer = 0
        cursor: integer = 0
        edits: integer = 0
        define insert n: integer
          length = length + n
          cursor = cursor + n
          edits = edits + 1
        end
        define move_left
          if cursor > 0 then cursor = cursor - 1 end
        end
      end
      class Stats
        count: integer = 0
      end
      class Margins
        left: integer = 4
        right: integer = 4
      end
      class Vec2
        x: number = 0.0
        y: number = 0.0
      end
      oneof Outcome
        commit
        abort: integer
      end
      oneof Conn
        reading: integer
        rejected: integer
        closed
      end
      oneof Event
        bytes: integer
        bad_line
        hang_up
      end
      macro edit doc body
        body doc
      end
      macro clamp_length doc max body
        body ()
        if doc.length > max then
          doc.length = max
          doc.cursor = max
        end
      end
      macro count_into stats body
        body ()
        stats.count = stats.count + 1
      end
      macro try_edit doc cap body
        local saved_len = doc.length
        local saved_cur = doc.cursor
        local saved_edits = doc.edits
        local ok = true
        defer if not ok then
          doc.length = saved_len
          doc.cursor = saved_cur
          doc.edits = saved_edits
        end
        body doc
        if doc.length > cap then
          ok = false
        end
      end
      define outcome_val o: Outcome : integer
        return match o do
          commit = 1
          abort n = -n
        end
      end
      define step c: Conn, e: Event : Conn
        return match c do
          reading n = match e do
            bytes k = Conn.reading (n + k)
            bad_line = Conn.rejected n
            hang_up = Conn.closed ()
          end
          rejected _n = Conn.reading 0
          closed = Conn.closed ()
        end
      end
      define conn_code c: Conn : integer
        return match c do
          reading n = n
          rejected n = -n
          closed = -999
        end
      end
      define main : boolean
        local doc = Doc.new 0 0 0
        local stats = Stats.new 0
        count_into stats do
        clamp_length doc 100 do
        edit doc do
          insert 250
          move_left
        endall
        local ok_spine = doc.length == 100 and doc.cursor == 100 and doc.edits == 1 and stats.count == 1

        local tdoc = Doc.new 0 0 0
        try_edit tdoc 10 do
          insert 4
        end
        local ok_t1 = tdoc.length == 4 and tdoc.cursor == 4 and tdoc.edits == 1
        try_edit tdoc 10 do
          insert 9
        end
        local ok_t2 = tdoc.length == 4 and tdoc.cursor == 4 and tdoc.edits == 1

        local d.. = Doc.new 0 0 0
        insert 5
        move_left
        local ok_open = length == 5 and cursor == 4 and edits == 1

        local o1 = Outcome.commit ()
        local o2 = Outcome.abort 42
        local ov1 = match o1 do
          commit = 1
          abort n = -n
        end
        local ok_out = ov1 == 1 and outcome_val o2 == -42

        local c0 = Conn.reading 3
        local c1 = step c0 (Event.bytes 4)
        local c2 = step c1 (Event.bad_line ())
        local c3 = step c2 (Event.hang_up ())
        local c4 = step c1 (Event.hang_up ())
        local ok_sm = conn_code c1 == 7 and conn_code c2 == -7 and conn_code c3 == 0 and conn_code c4 == -999

        local x: number = 3.0
        local y: number = 4.0
        local v: Vec2 = { .x, .y }
        local m = Margins.default ()
        local wide: Margins = { ..m, right = 12 }
        local ok_spread = v.x == 3.0 and v.y == 4.0 and wide.left == 4 and wide.right == 12

        return ok_spine and ok_t1 and ok_t2 and ok_open and ok_out and ok_sm and ok_spread
      end
      return main
    ]]
    local phil_lua_src = [[
      --!lua
      local Moves = {
        left = function(d)
          if d.cursor > 0 then d.cursor = d.cursor - 1 end
        end,
        right = function(d)
          if d.cursor < d.length then d.cursor = d.cursor + 1 end
        end,
      }
      local Edits = {
        insert = function(d, n)
          d.length = d.length + n
          d.cursor = d.cursor + n
        end,
      }
      local Editing = { ..Moves, ..Edits }
      local function join_vocab(a, b)
        return { ..a, ..b }
      end
      local ok_overlap = pcall(join_vocab, Edits, Edits)
      local Margins = { left = 4, right = 4 }
      local wide = { ..Margins, right = 12 }

      local d = { length = 0, cursor = 0 }
      Editing.insert d 5
      Editing.left d
      local ok_vocab = (not ok_overlap) and wide.left == 4 and wide.right == 12
                       and d.length == 5 and d.cursor == 4

      local key = "h"
      local cmd = "left"
      local entry = { .key, .cmd }
      local ok_shorthand = entry.key == "h" and entry.cmd == "left"

      local opened_sum = 0
      do
        local v.. = { a = 10, b = 32 }
        opened_sum = a + b
      end

      oneof Command
        move: integer
        reset
      end
      define keymap body
        local binds = {}
        local ctx = {
          bind = function(k, c)
            table.insert binds { key = k, cmd = c }
          end,
        }
        body ctx
        return binds
      end
      macro run_km body
        local binds = {}
        local ctx = {
          bind = function(k, c)
            table.insert binds { key = k, cmd = c }
          end,
        }
        body ctx
      end
      local binds = keymap do ctx
        ctx.bind "l" (Command.move 3)
        ctx.bind "r" (Command.reset ())
      end
      local total = 0
      for i = 1, #binds do
        local c = binds[i].cmd
        local delta = match c do
          move n = n
          reset = 100
        end
        total = total + delta
      end

      local calls = 0
      define bump
        calls = calls + 1
      end
      bump
      bump

      return ok_vocab and ok_shorthand and opened_sum == 42 and total == 103 and calls == 2
    ]]
    for _, item in ipairs {
      { "sugar_tl_class_macros", "sugar_tl.tul", true,  rtl_src },
      { "sugar_lua_env_dsl",     "sugar_lua.tul", false, rlua_src },
      { "sugar_rtl_defer_close", "sugar_defer_tl.tul", true, rtl_defer_src },
      { "sugar_rlua_defer_close", "sugar_defer_lua.tul", false, rlua_defer_src },
      { "turbolua_philosophy_strict", "philosophy_tl.tul", true, phil_tl_src },
      { "turbolua_philosophy_lua",    "philosophy_lua.tul", false, phil_lua_src },
    } do
      local name, fname, zero_gc, src = item[1], item[2], item[3], item[4]
      local prog, order = teal.program(src, fname)
      for _, fuse in ipairs { false, true } do
        local ok, got, col, used = pcall(jit, prog, {}, fuse, order, zero_gc and { audit = true, stress = 1 } or nil)
        runs = runs + 1
        if not (ok and same(got, alu.TRUE)) then
          fail(("FAIL %s (fusion %s): expected true, got %s"):format(
            name, fuse and "on" or "off", ok and show(got) or got))
        elseif zero_gc and (col ~= 0 or used ~= 0) then
          fail(("FAIL %s (fusion %s): expected zero GC, got col=%d used=%d"):format(
            name, fuse and "on" or "off", col, used))
        end
      end
    end
    -- Compile-time exhaustiveness, unknown variant, duplicate arm, and static spread overlap checks
    do
      local sugar = require "sugar"
      local checks = {
        { "non-exhaustive", "oneof O\n  a\n  b\nend\ndefine f x: O : integer\n  return match x do\n    a = 1\n  end\nend\n" },
        { "unknown variant", "oneof O\n  a\n  b\nend\ndefine f x: O : integer\n  return match x do\n    a = 1\n    c = 2\n  end\nend\n" },
        { "duplicate arm", "oneof O\n  a\n  b\nend\ndefine f x: O : integer\n  return match x do\n    a = 1\n    a = 2\n    b = 3\n  end\nend\n" },
        { "spread overlap", "local a = { x = 1 }\nlocal b = { x = 2 }\nlocal c = { ..a, ..b }\n" },
      }
      for _, ch in ipairs(checks) do
        runs = runs + 1
        local ok, err = pcall(sugar.compile, ch[2], { filename = "chk.tul" })
        if ok or not tostring(err):find(ch[1], 1, true) then
          fail(("FAIL sugar_check '%s': ok=%s err=%s"):format(ch[1], tostring(ok), tostring(err)))
        end
      end
    end
    local stmp = "/tmp/tealjit_sugar_cli"
    os.execute("rm -rf " .. stmp .. " && mkdir -p " .. stmp)
    local sf = assert(io.open(stmp .. "/app.tul", "wb"))
    sf:write("define add a: integer, b: integer : integer\n  return a + b\nend\ndefine main : integer\n  return add 19 23\nend\nreturn main\n")
    sf:close()
    local ok_sb = os.execute(("lua %stealjit.lua build %s/app.tul -o %s/app.lj"):format(root, stmp, stmp))
    local sp = assert(io.popen(("lua %stealjit.lua run %s/app.lj"):format(root, stmp)))
    local sout = (sp:read("*a") or ""):match("^%s*(.-)%s*$")
    sp:close()
    local lf = assert(io.open(stmp .. "/dyn.tul", "wb"))
    lf:write("define add a b\n  return a + b\nend\nreturn add 20 22\n")
    lf:close()
    local lp = assert(io.popen(("lua %stealjit.lua run %s/dyn.tul --lua"):format(root, stmp)))
    local lout = (lp:read("*a") or ""):match("^%s*(.-)%s*$")
    lp:close()
    os.execute("rm -rf " .. stmp)
    runs = runs + 1
    if not (ok_sb and sout == "42" and lout == "42") then
      fail(("FAIL sugar_cli_lj: expected '42'/'42', got '%s'/'%s' (build=%s)"):format(sout, lout, tostring(ok_sb)))
    end
  end

  -- Zero-drift Inspect + LSP + DAP stack (reusing sugar -> tl -> teal -> escape -> pe -> reference)
  do
    local inspect = require "inspect"
    local lsp = require "lsp"
    local dap = require "dap"
    local json = lsp.json

    local src_tl = [[class Vec2
  x: number = 0.0
  y: number = 0.0
  define length2: number
    return x * x + y * y
  end
end
macro with_val v body
  body v
end
define scale v: Vec2, k: number : Vec2
  local out = Vec2.new (v.x * k) (v.y * k)
  return out
end
define main : number
  local v: Vec2 = Vec2.new 3.0 4.0
  local w = scale v 2.0
  local acc = 0.0
  with_val w do
    acc = acc + x + y
  end
  return acc
end
return main
]]
    local bad_tl = "define f x: integer : integer\n  return x\nend\ndefine main : integer\n  return f \"oops\"\nend\nreturn main\n"
    local dyn_tul = "--!lua\nlocal a = 10\nlocal b = a + 5\nreturn b\n"

    -- 1. inspect: escape regions, macro preview, hover, def, completions, inlay hints, error mapping, --!lua PE
    runs = runs + 1
    local a = inspect.analyze(src_tl, "demo.tul")
    local has_s0, has_s1 = false, false
    for _, e in ipairs(a.escapes) do
      if e.status == "S0 dest (0 GC)" then has_s0 = true end
      if e.status == "S1 stack (0 GC)" then has_s1 = true end
    end
    local hv_cls = a:hover(1, 8) or ""
    local hv_mac = a:hover(19, 4) or ""
    local def = a:definition(16, 12)
    local comp_set = {}
    for _, c in ipairs(a:completions(12, 27)) do comp_set[c.label] = true end
    local ab = inspect.analyze(bad_tl, "bad.tul")
    local al = inspect.analyze(dyn_tul, "dyn.tul")
    if not (a.ok and #a.diagnostics == 0 and has_s0 and has_s1
            and hv_cls:find("Vec2", 1, true) and hv_mac:find("Macro `with_val`", 1, true)
            and def and def.line == 1
            and comp_set.x and comp_set.y and comp_set.length2
            and #a:inlay_hints() > 0
            and (not ab.ok) and ab.diagnostics[1] and ab.diagnostics[1].line == 5
            and al.ok and al.pe_types.a and al.pe_types.a:find("10", 1, true)
            and al.pe_types.b and al.pe_types.b:find("15", 1, true)) then
      fail("FAIL inspect_tul_escape_pe_diag")
    end

    -- 2. lsp JSON-RPC roundtrip
    runs = runs + 1
    local lsrv = lsp.new_server()
    local r1 = lsrv:handle({ jsonrpc = "2.0", id = 1, method = "initialize", params = {} })
    local r2 = lsrv:handle({ jsonrpc = "2.0", method = "textDocument/didOpen",
      params = { textDocument = { uri = "file:///demo.tul", languageId = "turbolua", version = 1, text = src_tl } } })
    local r3 = lsrv:handle({ jsonrpc = "2.0", id = 2, method = "textDocument/hover",
      params = { textDocument = { uri = "file:///demo.tul" }, position = { line = 0, character = 7 } } })
    local r4 = lsrv:handle({ jsonrpc = "2.0", id = 3, method = "textDocument/definition",
      params = { textDocument = { uri = "file:///demo.tul" }, position = { line = 15, character = 11 } } })
    local r5 = lsrv:handle({ jsonrpc = "2.0", id = 4, method = "textDocument/completion",
      params = { textDocument = { uri = "file:///demo.tul" }, position = { line = 11, character = 26 } } })
    local r6 = lsrv:handle({ jsonrpc = "2.0", id = 5, method = "textDocument/documentSymbol",
      params = { textDocument = { uri = "file:///demo.tul" } } })
    local r7 = lsrv:handle({ jsonrpc = "2.0", id = 6, method = "textDocument/inlayHint",
      params = { textDocument = { uri = "file:///demo.tul" } } })
    local r8 = lsrv:handle({ jsonrpc = "2.0", method = "textDocument/didChange",
      params = { textDocument = { uri = "file:///demo.tul", version = 2 }, contentChanges = { { text = bad_tl } } } })
    local r9 = lsrv:handle({ jsonrpc = "2.0", id = 7, method = "shutdown" })
    local dec = json.decode(json.encode(r8[1]))
    if not (r1[1].result.serverInfo.name == "tealjit-lsp"
            and #r2[1].params.diagnostics == 0
            and r3[1].result ~= json.null
            and r4[1].result ~= json.null and r4[1].result.range.start.line == 0
            and #r5[1].result >= 3 and #r6[1].result >= 5 and #r7[1].result >= 1
            and dec.params.diagnostics[1].range.start.line == 4
            and r9[1].result == json.null) then
      fail("FAIL lsp_jsonrpc_roundtrip")
    end

    -- 3. dap JSON-RPC debugger roundtrip
    runs = runs + 1
    local ds = dap.new_server()
    ds:handle({ seq = 1, type = "request", command = "initialize", arguments = {} })
    local d_ln = ds:handle({ seq = 2, type = "request", command = "launch", arguments = { source = src_tl, program = "demo.tul" } })
    ds:handle({ seq = 3, type = "request", command = "setBreakpoints",
      arguments = { source = { path = "demo.tul" }, breakpoints = { { line = 12 } } } })
    local d_go = ds:handle({ seq = 4, type = "request", command = "configurationDone" })
    local d_st = ds:handle({ seq = 5, type = "request", command = "stackTrace", arguments = { threadId = 1 } })
    local f0 = d_st[1].body.stackFrames[1]
    local f1 = d_st[1].body.stackFrames[2]
    local d_sc = ds:handle({ seq = 6, type = "request", command = "scopes", arguments = { frameId = f0 and f0.id or 1 } })
    local d_vr = ds:handle({ seq = 7, type = "request", command = "variables", arguments = { variablesReference = d_sc[1].body.scopes[1].variablesReference } })
    local vmap = {}
    for _, v in ipairs(d_vr[1].body.variables) do vmap[v.name] = v end
    local d_ev = ds:handle({ seq = 8, type = "request", command = "evaluate", arguments = { expression = "v.x + v.y", frameId = f0.id } })
    local d_so = ds:handle({ seq = 9, type = "request", command = "stepOut" })
    local d_st2 = ds:handle({ seq = 10, type = "request", command = "stackTrace", arguments = { threadId = 1 } })
    local d_end = ds:handle({ seq = 11, type = "request", command = "continue" })
    if not (d_ln[1].success
            and d_go[2] and d_go[2].event == "stopped" and d_go[2].body.reason == "breakpoint"
            and f0 and f0.name == "scale" and f0.line == 12
            and f1 and f1.name == "main"
            and vmap.v and vmap.v.value == "{ x = 3.0, y = 4.0 }"
            and d_ev[1].success and tonumber(d_ev[1].body.result) == 7
            and d_so[2] and d_so[2].event == "stopped"
            and d_st2[1].body.stackFrames[1] and d_st2[1].body.stackFrames[1].name == "main"
            and d_end[2] and d_end[2].event == "output" and d_end[2].body.output:find("14.0", 1, true)
            and d_end[3] and d_end[3].event == "terminated") then
      fail("FAIL dap_debugger_roundtrip")
    end

    -- 4. CLI inspect smoke test
    runs = runs + 1
    local itmp = "/tmp/tealjit_inspect_cli"
    os.execute("rm -rf " .. itmp .. " && mkdir -p " .. itmp)
    local inf = assert(io.open(itmp .. "/v.tul", "wb"))
    inf:write(src_tl)
    inf:close()
    local ip = assert(io.popen(("lua %stealjit.lua inspect %s/v.tul"):format(root, itmp)))
    local iout = ip:read("*a") or ""
    ip:close()
    os.execute("rm -rf " .. itmp)
    if not (iout:find("S0 dest (0 GC)", 1, true) and iout:find("S1 stack (0 GC)", 1, true)) then
      fail("FAIL inspect_cli: unexpected output: " .. iout)
    end
  end

  -- AWFY Teal benchmarks on small inputs checked against reference.
  for _, item in ipairs {
    { "sieve",      { 2, 5000 } },
    { "mandelbrot", { 50 } },
    { "queens",     { 2 } },
    { "nbody",      { 100 } },
  } do
    local name, input = item[1], item[2]
    local f = assert(io.open(root .. "bench/awfy/teal/" .. name .. ".tl", "rb"))
    local src = f:read("*a"); f:close()
    local prog, order = teal.program(src, name .. ".tl")
    local ok_r, exp = pcall(reference.call, prog, "main", input)
    for _, fuse in ipairs { false, true } do
      local ok, got = pcall(jit, prog, input, fuse, order)
      runs = runs + 1
      if not (ok_r and ok and same(got, exp)) then
        fail(("FAIL teal awfy %s (fusion %s): expected %s, got %s"):format(
          name, fuse and "on" or "off", ok_r and show(exp) or exp, ok and show(got) or got))
      end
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

-- Low-level HIR tests for NIL, BOOL, and the 5 binary i32 bitwise ops.
for _, op in ipairs { "band", "bor", "bxor", "shl", "shr" } do
  local prog = { main = { params = { "a", "b" },
    body = { { "bin", op, "r", "a", "b", inputs = { a = { tag = hir.INT }, b = { tag = hir.INT } } }, { "ret", "r" } } } }
  for _, pair in ipairs {
    { 0, 0 }, { -1, 1 }, { -1, 28 }, { 0x12345678, 4 }, { 0x12345678, -4 },
    { 1, 31 }, { 1, 32 }, { 1, -32 }, { -2147483648, 1 }, { -2147483648, -2147483648 },
  } do
    local expect = reference.call(prog, "main", pair)
    local ok, got = pcall(jit, prog, pair, false)
    runs = runs + 1
    if not (ok and same(got, expect)) then
      fail(("FAIL HIR %s (%d, %d): expected %s, got %s"):format(op, pair[1], pair[2], show(expect), ok and show(got) or got))
    end
  end
end
for _, a in ipairs { alu.NIL, alu.FALSE, alu.TRUE, 0, 1, alu.float(0.0) } do
  for name, body in pairs {
    truth = { { "if", "n", { { "ret", 1 } }, { { "ret", 0 } } } },
    tag = { { "tag", "t", "n" }, { "ret", "t" } },
    id = { { "ret", "n" } },
  } do
    local prog = { main = { params = { "n" }, body = body } }
    local expect = reference.call(prog, "main", { a })
    local ok, got = pcall(jit, prog, { a }, false)
    runs = runs + 1
    if not (ok and same(got, expect)) then
      fail(("FAIL %s %s: expected %s, got %s"):format(name, alu.lit(a), show(expect), ok and show(got) or got))
    end
  end
end

print(("%d ALU results, %d programs, %d JIT results: %d failures"):format(alu_runs, program_runs,
  runs - alu_runs - program_runs, failed))
os.exit(failed == 0 and 0 or 1)
