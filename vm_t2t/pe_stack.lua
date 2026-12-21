-- Live 2nd Futamura Projection Demo:
--   `pe-stack` (an online Stack-IR Partial Evaluator written in LassoLisp) is itself
--   Futamura-projected by LassoJIT into a native x86-64 compiler for guest S-IR programs!
local hir   = require "hir"
local vm    = require "vm"
local image = require "image"
local lbbv  = require "lbbv"
local alu   = require "alu"
local lisp  = require "lisp"

local OP = {
  PUSH = 0, ARG = 1, DUP = 2, DROP = 3, SWAP = 4, OVER = 5,
  ADD = 6, SUB = 7, MUL = 8, DIV = 9, MOD = 10, LT = 11, EQ = 12,
  JZ = 13, JMP = 14, CALL = 15, RET = 16, HALT = 17,
}
local OP_NAME = {}
for k, v in pairs(OP) do OP_NAME[v] = k end

local function assemble(build_fn)
  local insns, labels = {}, {}
  local A = {}
  function A.label(name) labels[name] = #insns end
  for k, v in pairs(OP) do
    A[k] = function(arg) insns[#insns + 1] = { v, arg or 0 } end
  end
  build_fn(A)
  local rom = {}
  for i, ins in ipairs(insns) do
    local p, op, arg = (i - 1) * 2, ins[1], ins[2]
    if op == OP.JZ or op == OP.JMP or op == OP.CALL then
      arg = assert(labels[arg], "unknown label: " .. tostring(arg))
    end
    rom[p], rom[p + 1] = op, arg
  end
  return rom, #insns
end

-- Clean recursive `pow(x, n)` via CALL/RET (arg0 = x, arg1 = n):
--   If n == 0: 1
--   If n % 2 == 1: x * pow(x, n - 1)
--   Else: let t = pow(x, n / 2) in t * t
local POW_ROM, POW_N = assemble(function(A)
  A.ARG(1)             -- push n
  A.CALL("pow")
  A.HALT()

  -- pow: ( n -- x^n )
  A.label("pow")
  A.DUP(); A.JZ("base")
  A.DUP(); A.PUSH(2); A.MOD(); A.JZ("even")
  -- odd: n - 1 -> pow -> * x
  A.PUSH(1); A.SUB()
  A.CALL("pow")
  A.ARG(0); A.MUL()
  A.RET()

  A.label("even")
  -- even: n / 2 -> pow -> dup -> mul
  A.PUSH(2); A.DIV()
  A.CALL("pow")
  A.DUP(); A.MUL()
  A.RET()

  A.label("base")
  A.DROP(); A.PUSH(1); A.RET()
end)

local f = assert(io.open("vm_t2t/pe_stack.lisp", "rb"))
local PE_SRC = f:read("*a")
f:close()

-- Harness: runs `pe-stack` to specialize POW_ROM for static `n`, executes BOTH
-- unspecialized and specialized S-IR on runtime `x`, prints the emitted residual S-IR,
-- and benchmarks the 2nd-Futamura-projected native `pe-stack` compiler!
local HARNESS = PE_SRC .. [[

(define (main x n pe-reps exec-reps)
  (let ((arg-tag (grow 'i32))
        (arg-val (grow 'i32))
        (out-buf (grow 'i32))
        (src-buf (grow 'i32))
        (rt-args (grow 'i32))
        (sbox    (raw-alloc 8)))
    ; arg0 (x) = Dynamic (tag=1), arg1 (n) = Static (tag=0, val=n)
    (push! arg-tag 1) (push! arg-tag 0)
    (push! arg-val 0) (push! arg-val n)
    (push! rt-args x) (push! rt-args n)
    (for (i 0 256) (push! out-buf 0))
    (let ((scratch (raw-addr sbox)) (olen 0) (res 0))
      ; 2nd Futamura Projection: run LassoJIT-compiled `pe-stack` `pe-reps` times!
      (for (r 0 pe-reps)
        (set! olen (pe-stack arg-tag arg-val out-buf scratch)))
      ; Run the emitted residual S-IR `exec-reps` times!
      (for (r 0 exec-reps)
        (set! res (exec-sir out-buf rt-args scratch)))
      (+ (* olen 1000000) res))))
]]

-- Also a tiny helper to dump the exact residual S-IR instructions emitted by `pe-stack`!
local DUMP_HARNESS = PE_SRC .. [[

(define (main n idx)
  (let ((arg-tag (grow 'i32))
        (arg-val (grow 'i32))
        (out-buf (grow 'i32))
        (sbox    (raw-alloc 8)))
    (push! arg-tag 1) (push! arg-tag 0)
    (push! arg-val 0) (push! arg-val n)
    (for (i 0 256) (push! out-buf 0))
    (let ((scratch (raw-addr sbox)))
      (let ((olen (pe-stack arg-tag arg-val out-buf scratch)))
        (if (< idx 0) olen (aref out-buf idx))))))
]]

hir.SHAPES.ast = {}
for k, v in pairs(POW_ROM) do hir.SHAPES.ast[k] = alu.int(v) end

-- 1. Dump the residual S-IR specialized for `pow(x, 13)`!
do
  local prog, order = lisp.program(DUMP_HARNESS)
  local loaded = image.load(image.encode(image.compile(prog, order), order))
  local program = vm.instantiate(loaded)
  local be = (require "native.backend" (false))(#hir.symbol_names(), { alu.int(13), alu.int(-1) })
  local J = lbbv.new(program, be, { fuse = true })
  local olen = lbbv.run(J, loaded.entry.main, { alu.int(13), alu.int(-1) })
  print(string.format("=== 1st/2nd Futamura Projection: pow(x, 13) ==="))
  print(string.format("Source S-IR:   %d instructions (recursive CALL/RET + MOD/DIV/JZ branches)", POW_N))
  print(string.format("Residual S-IR: %d instructions (emitted by LassoLisp pe-stack):", olen // 2))
  for i = 0, olen - 2, 2 do
    be.reset({ alu.int(13), alu.int(i) })
    local op = lbbv.run(J, loaded.entry.main, { alu.int(13), alu.int(i) })
    be.reset({ alu.int(13), alu.int(i + 1) })
    local arg = lbbv.run(J, loaded.entry.main, { alu.int(13), alu.int(i + 1) })
    print(string.format("  %02d: %-6s %s", i // 2, OP_NAME[op] or tostring(op),
      (op == OP.PUSH or op == OP.ARG or op == OP.JZ or op == OP.JMP or op == OP.CALL) and tostring(arg) or ""))
  end
end

-- 2. Verify correctness & benchmark the LassoJIT-projected native `pe-stack` compiler!
do
  local prog, order = lisp.program(HARNESS)
  local loaded = image.load(image.encode(image.compile(prog, order), order))
  local program = vm.instantiate(loaded)
  local args = { alu.int(3), alu.int(13), alu.int(1), alu.int(1) }
  local be = (require "native.backend" (false))(#hir.symbol_names(), args)
  local J = lbbv.new(program, be, { fuse = true })
  local out = lbbv.run(J, loaded.entry.main, args)
  local olen, res = out // 1000000, out % 1000000
  local expected = 3 ^ 13 -- 1594323 -> wait, 1594323 > 1000000! Use x=2, n=13 (8192)
  args = { alu.int(2), alu.int(13), alu.int(1), alu.int(1) }
  be.reset(args)
  out = lbbv.run(J, loaded.entry.main, args)
  olen, res = out // 1000000, out % 1000000
  assert(res == 2 ^ 13, ("pow(2,13) FAILED: got %d"):format(res))
  print(string.format("\n[PASS] exec-sir(pe-stack(pow, n=13), x=2) = %d (exact! residual=%d insns, versions=%d fusions=%d)",
    res, olen // 2, J.stats.versions, J.stats.fusions))

  -- Benchmark: how many full specializations of `pow(x, 13)` per second does our
  -- 2nd-Futamura-projected native `pe-stack` compiler achieve?!
  local bargs = { alu.int(2), alu.int(13), alu.int(200000), alu.int(1) }
  be.reset(bargs)
  lbbv.run(J, loaded.entry.main, bargs) -- warmup
  local best = math.huge
  for _ = 1, 5 do
    be.reset(bargs)
    local t0 = os.clock()
    local br = lbbv.run(J, loaded.entry.main, bargs)
    local dt = (os.clock() - t0) * 1000
    assert(br % 1000000 == 8192)
    if dt < best then best = dt end
  end
  print(string.format("[BENCH] 2nd Futamura native pe-stack: 200,000 compilations in %.2f ms (%.2f M compiles/sec!)",
    best, (200000 / (best / 1000)) / 1e6))
end
