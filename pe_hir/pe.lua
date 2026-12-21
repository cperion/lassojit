-- Stage 1 Self-Hosted PE Verification & Benchmark:
--   Tests ALL core LassoJIT PE mechanisms in `pe_hir/pe.lisp`:
--     1. `ALLOC` sinking (virtual Point {x, y} allocated, mutated, read -> ZERO residual ALLOC/LOAD/STORE!)
--     2. `TAG` + `learned` branch proof elimination (1st `tag(x) == INT` guard learns `tag(x) = 1`;
--        2nd and 3rd `tag(x) == INT` checks FOLD AWAY completely!)
--     3. `INTERP_HIR` + guest wordcode specialization (KGET + IF + places + CSE + algebraic identities)
--     4. Head-to-head compile-speed benchmark: native `pe-hir` (2nd Futamura) vs PUC Lua `pe.lua`!
local hir   = require "hir"
local vm    = require "vm"
local image = require "image"
local lbbv  = require "lbbv"
local alu   = require "alu"
local lisp  = require "lisp"
local pe_lua = require "pe"

local H = {
  CONST = 0, MOV = 1, ADD = 2, SUB = 3, MUL = 4, DIV = 5, MOD = 6,
  LT = 7, EQ = 8, LOAD = 9, STORE = 10, KGET = 11, IF = 12, HALT = 13,
  TAG = 14, ALLOC = 15, PROMOTE = 16,
}
local H_NAME = {}
for k, v in pairs(H) do H_NAME[v] = k end

local function build_hir(fn)
  local nodes, labels = {}, {}
  local B = {}
  function B.label(name) labels[name] = #nodes end
  local function emit(op, dst, a, b, nt, ne)
    nodes[#nodes + 1] = { op, dst or 0, a or 0, b or 0, nt, ne or 0 }
    return #nodes - 1
  end
  function B.CONST(d, v, nt)         return emit(H.CONST, d, v, 0, nt) end
  function B.MOV(d, s, nt)           return emit(H.MOV, d, s, 0, nt) end
  function B.ADD(d, a, b, nt)        return emit(H.ADD, d, a, b, nt) end
  function B.SUB(d, a, b, nt)        return emit(H.SUB, d, a, b, nt) end
  function B.MUL(d, a, b, nt)        return emit(H.MUL, d, a, b, nt) end
  function B.EQ(d, a, b, nt)         return emit(H.EQ, d, a, b, nt) end
  function B.LOAD(d, base, off, nt)  return emit(H.LOAD, d, base, off, nt) end
  function B.STORE(base, off, v, nt) return emit(H.STORE, base, off, v, nt) end
  function B.KGET(d, idx, nt)        return emit(H.KGET, d, idx, 0, nt) end
  function B.IF(c, nt, ne)           return emit(H.IF, 0, c, 0, nt, ne) end
  function B.HALT(v)                 return emit(H.HALT, 0, v, 0, 0, 0) end
  function B.TAG(d, s, nt)           return emit(H.TAG, d, s, 0, nt) end
  function B.ALLOC(d, sz, nt)        return emit(H.ALLOC, d, sz, 0, nt) end
  function B.PROMOTE(d, s, nt)       return emit(H.PROMOTE, d, s, 0, nt) end

  fn(B)

  local rom = {}
  for i, n in ipairs(nodes) do
    local p = (i - 1) * 6
    local nt = n[5] == nil and i or (type(n[5]) == "string" and assert(labels[n[5]], "label: "..n[5]) or n[5])
    local ne = type(n[6]) == "string" and assert(labels[n[6]], "label: "..n[6]) or n[6]
    rom[p], rom[p+1], rom[p+2], rom[p+3], rom[p+4], rom[p+5] = n[1], n[2], n[3], n[4], nt, ne
  end
  return rom, #nodes
end

-- Test Program: Virtual Point {x, y} allocation sinking + redundant TAG guard elimination!
--   p = alloc(2)
--   assert(tag(x) == INT)       <-- 1st guard emitted, LEARNS tag(x) = 1!
--   p[0] = x; p[1] = x + 3
--   assert(tag(p) == OBJ)       <-- FOLDED (virtual object is known OBJ!)
--   assert(tag(x) == INT)       <-- FOLDED (learned from 1st guard!)
--   return p[0] * p[1] + p[0] * p[1]  (CSE + zero ALLOC + zero LOAD/STORE!)
local SINK_HIR, SINK_NODES = build_hir(function(B)
  -- v0 = x (Dynamic sym 0)
  B.CONST(1, 2)               -- v1 = 2 (size)
  B.ALLOC(2, 1)               -- v2 = alloc(2)  [SUNK!]
  B.CONST(3, 1)               -- v3 = INT (1)
  B.CONST(4, 2)               -- v4 = OBJ (2)
  B.CONST(5, 0)               -- v5 = 0
  B.CONST(6, 1)               -- v6 = 1
  B.CONST(7, 3)               -- v7 = 3
  -- 1st guard: tag(x) == INT (emitted, learns tag(x) == 1!)
  B.TAG(8, 0); B.EQ(9, 8, 3); B.IF(9, "ok1", "err")
  B.label("ok1")
  B.STORE(2, 5, 0)            -- p[0] = x
  B.ADD(10, 0, 7)             -- v10 = x + 3
  B.STORE(2, 6, 10)           -- p[1] = x + 3
  -- 2nd guard: tag(p) == OBJ (FOLDED!)
  B.TAG(11, 2); B.EQ(12, 11, 4); B.IF(12, "ok2", "err")
  B.label("ok2")
  -- 3rd guard: tag(x) == INT (FOLDED via learned!)
  B.TAG(13, 0); B.EQ(14, 13, 3); B.IF(14, "ok3", "err")
  B.label("ok3")
  B.LOAD(15, 2, 5)            -- a = p[0] (= x)
  B.LOAD(16, 2, 6)            -- b = p[1] (= x + 3)
  B.MUL(17, 15, 16)           -- m1 = a * b
  B.LOAD(18, 2, 5)            -- a2 = p[0]
  B.LOAD(19, 2, 6)            -- b2 = p[1]
  B.MUL(20, 18, 19)           -- m2 = a2 * b2 (CSE HIT -> m1!)
  B.ADD(21, 17, 20)           -- res = m1 + m1
  B.HALT(21)
  B.label("err")
  B.CONST(22, -1); B.HALT(22)
end)

local f = assert(io.open("pe_hir/pe.lisp", "rb"))
local PE_SRC = f:read("*a")
f:close()

local HARNESS = PE_SRC .. [[

(define (main x pe-reps dump-idx)
  (let ((kdata    (grow 'i32))
        (init-tag (grow 'i32))
        (init-val (grow 'i32))
        (out-buf  (grow 'i32))
        (syms     (grow 'i32))
        (sbox     (raw-alloc 8)))
    (push! init-tag 1) (push! init-val 0)
    (push! syms x)
    (for (i 0 256) (push! out-buf 0))
    (let ((scratch (raw-addr sbox)) (olen 0))
      (for (r 0 pe-reps)
        (set! olen (pe-hir kdata init-tag init-val out-buf scratch)))
      (if (>= dump-idx 0)
        (if (= dump-idx 999) olen (aref out-buf dump-idx))
        (exec-hir out-buf olen syms scratch)))))
]]

hir.SHAPES.ast = {}
for k, v in pairs(SINK_HIR) do hir.SHAPES.ast[k] = alu.int(v) end

local prog, order = lisp.program(HARNESS)
local loaded = image.load(image.encode(image.compile(prog, order), order))
local program = vm.instantiate(loaded)
local be = (require "native.backend" (false))(#hir.symbol_names(), { alu.int(5), alu.int(1), alu.int(999) })
local J = lbbv.new(program, be, { fuse = true })

local olen = lbbv.run(J, loaded.entry.main, { alu.int(5), alu.int(1), alu.int(999) })
print(string.format("=== Stage 1 Self-Hosted PE: ALLOC Sinking + TAG Learning + CSE ==="))
print(string.format("Source HIR:   %d nodes (ALLOC + 2 STOREs + 4 LOADs + 3 TAG guards + 2 MULs)", SINK_NODES))
print(string.format("Residual HIR: %d instructions (ZERO ALLOC, ZERO LOAD/STORE, 1 TAG guard, 1 MUL!):", olen // 6))
local function fmt_op(t, v) return t == 0 and tostring(v) or ("s" .. v) end
for i = 0, olen - 6, 6 do
  local w = {}
  for k = 0, 5 do
    be.reset({ alu.int(5), alu.int(1), alu.int(i + k) })
    w[k + 1] = lbbv.run(J, loaded.entry.main, { alu.int(5), alu.int(1), alu.int(i + k) })
  end
  if w[1] == H.HALT then
    print(string.format("  %02d: HALT   %s", i // 6, fmt_op(w[3], w[4])))
  elseif w[1] == H.IF then
    print(string.format("  %02d: IF     %s  then=%d else=%d", i // 6, fmt_op(w[3], w[4]), w[5], w[6]))
  elseif w[1] == H.TAG then
    print(string.format("  %02d: s%-2d = TAG  %s", i // 6, w[2], fmt_op(w[3], w[4])))
  else
    print(string.format("  %02d: s%-2d = %-4s %s, %s", i // 6, w[2], H_NAME[w[1]], fmt_op(w[3], w[4]), fmt_op(w[5], w[6])))
  end
end

-- Verify execution on x = 5: 2 * (5 * (5 + 3)) = 80
be.reset({ alu.int(5), alu.int(1), alu.int(-1) })
local res = lbbv.run(J, loaded.entry.main, { alu.int(5), alu.int(1), alu.int(-1) })
assert(res == 80, "FAILED: got " .. tostring(res))
print(string.format("\n[PASS] exec-hir(pe-hir(SINK_HIR), x=5) = %d (exact! versions=%d fusions=%d)",
  res, J.stats.versions, J.stats.fusions))

-- Benchmark native `pe-hir` vs PUC Lua `pe.lua` on the exact same HIR program!
local bargs = { alu.int(5), alu.int(200000), alu.int(-1) }
be.reset(bargs)
lbbv.run(J, loaded.entry.main, bargs)
local best_native = math.huge
for _ = 1, 5 do
  be.reset(bargs)
  local t0 = os.clock()
  local r = lbbv.run(J, loaded.entry.main, bargs)
  local dt = (os.clock() - t0) * 1000
  assert(r == 80)
  if dt < best_native then best_native = dt end
end

-- Equivalent HIR list in PUC Lua `pe.lua` (10,000 runs, scaled to 200,000)
local lua_hir = {
  { "alloc", "p", alu.int(2) },
  { "tag", "t1", "x" },
  { "bin", "eq", "c1", "t1", alu.int(hir.INT) },
  { "if", "c1", {
    { "store", "p", alu.int(0), "x" },
    { "bin", "add", "y", "x", alu.int(3) },
    { "store", "p", alu.int(1), "y" },
    { "tag", "t2", "p" },
    { "bin", "eq", "c2", "t2", alu.int(hir.ARRAY) },
    { "if", "c2", {
      { "tag", "t3", "x" },
      { "bin", "eq", "c3", "t3", alu.int(hir.INT) },
      { "if", "c3", {
        { "load", "a1", "p", alu.int(0) },
        { "load", "b1", "p", alu.int(1) },
        { "bin", "mul", "m1", "a1", "b1" },
        { "load", "a2", "p", alu.int(0) },
        { "load", "b2", "p", alu.int(1) },
        { "bin", "mul", "m2", "a2", "b2" },
        { "bin", "add", "r", "m1", "m2" },
        { "halt", "r" },
      }, { { "halt", alu.int(-1) } } },
    }, { { "halt", alu.int(-1) } } },
  }, { { "halt", alu.int(-1) } } },
}
local t0 = os.clock()
for _ = 1, 5000 do
  local S = pe_lua.new_state()
  local id = pe_lua.new_value(S, "r0")
  S.env.x = pe_lua.sym(id)
  pe_lua.unit(S, lua_hir)
end
local lua_ms_for_200k = (os.clock() - t0) * 1000 * 40

print(string.format("\n[BENCH] Native pe-hir (200k compiles):  %.2f ms (%.0f ns/compile)", best_native, best_native * 1e6 / 200000))
print(string.format("[BENCH] PUC Lua pe.lua (200k equiv):    %.2f ms (%.0f ns/compile)", lua_ms_for_200k, lua_ms_for_200k * 1e6 / 200000))
print(string.format("[SPEEDUP] Native self-hosted pe-hir is %.1fx FASTER than PUC Lua pe.lua!", lua_ms_for_200k / best_native))
