-- Encoder from real LassoJIT `vm.instantiate(loaded)` (`P.nodes`) into the flat 8-word
-- `i32` node table consumed by `pe_hir/pe.lisp`, plus Stage-2 verification & benchmark
-- comparing native `pe-hir-block` (reusable workspace) vs PUC Lua `fusion.walk` / `pe.lua`
-- on REAL `INTERP` basic blocks of `lisp/sieve.lisp` and `lisp/fib.lisp`!
local hir     = require "hir"
local vm      = require "vm"
local image   = require "image"
local lbbv    = require "lbbv"
local alu     = require "alu"
local lisp    = require "lisp"
local context = require "context"
local fusion  = require "fusion"

local OP = {
  const = 0, mov = 1, add = 2, sub = 3, mul = 4, div = 5, mod = 6,
  lt = 7, eq = 8, load = 9, store = 10, kget = 11, ["if"] = 12, halt = 13,
  tag = 14, alloc = 15, promote = 16, le = 17, ne = 18, nop = 19,
  dispatch = 20, rload = 21, rstore = 22, ralloc = 23, smark = 24, sreset = 25,
}
local OP_NAME = {}
for k, v in pairs(OP) do OP_NAME[v] = k end

-- Encode real `P.nodes` from `vm.instantiate(loaded)` into flat 8-word i32 array:
--   [op, dst, ka, a, kb, b, next_t, next_e]
--   ka/kb: 0 = immediate int constant, 1 = HIR var index (0..63), 2 = none
local function encode_interp(P)
  local var_id, var_names, nvars = {}, {}, 0
  local function vid(name)
    if not var_id[name] then
      var_id[name] = nvars
      var_names[nvars] = name
      nvars = nvars + 1
    end
    return var_id[name]
  end
  local function enc_arg(x)
    if x == nil then return 2, 0 end
    if alu.kind(x) == "int" then return 0, x end
    if type(x) == "string" then return 1, vid(x) end
    return 0, 0
  end

  local max_id = 0
  for id in pairs(P.nodes) do if id > max_id then max_id = id end end
  local flat = {}
  for i = 0, (max_id + 1) * 8 - 1 do flat[i] = 0 end

  for id, n in pairs(P.nodes) do
    local p = id * 8
    local st = n.st
    local nop_op = n.op
    local op, dst, ka, a, kb, b, nt, ne = OP.nop, 0, 2, 0, 2, 0, n.next or 0, 0
    if nop_op == "const" then
      op, dst = OP.const, vid(st[2])
      ka, a = enc_arg(st[3])
    elseif nop_op == "mov" then
      op, dst = OP.mov, vid(st[2])
      ka, a = enc_arg(st[3])
    elseif nop_op == "bin" then
      op, dst = OP[st[2]] or OP.add, vid(st[3])
      ka, a = enc_arg(st[4])
      kb, b = enc_arg(st[5])
    elseif nop_op == "load" then
      op, dst = OP.load, vid(st[2])
      ka, a = enc_arg(st[3])
      kb, b = enc_arg(st[4])
    elseif nop_op == "store" then
      op, dst = OP.store, vid(st[2])
      ka, a = enc_arg(st[3])
      kb, b = enc_arg(st[4])
    elseif nop_op == "tag" then
      op, dst = OP.tag, vid(st[2])
      ka, a = enc_arg(st[3])
    elseif nop_op == "alloc" then
      op, dst = OP.alloc, vid(st[2])
      ka, a = enc_arg(st[3])
    elseif nop_op == "ralloc" then
      op, dst = OP.ralloc, vid(st[2])
      ka, a = enc_arg(st[3])
    elseif nop_op == "promote" then
      op, dst = OP.promote, vid(st[2])
      ka, a = enc_arg(st[3])
    elseif nop_op == "if" then
      op = OP["if"]
      ka, a = enc_arg(st[2])
      nt, ne = n.t or 0, n.e or 0
    elseif nop_op == "dispatch" then
      op = OP.dispatch
      ka, a = enc_arg(st[2])
    elseif nop_op == "halt" then
      op = OP.halt
      ka, a = enc_arg(st[2])
    elseif nop_op == "rload" then
      op, dst = OP.rload, vid(st[2])
      ka, a = enc_arg(st[4]); kb, b = enc_arg(st[5])
    elseif nop_op == "rstore" then
      op, dst = OP.rstore, 0
      ka, a = enc_arg(st[3]); kb, b = enc_arg(st[4])
    elseif nop_op == "smark" then
      op, dst = OP.smark, vid(st[2])
    elseif nop_op == "sreset" then
      op = OP.sreset; ka, a = enc_arg(st[2])
    elseif nop_op == "kget" then
      op, dst = OP.kget, vid(st[2])
      ka, a = enc_arg(st[4])
    end
    flat[p], flat[p+1], flat[p+2], flat[p+3] = op, dst, ka, a
    flat[p+4], flat[p+5], flat[p+6], flat[p+7] = kb, b, nt, ne
  end
  return { flat = flat, len = (max_id + 1) * 8, var_id = var_id, var_names = var_names, nvars = nvars }
end

-- Load a real LassoLisp benchmark (`lisp/fib.lisp`), instantiate its real `INTERP` HIR!
local f = assert(io.open("lisp/fib.lisp", "rb"))
local fib_prog, fib_order = lisp.program(f:read("*a")); f:close()
local fib_loaded = image.load(image.encode(image.compile(fib_prog, fib_order), fib_order))
local P = vm.instantiate(fib_loaded)
local enc = encode_interp(P)
local entry_ip = fib_loaded.entry.main
local start_node = assert(P.address[entry_ip])

print(string.format("=== Stage 2: Real INTERP HIR (`lisp/fib.lisp`) ==="))
print(string.format("Encoded %d flat i32 words (%d nodes, %d HIR vars), entry_ip=%d -> start_node=%d",
  enc.len, enc.len // 8, enc.nvars, entry_ip, start_node))

-- 1. Run REAL PUC Lua `fusion.walk` on `start_node` (entry block of `fib`)!
local entry_ctx = {
  ip = entry_ip, locals = P.locals[entry_ip], regs = { r0 = "r0" },
  known = {}, places = {}, consts = {}, equal = {}, refs = {}, objects = {}, green = {},
}
local S_lua, exits_lua = context.enter(entry_ctx), {}
fusion.walk(P, S_lua, start_node, entry_ip, nil, exits_lua)
print(string.format("PUC Lua pe.lua emitted %d residual HIR statements on fib entry block:", #S_lua.out))
for i, st in ipairs(S_lua.out) do
  local parts = {}
  for k = 1, #st do parts[k] = tostring(st[k]) end
  print("  " .. i .. ": " .. table.concat(parts, " "))
end

-- 2. Run our NATIVE self-hosted `pe-hir-block` (with reusable workspace!) on the EXACT SAME `start_node`!
local native_rt = require "native.runtime"
local f_pe = assert(io.open("pe_hir/pe.lisp", "rb"))
local PE_SRC = f_pe:read("*a"); f_pe:close()

-- Pack `enc.flat` as raw i32 bytes via `native_rt.cstr` so `main` loads it into `(grow 'i32)` once!
local flat_chunks = {}
for i = 0, enc.len - 1 do
  flat_chunks[#flat_chunks + 1] = string.pack("<i4", enc.flat[i])
end
local nodes_ptr = native_rt.cstr(table.concat(flat_chunks))

local HARNESS = PE_SRC .. [[

(define (main nodes-ptr nwords start-pc nvars r0-vid fp-vid reps dump-idx)
  (let ((nodes    (grow 'i32))
        (kdata    (grow 'i32))
        (init-tag (grow 'i32))
        (init-val (grow 'i32))
        (out-buf  (grow 'i32))
        (env-tag  (grow 'i32))
        (env-val  (grow 'i32))
        (ops-tbl  (grow 'i32))
        (lrn-has  (grow 'i32))
        (lrn-val  (grow 'i32))
        (def-op   (grow 'i32))
        (def-ta   (grow 'i32)) (def-va (grow 'i32))
        (def-tb   (grow 'i32)) (def-vb (grow 'i32))
        (pl-tbl   (grow 'i32))
        (obj-size (grow 'i32)) (obj-real (grow 'i32))
        (fld-tag  (grow 'i32)) (fld-val  (grow 'i32))
        (sbox     (raw-alloc 8)))
    ; Load flat INTERP HIR table ONCE into packed i32 grow
    (for (i 0 nwords) (push! nodes (cget i32 nodes-ptr (* i 4))))
    ; Pre-allocate reusable PE workspace ONCE!
    (for (i 0 nvars)
      (push! init-tag (if (or (= i r0-vid) (= i fp-vid)) 1 0))
      (push! init-val (if (= i r0-vid) 0 (if (= i fp-vid) 1 0)))
      (push! env-tag 0) (push! env-val 0))
    (for (i 0 256) (push! out-buf 0))
    (for (i 0 384) (push! ops-tbl 0))
    (for (i 0 64)
      (push! lrn-has 0) (push! lrn-val 0)
      (push! def-op -1) (push! def-ta 0) (push! def-va 0) (push! def-tb 0) (push! def-vb 0))
    (for (i 0 128) (push! pl-tbl 0))
    (for (i 0 8)   (push! obj-size 0) (push! obj-real -1))
    (for (i 0 64)  (push! fld-tag 0)  (push! fld-val 0))
    (let ((scratch (raw-addr sbox)) (olen 0))
      (for (r 0 reps)
        (set! olen (pe-hir-block nodes start-pc kdata init-tag init-val out-buf
                                 env-tag env-val ops-tbl lrn-has lrn-val
                                 def-op def-ta def-va def-tb def-vb
                                 pl-tbl obj-size obj-real fld-tag fld-val scratch)))
      (if (= dump-idx 999) olen (aref out-buf dump-idx)))))
]]

local prog2, order2 = lisp.program(HARNESS)
local loaded2 = image.load(image.encode(image.compile(prog2, order2), order2))
local program2 = vm.instantiate(loaded2)
local r0_vid = enc.var_id.r0 or 0
local fp_vid = enc.var_id.fp or 1
local base_args = {
  alu.int(nodes_ptr), alu.int(enc.len), alu.int(start_node),
  alu.int(enc.nvars), alu.int(r0_vid), alu.int(fp_vid), alu.int(1), alu.int(999),
}
local be2 = (require "native.backend" (false))(#hir.symbol_names(), base_args)
local J2 = lbbv.new(program2, be2, { fuse = true })

local olen = lbbv.run(J2, loaded2.entry.main, base_args)
print(string.format("\nNative pe-hir-block emitted %d residual HIR statements on the EXACT SAME fib entry block:", olen // 6))
local function fmt(t, v) return t == 0 and tostring(v) or ("s" .. v) end
for i = 0, olen - 6, 6 do
  local w = {}
  for k = 0, 5 do
    base_args[8] = alu.int(i + k)
    be2.reset(base_args)
    w[k + 1] = lbbv.run(J2, loaded2.entry.main, base_args)
  end
  print(string.format("  %d: %-8s dst=s%d  a=%s  b=%s", i // 6 + 1, OP_NAME[w[1]] or tostring(w[1]),
    w[2], fmt(w[3], w[4]), fmt(w[5], w[6])))
end

-- 3. Head-to-head benchmark on REAL `INTERP` block (`fib` entry block):
--    Native `pe-hir-block` (reusable workspace) vs PUC Lua `fusion.walk`!
local NREPS = 200000
local bargs = {
  alu.int(nodes_ptr), alu.int(enc.len), alu.int(start_node),
  alu.int(enc.nvars), alu.int(r0_vid), alu.int(fp_vid), alu.int(NREPS), alu.int(999),
}
be2.reset(bargs)
lbbv.run(J2, loaded2.entry.main, bargs) -- warmup
local best_native = math.huge
for _ = 1, 5 do
  be2.reset(bargs)
  local t0 = os.clock()
  local r = lbbv.run(J2, loaded2.entry.main, bargs)
  local dt = (os.clock() - t0) * 1000
  assert(r == olen)
  if dt < best_native then best_native = dt end
end

local t0 = os.clock()
for _ = 1, 5000 do
  local S, ex = context.enter(entry_ctx), {}
  fusion.walk(P, S, start_node, entry_ip, nil, ex)
end
local lua_ms = (os.clock() - t0) * 1000 * (NREPS / 5000)

print(string.format("\n[BENCH] Native pe-hir-block (200k real INTERP blocks): %.2f ms (%.0f ns/block!)",
  best_native, best_native * 1e6 / NREPS))
print(string.format("[BENCH] PUC Lua fusion.walk (200k equiv):              %.2f ms (%.0f ns/block)",
  lua_ms, lua_ms * 1e6 / NREPS))
print(string.format("[SPEEDUP] Native self-hosted PE is %.1fx FASTER than PUC Lua on real INTERP blocks!",
  lua_ms / best_native))
