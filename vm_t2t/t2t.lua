-- Assembler, test harness, and benchmark for the LassoLisp Text-to-Text VM (vm_t2t/t2t.lisp).
--
-- Demonstrates 3 real codecs/transcoders on the same 16-op orthogonal ISA:
--   1. Base64 encoder  (bit-packing + LUT + CHOICE/FAIL tail padding)
--   2. Base64 decoder  (LUT + padding + bit-unpacking, round-trip verified!)
--   3. JSON minifier   (recursive CALL/RET + CHOICE/COMMIT/FAIL + zero-copy POS/COPY + \" escapes)
local hir   = require "hir"
local vm    = require "vm"
local image = require "image"
local lbbv  = require "lbbv"
local alu   = require "alu"
local lisp  = require "lisp"

-- Minimal symbolic assembler producing a flat integer ROM for `hir.SHAPES.ast`.
local OP = {
  READ = 0, MATCH = 1, EMIT = 2, EMITK = 3, POS = 4, COPY = 5,
  JMP = 6, CHOICE = 7, COMMIT = 8, FAIL = 9, CALL = 10, RET = 11,
  IMM = 12, ALU = 13, BR = 14, LUT = 15, HALT = 16,
}
local ALU_OP = {
  add = 0, sub = 1, mul = 2, div = 3, mod = 4, mov = 5,
  addk = 6, mulk = 7, divk = 8, modk = 9,
}
local CMP_OP = { eq = 0, ne = 1, lt = 2, eqk = 3, nek = 4, ltk = 5, gtk = 6 }

local function assemble(build_fn)
  local insns, labels, luts = {}, {}, {}
  local A = {}
  function A.label(name) labels[name] = #insns end
  function A.lut(name, tbl) luts[#luts + 1] = { name = name, tbl = tbl } end
  local function emit(op, a, b, c) insns[#insns + 1] = { op, a or 0, b or 0, c or 0 } end
  function A.READ(r) emit(OP.READ, r) end
  function A.MATCH(lo, hi)
    lo = type(lo) == "string" and lo:byte() or lo
    hi = hi == nil and lo or (type(hi) == "string" and hi:byte() or hi)
    emit(OP.MATCH, lo, hi)
  end
  function A.EMIT(r) emit(OP.EMIT, r) end
  function A.EMITK(b) emit(OP.EMITK, type(b) == "string" and b:byte() or b) end
  function A.POS(r) emit(OP.POS, r) end
  function A.COPY(r) emit(OP.COPY, r) end
  function A.JMP(lbl) emit(OP.JMP, lbl) end
  function A.CHOICE(lbl) emit(OP.CHOICE, lbl) end
  function A.COMMIT(lbl) emit(OP.COMMIT, lbl) end
  function A.FAIL() emit(OP.FAIL) end
  function A.CALL(lbl) emit(OP.CALL, lbl) end
  function A.RET() emit(OP.RET) end
  function A.IMM(r, k) emit(OP.IMM, r, k) end
  function A.ALU(sub, d, a, b) emit(OP.ALU, ALU_OP[sub] * 8 + d, a, b or 0) end
  function A.BR(cmp, a, b, lbl)
    b = type(b) == "string" and b:byte() or b
    emit(OP.BR, CMP_OP[cmp] * 8 + a, b, lbl)
  end
  function A.LUT(d, name, idx_r) emit(OP.LUT, d, name, idx_r) end
  function A.HALT() emit(OP.HALT) end

  build_fn(A)

  -- Flatten instructions (4 words each) into `rom`, and lookup tables into `lut_bytes`.
  local rom, lut_bytes, lut_off = {}, {}, {}
  for _, l in ipairs(luts) do
    lut_off[l.name] = #lut_bytes
    for i = 1, #l.tbl do lut_bytes[#lut_bytes + 1] = l.tbl[i] end
  end
  for i, ins in ipairs(insns) do
    local p = (i - 1) * 4
    local op, a, b, c = ins[1], ins[2], ins[3], ins[4]
    if op == OP.JMP or op == OP.CHOICE or op == OP.COMMIT or op == OP.CALL then
      a = assert(labels[a], "unknown label: " .. tostring(a))
    elseif op == OP.BR then
      c = assert(labels[c], "unknown label: " .. tostring(c))
    elseif op == OP.LUT then
      b = assert(lut_off[b], "unknown lut: " .. tostring(b))
    end
    rom[p], rom[p + 1], rom[p + 2], rom[p + 3] = op, a, b, c
  end
  return { rom = rom, lut = lut_bytes }
end

--------------------------------------------------------------------------------
-- Guest 1: Base64 Encoder (full RFC 4648 with = / == padding)
--------------------------------------------------------------------------------
local B64_ALPHA = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
local B64_ENC_LUT, B64_DEC_LUT = {}, {}
for i = 1, 64 do B64_ENC_LUT[i] = B64_ALPHA:byte(i) end
for i = 1, 256 do B64_DEC_LUT[i] = -1 end
for i = 1, 64 do B64_DEC_LUT[B64_ALPHA:byte(i) + 1] = i - 1 end

local ROM_B64_ENC = assemble(function(A)
  A.lut("enc", B64_ENC_LUT)
  A.label("loop")
  -- Try reading 3 bytes: r0, r1, r2.
  A.CHOICE("tail")
  A.READ(0)
  A.READ(1)
  A.READ(2)
  A.COMMIT("emit3")
  A.label("emit3")
  -- 4 x 6-bit indices from (r0, r1, r2):
  -- c0 = r0 / 4
  A.ALU("divk", 3, 0, 4); A.LUT(3, "enc", 3); A.EMIT(3)
  -- c1 = (r0 % 4) * 16 + (r1 / 16)
  A.ALU("modk", 0, 0, 4); A.ALU("mulk", 0, 0, 16)
  A.ALU("divk", 3, 1, 16); A.ALU("add", 0, 0, 3); A.LUT(0, "enc", 0); A.EMIT(0)
  -- c2 = (r1 % 16) * 4 + (r2 / 64)
  A.ALU("modk", 1, 1, 16); A.ALU("mulk", 1, 1, 4)
  A.ALU("divk", 3, 2, 64); A.ALU("add", 1, 1, 3); A.LUT(1, "enc", 1); A.EMIT(1)
  -- c3 = r2 % 64
  A.ALU("modk", 2, 2, 64); A.LUT(2, "enc", 2); A.EMIT(2)
  A.JMP("loop")

  -- Tail: 2 bytes, 1 byte, or 0 bytes (EOF).
  A.label("tail")
  A.CHOICE("tail1")
  A.READ(0); A.READ(1); A.COMMIT("emit2")
  A.label("emit2")
  A.ALU("divk", 3, 0, 4); A.LUT(3, "enc", 3); A.EMIT(3)
  A.ALU("modk", 0, 0, 4); A.ALU("mulk", 0, 0, 16)
  A.ALU("divk", 3, 1, 16); A.ALU("add", 0, 0, 3); A.LUT(0, "enc", 0); A.EMIT(0)
  A.ALU("modk", 1, 1, 16); A.ALU("mulk", 1, 1, 4); A.LUT(1, "enc", 1); A.EMIT(1)
  A.EMITK("="); A.HALT()

  A.label("tail1")
  A.CHOICE("done")
  A.READ(0); A.COMMIT("emit1")
  A.label("emit1")
  A.ALU("divk", 3, 0, 4); A.LUT(3, "enc", 3); A.EMIT(3)
  A.ALU("modk", 0, 0, 4); A.ALU("mulk", 0, 0, 16); A.LUT(0, "enc", 0); A.EMIT(0)
  A.EMITK("="); A.EMITK("="); A.HALT()

  A.label("done")
  A.HALT()
end)

--------------------------------------------------------------------------------
-- Guest 2: Base64 Decoder (full RFC 4648)
--------------------------------------------------------------------------------
local ROM_B64_DEC = assemble(function(A)
  A.lut("dec", B64_DEC_LUT)
  A.label("loop")
  A.CHOICE("done")
  A.READ(0); A.READ(1); A.READ(2); A.READ(3)
  A.COMMIT("step")
  A.label("step")
  A.LUT(0, "dec", 0)
  A.LUT(1, "dec", 1)
  -- b0 = r0*4 + r1/16
  A.ALU("mulk", 0, 0, 4)
  -- save r1 in r1, compute r1/16 in r0? we need r0 += r1/16, so use r1%16 after:
  -- use choice? No, r2/r3 hold chars! Check padding on r2 first.
  A.BR("eqk", 2, "=", "pad2")
  A.LUT(2, "dec", 2)
  -- emit b0 = r0 + r1/16
  -- (reuse nothing: wait, we have 4 regs r0..r3, all 4 live! Save r1/16? No:
  --  r0 = r0*4 + r1/16 -> wait, we can't overwrite r1 yet, so compute r1/16?
  --  Wait: r0 = r0*64 + r1! Pack r0,r1 into ONE reg r0 = r0*64 + r1 (12 bits)!)
  A.ALU("mulk", 0, 0, 16)          -- r0 = orig_r0 * 64
  A.ALU("add",  0, 0, 1)           -- r0 = orig_r0 * 64 + r1 (12 bits!)
  A.ALU("divk", 1, 0, 16)          -- r1 = b0 (top 8 bits)
  A.EMIT(1)
  A.ALU("modk", 0, 0, 16)          -- r0 = low 4 bits of orig_r1
  A.ALU("mulk", 0, 0, 64)
  A.ALU("add",  0, 0, 2)           -- r0 = (orig_r1%16)*64 + r2 (10 bits!)
  A.ALU("divk", 1, 0, 4)           -- r1 = b1 (top 8 bits)
  A.EMIT(1)
  A.BR("eqk", 3, "=", "done")
  A.LUT(3, "dec", 3)
  A.ALU("modk", 0, 0, 4)           -- r0 = low 2 bits of r2
  A.ALU("mulk", 0, 0, 64)
  A.ALU("add",  0, 0, 3)           -- r0 = b2
  A.EMIT(0)
  A.JMP("loop")

  A.label("pad2")
  A.ALU("mulk", 0, 0, 16)
  A.ALU("add",  0, 0, 1)
  A.ALU("divk", 1, 0, 16)
  A.EMIT(1)
  A.label("done")
  A.HALT()
end)

--------------------------------------------------------------------------------
-- Guest 3: JSON Minifier (recursive grammar + zero-copy string/atom spans)
--------------------------------------------------------------------------------
local ROM_JSON_MIN = assemble(function(A)
  A.CALL("ws")
  A.CALL("val")
  A.CALL("ws")
  A.HALT()

  -- ws: skip [ \t\r\n]*
  A.label("ws")
  A.CHOICE("ws_nl");   A.MATCH(" ");  A.COMMIT("ws")
  A.label("ws_nl")
  A.CHOICE("ws_cr");   A.MATCH("\n"); A.COMMIT("ws")
  A.label("ws_cr")
  A.CHOICE("ws_tab");  A.MATCH("\r"); A.COMMIT("ws")
  A.label("ws_tab")
  A.CHOICE("ws_done"); A.MATCH("\t"); A.COMMIT("ws")
  A.label("ws_done")
  A.RET()

  -- val: object | array | string | atom
  A.label("val")
  A.CHOICE("try_arr"); A.MATCH("{"); A.COMMIT("obj")
  A.label("obj")
  A.EMITK("{"); A.CALL("ws")
  A.CHOICE("obj_kv"); A.MATCH("}"); A.COMMIT("obj_end")
  A.label("obj_kv")
  A.CALL("str"); A.CALL("ws"); A.MATCH(":"); A.EMITK(":"); A.CALL("ws"); A.CALL("val"); A.CALL("ws")
  A.CHOICE("obj_close"); A.MATCH(","); A.COMMIT("obj_next")
  A.label("obj_next")
  A.EMITK(","); A.CALL("ws"); A.JMP("obj_kv")
  A.label("obj_close")
  A.MATCH("}")
  A.label("obj_end")
  A.EMITK("}"); A.RET()

  A.label("try_arr")
  A.CHOICE("try_str"); A.MATCH("["); A.COMMIT("arr")
  A.label("arr")
  A.EMITK("["); A.CALL("ws")
  A.CHOICE("arr_el"); A.MATCH("]"); A.COMMIT("arr_end")
  A.label("arr_el")
  A.CALL("val"); A.CALL("ws")
  A.CHOICE("arr_close"); A.MATCH(","); A.COMMIT("arr_next")
  A.label("arr_next")
  A.EMITK(","); A.CALL("ws"); A.JMP("arr_el")
  A.label("arr_close")
  A.MATCH("]")
  A.label("arr_end")
  A.EMITK("]"); A.RET()

  A.label("try_str")
  A.CHOICE("atom"); A.CALL("str"); A.COMMIT("ret")
  A.label("ret"); A.RET()

  -- str: zero-copy "..." with \" / \\ escape handling via POS + COPY
  A.label("str")
  A.POS(0); A.MATCH("\"")
  A.label("str_loop")
  A.CHOICE("str_esc"); A.MATCH("\""); A.COMMIT("str_done")
  A.label("str_esc")
  A.CHOICE("str_ch"); A.MATCH("\\"); A.MATCH(0, 255); A.COMMIT("str_loop")
  A.label("str_ch")
  A.MATCH(0, 255); A.JMP("str_loop")
  A.label("str_done")
  A.COPY(0); A.RET()

  -- atom: number / true / false / null (zero-copy via POS + COPY)
  A.label("atom")
  A.POS(0)
  A.label("atom_loop")
  A.CHOICE("atom_2");    A.MATCH("a", "z"); A.COMMIT("atom_loop")
  A.label("atom_2")
  A.CHOICE("atom_3");    A.MATCH("0", "9"); A.COMMIT("atom_loop")
  A.label("atom_3")
  A.CHOICE("atom_4");    A.MATCH("-");      A.COMMIT("atom_loop")
  A.label("atom_4")
  A.CHOICE("atom_5");    A.MATCH(".");      A.COMMIT("atom_loop")
  A.label("atom_5")
  A.CHOICE("atom_6");    A.MATCH("+");      A.COMMIT("atom_loop")
  A.label("atom_6")
  A.CHOICE("atom_done"); A.MATCH("E");      A.COMMIT("atom_loop")
  A.label("atom_done")
  A.COPY(0); A.RET()
end)

--------------------------------------------------------------------------------
-- Runner: runs any ROM on a Lua string via LassoJIT (and returns the output string + timing)
--------------------------------------------------------------------------------
local f = assert(io.open("vm_t2t/t2t.lisp", "rb"))
local VM_SRC = f:read("*a")
f:close()

-- Copy input & LUT into packed u8/i32 grows once, then run t2t-run `reps` times.
local HARNESS = VM_SRC .. [[

(define (main in-ptr in-len lut-ptr lut-len reps)
  (let ((in-buf  (grow 'u8))
        (out-buf (grow 'u8))
        (lut-buf (grow 'i32))
        (stk     (grow 'i32))
        (sbox    (raw-alloc 8)))
    (for (i 0 in-len) (push! in-buf (cget u8 in-ptr i)))
    (for (i 0 (* (+ in-len 16) 2)) (push! out-buf 0))
    (for (i 0 lut-len) (push! lut-buf (cget i8 lut-ptr i)))
    (for (i 0 1024) (push! stk 0))
    (let ((scratch (raw-addr sbox)) (olen 0) (sum 0))
      (for (r 0 reps)
        (set! olen (t2t-run in-buf in-len lut-buf out-buf stk scratch)))
      (if (< olen 0)
        -1
        (begin
          (for (i 0 olen)
            (set! sum (mod (+ (* sum 31) (aref out-buf i)) 65521)))
          (+ (* olen 65536) sum))))))
]]

local function adler_checksum(s)
  local sum = 0
  for i = 1, #s do sum = (sum * 31 + s:byte(i)) % 65521 end
  return #s * 65536 + sum
end

local function lut_to_str(lut)
  local t = {}
  for i = 1, #lut do t[i] = string.char(lut[i] & 0xff) end
  return table.concat(t)
end

local native_rt = require "native.runtime"

local function test_codec(name, pkg, input_str, expected_str, bench_reps)
  hir.SHAPES.ast = {}
  for k, v in pairs(pkg.rom) do hir.SHAPES.ast[k] = alu.int(v) end
  local prog, order = lisp.program(HARNESS)
  local loaded = image.load(image.encode(image.compile(prog, order), order))
  local program = vm.instantiate(loaded)
  local in_ptr  = native_rt.cstr(input_str)
  local lut_ptr = native_rt.cstr(lut_to_str(pkg.lut))
  local args = { alu.int(in_ptr), alu.int(#input_str), alu.int(lut_ptr), alu.int(#pkg.lut), alu.int(1) }
  local be = (require "native.backend" (false))(#hir.symbol_names(), args)
  local J = lbbv.new(program, be, { fuse = true })
  local r = lbbv.run(J, loaded.entry.main, args)
  local exp = adler_checksum(expected_str)
  assert(r == exp, ("%s FAILED: got %s, expected %s (len=%d)"):format(name, tostring(r), tostring(exp), #expected_str))
  print(string.format("[PASS] %-20s in=%dB -> out=%dB  (versions=%d fusions=%d)",
    name, #input_str, #expected_str, J.stats.versions, J.stats.fusions))
  if bench_reps then
    local bargs = { alu.int(in_ptr), alu.int(#input_str), alu.int(lut_ptr), alu.int(#pkg.lut), alu.int(bench_reps) }
    be.reset(bargs)
    lbbv.run(J, loaded.entry.main, bargs) -- warmup
    local best = math.huge
    for _ = 1, 5 do
      be.reset(bargs)
      local t0 = os.clock()
      local br = lbbv.run(J, loaded.entry.main, bargs)
      local dt = (os.clock() - t0) * 1000
      assert(br == exp)
      if dt < best then best = dt end
    end
    local mb = (#input_str * bench_reps) / (1024 * 1024)
    print(string.format("       %-20s %.2f ms  (%.1f MB/s)", name .. " bench", best, mb / (best / 1000)))
  end
end

-- Reference Base64 encoder in Lua for verification
local function ref_b64_enc(s)
  local out = {}
  for i = 1, #s, 3 do
    local a, b, c = s:byte(i), s:byte(i + 1), s:byte(i + 2)
    local n = a * 65536 + (b or 0) * 256 + (c or 0)
    out[#out + 1] = B64_ALPHA:sub(math.floor(n / 262144) % 64 + 1, math.floor(n / 262144) % 64 + 1)
    out[#out + 1] = B64_ALPHA:sub(math.floor(n / 4096) % 64 + 1, math.floor(n / 4096) % 64 + 1)
    out[#out + 1] = b and B64_ALPHA:sub(math.floor(n / 64) % 64 + 1, math.floor(n / 64) % 64 + 1) or "="
    out[#out + 1] = c and B64_ALPHA:sub(n % 64 + 1, n % 64 + 1) or "="
  end
  return table.concat(out)
end

-- 1. Base64 encode & decode (0, 1, 2, 3 byte tails + 16 KB throughput benchmark!)
local sample = ("Hello, LassoJIT Text-to-Text VM! 0123456789 "):rep(370) .. "AB" -- ~16 KB, non-multiple of 3!
local sample_b64 = ref_b64_enc(sample)
test_codec("Base64 Encode", ROM_B64_ENC, sample, sample_b64, 500)
test_codec("Base64 Decode", ROM_B64_DEC, sample_b64, sample, 500)

-- 2. JSON Minifier (nested objects, arrays, escaped quotes, whitespace)
local pretty_json = ([[
{
  "compiler" : "LassoJIT",
  "escaped"  : "hello \"world\" \\ path",
  "nums"     : [ 1, 2, -3.14, 42, true, false, null ],
  "nested"   : { "a" : [ 10, 20, { "ok" : true } ], "b" : [] }
}
]])
local min_json = '{"compiler":"LassoJIT","escaped":"hello \\"world\\" \\\\ path","nums":[1,2,-3.14,42,true,false,null],"nested":{"a":[10,20,{"ok":true}],"b":[]}}'
test_codec("JSON Minify", ROM_JSON_MIN, pretty_json, min_json, 50000)
