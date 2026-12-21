-- Assembler, test harness, and benchmark for the Stack-Addressed Text-to-Text VM (vm_t2t/stack.lisp).
local hir       = require "hir"
local vm        = require "vm"
local image     = require "image"
local lbbv      = require "lbbv"
local alu       = require "alu"
local lisp      = require "lisp"
local native_rt = require "native.runtime"

local OP = {
  READ = 0, MATCH = 1, EMIT = 2, EMITK = 3, POS = 4, COPY = 5,
  STK = 6, PUSH = 7, JMP = 8, CHOICE = 9, COMMIT = 10, FAIL = 11,
  CALL = 12, RET = 13, ALU = 14, JNZ = 15, LUT = 16, HALT = 17,
}
local STK_OP = { dup = 0, drop = 1, swap = 2, over = 3, rot = 4 }
local ALU_OP = { add = 0, sub = 1, mul = 2, div = 3, mod = 4, eq = 5, ne = 6, lt = 7 }

local function assemble(build_fn)
  local insns, labels, luts = {}, {}, {}
  local A = {}
  function A.label(name) labels[name] = #insns end
  function A.lut(name, tbl) luts[#luts + 1] = { name = name, tbl = tbl } end
  local function emit(op, arg) insns[#insns + 1] = { op, arg or 0 } end
  function A.READ() emit(OP.READ) end
  function A.MATCH(lo, hi)
    lo = type(lo) == "string" and lo:byte() or lo
    hi = hi == nil and lo or (type(hi) == "string" and hi:byte() or hi)
    emit(OP.MATCH, lo * 256 + hi)
  end
  function A.EMIT() emit(OP.EMIT) end
  function A.EMITK(b) emit(OP.EMITK, type(b) == "string" and b:byte() or b) end
  function A.POS() emit(OP.POS) end
  function A.COPY() emit(OP.COPY) end
  for k, v in pairs(STK_OP) do A[k:upper()] = function() emit(OP.STK, v) end end
  function A.PUSH(k) emit(OP.PUSH, type(k) == "string" and k:byte() or k) end
  function A.JMP(lbl) emit(OP.JMP, lbl) end
  function A.CHOICE(lbl) emit(OP.CHOICE, lbl) end
  function A.COMMIT(lbl) emit(OP.COMMIT, lbl) end
  function A.FAIL() emit(OP.FAIL) end
  function A.CALL(lbl) emit(OP.CALL, lbl) end
  function A.RET() emit(OP.RET) end
  for k, v in pairs(ALU_OP) do A[k:upper()] = function() emit(OP.ALU, v) end end
  function A.JNZ(lbl) emit(OP.JNZ, lbl) end
  function A.LUT(name) emit(OP.LUT, name) end
  function A.HALT() emit(OP.HALT) end

  build_fn(A)

  local rom, lut_bytes, lut_off = {}, {}, {}
  for _, l in ipairs(luts) do
    lut_off[l.name] = #lut_bytes
    for i = 1, #l.tbl do lut_bytes[#lut_bytes + 1] = l.tbl[i] end
  end
  for i, ins in ipairs(insns) do
    local p, op, arg = (i - 1) * 2, ins[1], ins[2]
    if op == OP.JMP or op == OP.CHOICE or op == OP.COMMIT or op == OP.CALL or op == OP.JNZ then
      arg = assert(labels[arg], "unknown label: " .. tostring(arg))
    elseif op == OP.LUT then
      arg = assert(lut_off[arg], "unknown lut: " .. tostring(arg))
    end
    rom[p], rom[p + 1] = op, arg
  end
  return { rom = rom, lut = lut_bytes, ninsns = #insns }
end

local B64_ALPHA = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
local B64_ENC_LUT, B64_DEC_LUT = {}, {}
for i = 1, 64 do B64_ENC_LUT[i] = B64_ALPHA:byte(i) end
for i = 1, 256 do B64_DEC_LUT[i] = -1 end
for i = 1, 64 do B64_DEC_LUT[B64_ALPHA:byte(i) + 1] = i - 1 end

--------------------------------------------------------------------------------
-- Guest 1: Base64 Encoder (stack-addressed: pack 3 bytes -> 24-bit int, emit 4 chars!)
--------------------------------------------------------------------------------
local ROM_B64_ENC = assemble(function(A)
  A.lut("enc", B64_ENC_LUT)
  A.label("loop")
  A.CHOICE("tail")
  -- Pack (b0 << 16) + (b1 << 8) + b2 onto top of stack!
  A.READ(); A.PUSH(65536); A.MUL()
  A.READ(); A.PUSH(256);   A.MUL(); A.ADD()
  A.READ(); A.ADD()
  A.COMMIT("emit3")
  A.label("emit3")
  -- Emit 4 x 6-bit chars from 24-bit word on TOS:
  A.DUP(); A.PUSH(262144); A.DIV(); A.LUT("enc"); A.EMIT()
  A.DUP(); A.PUSH(4096);   A.DIV(); A.PUSH(64); A.MOD(); A.LUT("enc"); A.EMIT()
  A.DUP(); A.PUSH(64);     A.DIV(); A.PUSH(64); A.MOD(); A.LUT("enc"); A.EMIT()
           A.PUSH(64);     A.MOD(); A.LUT("enc"); A.EMIT()
  A.JMP("loop")

  A.label("tail")
  A.CHOICE("tail1")
  A.READ(); A.PUSH(256); A.MUL(); A.READ(); A.ADD(); A.COMMIT("emit2")
  A.label("emit2")
  A.DUP(); A.PUSH(1024); A.DIV(); A.LUT("enc"); A.EMIT()
  A.DUP(); A.PUSH(16);   A.DIV(); A.PUSH(64); A.MOD(); A.LUT("enc"); A.EMIT()
           A.PUSH(16);   A.MOD(); A.PUSH(4); A.MUL(); A.LUT("enc"); A.EMIT()
  A.EMITK("="); A.HALT()

  A.label("tail1")
  A.CHOICE("done")
  A.READ(); A.COMMIT("emit1")
  A.label("emit1")
  A.DUP(); A.PUSH(4); A.DIV(); A.LUT("enc"); A.EMIT()
           A.PUSH(4); A.MOD(); A.PUSH(16); A.MUL(); A.LUT("enc"); A.EMIT()
  A.EMITK("="); A.EMITK("="); A.HALT()

  A.label("done")
  A.HALT()
end)

--------------------------------------------------------------------------------
-- Guest 2: Base64 Decoder (stack-addressed: clean 12-bit / 10-bit / 8-bit pipeline!)
--------------------------------------------------------------------------------
local ROM_B64_DEC = assemble(function(A)
  A.lut("dec", B64_DEC_LUT)
  A.label("loop")
  A.CHOICE("done")
  -- Stack: ( c0*64 + c1 )
  A.READ(); A.LUT("dec"); A.PUSH(64); A.MUL()
  A.READ(); A.LUT("dec"); A.ADD()
  A.READ(); A.READ()
  A.COMMIT("step")
  A.label("step")
  -- Stack: ( v12 c2 c3 )
  A.SWAP()                            -- ( v12 c3 c2 )
  A.DUP(); A.PUSH("="); A.EQ(); A.JNZ("pad2")
  A.LUT("dec")                        -- ( v12 c3 d2 )
  A.ROT()                             -- ( c3 d2 v12 )
  A.DUP(); A.PUSH(16); A.DIV(); A.EMIT() -- emit b0
  A.PUSH(16); A.MOD(); A.PUSH(64); A.MUL() -- ( c3 d2 lo4<<6 )
  A.ADD()                             -- ( c3 v10 )
  A.DUP(); A.PUSH(4); A.DIV(); A.EMIT() -- emit b1
  A.SWAP()                            -- ( v10 c3 )
  A.DUP(); A.PUSH("="); A.EQ(); A.JNZ("pad1")
  A.LUT("dec")                        -- ( v10 d3 )
  A.SWAP(); A.PUSH(4); A.MOD(); A.PUSH(64); A.MUL()
  A.ADD(); A.EMIT()                   -- emit b2
  A.JMP("loop")

  A.label("pad2")
  A.DROP(); A.DROP()                  -- ( v12 )
  A.PUSH(16); A.DIV(); A.EMIT()
  A.JMP("done")

  A.label("pad1")
  A.DROP(); A.DROP()
  A.label("done")
  A.HALT()
end)

--------------------------------------------------------------------------------
-- Guest 3: JSON Minifier (zero registers! purely stack + POS/COPY + CALL/RET!)
--------------------------------------------------------------------------------
local ROM_JSON_MIN = assemble(function(A)
  A.CALL("ws"); A.CALL("val"); A.CALL("ws"); A.HALT()

  A.label("ws")
  A.CHOICE("ws_nl");   A.MATCH(" ");  A.COMMIT("ws")
  A.label("ws_nl")
  A.CHOICE("ws_cr");   A.MATCH("\n"); A.COMMIT("ws")
  A.label("ws_cr")
  A.CHOICE("ws_tab");  A.MATCH("\r"); A.COMMIT("ws")
  A.label("ws_tab")
  A.CHOICE("ws_done"); A.MATCH("\t"); A.COMMIT("ws")
  A.label("ws_done"); A.RET()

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
  A.label("obj_close"); A.MATCH("}")
  A.label("obj_end"); A.EMITK("}"); A.RET()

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
  A.label("arr_close"); A.MATCH("]")
  A.label("arr_end"); A.EMITK("]"); A.RET()

  A.label("try_str")
  A.CHOICE("atom"); A.CALL("str"); A.COMMIT("ret")
  A.label("ret"); A.RET()

  A.label("str")
  A.POS(); A.MATCH("\"")
  A.label("str_loop")
  A.CHOICE("str_esc"); A.MATCH("\""); A.COMMIT("str_done")
  A.label("str_esc")
  A.CHOICE("str_ch"); A.MATCH("\\"); A.MATCH(0, 255); A.COMMIT("str_loop")
  A.label("str_ch")
  A.MATCH(0, 255); A.JMP("str_loop")
  A.label("str_done"); A.COPY(); A.RET()

  A.label("atom")
  A.POS()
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
  A.label("atom_done"); A.COPY(); A.RET()
end)

--------------------------------------------------------------------------------
-- Runner & Benchmark
--------------------------------------------------------------------------------
local f = assert(io.open("vm_t2t/stack.lisp", "rb"))
local VM_SRC = f:read("*a")
f:close()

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
    (for (i 0 1280) (push! stk 0))
    (let ((scratch (raw-addr sbox)) (olen 0) (sum 0))
      (for (r 0 reps)
        (set! olen (t2t-stack in-buf in-len lut-buf out-buf stk scratch)))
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
  print(string.format("[PASS] %-20s %2d insns  in=%dB -> out=%dB  (versions=%d fusions=%d)",
    name, pkg.ninsns, #input_str, #expected_str, J.stats.versions, J.stats.fusions))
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

local sample = ("Hello, LassoJIT Text-to-Text VM! 0123456789 "):rep(370) .. "AB"
local sample_b64 = ref_b64_enc(sample)
test_codec("Base64 Encode", ROM_B64_ENC, sample, sample_b64, 500)
test_codec("Base64 Decode", ROM_B64_DEC, sample_b64, sample, 500)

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
