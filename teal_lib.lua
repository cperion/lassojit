-- Shared HIR helper builders for TealJIT: strings, typed array pushes, and open-addressed {K:V} maps.
-- Reused across modules compiled by teal.lua; every helper emits expanded primitive HIR so it gets
-- escape analysis (S0/S1), PE, TBAA, and AVX2 automatically.
local alu = require "alu"
local hir = require "hir"

local lib = {}

local TAG, KIND, META, LEN = hir.TAG, hir.KIND, hir.META, hir.LEN
local GROW_CAP, GROW_BUF = hir.GROW_CAP, hir.GROW_BUF
local G_STR = hir.G_STR

-- Map header layout (Box(TABLE), 6 slots, negative TBAA SHAPE ID).
lib.MAP_COUNT  = 0
lib.MAP_USED   = 1
lib.MAP_CAP    = 2
lib.MAP_STATES = 3   -- RAW u8[]: 0 = empty, 1 = occupied, 2 = tombstone
lib.MAP_KEYS   = 4   -- RAW i32[] / f64[] (cap+1 for bit-hash scratch) / ARRAY Val[]
lib.MAP_VALS   = 5   -- RAW f64[] / i32[] / u8[] / ARRAY Val[]
lib.MAP_SLOTS  = 6

-- Strict Teal 0.25 prelude for typed C FFI, injected into env.globals by teal.lua.
lib.FFI_PRELUDE = [[
global interface CStruct end
global interface CPtr end
global record Ptr<T> is {T}, CPtr end
global record CStr is {integer}, CPtr end
global record CLib end
global record FfiOpts
   noescape: boolean
end
global record ffi
   type i8 = integer
   type u8 = integer
   type i16 = integer
   type u16 = integer
   type i32 = integer
   type u32 = integer
   type i64 = integer
   type u64 = integer
   type f32 = number
   type f64 = number
   type cbool = boolean
   type cptr = CPtr
   null: CPtr
   C: CLib
   load: function(string): CLib
   bind: function<F>(CLib, string, string, opts?: FfiOpts): F
   data: function<T>({T}): Ptr<T>
   data: function(string): CStr
   cstr: function(string): CStr
   string: function(CPtr, len?: integer): string
   sizeof: function<T>(T): integer
   sizeof: function(string): integer
   offsetof: function<T>(T, string): integer
   addr: function(CStruct): CPtr
   new: function<T>(T): T
   malloc: function(integer): Ptr<any>
   free: function(CPtr)
   copy: function(CPtr, CPtr, integer)
   fill: function(CPtr, integer, integer)
   cast: function<T>(CPtr, T): T
   ptr_add: function<T>(Ptr<T>, integer): Ptr<T>
end
]]

function lib.fnv1a_32(s)
  local h = 0x811c9dc5
  for i = 1, #s do
    h = ((h ~ s:byte(i)) * 0x01000193) & 0xffffffff
  end
  if h >= 0x80000000 then return h - 0x100000000 end
  return h
end

local function add_input(inp, x, tag)
  if type(x) == "string" and tag then
    inp = inp or {}
    inp[x] = { tag = tag }
  end
  return inp
end

local function is_const(x) return alu.is(x) end

local function make_builder()
  local hbody, out_stack, ntmp = {}, {}, 0
  local function emit(s) hbody[#hbody + 1] = s end
  local function nested(fn)
    out_stack[#out_stack + 1] = hbody
    hbody = {}
    fn()
    local b = hbody
    hbody = out_stack[#out_stack]
    out_stack[#out_stack] = nil
    return b
  end
  local function temp() ntmp = ntmp + 1; return "_t" .. ntmp end
  local function with_int(val, tc, fn)
    if (is_const(val) and alu.kind(val) == "int") or tc == "sure_int" then return fn() end
    local k, c = temp(), temp()
    emit { "tag", k, val }
    emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
    emit { "if", c, nested(fn), { { "halt", hir.ERR_TYPE } }, inputs = { [c] = { tag = hir.INT } } }
  end
  return hbody, emit, nested, temp, with_int
end

function lib.emit_grow_header_with(emit, dst, gk, len, cap, buf)
  local li = type(len) == "string" and { [len] = { tag = hir.INT } } or nil
  local ci = type(cap) == "string" and { [cap] = { tag = hir.INT } } or nil
  emit { "alloc", dst, 2 }
  emit { "store", dst, TAG, hir.GROW }
  emit { "store", dst, KIND, gk }
  emit { "store", dst, META, 0 }
  emit { "store", dst, LEN, len, inputs = li }
  emit { "store", dst, GROW_CAP, cap, inputs = ci }
  emit { "store", dst, GROW_BUF, buf }
end

function lib.byte_off_with(emit, temp, idx, sz)
  if sz == 1 then return idx end
  local o = temp()
  emit { "bin", "mul", o, idx, sz, inputs = add_input(nil, idx, hir.INT) }
  return o
end

function lib.emit_raw_store_with(emit, ctype, buf, off, val)
  local inp = add_input(nil, buf, hir.RAW)
  inp = add_input(inp, off, hir.INT)
  inp = add_input(inp, val, ctype == "f64" and hir.FLOAT or hir.INT)
  emit { "rstore", ctype, buf, off, val, inputs = inp }
end

function lib.emit_push_with(emit, nested, temp, with_int, arr, sp, val, vtc)
  local function do_push()
    local l, p, b, c = temp(), temp(), temp(), temp()
    emit { "load", l, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
    emit { "load", p, arr, GROW_CAP, kind = hir.INT, inputs = add_input(nil, arr, hir.GROW) }
    emit { "load", b, arr, GROW_BUF, inputs = add_input(nil, arr, hir.GROW) }
    emit { "bin", "eq", c, l, p, inputs = { [l] = { tag = hir.INT }, [p] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      local nc, nb = temp(), temp()
      emit { "bin", "eq", c, p, 0, inputs = { [p] = { tag = hir.INT } } }
      if sp.ctype then
        local sz = sp.sz
        emit { "if", c,
          nested(function()
            emit { "const", nc, 8 }
            emit { "ralloc", nb, 8 * sz }
          end),
          nested(function()
            emit { "bin", "mul", nc, p, 2, inputs = { [p] = { tag = hir.INT } } }
            with_int(nc, "int", function()
              local bs = nc
              if sz ~= 1 then
                bs = temp()
                emit { "bin", "mul", bs, nc, sz, inputs = { [nc] = { tag = hir.INT } } }
              end
              emit { "ralloc", nb, bs, inputs = { [bs] = { tag = hir.INT } } }
            end)
          end),
          inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "lt", c, 0, l, inputs = { [l] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local bl, da, sa, r = temp(), temp(), temp(), temp()
          bl = lib.byte_off_with(emit, temp, l, sz)
          emit { "addr", da, nb }
          emit { "addr", sa, b }
          emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, bl }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      else
        emit { "if", c,
          { { "const", nc, 8 } },
          { { "bin", "mul", nc, p, 2, inputs = { [p] = { tag = hir.INT } } } },
          inputs = { [c] = { tag = hir.INT } } }
        emit { "alloc", nb, nc }
        local j, w = temp(), temp()
        emit { "const", j, 0 }
        emit { "loop", nested(function()
          emit { "bin", "lt", c, j, l, inputs = { [j] = { tag = hir.INT }, [l] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "load", w, b, j }
            emit { "store", nb, j, w }
            emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
            with_int(j, "int", function() end)
          end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
        end) }
      end
      emit { "store", arr, GROW_CAP, nc }
      emit { "store", arr, GROW_BUF, nb }
      emit { "mov", b, nb }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    if sp.ctype then
      local off = lib.byte_off_with(emit, temp, l, sp.sz)
      lib.emit_raw_store_with(emit, sp.ctype, b, off, val)
    else
      emit { "store", b, l, val }
    end
    emit { "bin", "add", l, l, 1, inputs = { [l] = { tag = hir.INT } } }
    emit { "store", arr, LEN, l }
  end
  if sp.req == hir.INT then with_int(val, vtc, do_push) else do_push() end
end

local function register(ctx, hname, params, body, scalar_params, returns_scalar, returns_scalars)
  ctx.prog[hname] = { params = params, body = body, scalar_params = scalar_params or {},
                      returns_scalar = returns_scalar == true,
                      returns_scalars = returns_scalars, expanded = true }
  ctx.order[#ctx.order + 1] = hname
  return hname
end

function lib.get_streq_helper(ctx)
  local hname = "__tl_streq"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local c, la, lb, ha, hb, ba, bb, j, xa, xb = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "bin", "eq", c, "a", "b", inputs = { a = { tag = hir.GROW }, b = { tag = hir.GROW } } }
  emit { "if", c, { { "ret", 1 } }, nested(function()
    emit { "load", la, "a", LEN, inputs = { a = { tag = hir.GROW } } }
    emit { "load", lb, "b", LEN, inputs = { b = { tag = hir.GROW } } }
    emit { "bin", "eq", c, la, lb, inputs = { [la] = { tag = hir.INT }, [lb] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", ha, "a", GROW_CAP, kind = hir.INT, inputs = { a = { tag = hir.GROW } } }
      emit { "load", hb, "b", GROW_CAP, kind = hir.INT, inputs = { b = { tag = hir.GROW } } }
      emit { "bin", "eq", c, ha, hb, inputs = { [ha] = { tag = hir.INT }, [hb] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", ba, "a", GROW_BUF, kind = hir.RAW, inputs = { a = { tag = hir.GROW } } }
        emit { "load", bb, "b", GROW_BUF, kind = hir.RAW, inputs = { b = { tag = hir.GROW } } }
        emit { "const", j, 0 }
        emit { "loop", nested(function()
          emit { "bin", "lt", c, j, la, inputs = { [j] = { tag = hir.INT }, [la] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "rload", xa, "u8", ba, j, inputs = { [ba] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
            emit { "rload", xb, "u8", bb, j, inputs = { [bb] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
            emit { "bin", "ne", c, xa, xb, inputs = { [xa] = { tag = hir.INT }, [xb] = { tag = hir.INT } } }
            emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
            emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
          end), { { "ret", 1 } }, inputs = { [c] = { tag = hir.INT } } }
        end) }
      end), { { "ret", 0 } }, inputs = { [c] = { tag = hir.INT } } }
    end), { { "ret", 0 } }, inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", 0 }
  return register(ctx, hname, { "a", "b" }, hbody, {}, true)
end

function lib.get_strcmp_helper(ctx)
  local hname = "__tl_strcmp"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local la, lb, lim, ba, bb, j, xa, xb, c = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", la, "a", LEN, inputs = { a = { tag = hir.GROW } } }
  emit { "load", lb, "b", LEN, inputs = { b = { tag = hir.GROW } } }
  emit { "bin", "lt", c, la, lb, inputs = { [la] = { tag = hir.INT }, [lb] = { tag = hir.INT } } }
  emit { "if", c, { { "mov", lim, la } }, { { "mov", lim, lb } }, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", ba, "a", GROW_BUF, kind = hir.RAW, inputs = { a = { tag = hir.GROW } } }
  emit { "load", bb, "b", GROW_BUF, kind = hir.RAW, inputs = { b = { tag = hir.GROW } } }
  emit { "const", j, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, j, lim, inputs = { [j] = { tag = hir.INT }, [lim] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "rload", xa, "u8", ba, j, inputs = { [ba] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
      emit { "rload", xb, "u8", bb, j, inputs = { [bb] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
      emit { "bin", "lt", c, xa, xb, inputs = { [xa] = { tag = hir.INT }, [xb] = { tag = hir.INT } } }
      emit { "if", c, { { "ret", -1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "lt", c, xb, xa, inputs = { [xb] = { tag = hir.INT }, [xa] = { tag = hir.INT } } }
      emit { "if", c, { { "ret", 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "bin", "lt", c, la, lb, inputs = { [la] = { tag = hir.INT }, [lb] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", -1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, lb, la, inputs = { [lb] = { tag = hir.INT }, [la] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", 1 } }, { { "ret", 0 } }, inputs = { [c] = { tag = hir.INT } } }
  return register(ctx, hname, { "a", "b" }, hbody, {}, true)
end

function lib.get_push_helper(ctx, sp)
  local tag = sp.ctype or "val"
  local hname = "__tl_push_" .. tag
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp, with_int = make_builder()
  local vtc = sp.ctype == "f64" and "float" or (sp.ctype and "int" or "other")
  lib.emit_push_with(emit, nested, temp, with_int, "arr", sp, "val", vtc)
  emit { "ret", 0 }
  return register(ctx, hname, { "arr", "val" }, hbody, sp.ctype and { [2] = true } or {}, true)
end

---------------------------------------------------------------------------------------------------------
-- Open-addressed {K:V} maps over typed GROW/RAW/ARRAY buffers
---------------------------------------------------------------------------------------------------------
local MAP_COUNT, MAP_USED, MAP_CAP = lib.MAP_COUNT, lib.MAP_USED, lib.MAP_CAP
local MAP_STATES, MAP_KEYS, MAP_VALS = lib.MAP_STATES, lib.MAP_KEYS, lib.MAP_VALS

local function alloc_map_bufs(emit, temp, kspec, vspec, cap)
  local states, keys, vals = temp(), temp(), temp()
  emit { "ralloc", states, cap, inputs = { [cap] = { tag = hir.INT } } }
  if kspec == "i32" then
    local kb = lib.byte_off_with(emit, temp, cap, 4)
    emit { "ralloc", keys, kb, inputs = { [kb] = { tag = hir.INT } } }
  elseif kspec == "f64" then
    local c1 = temp()
    emit { "bin", "add", c1, cap, 1, inputs = { [cap] = { tag = hir.INT } } }
    local kb = lib.byte_off_with(emit, temp, c1, 8)
    emit { "ralloc", keys, kb, inputs = { [kb] = { tag = hir.INT } } }
  else
    emit { "alloc", keys, cap, inputs = { [cap] = { tag = hir.INT } } }
  end
  if vspec == "f64" then
    local vb = lib.byte_off_with(emit, temp, cap, 8)
    emit { "ralloc", vals, vb, inputs = { [vb] = { tag = hir.INT } } }
  elseif vspec == "i32" then
    local vb = lib.byte_off_with(emit, temp, cap, 4)
    emit { "ralloc", vals, vb, inputs = { [vb] = { tag = hir.INT } } }
  elseif vspec == "u8" then
    emit { "ralloc", vals, cap, inputs = { [cap] = { tag = hir.INT } } }
  else
    emit { "alloc", vals, cap, inputs = { [cap] = { tag = hir.INT } } }
  end
  return states, keys, vals
end

local function emit_key_hash(emit, nested, temp, kspec, key, keys_buf, cap, mask)
  local h = temp()
  if kspec == "i32" then
    local s = temp()
    emit { "bin", "shr", s, key, 16, inputs = { [key] = { tag = hir.INT } } }
    emit { "bin", "bxor", h, key, s, inputs = { [key] = { tag = hir.INT }, [s] = { tag = hir.INT } } }
    emit { "bin", "band", h, h, mask, inputs = { [h] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
  elseif kspec == "f64" then
    -- Normalize -0.0 -> +0.0 and hash the 64-bit IEEE representation via scratch slot keys_buf[cap].
    local nk, off0, off1, lo, hi, c = temp(), temp(), temp(), temp(), temp(), temp()
    emit { "bin", "eq", c, key, alu.float(0.0), inputs = { [key] = { tag = hir.FLOAT } } }
    emit { "if", c, { { "const", nk, alu.float(0.0) } }, { { "mov", nk, key } }, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "mul", off0, cap, 8, inputs = { [cap] = { tag = hir.INT } } }
    emit { "bin", "add", off1, off0, 4, inputs = { [off0] = { tag = hir.INT } } }
    emit { "rstore", "f64", keys_buf, off0, nk, inputs = { [keys_buf] = { tag = hir.RAW }, [off0] = { tag = hir.INT }, [nk] = { tag = hir.FLOAT } } }
    emit { "rload", lo, "i32", keys_buf, off0, inputs = { [keys_buf] = { tag = hir.RAW }, [off0] = { tag = hir.INT } } }
    emit { "rload", hi, "i32", keys_buf, off1, inputs = { [keys_buf] = { tag = hir.RAW }, [off1] = { tag = hir.INT } } }
    emit { "bin", "bxor", h, lo, hi, inputs = { [lo] = { tag = hir.INT }, [hi] = { tag = hir.INT } } }
    emit { "bin", "band", h, h, mask, inputs = { [h] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
  elseif kspec == "str" then
    local kh = temp()
    emit { "load", kh, key, GROW_CAP, kind = hir.INT, inputs = { [key] = { tag = hir.GROW } } }
    emit { "bin", "band", h, kh, mask, inputs = { [kh] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
  else
    local tk, c = temp(), temp()
    emit { "tag", tk, key }
    emit { "bin", "eq", c, tk, hir.INT, inputs = { [tk] = { tag = hir.INT } } }
    emit { "if", c,
      { { "bin", "band", h, key, mask, inputs = { [key] = { tag = hir.INT }, [mask] = { tag = hir.INT } } } },
      nested(function()
        emit { "bin", "eq", c, tk, hir.FLOAT, inputs = { [tk] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local nk, sb, lo, hi = temp(), temp(), temp(), temp()
          emit { "bin", "eq", c, key, alu.float(0.0), inputs = { [key] = { tag = hir.FLOAT } } }
          emit { "if", c, { { "const", nk, alu.float(0.0) } }, { { "mov", nk, key } }, inputs = { [c] = { tag = hir.INT } } }
          emit { "ralloc", sb, 8 }
          emit { "rstore", "f64", sb, 0, nk, inputs = { [sb] = { tag = hir.RAW }, [nk] = { tag = hir.FLOAT } } }
          emit { "rload", lo, "i32", sb, 0, inputs = { [sb] = { tag = hir.RAW } } }
          emit { "rload", hi, "i32", sb, 4, inputs = { [sb] = { tag = hir.RAW } } }
          emit { "bin", "bxor", h, lo, hi, inputs = { [lo] = { tag = hir.INT }, [hi] = { tag = hir.INT } } }
          emit { "bin", "band", h, h, mask, inputs = { [h] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
        end), nested(function()
          emit { "bin", "eq", c, tk, hir.BOOL, inputs = { [tk] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "bin", "eq", c, key, alu.TRUE }
            emit { "if", c, { { "const", h, 1 } }, { { "const", h, 0 } }, inputs = { [c] = { tag = hir.INT } } }
          end), nested(function()
            emit { "bin", "eq", c, tk, hir.GROW, inputs = { [tk] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              local gk, kh = temp(), temp()
              emit { "load", gk, key, KIND, inputs = { [key] = { tag = hir.GROW } } }
              emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "load", kh, key, GROW_CAP, kind = hir.INT, inputs = { [key] = { tag = hir.GROW } } }
                emit { "bin", "band", h, kh, mask, inputs = { [kh] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
              end), { { "const", h, 0 } }, inputs = { [c] = { tag = hir.INT } } }
            end), { { "const", h, 0 } }, inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end),
      inputs = { [c] = { tag = hir.INT } } }
  end
  return h
end

local function emit_load_key(emit, temp, kspec, keys, idx)
  local k = temp()
  if kspec == "i32" then
    local off = lib.byte_off_with(emit, temp, idx, 4)
    emit { "rload", k, "i32", keys, off, inputs = { [keys] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
  elseif kspec == "f64" then
    local off = lib.byte_off_with(emit, temp, idx, 8)
    emit { "rload", k, "f64", keys, off, inputs = { [keys] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
  else
    emit { "load", k, keys, idx, inputs = { [keys] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
  end
  return k
end

local function emit_store_key(emit, temp, kspec, keys, idx, val)
  if kspec == "i32" then
    local off = lib.byte_off_with(emit, temp, idx, 4)
    emit { "rstore", "i32", keys, off, val, inputs = { [keys] = { tag = hir.RAW }, [off] = { tag = hir.INT }, [val] = { tag = hir.INT } } }
  elseif kspec == "f64" then
    local off = lib.byte_off_with(emit, temp, idx, 8)
    emit { "rstore", "f64", keys, off, val, inputs = { [keys] = { tag = hir.RAW }, [off] = { tag = hir.INT }, [val] = { tag = hir.FLOAT } } }
  else
    emit { "store", keys, idx, val, inputs = { [keys] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
  end
end

local function emit_load_val(emit, temp, vspec, vals, idx)
  local v = temp()
  if vspec == "f64" then
    local off = lib.byte_off_with(emit, temp, idx, 8)
    emit { "rload", v, "f64", vals, off, inputs = { [vals] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
  elseif vspec == "i32" then
    local off = lib.byte_off_with(emit, temp, idx, 4)
    emit { "rload", v, "i32", vals, off, inputs = { [vals] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
  elseif vspec == "u8" then
    emit { "rload", v, "u8", vals, idx, inputs = { [vals] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
  else
    emit { "load", v, vals, idx, inputs = { [vals] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
  end
  return v
end

local function emit_store_val(emit, temp, vspec, vals, idx, val)
  if vspec == "f64" then
    local off = lib.byte_off_with(emit, temp, idx, 8)
    emit { "rstore", "f64", vals, off, val, inputs = { [vals] = { tag = hir.RAW }, [off] = { tag = hir.INT }, [val] = { tag = hir.FLOAT } } }
  elseif vspec == "i32" then
    local off = lib.byte_off_with(emit, temp, idx, 4)
    emit { "rstore", "i32", vals, off, val, inputs = { [vals] = { tag = hir.RAW }, [off] = { tag = hir.INT }, [val] = { tag = hir.INT } } }
  elseif vspec == "u8" then
    emit { "rstore", "u8", vals, idx, val, inputs = { [vals] = { tag = hir.RAW }, [idx] = { tag = hir.INT }, [val] = { tag = hir.INT } } }
  else
    emit { "store", vals, idx, val, inputs = { [vals] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
  end
end

local function emit_key_eq(ctx, emit, nested, temp, kspec, k1, k2)
  local eq = temp()
  if kspec == "i32" then
    emit { "bin", "eq", eq, k1, k2, inputs = { [k1] = { tag = hir.INT }, [k2] = { tag = hir.INT } } }
  elseif kspec == "f64" then
    emit { "bin", "eq", eq, k1, k2, inputs = { [k1] = { tag = hir.FLOAT }, [k2] = { tag = hir.FLOAT } } }
  elseif kspec == "str" then
    emit { "call", eq, lib.get_streq_helper(ctx), { k1, k2 }, kind = hir.INT }
  else
    local t1, t2, c = temp(), temp(), temp()
    emit { "tag", t1, k1 }
    emit { "tag", t2, k2 }
    emit { "bin", "eq", c, t1, hir.GROW, inputs = { [t1] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "eq", c, t2, hir.GROW, inputs = { [t2] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local g1, g2 = temp(), temp()
        emit { "load", g1, k1, KIND, inputs = { [k1] = { tag = hir.GROW } } }
        emit { "load", g2, k2, KIND, inputs = { [k2] = { tag = hir.GROW } } }
        emit { "bin", "eq", c, g1, G_STR, inputs = { [g1] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "eq", c, g2, G_STR, inputs = { [g2] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "call", eq, lib.get_streq_helper(ctx), { k1, k2 }, kind = hir.INT }
          end), { { "const", eq, 0 } }, inputs = { [c] = { tag = hir.INT } } }
        end), { { "bin", "eq", eq, k1, k2 } }, inputs = { [c] = { tag = hir.INT } } }
      end), { { "const", eq, 0 } }, inputs = { [c] = { tag = hir.INT } } }
    end), { { "bin", "eq", eq, k1, k2 } }, inputs = { [c] = { tag = hir.INT } } }
  end
  return eq
end

function lib.get_map_helpers(ctx, kspec, vspec)
  local key = kspec .. "_" .. vspec
  if ctx.maps[key] then return ctx.maps[key] end
  local map_tbaa = ctx.alloc_tbaa()
  local entry = {
    tbaa = map_tbaa, kspec = kspec, vspec = vspec,
    new    = "__tl_map_new_" .. key,
    get    = "__tl_map_get_" .. key,
    rehash = "__tl_map_rehash_" .. key,
    set    = "__tl_map_set_" .. key,
  }
  ctx.maps[key] = entry

  local k_scalar = (kspec == "i32" or kspec == "f64")
  local v_scalar = (vspec == "f64" or vspec == "i32" or vspec == "u8")
  local k_tag = kspec == "i32" and hir.INT or kspec == "f64" and hir.FLOAT or kspec == "str" and hir.GROW or nil
  local v_tag = vspec == "f64" and hir.FLOAT or (vspec == "i32" or vspec == "u8") and hir.INT or nil

  -- 1. __tl_map_new(init_cap)
  do
    local hbody, emit, nested, temp = make_builder()
    local m, c, cap = temp(), temp(), temp()
    emit { "alloc", m, lib.MAP_SLOTS }
    emit { "store", m, TAG, hir.TABLE }
    emit { "store", m, hir.SHAPE, map_tbaa }
    emit { "bin", "lt", c, 0, "init_cap", inputs = { init_cap = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "const", cap, 8 }
      emit { "loop", nested(function()
        emit { "bin", "lt", c, cap, "init_cap", inputs = { [cap] = { tag = hir.INT }, init_cap = { tag = hir.INT } } }
        emit { "if", c,
          { { "bin", "mul", cap, cap, 2, inputs = { [cap] = { tag = hir.INT } } } },
          { { "break" } },
          inputs = { [c] = { tag = hir.INT } } }
      end) }
      local st, ks, vs = alloc_map_bufs(emit, temp, kspec, vspec, cap)
      emit { "store", m, MAP_CAP, cap }
      emit { "store", m, MAP_STATES, st }
      emit { "store", m, MAP_KEYS, ks }
      emit { "store", m, MAP_VALS, vs }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "ret", m }
    register(ctx, entry.new, { "init_cap" }, hbody, { [1] = true }, false)
  end

  -- 2. __tl_map_rehash(m, new_cap)
  do
    local hbody, emit, nested, temp = make_builder()
    local ocap, ost, oks, ovs = temp(), temp(), temp(), temp()
    local nst, nks, nvs, nmask = temp(), temp(), temp(), temp()
    local i, c, stv, ok, ov, h, d, dstv = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
    emit { "load", ocap, "m", MAP_CAP, inputs = { m = { tag = hir.TABLE } } }
    emit { "load", ost, "m", MAP_STATES, kind = hir.RAW, inputs = { m = { tag = hir.TABLE } } }
    emit { "load", oks, "m", MAP_KEYS, kind = k_scalar and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
    emit { "load", ovs, "m", MAP_VALS, kind = (vspec ~= "val") and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
    nst, nks, nvs = alloc_map_bufs(emit, temp, kspec, vspec, "new_cap")
    emit { "bin", "sub", nmask, "new_cap", 1, inputs = { new_cap = { tag = hir.INT } } }
    emit { "const", i, 0 }
    emit { "loop", nested(function()
      emit { "bin", "lt", c, i, ocap, inputs = { [i] = { tag = hir.INT }, [ocap] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "rload", stv, "u8", ost, i, inputs = { [ost] = { tag = hir.RAW }, [i] = { tag = hir.INT } } }
        emit { "bin", "eq", c, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          ok = emit_load_key(emit, temp, kspec, oks, i)
          ov = emit_load_val(emit, temp, vspec, ovs, i)
          h = emit_key_hash(emit, nested, temp, kspec, ok, nks, "new_cap", nmask)
          emit { "mov", d, h }
          emit { "loop", nested(function()
            emit { "rload", dstv, "u8", nst, d, inputs = { [nst] = { tag = hir.RAW }, [d] = { tag = hir.INT } } }
            emit { "bin", "eq", c, dstv, 0, inputs = { [dstv] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "rstore", "u8", nst, d, 1, inputs = { [nst] = { tag = hir.RAW }, [d] = { tag = hir.INT } } }
              emit_store_key(emit, temp, kspec, nks, d, ok)
              emit_store_val(emit, temp, vspec, nvs, d, ov)
              emit { "break" }
            end), nested(function()
              emit { "bin", "add", d, d, 1, inputs = { [d] = { tag = hir.INT } } }
              emit { "bin", "band", d, d, nmask, inputs = { [d] = { tag = hir.INT }, [nmask] = { tag = hir.INT } } }
            end), inputs = { [c] = { tag = hir.INT } } }
          end) }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "add", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
    local cnt = temp()
    emit { "load", cnt, "m", MAP_COUNT, inputs = { m = { tag = hir.TABLE } } }
    emit { "store", "m", MAP_USED, cnt }
    emit { "store", "m", MAP_CAP, "new_cap" }
    emit { "store", "m", MAP_STATES, nst }
    emit { "store", "m", MAP_KEYS, nks }
    emit { "store", "m", MAP_VALS, nvs }
    emit { "ret", 0 }
    register(ctx, entry.rehash, { "m", "new_cap" }, hbody, { [2] = true }, true)
  end

  -- 3. __tl_map_get(m, key) -> value or alu.NIL
  do
    local hbody, emit, nested, temp, with_int = make_builder()
    local function do_get()
      local cap, st, ks, vs, mask, idx, c, stv, ek, eq, steps = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
      emit { "load", cap, "m", MAP_CAP, inputs = { m = { tag = hir.TABLE } } }
      emit { "bin", "eq", c, cap, 0, inputs = { [cap] = { tag = hir.INT } } }
      emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
      if kspec == "f64" then
        emit { "bin", "ne", c, "key", "key", inputs = { key = { tag = hir.FLOAT } } }
        emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
      end
      emit { "load", st, "m", MAP_STATES, kind = hir.RAW, inputs = { m = { tag = hir.TABLE } } }
      emit { "load", ks, "m", MAP_KEYS, kind = k_scalar and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
      emit { "load", vs, "m", MAP_VALS, kind = (vspec ~= "val") and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
      emit { "bin", "sub", mask, cap, 1, inputs = { [cap] = { tag = hir.INT } } }
      idx = emit_key_hash(emit, nested, temp, kspec, "key", ks, cap, mask)
      emit { "const", steps, 0 }
      emit { "loop", nested(function()
        emit { "rload", stv, "u8", st, idx, inputs = { [st] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
        emit { "bin", "eq", c, stv, 0, inputs = { [stv] = { tag = hir.INT } } }
        emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "eq", c, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          ek = emit_load_key(emit, temp, kspec, ks, idx)
          eq = emit_key_eq(ctx, emit, nested, temp, kspec, ek, "key")
          emit { "if", eq, nested(function()
            local v = emit_load_val(emit, temp, vspec, vs, idx)
            if vspec == "u8" then
              local bv = temp()
              emit { "if", v, { { "const", bv, alu.TRUE } }, { { "const", bv, alu.FALSE } } }
              emit { "ret", bv }
            else
              emit { "ret", v }
            end
          end), {}, inputs = { [eq] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "add", steps, steps, 1, inputs = { [steps] = { tag = hir.INT } } }
        emit { "bin", "eq", c, steps, cap, inputs = { [steps] = { tag = hir.INT }, [cap] = { tag = hir.INT } } }
        emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
        emit { "bin", "band", idx, idx, mask, inputs = { [idx] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
      end) }
      emit { "ret", alu.NIL }
    end
    if kspec == "i32" then with_int("key", "int", do_get) else do_get() end
    register(ctx, entry.get, { "m", "key" }, hbody, { [2] = k_scalar or nil }, vspec ~= "val")
  end

  -- 4. __tl_map_set(m, key, val)  (val == alu.NIL deletes)
  do
    local hbody, emit, nested, temp, with_int = make_builder()
    local function do_set()
      local c, cap, used, cnt, st, ks, vs, mask, idx, stv, ek, eq, tomb, steps =
        temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
      emit { "bin", "eq", c, "val", alu.NIL }
      emit { "if", c, nested(function()
        -- Delete path: mark matching occupied slot as tombstone.
        if kspec == "f64" then
          emit { "bin", "ne", c, "key", "key", inputs = { key = { tag = hir.FLOAT } } }
          emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
        end
        emit { "load", cap, "m", MAP_CAP, inputs = { m = { tag = hir.TABLE } } }
        emit { "bin", "eq", c, cap, 0, inputs = { [cap] = { tag = hir.INT } } }
        emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "load", st, "m", MAP_STATES, kind = hir.RAW, inputs = { m = { tag = hir.TABLE } } }
        emit { "load", ks, "m", MAP_KEYS, kind = k_scalar and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
        emit { "load", vs, "m", MAP_VALS, kind = (vspec ~= "val") and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
        emit { "bin", "sub", mask, cap, 1, inputs = { [cap] = { tag = hir.INT } } }
        idx = emit_key_hash(emit, nested, temp, kspec, "key", ks, cap, mask)
        emit { "const", steps, 0 }
        emit { "loop", nested(function()
          emit { "rload", stv, "u8", st, idx, inputs = { [st] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
          emit { "bin", "eq", c, stv, 0, inputs = { [stv] = { tag = hir.INT } } }
          emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
          emit { "bin", "eq", c, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            ek = emit_load_key(emit, temp, kspec, ks, idx)
            eq = emit_key_eq(ctx, emit, nested, temp, kspec, ek, "key")
            emit { "if", eq, nested(function()
              emit { "rstore", "u8", st, idx, 2, inputs = { [st] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
              if not k_scalar then emit { "store", ks, idx, 0, inputs = { [ks] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } } end
              if vspec == "val" then emit { "store", vs, idx, 0, inputs = { [vs] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } } end
              emit { "load", cnt, "m", MAP_COUNT, inputs = { m = { tag = hir.TABLE } } }
              emit { "bin", "sub", cnt, cnt, 1, inputs = { [cnt] = { tag = hir.INT } } }
              emit { "store", "m", MAP_COUNT, cnt }
              emit { "ret", 0 }
            end), {}, inputs = { [eq] = { tag = hir.INT } } }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
          emit { "bin", "add", steps, steps, 1, inputs = { [steps] = { tag = hir.INT } } }
          emit { "bin", "eq", c, steps, cap, inputs = { [steps] = { tag = hir.INT }, [cap] = { tag = hir.INT } } }
          emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
          emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
          emit { "bin", "band", idx, idx, mask, inputs = { [idx] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
        end) }
        emit { "ret", 0 }
      end), {}, inputs = { [c] = { tag = hir.INT } } }

      -- Insert/update path: grow when empty or (used + 1) * 10 >= cap * 7.
      if kspec == "f64" then
        emit { "bin", "ne", c, "key", "key", inputs = { key = { tag = hir.FLOAT } } }
        emit { "if", c, { { "halt", hir.ERR_TYPE } }, {}, inputs = { [c] = { tag = hir.INT } } }
      end
      emit { "load", cap, "m", MAP_CAP, inputs = { m = { tag = hir.TABLE } } }
      emit { "load", used, "m", MAP_USED, inputs = { m = { tag = hir.TABLE } } }
      local u1, u10, c7, need = temp(), temp(), temp(), temp()
      emit { "bin", "eq", need, cap, 0, inputs = { [cap] = { tag = hir.INT } } }
      emit { "if", need, nested(function()
        local r = temp()
        emit { "call", r, entry.rehash, { "m", 8 }, kind = hir.INT }
      end), nested(function()
        emit { "bin", "add", u1, used, 1, inputs = { [used] = { tag = hir.INT } } }
        emit { "bin", "mul", u10, u1, 10, inputs = { [u1] = { tag = hir.INT } } }
        emit { "bin", "mul", c7, cap, 7, inputs = { [cap] = { tag = hir.INT } } }
        emit { "bin", "le", c, c7, u10, inputs = { [c7] = { tag = hir.INT }, [u10] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local nc, cnt2, r = temp(), temp(), temp()
          emit { "load", cnt, "m", MAP_COUNT, inputs = { m = { tag = hir.TABLE } } }
          emit { "bin", "mul", cnt2, cnt, 2, inputs = { [cnt] = { tag = hir.INT } } }
          emit { "bin", "le", c, cap, cnt2, inputs = { [cap] = { tag = hir.INT }, [cnt2] = { tag = hir.INT } } }
          emit { "if", c,
            { { "bin", "mul", nc, cap, 2, inputs = { [cap] = { tag = hir.INT } } } },
            { { "mov", nc, cap } },
            inputs = { [c] = { tag = hir.INT } } }
          emit { "call", r, entry.rehash, { "m", nc }, kind = hir.INT }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [need] = { tag = hir.INT } } }

      local store_key = "key"
      if kspec == "f64" then
        local nk = temp()
        emit { "bin", "eq", c, "key", alu.float(0.0), inputs = { key = { tag = hir.FLOAT } } }
        emit { "if", c, { { "const", nk, alu.float(0.0) } }, { { "mov", nk, "key" } }, inputs = { [c] = { tag = hir.INT } } }
        store_key = nk
      end
      local store_val = "val"
      if vspec == "u8" then
        local iv = temp()
        emit { "if", "val", { { "const", iv, 1 } }, { { "const", iv, 0 } } }
        store_val = iv
      end

      emit { "load", cap, "m", MAP_CAP, inputs = { m = { tag = hir.TABLE } } }
      emit { "load", st, "m", MAP_STATES, kind = hir.RAW, inputs = { m = { tag = hir.TABLE } } }
      emit { "load", ks, "m", MAP_KEYS, kind = k_scalar and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
      emit { "load", vs, "m", MAP_VALS, kind = (vspec ~= "val") and hir.RAW or hir.ARRAY, inputs = { m = { tag = hir.TABLE } } }
      emit { "bin", "sub", mask, cap, 1, inputs = { [cap] = { tag = hir.INT } } }
      idx = emit_key_hash(emit, nested, temp, kspec, store_key, ks, cap, mask)
      emit { "const", tomb, -1 }
      emit { "loop", nested(function()
        emit { "rload", stv, "u8", st, idx, inputs = { [st] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
        emit { "bin", "eq", c, stv, 0, inputs = { [stv] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local slot = temp()
          emit { "bin", "ne", c, tomb, -1, inputs = { [tomb] = { tag = hir.INT } } }
          emit { "if", c, { { "mov", slot, tomb } }, nested(function()
            emit { "mov", slot, idx }
            emit { "load", used, "m", MAP_USED, inputs = { m = { tag = hir.TABLE } } }
            emit { "bin", "add", used, used, 1, inputs = { [used] = { tag = hir.INT } } }
            emit { "store", "m", MAP_USED, used }
          end), inputs = { [c] = { tag = hir.INT } } }
          emit { "rstore", "u8", st, slot, 1, inputs = { [st] = { tag = hir.RAW }, [slot] = { tag = hir.INT } } }
          emit_store_key(emit, temp, kspec, ks, slot, store_key)
          emit_store_val(emit, temp, vspec, vs, slot, store_val)
          emit { "load", cnt, "m", MAP_COUNT, inputs = { m = { tag = hir.TABLE } } }
          emit { "bin", "add", cnt, cnt, 1, inputs = { [cnt] = { tag = hir.INT } } }
          emit { "store", "m", MAP_COUNT, cnt }
          emit { "ret", 0 }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "eq", c, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          ek = emit_load_key(emit, temp, kspec, ks, idx)
          eq = emit_key_eq(ctx, emit, nested, temp, kspec, ek, store_key)
          emit { "if", eq, nested(function()
            emit_store_val(emit, temp, vspec, vs, idx, store_val)
            emit { "ret", 0 }
          end), {}, inputs = { [eq] = { tag = hir.INT } } }
        end), nested(function()
          emit { "bin", "eq", c, tomb, -1, inputs = { [tomb] = { tag = hir.INT } } }
          emit { "if", c, { { "mov", tomb, idx } }, {}, inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
        emit { "bin", "band", idx, idx, mask, inputs = { [idx] = { tag = hir.INT }, [mask] = { tag = hir.INT } } }
      end) }
      emit { "ret", 0 }
    end
    local function guarded()
      if vspec == "i32" then
        local c = temp()
        emit { "bin", "eq", c, "val", alu.NIL }
        emit { "if", c, nested(do_set), nested(function() with_int("val", "int", do_set) end),
               inputs = { [c] = { tag = hir.INT } } }
      else
        do_set()
      end
    end
    if kspec == "i32" then with_int("key", "int", guarded) else guarded() end
    local sp = {}
    if k_scalar then sp[2] = true end
    if v_scalar then sp[3] = true end
    register(ctx, entry.set, { "m", "key", "val" }, hbody, sp, true)
  end

  return entry
end

---------------------------------------------------------------------------------------------------------
-- Phase 3 helpers: strings, patterns, conversions, table ops, IO
---------------------------------------------------------------------------------------------------------
function lib.emit_hash_bytes_with(emit, nested, temp, buf, len)
  local h, j, c, b = temp(), temp(), temp(), temp()
  local lo, hi, plo, phi, lo8, c16, lo16, hi16 = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "const", h, -2128831035 } -- 0x811c9dc5 as signed i32
  emit { "const", j, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, j, len, inputs = add_input({ [j] = { tag = hir.INT } }, len, hir.INT) }
    emit { "if", c, nested(function()
      emit { "rload", b, "u8", buf, j, inputs = { [buf] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
      emit { "bin", "bxor", h, h, b, inputs = { [h] = { tag = hir.INT }, [b] = { tag = hir.INT } } }
      -- Exact 32-bit FNV-1a multiply by 0x01000193 (2^24 + 403) via 16-bit halves (never overflows i32).
      emit { "bin", "band", lo, h, 0xffff, inputs = { [h] = { tag = hir.INT } } }
      emit { "bin", "shr", hi, h, 16, inputs = { [h] = { tag = hir.INT } } }
      emit { "bin", "band", hi, hi, 0xffff, inputs = { [hi] = { tag = hir.INT } } }
      emit { "bin", "mul", plo, lo, 403, inputs = { [lo] = { tag = hir.INT } } }
      emit { "bin", "mul", phi, hi, 403, inputs = { [hi] = { tag = hir.INT } } }
      emit { "bin", "shl", lo8, lo, 8, inputs = { [lo] = { tag = hir.INT } } }
      emit { "bin", "add", phi, phi, lo8, inputs = { [phi] = { tag = hir.INT }, [lo8] = { tag = hir.INT } } }
      emit { "bin", "shr", c16, plo, 16, inputs = { [plo] = { tag = hir.INT } } }
      emit { "bin", "add", phi, phi, c16, inputs = { [phi] = { tag = hir.INT }, [c16] = { tag = hir.INT } } }
      emit { "bin", "shl", hi16, phi, 16, inputs = { [phi] = { tag = hir.INT } } }
      emit { "bin", "band", lo16, plo, 0xffff, inputs = { [plo] = { tag = hir.INT } } }
      emit { "bin", "bor", h, hi16, lo16, inputs = { [hi16] = { tag = hir.INT }, [lo16] = { tag = hir.INT } } }
      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  return h
end

local function emit_ptr_add_int(emit, nested, temp, dst, ptr, off)
  local k, c = temp(), temp()
  emit { "tag", k, ptr }
  emit { "bin", "eq", c, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } }
  emit { "if", c,
    { { "bin", "add", dst, ptr, off, inputs = add_input({ [ptr] = { tag = hir.FLOAT } }, off, hir.INT) } },
    { { "bin", "add", dst, ptr, off, inputs = add_input({ [ptr] = { tag = hir.INT } }, off, hir.INT) } },
    inputs = { [c] = { tag = hir.INT } } }
end
function lib.emit_ptr_add_int_with(emit, nested, temp, ptr, off, dst)
  local d = dst or temp()
  emit_ptr_add_int(emit, nested, temp, d, ptr, off)
  return d
end

local function emit_bin_num(emit, nested, temp, op, dst, a, b)
  local ka, kb, ca, cb = temp(), temp(), temp(), temp()
  emit { "tag", ka, a }
  emit { "tag", kb, b }
  emit { "bin", "eq", ca, ka, hir.INT, inputs = { [ka] = { tag = hir.INT } } }
  emit { "bin", "eq", cb, kb, hir.INT, inputs = { [kb] = { tag = hir.INT } } }
  emit { "if", ca, nested(function()
    emit { "if", cb,
      { { "bin", op, dst, a, b, inputs = { [a] = { tag = hir.INT }, [b] = { tag = hir.INT } } } },
      { { "bin", op, dst, a, b, inputs = { [a] = { tag = hir.INT }, [b] = { tag = hir.FLOAT } } } },
      inputs = { [cb] = { tag = hir.INT } } }
  end), nested(function()
    emit { "if", cb,
      { { "bin", op, dst, a, b, inputs = { [a] = { tag = hir.FLOAT }, [b] = { tag = hir.INT } } } },
      { { "bin", op, dst, a, b, inputs = { [a] = { tag = hir.FLOAT }, [b] = { tag = hir.FLOAT } } } },
      inputs = { [cb] = { tag = hir.INT } } }
  end), inputs = { [ca] = { tag = hir.INT } } }
end

function lib.emit_finish_str_with(emit, nested, temp, dst, buf, len)
  emit { "rstore", "u8", buf, len, 0, inputs = add_input({ [buf] = { tag = hir.RAW } }, len, hir.INT) }
  local h = lib.emit_hash_bytes_with(emit, nested, temp, buf, len)
  lib.emit_grow_header_with(emit, dst, G_STR, len, h, buf)
end

function lib.get_strcat_helper(ctx)
  local hname = "__tl_strcat"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local la, lb, tot, tot1, ba, bb, buf, da, sa, da2, sa2, r, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", la, "a", LEN, inputs = { a = { tag = hir.GROW } } }
  emit { "load", lb, "b", LEN, inputs = { b = { tag = hir.GROW } } }
  emit { "bin", "add", tot, la, lb, inputs = { [la] = { tag = hir.INT }, [lb] = { tag = hir.INT } } }
  emit { "bin", "add", tot1, tot, 1, inputs = { [tot] = { tag = hir.INT } } }
  emit { "ralloc", buf, tot1, inputs = { [tot1] = { tag = hir.INT } } }
  emit { "load", ba, "a", GROW_BUF, kind = hir.RAW, inputs = { a = { tag = hir.GROW } } }
  emit { "load", bb, "b", GROW_BUF, kind = hir.RAW, inputs = { b = { tag = hir.GROW } } }
  local c = temp()
  emit { "bin", "lt", c, 0, la, inputs = { [la] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "addr", da, buf }
    emit { "addr", sa, ba }
    emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, la, noescape = true }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, lb, inputs = { [lb] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "addr", da2, buf }
    emit_ptr_add_int(emit, nested, temp, da2, da2, la)
    emit { "addr", sa2, bb }
    emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da2, sa2, lb, noescape = true }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, tot)
  emit { "ret", d }
  return register(ctx, hname, { "a", "b" }, hbody, {}, false)
end

function lib.get_strsub_helper(ctx)
  local hname = "__tl_strsub"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local slen, si, sj, c, nlen, nlen1, sb, buf, da, sa, r, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "mov", si, "i" }
  emit { "mov", sj, "j" }
  -- Normalize negative indices relative to len + 1.
  emit { "bin", "lt", c, si, 0, inputs = { [si] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "add", si, si, slen, inputs = { [si] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
    emit { "bin", "add", si, si, 1, inputs = { [si] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, sj, 0, inputs = { [sj] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "add", sj, sj, slen, inputs = { [sj] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
    emit { "bin", "add", sj, sj, 1, inputs = { [sj] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  -- Clamp si >= 1, sj <= slen.
  emit { "bin", "lt", c, si, 1, inputs = { [si] = { tag = hir.INT } } }
  emit { "if", c, { { "const", si, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, slen, sj, inputs = { [slen] = { tag = hir.INT }, [sj] = { tag = hir.INT } } }
  emit { "if", c, { { "mov", sj, slen } }, {}, inputs = { [c] = { tag = hir.INT } } }
  -- If si > sj return empty string.
  emit { "bin", "lt", c, sj, si, inputs = { [sj] = { tag = hir.INT }, [si] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "ralloc", buf, 1 }
    emit { "rstore", "u8", buf, 0, 0, inputs = { [buf] = { tag = hir.RAW } } }
    lib.emit_grow_header_with(emit, d, G_STR, 0, lib.fnv1a_32(""), buf)
    emit { "ret", d }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "sub", nlen, sj, si, inputs = { [sj] = { tag = hir.INT }, [si] = { tag = hir.INT } } }
  emit { "bin", "add", nlen, nlen, 1, inputs = { [nlen] = { tag = hir.INT } } }
  emit { "bin", "add", nlen1, nlen, 1, inputs = { [nlen] = { tag = hir.INT } } }
  emit { "ralloc", buf, nlen1, inputs = { [nlen1] = { tag = hir.INT } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  emit { "addr", da, buf }
  emit { "addr", sa, sb }
  local si0 = temp()
  emit { "bin", "sub", si0, si, 1, inputs = { [si] = { tag = hir.INT } } }
  emit_ptr_add_int(emit, nested, temp, sa, sa, si0)
  emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, nlen, noescape = true }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, nlen)
  emit { "ret", d }
  return register(ctx, hname, { "s", "i", "j" }, hbody, { [2] = true, [3] = true }, false)
end

function lib.get_strrep_helper(ctx)
  local hname = "__tl_strrep"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local c, slen, seplen, tot, tot1, sb, sepb, buf, off, k, da, sa, r, d, has_sep =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "bin", "le", c, "n", 0, inputs = { n = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "ralloc", buf, 1 }
    emit { "rstore", "u8", buf, 0, 0, inputs = { [buf] = { tag = hir.RAW } } }
    lib.emit_grow_header_with(emit, d, G_STR, 0, lib.fnv1a_32(""), buf)
    emit { "ret", d }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  emit { "const", seplen, 0 }
  emit { "const", has_sep, 0 }
  emit { "bin", "ne", c, "sep", alu.NIL }
  emit { "if", c, nested(function()
    emit { "load", seplen, "sep", LEN, inputs = { sep = { tag = hir.GROW } } }
    emit { "load", sepb, "sep", GROW_BUF, kind = hir.RAW, inputs = { sep = { tag = hir.GROW } } }
    emit { "const", has_sep, 1 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  local n1, t1, t2 = temp(), temp(), temp()
  emit { "bin", "mul", t1, slen, "n", inputs = { [slen] = { tag = hir.INT }, n = { tag = hir.INT } } }
  emit { "bin", "sub", n1, "n", 1, inputs = { n = { tag = hir.INT } } }
  emit { "bin", "mul", t2, seplen, n1, inputs = { [seplen] = { tag = hir.INT }, [n1] = { tag = hir.INT } } }
  emit { "bin", "add", tot, t1, t2, inputs = { [t1] = { tag = hir.INT }, [t2] = { tag = hir.INT } } }
  emit { "bin", "add", tot1, tot, 1, inputs = { [tot] = { tag = hir.INT } } }
  emit { "ralloc", buf, tot1, inputs = { [tot1] = { tag = hir.INT } } }
  emit { "const", off, 0 }
  emit { "const", k, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, k, "n", inputs = { [k] = { tag = hir.INT }, n = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "lt", c, 0, k, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "lt", c, 0, seplen, inputs = { [seplen] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "addr", da, buf }
          emit_ptr_add_int(emit, nested, temp, da, da, off)
          emit { "addr", sa, sepb }
          emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, seplen, noescape = true }
          emit { "bin", "add", off, off, seplen, inputs = { [off] = { tag = hir.INT }, [seplen] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "lt", c, 0, slen, inputs = { [slen] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "addr", da, buf }
        emit_ptr_add_int(emit, nested, temp, da, da, off)
        emit { "addr", sa, sb }
        emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, slen, noescape = true }
        emit { "bin", "add", off, off, slen, inputs = { [off] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "add", k, k, 1, inputs = { [k] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, tot)
  emit { "ret", d }
  return register(ctx, hname, { "s", "n", "sep" }, hbody, { [2] = true }, false)
end

function lib.get_strcase_helper(ctx, upper)
  local hname = upper and "__tl_strupper" or "__tl_strlower"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local slen, slen1, sb, buf, j, c, c2, ch, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local lo, hi, delta = upper and 97 or 65, upper and 122 or 90, upper and -32 or 32
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  emit { "bin", "add", slen1, slen, 1, inputs = { [slen] = { tag = hir.INT } } }
  emit { "ralloc", buf, slen1, inputs = { [slen1] = { tag = hir.INT } } }
  emit { "const", j, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, j, slen, inputs = { [j] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "rload", ch, "u8", sb, j, inputs = { [sb] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
      emit { "bin", "le", c2, lo, ch, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c2, nested(function()
        emit { "bin", "le", c2, ch, hi, inputs = { [ch] = { tag = hir.INT } } }
        emit { "if", c2, { { "bin", "add", ch, ch, delta, inputs = { [ch] = { tag = hir.INT } } } }, {},
               inputs = { [c2] = { tag = hir.INT } } }
      end), {}, inputs = { [c2] = { tag = hir.INT } } }
      emit { "rstore", "u8", buf, j, ch, inputs = { [buf] = { tag = hir.RAW }, [j] = { tag = hir.INT }, [ch] = { tag = hir.INT } } }
      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, slen)
  emit { "ret", d }
  return register(ctx, hname, { "s" }, hbody, {}, false)
end

function lib.get_strrev_helper(ctx)
  local hname = "__tl_strrev"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local slen, slen1, sb, buf, j, c, src_i, ch, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  emit { "bin", "add", slen1, slen, 1, inputs = { [slen] = { tag = hir.INT } } }
  emit { "ralloc", buf, slen1, inputs = { [slen1] = { tag = hir.INT } } }
  emit { "const", j, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, j, slen, inputs = { [j] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "sub", src_i, slen, 1, inputs = { [slen] = { tag = hir.INT } } }
      emit { "bin", "sub", src_i, src_i, j, inputs = { [src_i] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
      emit { "rload", ch, "u8", sb, src_i, inputs = { [sb] = { tag = hir.RAW }, [src_i] = { tag = hir.INT } } }
      emit { "rstore", "u8", buf, j, ch, inputs = { [buf] = { tag = hir.RAW }, [j] = { tag = hir.INT }, [ch] = { tag = hir.INT } } }
      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, slen)
  emit { "ret", d }
  return register(ctx, hname, { "s" }, hbody, {}, false)
end

-- Character class helper for Lua pattern subset (`__tl_pat_class(ch, code) -> 0|1`).
local function get_pat_class_helper(ctx)
  local hname = "__tl_pat_class"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local function in_range(ch, lo, hi, out_var)
    local c1, c2 = temp(), temp()
    emit { "bin", "le", c1, lo, ch, inputs = { [ch] = { tag = hir.INT } } }
    emit { "if", c1, nested(function()
      emit { "bin", "le", c2, ch, hi, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c2, { { "const", out_var, 1 } }, {}, inputs = { [c2] = { tag = hir.INT } } }
    end), {}, inputs = { [c1] = { tag = hir.INT } } }
  end
  local function test_lower(lc, out_var)
    local c = temp()
    emit { "const", out_var, 0 }
    local function when(ch_code, body_fn)
      emit { "bin", "eq", c, lc, ch_code, inputs = { [lc] = { tag = hir.INT } } }
      emit { "if", c, nested(body_fn), {}, inputs = { [c] = { tag = hir.INT } } }
    end
    when(100, function() in_range("ch", 48, 57, out_var) end)                                     -- %d
    when(108, function() in_range("ch", 97, 122, out_var) end)                                    -- %l
    when(117, function() in_range("ch", 65, 90, out_var) end)                                     -- %u
    when(97,  function() in_range("ch", 65, 90, out_var); in_range("ch", 97, 122, out_var) end)   -- %a
    when(119, function()                                                                           -- %w
      in_range("ch", 48, 57, out_var); in_range("ch", 65, 90, out_var); in_range("ch", 97, 122, out_var)
    end)
    when(120, function()                                                                           -- %x
      in_range("ch", 48, 57, out_var); in_range("ch", 65, 70, out_var); in_range("ch", 97, 102, out_var)
    end)
    when(115, function()                                                                           -- %s
      in_range("ch", 9, 13, out_var)
      local c2 = temp()
      emit { "bin", "eq", c2, "ch", 32, inputs = { ch = { tag = hir.INT } } }
      emit { "if", c2, { { "const", out_var, 1 } }, {}, inputs = { [c2] = { tag = hir.INT } } }
    end)
    when(112, function()                                                                           -- %p
      in_range("ch", 33, 47, out_var); in_range("ch", 58, 64, out_var)
      in_range("ch", 91, 96, out_var); in_range("ch", 123, 126, out_var)
    end)
  end
  local c, lc, res, inv = temp(), temp(), temp(), temp()
  emit { "const", inv, 0 }
  emit { "mov", lc, "code" }
  emit { "bin", "le", c, 65, lc, inputs = { [lc] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "le", c, lc, 90, inputs = { [lc] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "add", lc, lc, 32, inputs = { [lc] = { tag = hir.INT } } }
      emit { "const", inv, 1 }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  -- Check if lc is a known class letter (d, l, u, a, w, x, s, p).
  local known = temp()
  emit { "const", known, 0 }
  for _, kc in ipairs { 100, 108, 117, 97, 119, 120, 115, 112 } do
    emit { "bin", "eq", c, lc, kc, inputs = { [lc] = { tag = hir.INT } } }
    emit { "if", c, { { "const", known, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  end
  emit { "if", known, nested(function()
    test_lower(lc, res)
    emit { "if", inv, { { "bin", "bxor", res, res, 1, inputs = { [res] = { tag = hir.INT } } } }, {},
           inputs = { [inv] = { tag = hir.INT } } }
    emit { "ret", res }
  end), nested(function()
    emit { "bin", "eq", res, "ch", "code", inputs = { ch = { tag = hir.INT }, code = { tag = hir.INT } } }
    emit { "ret", res }
  end), inputs = { [known] = { tag = hir.INT } } }
  return register(ctx, hname, { "ch", "code" }, hbody, { [1] = true, [2] = true }, true)
end

-- Match a single pattern atom at `pb[pi]` against `sb[si]`. Returns (matched: 0|1, next_pi).
local function get_pat_atom_helper(ctx)
  local hname = "__tl_pat_atom"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local cls_fn = get_pat_class_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local c, c2, pch, sch, npi, matched, neg, hi, lo, m1 =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "rload", pch, "u8", "pb", "pi", inputs = { pb = { tag = hir.RAW }, pi = { tag = hir.INT } } }
  emit { "bin", "add", npi, "pi", 1, inputs = { pi = { tag = hir.INT } } }
  emit { "bin", "eq", c, pch, 37, inputs = { [pch] = { tag = hir.INT } } } -- '%'
  emit { "if", c, nested(function()
    local esc = temp()
    emit { "rload", esc, "u8", "pb", npi, inputs = { pb = { tag = hir.RAW }, [npi] = { tag = hir.INT } } }
    emit { "bin", "add", npi, npi, 1, inputs = { [npi] = { tag = hir.INT } } }
    emit { "bin", "lt", c2, "si", "slen", inputs = { si = { tag = hir.INT }, slen = { tag = hir.INT } } }
    emit { "if", c2, nested(function()
      emit { "rload", sch, "u8", "sb", "si", inputs = { sb = { tag = hir.RAW }, si = { tag = hir.INT } } }
      emit { "call", matched, cls_fn, { sch, esc } }
      emit { "mret", { matched, npi } }
    end), { { "mret", { 0, npi } } }, inputs = { [c2] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, pch, 91, inputs = { [pch] = { tag = hir.INT } } } -- '['
  emit { "if", c, nested(function()
    emit { "const", neg, 0 }
    emit { "const", matched, 0 }
    local cur = temp()
    emit { "mov", cur, npi }
    emit { "bin", "lt", c2, cur, "plen", inputs = { [cur] = { tag = hir.INT }, plen = { tag = hir.INT } } }
    emit { "if", c2, nested(function()
      local fch = temp()
      emit { "rload", fch, "u8", "pb", cur, inputs = { pb = { tag = hir.RAW }, [cur] = { tag = hir.INT } } }
      emit { "bin", "eq", c2, fch, 94, inputs = { [fch] = { tag = hir.INT } } } -- '^'
      emit { "if", c2, nested(function()
        emit { "const", neg, 1 }
        emit { "bin", "add", cur, cur, 1, inputs = { [cur] = { tag = hir.INT } } }
      end), {}, inputs = { [c2] = { tag = hir.INT } } }
    end), {}, inputs = { [c2] = { tag = hir.INT } } }
    local have_s = temp()
    emit { "bin", "lt", have_s, "si", "slen", inputs = { si = { tag = hir.INT }, slen = { tag = hir.INT } } }
    emit { "const", sch, -1 }
    emit { "if", have_s, nested(function()
      emit { "rload", sch, "u8", "sb", "si", inputs = { sb = { tag = hir.RAW }, si = { tag = hir.INT } } }
    end), {}, inputs = { [have_s] = { tag = hir.INT } } }
    local first = temp()
    emit { "const", first, 1 }
    emit { "loop", nested(function()
      emit { "bin", "lt", c2, cur, "plen", inputs = { [cur] = { tag = hir.INT }, plen = { tag = hir.INT } } }
      emit { "if", c2, nested(function()
        emit { "rload", lo, "u8", "pb", cur, inputs = { pb = { tag = hir.RAW }, [cur] = { tag = hir.INT } } }
        emit { "bin", "eq", c2, lo, 93, inputs = { [lo] = { tag = hir.INT } } } -- ']'
        emit { "if", c2, nested(function()
          emit { "if", first, {}, nested(function()
            emit { "bin", "add", npi, cur, 1, inputs = { [cur] = { tag = hir.INT } } }
            emit { "break", 0 }
          end), inputs = { [first] = { tag = hir.INT } } }
        end), {}, inputs = { [c2] = { tag = hir.INT } } }
        emit { "const", first, 0 }
        emit { "bin", "add", cur, cur, 1, inputs = { [cur] = { tag = hir.INT } } }
        emit { "bin", "eq", c2, lo, 37, inputs = { [lo] = { tag = hir.INT } } } -- '%'
        emit { "if", c2, nested(function()
          local esc = temp()
          emit { "bin", "lt", c2, cur, "plen", inputs = { [cur] = { tag = hir.INT }, plen = { tag = hir.INT } } }
          emit { "if", c2, nested(function()
            emit { "rload", esc, "u8", "pb", cur, inputs = { pb = { tag = hir.RAW }, [cur] = { tag = hir.INT } } }
            emit { "bin", "add", cur, cur, 1, inputs = { [cur] = { tag = hir.INT } } }
            emit { "if", have_s, nested(function()
              emit { "call", m1, cls_fn, { sch, esc } }
              emit { "if", m1, { { "const", matched, 1 } }, {}, inputs = { [m1] = { tag = hir.INT } } }
            end), {}, inputs = { [have_s] = { tag = hir.INT } } }
          end), {}, inputs = { [c2] = { tag = hir.INT } } }
        end), nested(function()
          local is_range = temp()
          emit { "const", is_range, 0 }
          local c3 = temp()
          emit { "bin", "add", c3, cur, 1, inputs = { [cur] = { tag = hir.INT } } }
          emit { "bin", "lt", c2, c3, "plen", inputs = { [c3] = { tag = hir.INT }, plen = { tag = hir.INT } } }
          emit { "if", c2, nested(function()
            local dash = temp()
            emit { "rload", dash, "u8", "pb", cur, inputs = { pb = { tag = hir.RAW }, [cur] = { tag = hir.INT } } }
            emit { "bin", "eq", c2, dash, 45, inputs = { [dash] = { tag = hir.INT } } } -- '-'
            emit { "if", c2, nested(function()
              emit { "rload", hi, "u8", "pb", c3, inputs = { pb = { tag = hir.RAW }, [c3] = { tag = hir.INT } } }
              emit { "bin", "ne", c2, hi, 93, inputs = { [hi] = { tag = hir.INT } } }
              emit { "if", c2, nested(function()
                emit { "const", is_range, 1 }
                emit { "bin", "add", cur, c3, 1, inputs = { [c3] = { tag = hir.INT } } }
              end), {}, inputs = { [c2] = { tag = hir.INT } } }
            end), {}, inputs = { [c2] = { tag = hir.INT } } }
          end), {}, inputs = { [c2] = { tag = hir.INT } } }
          emit { "if", is_range, nested(function()
            emit { "bin", "le", c2, lo, sch, inputs = { [lo] = { tag = hir.INT }, [sch] = { tag = hir.INT } } }
            emit { "if", c2, nested(function()
              emit { "bin", "le", c2, sch, hi, inputs = { [sch] = { tag = hir.INT }, [hi] = { tag = hir.INT } } }
              emit { "if", c2, { { "const", matched, 1 } }, {}, inputs = { [c2] = { tag = hir.INT } } }
            end), {}, inputs = { [c2] = { tag = hir.INT } } }
          end), nested(function()
            emit { "bin", "eq", c2, lo, sch, inputs = { [lo] = { tag = hir.INT }, [sch] = { tag = hir.INT } } }
            emit { "if", c2, { { "const", matched, 1 } }, {}, inputs = { [c2] = { tag = hir.INT } } }
          end), inputs = { [is_range] = { tag = hir.INT } } }
        end), inputs = { [c2] = { tag = hir.INT } } }
      end), { { "mov", npi, cur }, { "break" } }, inputs = { [c2] = { tag = hir.INT } } }
    end) }
    emit { "if", have_s, nested(function()
      emit { "if", neg, { { "bin", "bxor", matched, matched, 1, inputs = { [matched] = { tag = hir.INT } } } }, {},
             inputs = { [neg] = { tag = hir.INT } } }
      emit { "mret", { matched, npi } }
    end), { { "mret", { 0, npi } } }, inputs = { [have_s] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  -- '.' or literal byte.
  emit { "bin", "lt", c, "si", "slen", inputs = { si = { tag = hir.INT }, slen = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c2, pch, 46, inputs = { [pch] = { tag = hir.INT } } } -- '.'
    emit { "if", c2, { { "mret", { 1, npi } } }, nested(function()
      emit { "rload", sch, "u8", "sb", "si", inputs = { sb = { tag = hir.RAW }, si = { tag = hir.INT } } }
      emit { "bin", "eq", matched, sch, pch, inputs = { [sch] = { tag = hir.INT }, [pch] = { tag = hir.INT } } }
      emit { "mret", { matched, npi } }
    end), inputs = { [c2] = { tag = hir.INT } } }
  end), { { "mret", { 0, npi } } }, inputs = { [c] = { tag = hir.INT } } }
  return register(ctx, hname, { "sb", "slen", "pb", "plen", "si", "pi" }, hbody,
                  { [2] = true, [4] = true, [5] = true, [6] = true }, false, { true, true })
end

-- Recursive matcher `__tl_pat_at(sb, slen, pb, plen, si, pi) -> end_0based | -1`.
local function get_pat_at_helper(ctx)
  local hname = "__tl_pat_at"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local atom_fn = get_pat_atom_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local c, c2, pch, matched, npi, q, after_q, max_i, cur_i, res, si1 =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  -- End of pattern -> match succeeds at `si`.
  emit { "bin", "le", c, "plen", "pi", inputs = { plen = { tag = hir.INT }, pi = { tag = hir.INT } } }
  emit { "if", c, { { "ret", "si" } }, {}, inputs = { [c] = { tag = hir.INT } } }
  -- End anchor `$` at end of pattern.
  emit { "rload", pch, "u8", "pb", "pi", inputs = { pb = { tag = hir.RAW }, pi = { tag = hir.INT } } }
  emit { "bin", "eq", c, pch, 36, inputs = { [pch] = { tag = hir.INT } } } -- '$'
  emit { "if", c, nested(function()
    local pi1 = temp()
    emit { "bin", "add", pi1, "pi", 1, inputs = { pi = { tag = hir.INT } } }
    emit { "bin", "eq", c2, pi1, "plen", inputs = { [pi1] = { tag = hir.INT }, plen = { tag = hir.INT } } }
    emit { "if", c2, nested(function()
      emit { "bin", "eq", c2, "si", "slen", inputs = { si = { tag = hir.INT }, slen = { tag = hir.INT } } }
      emit { "if", c2, { { "ret", "si" } }, { { "ret", -1 } }, inputs = { [c2] = { tag = hir.INT } } }
    end), {}, inputs = { [c2] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  -- Parse atom (skip with dummy si = slen to discover npi cleanly).
  emit { "mcall", nil, { matched, npi }, atom_fn, { "sb", "slen", "pb", "plen", "si", "pi" } }
  -- Inspect optional quantifier at pb[npi].
  emit { "const", q, 0 }
  emit { "bin", "lt", c, npi, "plen", inputs = { [npi] = { tag = hir.INT }, plen = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    local qc = temp()
    emit { "rload", qc, "u8", "pb", npi, inputs = { pb = { tag = hir.RAW }, [npi] = { tag = hir.INT } } }
    for _, qch in ipairs { 42, 43, 63, 45 } do -- '*', '+', '?', '-'
      emit { "bin", "eq", c2, qc, qch, inputs = { [qc] = { tag = hir.INT } } }
      emit { "if", c2, { { "const", q, qch } }, {}, inputs = { [c2] = { tag = hir.INT } } }
    end
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "if", q, nested(function()
    emit { "bin", "add", after_q, npi, 1, inputs = { [npi] = { tag = hir.INT } } }
    -- '?' (63)
    emit { "bin", "eq", c, q, 63, inputs = { [q] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "if", matched, nested(function()
        emit { "bin", "add", si1, "si", 1, inputs = { si = { tag = hir.INT } } }
        emit { "call", res, hname, { "sb", "slen", "pb", "plen", si1, after_q } }
        emit { "bin", "le", c2, 0, res, inputs = { [res] = { tag = hir.INT } } }
        emit { "if", c2, { { "ret", res } }, {}, inputs = { [c2] = { tag = hir.INT } } }
      end), {}, inputs = { [matched] = { tag = hir.INT } } }
      emit { "tail", hname, { "sb", "slen", "pb", "plen", "si", after_q } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    -- '-' (45): lazy 0+
    emit { "bin", "eq", c, q, 45, inputs = { [q] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "mov", cur_i, "si" }
      emit { "loop", nested(function()
        emit { "call", res, hname, { "sb", "slen", "pb", "plen", cur_i, after_q } }
        emit { "bin", "le", c2, 0, res, inputs = { [res] = { tag = hir.INT } } }
        emit { "if", c2, { { "ret", res } }, {}, inputs = { [c2] = { tag = hir.INT } } }
        local m2, np2 = temp(), temp()
        emit { "mcall", nil, { m2, np2 }, atom_fn, { "sb", "slen", "pb", "plen", cur_i, "pi" } }
        emit { "if", m2, { { "bin", "add", cur_i, cur_i, 1, inputs = { [cur_i] = { tag = hir.INT } } } },
               { { "ret", -1 } }, inputs = { [m2] = { tag = hir.INT } } }
      end) }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    -- '+' (43) requires at least 1 match, '*' (42) allows 0.
    emit { "bin", "eq", c, q, 43, inputs = { [q] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "if", matched, {}, { { "ret", -1 } }, inputs = { [matched] = { tag = hir.INT } } }
      emit { "bin", "add", max_i, "si", 1, inputs = { si = { tag = hir.INT } } }
    end), { { "mov", max_i, "si" } }, inputs = { [c] = { tag = hir.INT } } }
    emit { "loop", nested(function()
      local m2, np2 = temp(), temp()
      emit { "mcall", nil, { m2, np2 }, atom_fn, { "sb", "slen", "pb", "plen", max_i, "pi" } }
      emit { "if", m2, { { "bin", "add", max_i, max_i, 1, inputs = { [max_i] = { tag = hir.INT } } } },
             { { "break" } }, inputs = { [m2] = { tag = hir.INT } } }
    end) }
    local min_i = temp()
    emit { "bin", "eq", c, q, 43, inputs = { [q] = { tag = hir.INT } } }
    emit { "if", c, { { "bin", "add", min_i, "si", 1, inputs = { si = { tag = hir.INT } } } },
           { { "mov", min_i, "si" } }, inputs = { [c] = { tag = hir.INT } } }
    emit { "mov", cur_i, max_i }
    emit { "loop", nested(function()
      emit { "bin", "le", c2, min_i, cur_i, inputs = { [min_i] = { tag = hir.INT }, [cur_i] = { tag = hir.INT } } }
      emit { "if", c2, nested(function()
        emit { "call", res, hname, { "sb", "slen", "pb", "plen", cur_i, after_q } }
        emit { "bin", "le", c2, 0, res, inputs = { [res] = { tag = hir.INT } } }
        emit { "if", c2, { { "ret", res } }, {}, inputs = { [c2] = { tag = hir.INT } } }
        emit { "bin", "sub", cur_i, cur_i, 1, inputs = { [cur_i] = { tag = hir.INT } } }
      end), { { "ret", -1 } }, inputs = { [c2] = { tag = hir.INT } } }
    end) }
  end), nested(function()
    emit { "if", matched, nested(function()
      emit { "bin", "add", si1, "si", 1, inputs = { si = { tag = hir.INT } } }
      emit { "tail", hname, { "sb", "slen", "pb", "plen", si1, npi } }
    end), { { "ret", -1 } }, inputs = { [matched] = { tag = hir.INT } } }
  end), inputs = { [q] = { tag = hir.INT } } }
  return register(ctx, hname, { "sb", "slen", "pb", "plen", "si", "pi" }, hbody,
                  { [2] = true, [4] = true, [5] = true, [6] = true }, true)
end

-- `__tl_strfind(s, pat, init, plain) -> (start_1based, end_1based) | (nil, nil)`.
function lib.get_strfind_helper(ctx)
  local hname = "__tl_strfind"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local pat_at = get_pat_at_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local slen, plen, sb, pb, si, c, c2, en, anchored, pi0, j, ok =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "load", plen, "pat", LEN, inputs = { pat = { tag = hir.GROW } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  emit { "load", pb, "pat", GROW_BUF, kind = hir.RAW, inputs = { pat = { tag = hir.GROW } } }
  emit { "mov", si, "init" }
  emit { "bin", "lt", c, si, 0, inputs = { [si] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "add", si, si, slen, inputs = { [si] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
    emit { "bin", "add", si, si, 1, inputs = { [si] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, si, 1, inputs = { [si] = { tag = hir.INT } } }
  emit { "if", c, { { "const", si, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "sub", si, si, 1, inputs = { [si] = { tag = hir.INT } } } -- 0-based
  emit { "bin", "lt", c, slen, si, inputs = { [slen] = { tag = hir.INT }, [si] = { tag = hir.INT } } }
  emit { "if", c, { { "mret", { alu.NIL, alu.NIL } } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "if", "plain", nested(function()
    local lim = temp()
    emit { "bin", "sub", lim, slen, plen, inputs = { [slen] = { tag = hir.INT }, [plen] = { tag = hir.INT } } }
    emit { "loop", nested(function()
      emit { "bin", "le", c, si, lim, inputs = { [si] = { tag = hir.INT }, [lim] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "const", j, 0 }
        emit { "const", ok, 1 }
        emit { "loop", nested(function()
          emit { "bin", "lt", c2, j, plen, inputs = { [j] = { tag = hir.INT }, [plen] = { tag = hir.INT } } }
          emit { "if", c2, nested(function()
            local idx, b1, b2 = temp(), temp(), temp()
            emit { "bin", "add", idx, si, j, inputs = { [si] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
            emit { "rload", b1, "u8", sb, idx, inputs = { [sb] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
            emit { "rload", b2, "u8", pb, j, inputs = { [pb] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
            emit { "bin", "ne", c2, b1, b2, inputs = { [b1] = { tag = hir.INT }, [b2] = { tag = hir.INT } } }
            emit { "if", c2, { { "const", ok, 0 }, { "break", 0 } }, {}, inputs = { [c2] = { tag = hir.INT } } }
            emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
          end), { { "break" } }, inputs = { [c2] = { tag = hir.INT } } }
        end) }
        emit { "if", ok, nested(function()
          local st1, en1 = temp(), temp()
          emit { "bin", "add", st1, si, 1, inputs = { [si] = { tag = hir.INT } } }
          emit { "bin", "add", en1, si, plen, inputs = { [si] = { tag = hir.INT }, [plen] = { tag = hir.INT } } }
          emit { "mret", { st1, en1 } }
        end), {}, inputs = { [ok] = { tag = hir.INT } } }
        emit { "bin", "add", si, si, 1, inputs = { [si] = { tag = hir.INT } } }
      end), { { "mret", { alu.NIL, alu.NIL } } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end), nested(function()
    emit { "const", anchored, 0 }
    emit { "const", pi0, 0 }
    emit { "bin", "lt", c, 0, plen, inputs = { [plen] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      local fch = temp()
      emit { "rload", fch, "u8", pb, 0, inputs = { [pb] = { tag = hir.RAW } } }
      emit { "bin", "eq", c2, fch, 94, inputs = { [fch] = { tag = hir.INT } } } -- '^'
      emit { "if", c2, { { "const", anchored, 1 }, { "const", pi0, 1 } }, {}, inputs = { [c2] = { tag = hir.INT } } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "loop", nested(function()
      emit { "call", en, pat_at, { sb, slen, pb, plen, si, pi0 } }
      emit { "bin", "le", c, 0, en, inputs = { [en] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local st1 = temp()
        emit { "bin", "add", st1, si, 1, inputs = { [si] = { tag = hir.INT } } }
        emit { "mret", { st1, en } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "if", anchored, { { "mret", { alu.NIL, alu.NIL } } }, {}, inputs = { [anchored] = { tag = hir.INT } } }
      emit { "bin", "lt", c, si, slen, inputs = { [si] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
      emit { "if", c, { { "bin", "add", si, si, 1, inputs = { [si] = { tag = hir.INT } } } },
             { { "mret", { alu.NIL, alu.NIL } } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end), inputs = { plain = { tag = hir.INT } } }
  return register(ctx, hname, { "s", "pat", "init", "plain" }, hbody, { [3] = true, [4] = true }, false, { false, false })
end

function lib.get_strmatch_helper(ctx)
  local hname = "__tl_strmatch"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local find_fn = lib.get_strfind_helper(ctx)
  local sub_fn = lib.get_strsub_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local st, en, c, res = temp(), temp(), temp(), temp()
  emit { "mcall", nil, { st, en }, find_fn, { "s", "pat", "init", 0 } }
  emit { "bin", "eq", c, st, alu.NIL }
  emit { "if", c, { { "ret", alu.NIL } }, nested(function()
    emit { "call", res, sub_fn, { "s", st, en } }
    emit { "ret", res }
  end), inputs = { [c] = { tag = hir.INT } } }
  return register(ctx, hname, { "s", "pat", "init" }, hbody, { [3] = true }, false)
end

function lib.get_i2s_helper(ctx)
  local hname = "__tl_i2s"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local tmp, ta, fmt, n, n1, buf, da, r, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "ralloc", tmp, 32 }
  emit { "addr", ta, tmp }
  emit { "cstr", fmt, "%d" }
  emit { "ffi", n, "snprintf", "ptr,u64,cstr,i32>i32", ta, 32, fmt, "x", noescape = true }
  emit { "bin", "add", n1, n, 1, inputs = { [n] = { tag = hir.INT } } }
  emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "addr", da, buf }
  emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, ta, n, noescape = true }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, n)
  emit { "ret", d }
  return register(ctx, hname, { "x" }, hbody, { [1] = true }, false)
end

function lib.get_f2s_helper(ctx)
  local hname = "__tl_f2s"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local tmp, ta, fmt, n, n1, buf, da, r, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "ralloc", tmp, 64 }
  emit { "addr", ta, tmp }
  emit { "cstr", fmt, "%.14g" }
  emit { "ffi", n, "snprintf", "ptr,u64,cstr,f64>i32", ta, 64, fmt, "x", noescape = true }
  emit { "bin", "add", n1, n, 1, inputs = { [n] = { tag = hir.INT } } }
  emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "addr", da, buf }
  emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, ta, n, noescape = true }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, n)
  emit { "ret", d }
  return register(ctx, hname, { "x" }, hbody, { [1] = true }, false)
end

function lib.get_tonumber_helper(ctx)
  local hname = "__tl_tonumber"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local slen, sb, sa, epb, epa, epv, c, res, off, ch =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  emit { "bin", "eq", c, slen, 0, inputs = { [slen] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "addr", sa, sb }
  emit { "ralloc", epb, 8 }
  emit { "addr", epa, epb }
  emit { "bin", "eq", c, "base", 0, inputs = { base = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "ffi", res, "strtod", "ptr,ptr>f64", sa, epa, noescape = true }
  end), nested(function()
    emit { "ffi", res, "strtol", "ptr,ptr,i32>i64", sa, epa, "base", noescape = true }
  end), inputs = { [c] = { tag = hir.INT } } }
  emit { "rload", epv, "i64", epb, 0, inputs = { [epb] = { tag = hir.RAW } } }
  emit_bin_num(emit, nested, temp, "eq", c, epv, sa)
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit_ptr_add_int(emit, nested, temp, off, sa, slen)
  -- Ensure remaining bytes (if any) are ASCII whitespace.
  emit { "loop", nested(function()
    emit_bin_num(emit, nested, temp, "lt", c, epv, off)
    emit { "if", c, nested(function()
      emit { "rload", ch, "u8", epv, 0 }
      local ws = temp()
      emit { "const", ws, 0 }
      emit { "bin", "eq", c, ch, 32, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, { { "const", ws, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "le", c, 9, ch, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "le", c, ch, 13, inputs = { [ch] = { tag = hir.INT } } }
        emit { "if", c, { { "const", ws, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "if", ws, nested(function() emit_ptr_add_int(emit, nested, temp, epv, epv, 1) end),
             { { "ret", alu.NIL } }, inputs = { [ws] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "ret", res }
  return register(ctx, hname, { "s", "base" }, hbody, { [2] = true }, true)
end

function lib.get_cstr_to_str_helper(ctx)
  local hname = "__tl_cstr_to_str"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local c, n, n1, buf, da, r, d = temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit_bin_num(emit, nested, temp, "eq", c, "p", 0)
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ffi", n, "strlen", "ptr>i32", "p", noescape = true }
  emit { "bin", "add", n1, n, 1, inputs = { [n] = { tag = hir.INT } } }
  emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "addr", da, buf }
  emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, "p", n, noescape = true }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, n)
  emit { "ret", d }
  return register(ctx, hname, { "p" }, hbody, { [1] = true }, false)
end

function lib.get_cbytes_to_str_helper(ctx)
  local hname = "__tl_cbytes_to_str"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local c, n, n1, buf, da, r, d = temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "mov", n, "len" }
  emit { "bin", "lt", c, n, 0, inputs = { [n] = { tag = hir.INT } } }
  emit { "if", c, { { "const", n, 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "add", n1, n, 1, inputs = { [n] = { tag = hir.INT } } }
  emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, n, inputs = { [n] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "addr", da, buf }
    emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, "ptr", n, noescape = true }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "rstore", "u8", buf, n, 0, inputs = { [buf] = { tag = hir.RAW }, [n] = { tag = hir.INT } } }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, n)
  emit { "ret", d }
  return register(ctx, hname, { "ptr", "len" }, hbody, { [2] = true }, false)
end

-- Table helpers (monomorphic per array spec `sp`).
local function arr_kind_tag(sp)
  return sp.ctype or "val"
end

local function emit_arr_load(emit, temp, sp, buf, idx)
  local v = temp()
  if sp.ctype then
    local off = lib.byte_off_with(emit, temp, idx, sp.sz)
    emit { "rload", v, sp.ctype, buf, off, inputs = add_input({ [buf] = { tag = hir.RAW } }, off, hir.INT) }
  else
    emit { "load", v, buf, idx, inputs = add_input({ [buf] = { tag = hir.ARRAY } }, idx, hir.INT) }
  end
  return v
end

local function emit_arr_store(emit, temp, sp, buf, idx, val)
  if sp.ctype then
    local off = lib.byte_off_with(emit, temp, idx, sp.sz)
    lib.emit_raw_store_with(emit, sp.ctype, buf, off, val)
  else
    emit { "store", buf, idx, val, inputs = add_input({ [buf] = { tag = hir.ARRAY } }, idx, hir.INT) }
  end
end

local function emit_ensure_cap(emit, nested, temp, arr, sp, need)
  local p, l, b, c, nc, nb = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", l, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
  emit { "load", p, arr, GROW_CAP, inputs = add_input(nil, arr, hir.GROW) }
  emit { "load", b, arr, GROW_BUF, inputs = add_input(nil, arr, hir.GROW) }
  emit { "bin", "lt", c, p, need, inputs = add_input({ [p] = { tag = hir.INT } }, need, hir.INT) }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, p, 0, inputs = { [p] = { tag = hir.INT } } }
    emit { "if", c, { { "const", nc, 8 } }, { { "bin", "mul", nc, p, 2, inputs = { [p] = { tag = hir.INT } } } },
           inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "lt", c, nc, need, inputs = add_input({ [nc] = { tag = hir.INT } }, need, hir.INT) }
    emit { "if", c, { { "mov", nc, need } }, {}, inputs = { [c] = { tag = hir.INT } } }
    if sp.ctype then
      local bs = lib.byte_off_with(emit, temp, nc, sp.sz)
      emit { "ralloc", nb, bs, inputs = add_input(nil, bs, hir.INT) }
      emit { "bin", "lt", c, 0, l, inputs = { [l] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local bl, da, sa, r = temp(), temp(), temp(), temp()
        bl = lib.byte_off_with(emit, temp, l, sp.sz)
        emit { "addr", da, nb }
        emit { "addr", sa, b }
        emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, bl, noescape = true }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    else
      emit { "alloc", nb, nc, inputs = { [nc] = { tag = hir.INT } } }
      local j, w = temp(), temp()
      emit { "const", j, 0 }
      emit { "loop", nested(function()
        emit { "bin", "lt", c, j, l, inputs = { [j] = { tag = hir.INT }, [l] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "load", w, b, j }
          emit { "store", nb, j, w }
          emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end
    emit { "store", arr, GROW_CAP, nc }
    emit { "store", arr, GROW_BUF, nb }
    emit { "mov", b, nb }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  return l, b
end

function lib.get_tinsert_at_helper(ctx, sp)
  local hname = "__tl_tinsert_" .. arr_kind_tag(sp)
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp, with_int = make_builder()
  local l0, need, c, idx, cnt, r = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", l0, "arr", LEN, inputs = { arr = { tag = hir.GROW } } }
  emit { "bin", "add", need, l0, 1, inputs = { [l0] = { tag = hir.INT } } }
  local l, b = emit_ensure_cap(emit, nested, temp, "arr", sp, need)
  emit { "bin", "sub", idx, "pos", 1, inputs = { pos = { tag = hir.INT } } }
  emit { "bin", "lt", c, idx, 0, inputs = { [idx] = { tag = hir.INT } } }
  emit { "if", c, { { "halt", hir.ERR_BOUNDS } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, l, idx, inputs = { [l] = { tag = hir.INT }, [idx] = { tag = hir.INT } } }
  emit { "if", c, { { "halt", hir.ERR_BOUNDS } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "sub", cnt, l, idx, inputs = { [l] = { tag = hir.INT }, [idx] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, cnt, inputs = { [cnt] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    if sp.ctype then
      local da, sa, boff, bcnt = temp(), temp(), lib.byte_off_with(emit, temp, idx, sp.sz), lib.byte_off_with(emit, temp, cnt, sp.sz)
      emit { "addr", sa, b }
      emit_ptr_add_int(emit, nested, temp, sa, sa, boff)
      emit_ptr_add_int(emit, nested, temp, da, sa, sp.sz)
      emit { "ffi", r, "memmove", "ptr,ptr,u64>ptr", da, sa, bcnt, noescape = true }
    else
      local j, j1, w = temp(), temp(), temp()
      emit { "mov", j, l }
      emit { "loop", nested(function()
        emit { "bin", "lt", c, idx, j, inputs = { [idx] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "sub", j1, j, 1, inputs = { [j] = { tag = hir.INT } } }
          emit { "load", w, b, j1 }
          emit { "store", b, j, w }
          emit { "mov", j, j1 }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_arr_store(emit, temp, sp, b, idx, "val")
  emit { "store", "arr", LEN, need }
  emit { "ret", 0 }
  local sp_flags = { [2] = true }
  if sp.ctype then sp_flags[3] = true end
  return register(ctx, hname, { "arr", "pos", "val" }, hbody, sp_flags, true)
end

function lib.get_tremove_helper(ctx, sp)
  local hname = "__tl_tremove_" .. arr_kind_tag(sp)
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local l, b, idx, c, nl, cnt, r = temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", l, "arr", LEN, inputs = { arr = { tag = hir.GROW } } }
  emit { "bin", "eq", c, l, 0, inputs = { [l] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", b, "arr", GROW_BUF, inputs = { arr = { tag = hir.GROW } } }
  emit { "bin", "eq", c, "pos", 0, inputs = { pos = { tag = hir.INT } } }
  emit { "if", c, { { "bin", "sub", idx, l, 1, inputs = { [l] = { tag = hir.INT } } } },
         { { "bin", "sub", idx, "pos", 1, inputs = { pos = { tag = hir.INT } } } },
         inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, idx, 0, inputs = { [idx] = { tag = hir.INT } } }
  emit { "if", c, { { "halt", hir.ERR_BOUNDS } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "le", c, l, idx, inputs = { [l] = { tag = hir.INT }, [idx] = { tag = hir.INT } } }
  emit { "if", c, { { "halt", hir.ERR_BOUNDS } }, {}, inputs = { [c] = { tag = hir.INT } } }
  local val = emit_arr_load(emit, temp, sp, b, idx)
  emit { "bin", "sub", nl, l, 1, inputs = { [l] = { tag = hir.INT } } }
  emit { "bin", "sub", cnt, nl, idx, inputs = { [nl] = { tag = hir.INT }, [idx] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, cnt, inputs = { [cnt] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    if sp.ctype then
      local da, sa, boff, bcnt = temp(), temp(), lib.byte_off_with(emit, temp, idx, sp.sz), lib.byte_off_with(emit, temp, cnt, sp.sz)
      emit { "addr", da, b }
      emit_ptr_add_int(emit, nested, temp, da, da, boff)
      emit_ptr_add_int(emit, nested, temp, sa, da, sp.sz)
      emit { "ffi", r, "memmove", "ptr,ptr,u64>ptr", da, sa, bcnt, noescape = true }
    else
      local j, j1, w = temp(), temp(), temp()
      emit { "mov", j, idx }
      emit { "loop", nested(function()
        emit { "bin", "lt", c, j, nl, inputs = { [j] = { tag = hir.INT }, [nl] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "add", j1, j, 1, inputs = { [j] = { tag = hir.INT } } }
          emit { "load", w, b, j1 }
          emit { "store", b, j, w }
          emit { "mov", j, j1 }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "store", "arr", LEN, nl }
  if sp.is_bool then
    local bv = temp()
    emit { "if", val, { { "const", bv, alu.TRUE } }, { { "const", bv, alu.FALSE } }, inputs = { [val] = { tag = hir.INT } } }
    emit { "ret", bv }
  else
    emit { "ret", val }
  end
  return register(ctx, hname, { "arr", "pos" }, hbody, { [2] = true }, sp.ctype ~= nil and not sp.is_bool)
end

function lib.get_tmove_helper(ctx, sp)
  local hname = "__tl_tmove_" .. arr_kind_tag(sp)
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local c, cnt, fi, ti, need, b1, b2, r = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "bin", "lt", c, "e", "f", inputs = { e = { tag = hir.INT }, f = { tag = hir.INT } } }
  emit { "if", c, { { "ret", "a2" } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "sub", cnt, "e", "f", inputs = { e = { tag = hir.INT }, f = { tag = hir.INT } } }
  emit { "bin", "add", cnt, cnt, 1, inputs = { [cnt] = { tag = hir.INT } } }
  emit { "bin", "sub", fi, "f", 1, inputs = { f = { tag = hir.INT } } }
  emit { "bin", "sub", ti, "t", 1, inputs = { t = { tag = hir.INT } } }
  emit { "bin", "add", need, ti, cnt, inputs = { [ti] = { tag = hir.INT }, [cnt] = { tag = hir.INT } } }
  local l2 = emit_ensure_cap(emit, nested, temp, "a2", sp, need)
  emit { "load", b1, "a1", GROW_BUF, inputs = { a1 = { tag = hir.GROW } } }
  emit { "load", b2, "a2", GROW_BUF, inputs = { a2 = { tag = hir.GROW } } }
  if sp.ctype then
    local da, sa, foff, toff, bcnt =
      temp(), temp(), lib.byte_off_with(emit, temp, fi, sp.sz), lib.byte_off_with(emit, temp, ti, sp.sz), lib.byte_off_with(emit, temp, cnt, sp.sz)
    emit { "addr", sa, b1 }; emit_ptr_add_int(emit, nested, temp, sa, sa, foff)
    emit { "addr", da, b2 }; emit_ptr_add_int(emit, nested, temp, da, da, toff)
    emit { "ffi", r, "memmove", "ptr,ptr,u64>ptr", da, sa, bcnt, noescape = true }
  else
    local j, si, di, w = temp(), temp(), temp(), temp()
    emit { "bin", "lt", c, fi, ti, inputs = { [fi] = { tag = hir.INT }, [ti] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "sub", j, cnt, 1, inputs = { [cnt] = { tag = hir.INT } } }
      emit { "loop", nested(function()
        emit { "bin", "le", c, 0, j, inputs = { [j] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "add", si, fi, j, inputs = { [fi] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
          emit { "bin", "add", di, ti, j, inputs = { [ti] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
          emit { "load", w, b1, si }; emit { "store", b2, di, w }
          emit { "bin", "sub", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end), nested(function()
      emit { "const", j, 0 }
      emit { "loop", nested(function()
        emit { "bin", "lt", c, j, cnt, inputs = { [j] = { tag = hir.INT }, [cnt] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "add", si, fi, j, inputs = { [fi] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
          emit { "bin", "add", di, ti, j, inputs = { [ti] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
          emit { "load", w, b1, si }; emit { "store", b2, di, w }
          emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end), inputs = { [c] = { tag = hir.INT } } }
  end
  emit { "bin", "lt", c, l2, need, inputs = { [l2] = { tag = hir.INT }, [need] = { tag = hir.INT } } }
  emit { "if", c, { { "store", "a2", LEN, need } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", "a2" }
  return register(ctx, hname, { "a1", "f", "e", "t", "a2" }, hbody, { [2] = true, [3] = true, [4] = true }, false)
end

-- In-place heapsort (O(n log n) worst-case, O(1) space, zero recursion).
function lib.get_tsort_helper(ctx, sp, has_comp)
  local hname = "__tl_tsort_" .. arr_kind_tag(sp) .. (has_comp and "_cmp" or "")
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local l, b, c, i, n, root, child, right = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local function emit_lt(dst, a, bv)
    if has_comp then
      local fn_ptr, r = temp(), temp()
      emit { "load", fn_ptr, "cmp", 0, inputs = { cmp = { tag = hir.TABLE } } }
      emit { "calli", r, fn_ptr, { "cmp", a, bv } }
      emit { "bin", "eq", dst, r, alu.TRUE }
    else
      local tk = sp.ctype == "f64" and hir.FLOAT or hir.INT
      emit { "bin", "lt", dst, a, bv, inputs = add_input(add_input(nil, a, tk), bv, tk) }
    end
  end
  local function emit_sift(start_var, count_var)
    emit { "mov", root, start_var }
    emit { "loop", nested(function()
      emit { "bin", "mul", child, root, 2, inputs = { [root] = { tag = hir.INT } } }
      emit { "bin", "add", child, child, 1, inputs = { [child] = { tag = hir.INT } } }
      emit { "bin", "lt", c, child, count_var, inputs = add_input({ [child] = { tag = hir.INT } }, count_var, hir.INT) }
      emit { "if", c, nested(function()
        emit { "bin", "add", right, child, 1, inputs = { [child] = { tag = hir.INT } } }
        local vc = emit_arr_load(emit, temp, sp, b, child)
        emit { "bin", "lt", c, right, count_var, inputs = add_input({ [right] = { tag = hir.INT } }, count_var, hir.INT) }
        emit { "if", c, nested(function()
          local vr = emit_arr_load(emit, temp, sp, b, right)
          local lt = temp()
          emit_lt(lt, vc, vr)
          emit { "if", lt, { { "mov", child, right }, { "mov", vc, vr } }, {}, inputs = { [lt] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
        local vroot = emit_arr_load(emit, temp, sp, b, root)
        local lt2 = temp()
        emit_lt(lt2, vroot, vc)
        emit { "if", lt2, nested(function()
          emit_arr_store(emit, temp, sp, b, root, vc)
          emit_arr_store(emit, temp, sp, b, child, vroot)
          emit { "mov", root, child }
        end), { { "break", 0 } }, inputs = { [lt2] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end
  emit { "load", l, "arr", LEN, inputs = { arr = { tag = hir.GROW } } }
  emit { "bin", "le", c, l, 1, inputs = { [l] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", b, "arr", GROW_BUF, inputs = { arr = { tag = hir.GROW } } }
  -- Heapify
  emit { "bin", "shr", i, l, 1, inputs = { [l] = { tag = hir.INT } } }
  emit { "bin", "sub", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
  emit { "loop", nested(function()
    emit { "bin", "le", c, 0, i, inputs = { [i] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit_sift(i, l)
      emit { "bin", "sub", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  -- Extract max
  emit { "bin", "sub", n, l, 1, inputs = { [l] = { tag = hir.INT } } }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, 0, n, inputs = { [n] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      local v0 = emit_arr_load(emit, temp, sp, b, 0)
      local vn = emit_arr_load(emit, temp, sp, b, n)
      emit_arr_store(emit, temp, sp, b, 0, vn)
      emit_arr_store(emit, temp, sp, b, n, v0)
      emit_sift(0, n)
      emit { "bin", "sub", n, n, 1, inputs = { [n] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "ret", 0 }
  local params = has_comp and { "arr", "cmp" } or { "arr" }
  return register(ctx, hname, params, hbody, {}, true)
end

function lib.get_tconcat_helper(ctx, ekind)
  local hname = "__tl_tconcat_" .. ekind
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local i2s = ekind == "i32" and lib.get_i2s_helper(ctx) or nil
  local f2s = ekind == "f64" and lib.get_f2s_helper(ctx) or nil
  local hbody, emit, nested, temp = make_builder()
  local l, seplen, sepb, buf, c, tot, tot1, idx, end_i, off, k, ab, da, sa, r, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", l, "arr", LEN, inputs = { arr = { tag = hir.GROW } } }
  emit { "mov", end_i, "j" }
  emit { "bin", "lt", c, end_i, 0, inputs = { [end_i] = { tag = hir.INT } } }
  emit { "if", c, { { "mov", end_i, l } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, end_i, "i", inputs = { [end_i] = { tag = hir.INT }, i = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "ralloc", buf, 1 }
    emit { "rstore", "u8", buf, 0, 0, inputs = { [buf] = { tag = hir.RAW } } }
    lib.emit_grow_header_with(emit, d, G_STR, 0, lib.fnv1a_32(""), buf)
    emit { "ret", d }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", seplen, "sep", LEN, inputs = { sep = { tag = hir.GROW } } }
  emit { "load", sepb, "sep", GROW_BUF, kind = hir.RAW, inputs = { sep = { tag = hir.GROW } } }
  emit { "load", ab, "arr", GROW_BUF, inputs = { arr = { tag = hir.GROW } } }
  local function elem_str(idx0)
    local es = temp()
    if ekind == "str" then
      emit { "load", es, ab, idx0, inputs = { [ab] = { tag = hir.ARRAY }, [idx0] = { tag = hir.INT } } }
    elseif ekind == "i32" then
      local v, o = temp(), lib.byte_off_with(emit, temp, idx0, 4)
      emit { "rload", v, "i32", ab, o, inputs = { [ab] = { tag = hir.RAW }, [o] = { tag = hir.INT } } }
      emit { "call", es, i2s, { v } }
    else
      local v, o = temp(), lib.byte_off_with(emit, temp, idx0, 8)
      emit { "rload", v, "f64", ab, o, inputs = { [ab] = { tag = hir.RAW }, [o] = { tag = hir.INT } } }
      emit { "call", es, f2s, { v } }
    end
    return es
  end
  -- Pass 1: total byte length.
  emit { "const", tot, 0 }
  emit { "bin", "sub", idx, "i", 1, inputs = { i = { tag = hir.INT } } }
  emit { "const", k, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, idx, end_i, inputs = { [idx] = { tag = hir.INT }, [end_i] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "lt", c, 0, k, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, { { "bin", "add", tot, tot, seplen, inputs = { [tot] = { tag = hir.INT }, [seplen] = { tag = hir.INT } } } }, {},
             inputs = { [c] = { tag = hir.INT } } }
      local es = elem_str(idx)
      local el = temp()
      emit { "load", el, es, LEN, inputs = { [es] = { tag = hir.GROW } } }
      emit { "bin", "add", tot, tot, el, inputs = { [tot] = { tag = hir.INT }, [el] = { tag = hir.INT } } }
      emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
      emit { "bin", "add", k, k, 1, inputs = { [k] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "bin", "add", tot1, tot, 1, inputs = { [tot] = { tag = hir.INT } } }
  emit { "ralloc", buf, tot1, inputs = { [tot1] = { tag = hir.INT } } }
  -- Pass 2: copy bytes.
  emit { "const", off, 0 }
  emit { "bin", "sub", idx, "i", 1, inputs = { i = { tag = hir.INT } } }
  emit { "const", k, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, idx, end_i, inputs = { [idx] = { tag = hir.INT }, [end_i] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "lt", c, 0, k, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "lt", c, 0, seplen, inputs = { [seplen] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "addr", da, buf }; emit_ptr_add_int(emit, nested, temp, da, da, off)
          emit { "addr", sa, sepb }
          emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, seplen, noescape = true }
          emit { "bin", "add", off, off, seplen, inputs = { [off] = { tag = hir.INT }, [seplen] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      local es = elem_str(idx)
      local el, eb = temp(), temp()
      emit { "load", el, es, LEN, inputs = { [es] = { tag = hir.GROW } } }
      emit { "bin", "lt", c, 0, el, inputs = { [el] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", eb, es, GROW_BUF, kind = hir.RAW, inputs = { [es] = { tag = hir.GROW } } }
        emit { "addr", da, buf }; emit_ptr_add_int(emit, nested, temp, da, da, off)
        emit { "addr", sa, eb }
        emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, el, noescape = true }
        emit { "bin", "add", off, off, el, inputs = { [off] = { tag = hir.INT }, [el] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
      emit { "bin", "add", k, k, 1, inputs = { [k] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, tot)
  emit { "ret", d }
  return register(ctx, hname, { "arr", "sep", "i", "j" }, hbody, { [3] = true, [4] = true }, false)
end

-- IO helpers (FILE * pointer; returns G_STR or nil on EOF).
function lib.get_file_read_all_helper(ctx)
  local hname = "__tl_fread_all"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local cur, sz, sz1, buf, da, nread, r, d, c = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "ffi", cur, "ftell", "ptr>i64", "fp", noescape = true }
  emit { "ffi", r, "fseek", "ptr,i64,i32>i32", "fp", 0, 2, noescape = true } -- SEEK_END = 2
  emit { "ffi", sz, "ftell", "ptr>i64", "fp", noescape = true }
  emit { "ffi", r, "fseek", "ptr,i64,i32>i32", "fp", cur, 0, noescape = true } -- SEEK_SET = 0
  emit_bin_num(emit, nested, temp, "sub", sz, sz, cur)
  emit_bin_num(emit, nested, temp, "lt", c, sz, 0)
  emit { "if", c, { { "const", sz, 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit_bin_num(emit, nested, temp, "add", sz1, sz, 1)
  emit { "ralloc", buf, sz1 }
  emit { "addr", da, buf }
  emit { "ffi", nread, "fread", "ptr,u64,u64,ptr>i64", da, 1, sz, "fp", noescape = true }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, nread)
  emit { "ret", d }
  return register(ctx, hname, { "fp" }, hbody, { [1] = true }, false)
end

function lib.get_file_read_line_helper(ctx)
  local hname = "__tl_fread_line"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local tmp, ta, res, n, n1, buf, da, r, c, ch, d =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "ralloc", tmp, 4096 }
  emit { "addr", ta, tmp }
  emit { "ffi", res, "fgets", "ptr,i32,ptr>ptr", ta, 4096, "fp", noescape = true }
  emit_bin_num(emit, nested, temp, "eq", c, res, 0)
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ffi", n, "strlen", "ptr>i32", ta, noescape = true }
  -- Strip trailing '\n' and '\r'.
  emit { "bin", "lt", c, 0, n, inputs = { [n] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    local ni = temp()
    emit { "bin", "sub", ni, n, 1, inputs = { [n] = { tag = hir.INT } } }
    emit { "rload", ch, "u8", tmp, ni, inputs = { [tmp] = { tag = hir.RAW }, [ni] = { tag = hir.INT } } }
    emit { "bin", "eq", c, ch, 10, inputs = { [ch] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", n, ni } }, {}, inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, n, inputs = { [n] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    local ni = temp()
    emit { "bin", "sub", ni, n, 1, inputs = { [n] = { tag = hir.INT } } }
    emit { "rload", ch, "u8", tmp, ni, inputs = { [tmp] = { tag = hir.RAW }, [ni] = { tag = hir.INT } } }
    emit { "bin", "eq", c, ch, 13, inputs = { [ch] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", n, ni } }, {}, inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "add", n1, n, 1, inputs = { [n] = { tag = hir.INT } } }
  emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "addr", da, buf }
  emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, ta, n, noescape = true }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, n)
  emit { "ret", d }
  return register(ctx, hname, { "fp" }, hbody, { [1] = true }, false)
end

function lib.get_file_read_n_helper(ctx)
  local hname = "__tl_fread_n"
  if ctx.helpers[hname] then return hname end
  ctx.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local n1, buf, da, nread, c, d = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "bin", "add", n1, "n", 1, inputs = { n = { tag = hir.INT } } }
  emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "addr", da, buf }
  emit { "ffi", nread, "fread", "ptr,u64,u64,ptr>i64", da, 1, "n", "fp", noescape = true }
  emit_bin_num(emit, nested, temp, "eq", c, nread, 0)
  emit { "if", c, nested(function()
    emit { "bin", "lt", c, 0, "n", inputs = { n = { tag = hir.INT } } }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  lib.emit_finish_str_with(emit, nested, temp, d, buf, nread)
  emit { "ret", d }
  return register(ctx, hname, { "fp", "n" }, hbody, { [1] = true, [2] = true }, false)
end

return lib
