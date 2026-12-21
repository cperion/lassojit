-- Dynamic Lua / `any` runtime helpers for TealJIT (Gradual Lua Phase G1).
--
-- Keeps all dynamic value operations on the exact same 5-tag universe as strict Teal:
--   * SHAPE == clo_tbaa         -> closure / function
--   * SHAPE >= 0 (hir.SHAPES)   -> DynTable (8 inline slots + META + lazy 3-word EXT)
--   * SHAPE < 0 (~= clo_tbaa)   -> strict Teal record / tuple / map / flat SoA
--   * GROW (KIND == G_STR)      -> immutable NUL-terminated string
--   * GROW (KIND ~= G_STR)      -> strict Teal typed array (accessible in-place from any/.lua)
--
-- Hot paths stay inline in HIR so PE/LBBV specialize tags, shapes, and array kinds away;
-- cold/slow paths (metatable-ready hooks, string-to-number coercion, hash/overflow growth,
-- errors via `throw`) live in helpers registered here.
local alu = require "alu"
local hir = require "hir"
local lib = require "teal_lib"

local dyn = {}

local TAG, SHAPE, KIND, META, LEN = hir.TAG, hir.SHAPE, hir.KIND, hir.META, hir.LEN
local EXT, INLINE = hir.EXT, hir.INLINE_SLOTS
local GROW_CAP, GROW_BUF = hir.GROW_CAP, hir.GROW_BUF
local G_EMPTY, G_U8, G_I32, G_F64, G_VAL, G_STR =
  hir.G_EMPTY, hir.G_U8, hir.G_I32, hir.G_F64, hir.G_VAL, hir.G_STR

dyn.EXT_OVER = 0   -- G_VAL grow for symbol-keyed fields at slot >= 8
dyn.EXT_ARR  = 1   -- typed GROW for dense 1..len integer keys
dyn.EXT_HASH = 2   -- open-addressed {any:any} map for sparse / arbitrary keys

local ARITH_OP_ID = { ["+"] = 1, ["-"] = 2, ["*"] = 3, ["/"] = 4, ["//"] = 5, ["%"] = 6, ["^"] = 7 }
local ARITH_MM = {
  ["+"] = "__add", ["-"] = "__sub", ["*"] = "__mul", ["/"] = "__div",
  ["//"] = "__idiv", ["%"] = "__mod", ["^"] = "__pow",
}
local BIT_MM = {
  band = "__band", bor = "__bor", bxor = "__bxor", shl = "__shl", shr = "__shr",
}

local function emit_truth_int(emit, temp, v, dst)
  local c, d = temp(), dst or temp()
  emit { "bin", "ne", c, v, alu.NIL }
  emit { "if", c, { { "bin", "ne", d, v, alu.FALSE } }, { { "const", d, 0 } },
         inputs = { [c] = { tag = hir.INT } } }
  return d
end

local function emit_norm_mrets(emit, nested, temp, nr, dsts)
  for j = 1, #dsts do
    local ok = temp()
    emit { "bin", "le", ok, j, nr, inputs = { [nr] = { tag = hir.INT } } }
    emit { "if", ok, {}, { { "const", dsts[j], alu.NIL } }, inputs = { [ok] = { tag = hir.INT } } }
  end
end

dyn.emit_norm_mrets = emit_norm_mrets

function dyn.emit_pack_grow(emit, temp, args, dst)
  local d = dst or temp()
  local n = #args
  if n == 0 then
    lib.emit_grow_header_with(emit, d, G_VAL, 0, 0, 0)
    return d
  end
  local buf = temp()
  emit { "alloc", buf, n }
  for j = 1, n do emit { "store", buf, j - 1, args[j] } end
  lib.emit_grow_header_with(emit, d, G_VAL, n, n, buf)
  return d
end

local function add_input(inp, x, tag)
  if type(x) == "string" and tag then
    inp = inp or {}
    inp[x] = { tag = tag }
  end
  return inp
end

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
  local function temp() ntmp = ntmp + 1; return "_d" .. ntmp end
  local function with_int(val, tc, fn)
    if (alu.is(val) and alu.kind(val) == "int") or tc == "sure_int" then return fn() end
    local k, c = temp(), temp()
    emit { "tag", k, val }
    emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
    emit { "if", c, nested(fn), { { "halt", hir.ERR_TYPE } }, inputs = { [c] = { tag = hir.INT } } }
  end
  return hbody, emit, nested, temp, with_int
end

local function register(ctx, hname, params, body, scalar_params, returns_scalar, returns_scalars)
  ctx.prog[hname] = {
    params = params, body = body, scalar_params = scalar_params or {},
    returns_scalar = returns_scalar == true,
    returns_scalars = returns_scalars, expanded = true,
  }
  ctx.order[#ctx.order + 1] = hname
  return hname
end

function dyn.init(ctx, clo_tbaa)
  ctx.dyn = {
    ext_tbaa = ctx.alloc_tbaa(),
    clo_tbaa = clo_tbaa,
    syms = {},
    need_str_to_sym = false,
    need_dyn_sym_get = false,
    need_dyn_sym_set = false,
    need_pairs_fields = false,
    allow_strict = false,
    strict_recs = {},
    strict_maps = {},
    need_strict_getfield = false,
    need_strict_setfield = false,
    need_strict_getindex = false,
    need_strict_setindex = false,
    need_strict_len = false,
    helpers = {},
    mm_helpers = {},
    err_helpers = {},
    err_next = 0,
    val_map = nil,
  }
end

function dyn.enable_strict(ctx)
  ctx.dyn.allow_strict = true
end

function dyn.register_strict_rec(ctx, entry)
  ctx.dyn.strict_recs[#ctx.dyn.strict_recs + 1] = entry
end

function dyn.register_strict_map(ctx, entry)
  ctx.dyn.strict_maps[#ctx.dyn.strict_maps + 1] = entry
end

local emit_f2i_branch

function dyn.emit_boundary_coerce(ctx, emit, nested, temp, val, tc, dst)
  if tc == "any" or tc == "other" or tc == "nil" or not tc then
    if dst and dst ~= val then emit { "mov", dst, val }; return dst end
    return val
  end
  local d = dst or temp()
  local tg, c = temp(), temp()
  emit { "tag", tg, val }
  if tc == "float" then
    emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", d, val } }, nested(function()
      emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, { { "bin", "add", d, val, alu.float(0.0), inputs = add_input(nil, val, hir.INT) } },
             nested(function() dyn.emit_throw(ctx, emit, nested, temp, "type mismatch at typed boundary") end),
             inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
    return d
  elseif tc == "int" then
    emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", d, val } }, nested(function()
      emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_f2i_branch(emit, nested, temp, val, function(iv)
          emit { "mov", d, iv }
        end, function()
          dyn.emit_throw(ctx, emit, nested, temp, "type mismatch at typed boundary")
        end)
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "type mismatch at typed boundary")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
    return d
  elseif tc == "bool" then
    emit { "bin", "eq", c, tg, hir.BOOL, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", d, val } },
           nested(function() dyn.emit_throw(ctx, emit, nested, temp, "type mismatch at typed boundary") end),
           inputs = { [c] = { tag = hir.INT } } }
    return d
  elseif tc == "string" then
    local gk = temp()
    emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", gk, val, KIND, inputs = add_input(nil, val, hir.GROW) }
      emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
      emit { "if", c, { { "mov", d, val } },
             nested(function() dyn.emit_throw(ctx, emit, nested, temp, "type mismatch at typed boundary") end),
             inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "type mismatch at typed boundary")
    end), inputs = { [c] = { tag = hir.INT } } }
    return d
  end
  if dst and dst ~= val then emit { "mov", dst, val }; return dst end
  return val
end

function dyn.intern_sym(ctx, name)
  local id = hir.symbol(name)
  ctx.dyn.syms[name] = id
  return id
end

local function get_val_map(ctx)
  if not ctx.dyn.val_map then
    ctx.dyn.val_map = lib.get_map_helpers(ctx, "val", "val")
  end
  return ctx.dyn.val_map
end

function dyn.emit_str_lit(emit, nested, temp, text, dst)
  local d, b, len = dst or temp(), temp(), #text
  emit { "ralloc", b, len + 1 }
  if len > 0 then
    local s, da, sa, r = temp(), temp(), temp(), temp()
    emit { "cstr", s, text }
    emit { "addr", da, b }
    emit { "addr", sa, s }
    emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, len, noescape = true }
  end
  emit { "rstore", "u8", b, len, 0, inputs = { [b] = { tag = hir.RAW } } }
  lib.emit_grow_header_with(emit, d, G_STR, len, lib.fnv1a_32(text), b)
  return d
end

function dyn.get_throw_helper(ctx, msg)
  local hname = ctx.dyn.err_helpers[msg]
  if hname then return hname end
  ctx.dyn.err_next = ctx.dyn.err_next + 1
  hname = "__dyn_err_" .. ctx.dyn.err_next
  ctx.dyn.err_helpers[msg] = hname
  local hbody, emit, nested, temp = make_builder()
  local s = dyn.emit_str_lit(emit, nested, temp, msg)
  emit { "throw", s }
  emit { "ret", alu.NIL }
  return register(ctx, hname, {}, hbody, {}, true)
end

function dyn.emit_throw(ctx, emit, nested, temp, msg)
  emit { "call", temp(), dyn.get_throw_helper(ctx, msg), {}, kind = hir.NIL }
end

function dyn.emit_new(emit, dst)
  emit { "alloc", dst, INLINE }
  emit { "store", dst, TAG, hir.TABLE }
  emit { "store", dst, SHAPE, 0 }
  emit { "store", dst, META, alu.NIL }
  emit { "store", dst, EXT, alu.NIL }
  return dst
end

-- Helper: test if FLOAT `fval` is an exact 32-bit signed integer; if so, convert via lrint -> INT.
emit_f2i_branch = function(emit, nested, temp, fval, on_int, on_other)
  local fl, c1, c2, c3, iv = temp(), temp(), temp(), temp(), temp()
  emit { "un", "floor", fl, fval, inputs = add_input(nil, fval, hir.FLOAT) }
  emit { "bin", "eq", c1, fl, fval, inputs = add_input({ [fl] = { tag = hir.FLOAT } }, fval, hir.FLOAT) }
  emit { "if", c1, nested(function()
    emit { "bin", "le", c2, alu.float(-2147483648.0), fval, inputs = add_input(nil, fval, hir.FLOAT) }
    emit { "if", c2, nested(function()
      emit { "bin", "le", c3, fval, alu.float(2147483647.0), inputs = add_input(nil, fval, hir.FLOAT) }
      emit { "if", c3, nested(function()
        emit { "ffi", iv, "lrint", "f64>i32", fval, noescape = true }
        on_int(iv)
      end), nested(on_other), inputs = { [c3] = { tag = hir.INT } } }
    end), nested(on_other), inputs = { [c2] = { tag = hir.INT } } }
  end), nested(on_other), inputs = { [c1] = { tag = hir.INT } } }
end

local function emit_is_dyn_table(emit, nested, temp, t, on_yes, on_no)
  local c = temp()
  emit { "tag", c, t }
  emit { "bin", "eq", c, c, hir.TABLE, inputs = { [c] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", c, t, SHAPE, inputs = add_input(nil, t, hir.TABLE) }
    emit { "bin", "le", c, 0, c, inputs = { [c] = { tag = hir.INT } } }
    emit { "if", c, nested(on_yes), nested(on_no), inputs = { [c] = { tag = hir.INT } } }
  end), nested(on_no), inputs = { [c] = { tag = hir.INT } } }
end

local function emit_is_str(emit, nested, temp, v, on_yes, on_no)
  local tg, gk, c = temp(), temp(), temp()
  emit { "tag", tg, v }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", gk, v, KIND, inputs = add_input(nil, v, hir.GROW) }
    emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, nested(on_yes), nested(on_no), inputs = { [c] = { tag = hir.INT } } }
  end), nested(on_no), inputs = { [c] = { tag = hir.INT } } }
end

function dyn.get_ensure_ext_helper(ctx)
  local hname = "__dyn_ensure_ext"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local e, c = temp(), temp()
  emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
  emit { "bin", "eq", c, e, alu.NIL }
  emit { "if", c, nested(function()
    emit { "alloc", e, 3 }
    emit { "store", e, TAG, hir.TABLE }
    emit { "store", e, SHAPE, ctx.dyn.ext_tbaa }
    emit { "store", e, dyn.EXT_OVER, alu.NIL }
    emit { "store", e, dyn.EXT_ARR, alu.NIL }
    emit { "store", e, dyn.EXT_HASH, alu.NIL }
    emit { "store", "t", EXT, e }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", e }
  return register(ctx, hname, { "t" }, hbody, {}, false)
end

function dyn.get_ext_over_push_helper(ctx)
  local hname = "__dyn_ext_over_push"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local ensure_ext = dyn.get_ensure_ext_helper(ctx)
  local hbody, emit, nested, temp, with_int = make_builder()
  local e, ov, c = temp(), temp(), temp()
  emit { "call", e, ensure_ext, { "t" }, kind = hir.TABLE }
  emit { "load", ov, e, dyn.EXT_OVER, inputs = { [e] = { tag = hir.TABLE } } }
  emit { "bin", "eq", c, ov, alu.NIL }
  emit { "if", c, nested(function()
    lib.emit_grow_header_with(emit, ov, G_VAL, 0, 0, 0)
    emit { "store", e, dyn.EXT_OVER, ov }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  lib.emit_push_with(emit, nested, temp, with_int, ov, { gk = G_VAL }, "val", "other")
  emit { "ret", 0 }
  return register(ctx, hname, { "t", "val" }, hbody, {}, true)
end

function dyn.get_ensure_hash_helper(ctx)
  local hname = "__dyn_ensure_hash"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local ensure_ext = dyn.get_ensure_ext_helper(ctx)
  local vm = get_val_map(ctx)
  local hbody, emit, nested, temp = make_builder()
  local e, h, c = temp(), temp(), temp()
  emit { "call", e, ensure_ext, { "t" }, kind = hir.TABLE }
  emit { "load", h, e, dyn.EXT_HASH, inputs = { [e] = { tag = hir.TABLE } } }
  emit { "bin", "eq", c, h, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", h, vm.new, { 8 }, kind = hir.TABLE }
    emit { "store", e, dyn.EXT_HASH, h }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", h }
  return register(ctx, hname, { "t" }, hbody, {}, false)
end

-- Widen a scalar GROW (G_I32 / G_F64 / G_U8) in-place to G_VAL.
function dyn.get_arr_widen_to_val_helper(ctx)
  local hname = "__dyn_arr_widen_to_val"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local gk, l, p, b, nc, nb, j, c, w, off, bv =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", gk, "arr", KIND, inputs = { arr = { tag = hir.GROW } } }
  emit { "bin", "eq", c, gk, G_VAL, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", l, "arr", LEN, inputs = { arr = { tag = hir.GROW } } }
  emit { "load", p, "arr", GROW_CAP, kind = hir.INT, inputs = { arr = { tag = hir.GROW } } }
  emit { "load", b, "arr", GROW_BUF, kind = hir.RAW, inputs = { arr = { tag = hir.GROW } } }
  emit { "bin", "lt", c, p, 8, inputs = { [p] = { tag = hir.INT } } }
  emit { "if", c, { { "const", nc, 8 } }, { { "mov", nc, p } }, inputs = { [c] = { tag = hir.INT } } }
  emit { "alloc", nb, nc, inputs = { [nc] = { tag = hir.INT } } }
  emit { "const", j, 0 }
  local function copy_loop(ctype, sz, is_bool)
    emit { "loop", nested(function()
      emit { "bin", "lt", c, j, l, inputs = { [j] = { tag = hir.INT }, [l] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        off = lib.byte_off_with(emit, temp, j, sz)
        emit { "rload", w, ctype, b, off, inputs = { [b] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
        if is_bool then
          emit { "if", w, { { "const", bv, alu.TRUE } }, { { "const", bv, alu.FALSE } } }
          emit { "store", nb, j, bv, inputs = { [nb] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
        else
          emit { "store", nb, j, w, inputs = { [nb] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
        end
        emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end
  emit { "bin", "eq", c, gk, G_I32, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function() copy_loop("i32", 4, false) end), nested(function()
    emit { "bin", "eq", c, gk, G_F64, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, nested(function() copy_loop("f64", 8, false) end), nested(function()
      copy_loop("u8", 1, true)
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
  emit { "store", "arr", GROW_CAP, nc }
  emit { "store", "arr", GROW_BUF, nb }
  emit { "store", "arr", KIND, G_VAL }
  emit { "ret", 0 }
  return register(ctx, hname, { "arr" }, hbody, {}, true)
end

-- Push a value onto a GROW whose kind may widen to G_VAL if `val`'s tag doesn't match.
local function get_dyn_grow_push_helper(ctx)
  local hname = "__dyn_grow_push"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local widen = dyn.get_arr_widen_to_val_helper(ctx)
  local push_i32 = lib.get_push_helper(ctx, { gk = G_I32, ctype = "i32", sz = 4, req = hir.INT })
  local push_f64 = lib.get_push_helper(ctx, { gk = G_F64, ctype = "f64", sz = 8, req = nil })
  local push_u8  = lib.get_push_helper(ctx, { gk = G_U8,  ctype = "u8",  sz = 1, req = hir.INT })
  local push_val = lib.get_push_helper(ctx, { gk = G_VAL })
  local hbody, emit, nested, temp = make_builder()
  local gk, tv, c, bv = temp(), temp(), temp(), temp()
  emit { "load", gk, "arr", KIND, inputs = { arr = { tag = hir.GROW } } }
  emit { "tag", tv, "val" }
  local function push_as_val()
    emit { "call", temp(), widen, { "arr" }, kind = hir.INT }
    emit { "call", temp(), push_val, { "arr", "val" }, kind = hir.INT }
    emit { "ret", 0 }
  end
  emit { "bin", "eq", c, gk, G_VAL, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "call", temp(), push_val, { "arr", "val" }, kind = hir.INT }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_I32, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", temp(), push_i32, { "arr", "val" }, kind = hir.INT }
    end), nested(push_as_val), inputs = { [c] = { tag = hir.INT } } }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_F64, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", temp(), push_f64, { "arr", "val" }, kind = hir.INT }
    end), nested(push_as_val), inputs = { [c] = { tag = hir.INT } } }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_U8, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.BOOL, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "if", "val", { { "const", bv, 1 } }, { { "const", bv, 0 } } }
      emit { "call", temp(), push_u8, { "arr", bv }, kind = hir.INT }
    end), nested(push_as_val), inputs = { [c] = { tag = hir.INT } } }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  push_as_val()
  return register(ctx, hname, { "arr", "val" }, hbody, {}, true)
end

-- Create a fresh EXT_ARR typed from `val` and push `val` as element 1.
local function get_arr_init_push_helper(ctx)
  local hname = "__dyn_arr_init_push"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local ensure_ext = dyn.get_ensure_ext_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local e, arr, buf, tv, c, bv = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "call", e, ensure_ext, { "t" }, kind = hir.TABLE }
  emit { "tag", tv, "val" }
  emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "ralloc", buf, 32 }
    emit { "rstore", "i32", buf, 0, "val", inputs = { [buf] = { tag = hir.RAW }, val = { tag = hir.INT } } }
    lib.emit_grow_header_with(emit, arr, G_I32, 1, 8, buf)
  end), nested(function()
    emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "ralloc", buf, 64 }
      emit { "rstore", "f64", buf, 0, "val", inputs = { [buf] = { tag = hir.RAW }, val = { tag = hir.FLOAT } } }
      lib.emit_grow_header_with(emit, arr, G_F64, 1, 8, buf)
    end), nested(function()
      emit { "bin", "eq", c, tv, hir.BOOL, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "ralloc", buf, 8 }
        emit { "if", "val", { { "const", bv, 1 } }, { { "const", bv, 0 } } }
        emit { "rstore", "u8", buf, 0, bv, inputs = { [buf] = { tag = hir.RAW }, [bv] = { tag = hir.INT } } }
        lib.emit_grow_header_with(emit, arr, G_U8, 1, 8, buf)
      end), nested(function()
        emit { "alloc", buf, 8 }
        emit { "store", buf, 0, "val" }
        lib.emit_grow_header_with(emit, arr, G_VAL, 1, 8, buf)
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
  emit { "store", e, dyn.EXT_ARR, arr }
  emit { "ret", arr }
  return register(ctx, hname, { "t", "val" }, hbody, {}, false)
end

-- Set an existing in-bounds element arr[idx0] = val, widening to G_VAL if needed.
local function emit_grow_elem_get(emit, nested, temp, arr, idx0, dst)
  local gk, buf, off, iv, c = temp(), temp(), temp(), temp(), temp()
  emit { "promote", gk, arr, KIND }
  emit { "bin", "eq", c, gk, G_F64, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
    off = lib.byte_off_with(emit, temp, idx0, 8)
    emit { "rload", dst, "f64", buf, off, inputs = add_input({ [buf] = { tag = hir.RAW } }, off, hir.INT) }
  end), nested(function()
    emit { "bin", "eq", c, gk, G_I32, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
      off = lib.byte_off_with(emit, temp, idx0, 4)
      emit { "rload", dst, "i32", buf, off, inputs = add_input({ [buf] = { tag = hir.RAW } }, off, hir.INT) }
    end), nested(function()
      emit { "bin", "eq", c, gk, G_U8, inputs = { [gk] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
        emit { "rload", iv, "u8", buf, idx0, inputs = add_input({ [buf] = { tag = hir.RAW } }, idx0, hir.INT) }
        emit { "if", iv, { { "const", dst, alu.TRUE } }, { { "const", dst, alu.FALSE } } }
      end), nested(function()
        emit { "load", buf, arr, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, arr, hir.GROW) }
        emit { "load", dst, buf, idx0, inputs = add_input({ [buf] = { tag = hir.ARRAY } }, idx0, hir.INT) }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
end

local function emit_grow_elem_set_inbounds(ctx, emit, nested, temp, arr, idx0, val, on_mismatch)
  local gk, tv, buf, off, bv, c = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "promote", gk, arr, KIND }
  emit { "bin", "eq", c, gk, G_F64, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "tag", tv, val }
    emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
      off = lib.byte_off_with(emit, temp, idx0, 8)
      emit { "rstore", "f64", buf, off, val, inputs = add_input({ [buf] = { tag = hir.RAW } }, off, hir.INT) }
    end), nested(on_mismatch), inputs = { [c] = { tag = hir.INT } } }
  end), nested(function()
    emit { "bin", "eq", c, gk, G_I32, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "tag", tv, val }
      emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
        off = lib.byte_off_with(emit, temp, idx0, 4)
        emit { "rstore", "i32", buf, off, val, inputs = add_input({ [buf] = { tag = hir.RAW } }, off, hir.INT) }
      end), nested(on_mismatch), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "bin", "eq", c, gk, G_U8, inputs = { [gk] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "tag", tv, val }
        emit { "bin", "eq", c, tv, hir.BOOL, inputs = { [tv] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
          emit { "if", val, { { "const", bv, 1 } }, { { "const", bv, 0 } } }
          emit { "rstore", "u8", buf, idx0, bv, inputs = add_input({ [buf] = { tag = hir.RAW }, [bv] = { tag = hir.INT } }, idx0, hir.INT) }
        end), nested(on_mismatch), inputs = { [c] = { tag = hir.INT } } }
      end), nested(function()
        emit { "load", buf, arr, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, arr, hir.GROW) }
        emit { "store", buf, idx0, val, inputs = add_input({ [buf] = { tag = hir.ARRAY } }, idx0, hir.INT) }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
end

function dyn.get_arr_set_slow_helper(ctx)
  local hname = "__dyn_arr_set_slow"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local widen = dyn.get_arr_widen_to_val_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local c, l, last, buf, gk, w = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "bin", "eq", c, "val", alu.NIL }
  emit { "if", c, nested(function()
    emit { "load", l, "arr", LEN, inputs = { arr = { tag = hir.GROW } } }
    emit { "bin", "sub", last, l, 1, inputs = { [l] = { tag = hir.INT } } }
    emit { "bin", "eq", c, "idx0", last, inputs = { idx0 = { tag = hir.INT }, [last] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "store", "arr", LEN, last }
      emit { "load", gk, "arr", KIND, inputs = { arr = { tag = hir.GROW } } }
      emit { "bin", "eq", c, gk, G_VAL, inputs = { [gk] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", buf, "arr", GROW_BUF, kind = hir.ARRAY, inputs = { arr = { tag = hir.GROW } } }
        emit { "store", buf, last, 0 }
        -- Trim trailing nils in G_VAL arrays.
        emit { "loop", nested(function()
          emit { "bin", "lt", c, 0, last, inputs = { [last] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            local p = temp()
            emit { "bin", "sub", p, last, 1, inputs = { [last] = { tag = hir.INT } } }
            emit { "load", w, buf, p, inputs = { [buf] = { tag = hir.ARRAY }, [p] = { tag = hir.INT } } }
            emit { "bin", "eq", c, w, alu.NIL }
            emit { "if", c, nested(function()
              emit { "store", buf, p, 0 }
              emit { "mov", last, p }
              emit { "store", "arr", LEN, last }
            end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
          end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
        end) }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "ret", 0 }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "call", temp(), widen, { "arr" }, kind = hir.INT }
  emit { "load", buf, "arr", GROW_BUF, kind = hir.ARRAY, inputs = { arr = { tag = hir.GROW } } }
  emit { "store", buf, "idx0", "val", inputs = { [buf] = { tag = hir.ARRAY }, idx0 = { tag = hir.INT } } }
  emit { "ret", 0 }
  return register(ctx, hname, { "arr", "idx0", "val" }, hbody, { [2] = true }, true)
end

-- Fast inline field read on DynTable (promote SHAPE + kget + fkind).
local function emit_getfield_known_dyn(emit, nested, temp, t, sym, dst)
  local sh, slot, e, ov, b, i, c = temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "promote", sh, t, SHAPE }
  emit { "kget", slot, "slots", sh, sym }
  emit { "bin", "le", c, 0, slot, inputs = { [slot] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "lt", c, slot, INLINE, inputs = { [slot] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", dst, t, slot, inputs = add_input(nil, t, hir.TABLE) }
    end), nested(function()
      emit { "load", e, t, EXT, inputs = add_input(nil, t, hir.TABLE) }
      emit { "load", ov, e, dyn.EXT_OVER, inputs = add_input(nil, e, hir.TABLE) }
      emit { "load", b, ov, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, ov, hir.GROW) }
      emit { "bin", "sub", i, slot, INLINE, inputs = { [slot] = { tag = hir.INT } } }
      emit { "load", dst, b, i, inputs = { [b] = { tag = hir.ARRAY }, [i] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), { { "const", dst, alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
end

local function emit_setfield_known_dyn(ctx, emit, nested, temp, t, sym, val)
  local over_push = dyn.get_ext_over_push_helper(ctx)
  local sh, slot, fk, w, tv, e, ov, b, i, cnt, nsh, c =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "promote", sh, t, SHAPE }
  emit { "kget", slot, "slots", sh, sym }
  emit { "bin", "le", c, 0, slot, inputs = { [slot] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "lt", c, slot, INLINE, inputs = { [slot] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "kget", fk, "fkind", sh, slot }
      emit { "kget", w, "widen", sh, slot }
      emit { "bin", "eq", c, fk, 0, inputs = { [fk] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "store", t, slot, val, inputs = add_input(nil, t, hir.TABLE) }
      end), nested(function()
        emit { "tag", tv, val }
        emit { "bin", "eq", c, tv, fk, inputs = { [tv] = { tag = hir.INT }, [fk] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "store", t, slot, val, inputs = add_input(nil, t, hir.TABLE) }
        end), nested(function()
          emit { "store", t, slot, val, inputs = add_input(nil, t, hir.TABLE) }
          emit { "store", t, SHAPE, w }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "load", e, t, EXT, inputs = add_input(nil, t, hir.TABLE) }
      emit { "load", ov, e, dyn.EXT_OVER, inputs = add_input(nil, e, hir.TABLE) }
      emit { "load", b, ov, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, ov, hir.GROW) }
      emit { "bin", "sub", i, slot, INLINE, inputs = { [slot] = { tag = hir.INT } } }
      emit { "store", b, i, val, inputs = { [b] = { tag = hir.ARRAY }, [i] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), nested(function()
    emit { "kget", cnt, "count", sh }
    emit { "tag", tv, val }
    emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, { { "kget", nsh, "successor_i", sh, sym } }, nested(function()
      emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, { { "kget", nsh, "successor_f", sh, sym } }, nested(function()
        emit { "bin", "eq", c, tv, hir.GROW, inputs = { [tv] = { tag = hir.INT } } }
        emit { "if", c, { { "kget", nsh, "successor_g", sh, sym } },
               { { "kget", nsh, "successor", sh, sym } }, inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "lt", c, cnt, INLINE, inputs = { [cnt] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "store", t, cnt, val, inputs = add_input(nil, t, hir.TABLE) }
      emit { "store", t, SHAPE, nsh }
    end), nested(function()
      emit { "call", temp(), over_push, { t, val }, kind = hir.INT }
      emit { "store", t, SHAPE, nsh }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
end

function dyn.emit_rawget_field(ctx, emit, nested, temp, t, sym, dst)
  local d = dst or temp()
  emit_is_dyn_table(emit, nested, temp, t, function()
    emit_getfield_known_dyn(emit, nested, temp, t, sym, d)
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a non-table value")
  end)
  return d
end

function dyn.emit_rawset_field(ctx, emit, nested, temp, t, sym, val)
  emit_is_dyn_table(emit, nested, temp, t, function()
    emit_setfield_known_dyn(ctx, emit, nested, temp, t, sym, val)
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a non-table value")
  end)
end

-- Cached cold helper: look up metamethod `mm_name` on `t`'s metatable (returns NIL if absent).
function dyn.get_meta_field_helper(ctx, mm_name)
  local hname = ctx.dyn.mm_helpers[mm_name]
  if hname then return hname end
  hname = "__dyn_mm_" .. mm_name
  ctx.dyn.mm_helpers[mm_name] = hname
  local sym = dyn.intern_sym(ctx, mm_name)
  local hbody, emit, nested, temp = make_builder()
  local mt, c, r = temp(), temp(), temp()
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", mt, "t", META, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "ne", c, mt, alu.NIL }
    emit { "if", c, nested(function()
      emit_is_dyn_table(emit, nested, temp, mt, function()
        emit_getfield_known_dyn(emit, nested, temp, mt, sym, r)
        emit { "ret", r }
      end, function()
        emit { "ret", alu.NIL }
      end)
    end), { { "ret", alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
  end, function()
    emit { "ret", alu.NIL }
  end)
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "t" }, hbody, {}, false)
end

-- Helper: prepend `first` to a G_VAL grow `argv`, returning a new G_VAL grow.
local function get_prepend_argv_helper(ctx)
  local hname = "__dyn_prepend_argv"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local ln, n1, ob, nb, j, c, w, out = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", ln, "argv", LEN, inputs = { argv = { tag = hir.GROW } } }
  emit { "bin", "add", n1, ln, 1, inputs = { [ln] = { tag = hir.INT } } }
  emit { "alloc", nb, n1, inputs = { [n1] = { tag = hir.INT } } }
  emit { "store", nb, 0, "first" }
  emit { "bin", "lt", c, 0, ln, inputs = { [ln] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", ob, "argv", GROW_BUF, kind = hir.ARRAY, inputs = { argv = { tag = hir.GROW } } }
    emit { "const", j, 0 }
    emit { "loop", nested(function()
      emit { "bin", "lt", c, j, ln, inputs = { [j] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local di = temp()
        emit { "load", w, ob, j, inputs = { [ob] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
        emit { "bin", "add", di, j, 1, inputs = { [j] = { tag = hir.INT } } }
        emit { "store", nb, di, w, inputs = { [nb] = { tag = hir.ARRAY }, [di] = { tag = hir.INT } } }
        emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  lib.emit_grow_header_with(emit, out, G_VAL, n1, n1, nb)
  emit { "ret", out }
  return register(ctx, hname, { "first", "argv" }, hbody, {}, false)
end

-- Cold helper: call any dynamic callable (`clo_tbaa` or `__call` chain) with a G_VAL grow `argv`.
function dyn.get_call_argv_helper(ctx)
  local hname = "__dyn_call_argv"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_call = dyn.get_meta_field_helper(ctx, "__call")
  local prep = get_prepend_argv_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local cur, av, depth, tg, sh, dfp, mm, c, res =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "mov", cur, "fn" }
  emit { "mov", av, "argv" }
  emit { "const", depth, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, depth, 100, inputs = { [depth] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "tag", tg, cur }
      emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", sh, cur, SHAPE, inputs = { [cur] = { tag = hir.TABLE } } }
        emit { "bin", "eq", c, sh, ctx.dyn.clo_tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "load", dfp, cur, 2, inputs = { [cur] = { tag = hir.TABLE } } }
          emit { "calli", res, dfp, { cur, av } }
          emit { "ret", res }
        end), nested(function()
          emit { "bin", "le", c, 0, sh, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "call", mm, mm_call, { cur } }
            emit { "bin", "ne", c, mm, alu.NIL }
            emit { "if", c, nested(function()
              emit { "call", av, prep, { cur, av }, kind = hir.GROW }
              emit { "mov", cur, mm }
              emit { "bin", "add", depth, depth, 1, inputs = { [depth] = { tag = hir.INT } } }
            end), nested(function()
              dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a table value")
            end), inputs = { [c] = { tag = hir.INT } } }
          end), nested(function()
            dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a non-function value")
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a non-function value")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "'__call' chain too long")
    end), inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "fn", "argv" }, hbody, {}, false)
end

-- Cold helper: call any dynamic callable with `argv`, returning up to `nret_max` values via `mret`.
local function get_call_argv_m_helper(ctx, nret_max)
  local hname = "__dyn_call_argv_m" .. nret_max
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_call = dyn.get_meta_field_helper(ctx, "__call")
  local prep = get_prepend_argv_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local cur, av, depth, tg, sh, dfp, mm, c, nr =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local rs = {}
  local rsc = {}
  for j = 1, nret_max do rs[j] = temp(); rsc[j] = false end
  emit { "mov", cur, "fn" }
  emit { "mov", av, "argv" }
  emit { "const", depth, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, depth, 100, inputs = { [depth] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "tag", tg, cur }
      emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", sh, cur, SHAPE, inputs = { [cur] = { tag = hir.TABLE } } }
        emit { "bin", "eq", c, sh, ctx.dyn.clo_tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "load", dfp, cur, 2, inputs = { [cur] = { tag = hir.TABLE } } }
          emit { "mcalli", nr, rs, dfp, { cur, av } }
          emit_norm_mrets(emit, nested, temp, nr, rs)
          emit { "mret", rs }
        end), nested(function()
          emit { "bin", "le", c, 0, sh, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "call", mm, mm_call, { cur } }
            emit { "bin", "ne", c, mm, alu.NIL }
            emit { "if", c, nested(function()
              emit { "call", av, prep, { cur, av }, kind = hir.GROW }
              emit { "mov", cur, mm }
              emit { "bin", "add", depth, depth, 1, inputs = { [depth] = { tag = hir.INT } } }
            end), nested(function()
              dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a table value")
            end), inputs = { [c] = { tag = hir.INT } } }
          end), nested(function()
            dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a non-function value")
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a non-function value")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "'__call' chain too long")
    end), inputs = { [c] = { tag = hir.INT } } }
  end) }
  for j = 1, nret_max do emit { "const", rs[j], alu.NIL } end
  emit { "mret", rs }
  return register(ctx, hname, { "fn", "argv" }, hbody, {}, false, rsc)
end

-- Cold helper: slice G_VAL grow `argv[start..ln-1]` into a fresh G_VAL grow.
function dyn.get_slice_argv_helper(ctx)
  local hname = "__dyn_slice_argv"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local ln, rem, c, src, dst_b, out, j, v =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", ln, "argv", LEN, inputs = { argv = { tag = hir.GROW } } }
  emit { "bin", "sub", rem, ln, "start", inputs = { [ln] = { tag = hir.INT }, start = { tag = hir.INT } } }
  emit { "bin", "le", c, rem, 0, inputs = { [rem] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    lib.emit_grow_header_with(emit, out, G_VAL, 0, 0, 0)
    emit { "ret", out }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", src, "argv", GROW_BUF, kind = hir.ARRAY, inputs = { argv = { tag = hir.GROW } } }
  emit { "alloc", dst_b, rem, inputs = { [rem] = { tag = hir.INT } } }
  emit { "const", j, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, j, rem, inputs = { [j] = { tag = hir.INT }, [rem] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      local si = temp()
      emit { "bin", "add", si, "start", j, inputs = { start = { tag = hir.INT }, [j] = { tag = hir.INT } } }
      emit { "load", v, src, si, inputs = { [src] = { tag = hir.ARRAY }, [si] = { tag = hir.INT } } }
      emit { "store", dst_b, j, v }
      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  lib.emit_grow_header_with(emit, out, G_VAL, rem, rem, dst_b)
  emit { "ret", out }
  return register(ctx, hname, { "argv", "start" }, hbody, { [2] = true }, false)
end

-- Cold helper: concatenate two G_VAL grows `a` and `b` into a fresh G_VAL grow.
function dyn.get_append_argv_helper(ctx)
  local hname = "__dyn_append_argv"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local la, lb, tot, c, ba, bb, dst_b, out, j, v =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", la, "a", LEN, inputs = { a = { tag = hir.GROW } } }
  emit { "load", lb, "b", LEN, inputs = { b = { tag = hir.GROW } } }
  emit { "bin", "add", tot, la, lb, inputs = { [la] = { tag = hir.INT }, [lb] = { tag = hir.INT } } }
  emit { "bin", "eq", c, tot, 0, inputs = { [tot] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    lib.emit_grow_header_with(emit, out, G_VAL, 0, 0, 0)
    emit { "ret", out }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "alloc", dst_b, tot, inputs = { [tot] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, la, inputs = { [la] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", ba, "a", GROW_BUF, kind = hir.ARRAY, inputs = { a = { tag = hir.GROW } } }
    emit { "const", j, 0 }
    emit { "loop", nested(function()
      emit { "bin", "lt", c, j, la, inputs = { [j] = { tag = hir.INT }, [la] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", v, ba, j, inputs = { [ba] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
        emit { "store", dst_b, j, v }
        emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "lt", c, 0, lb, inputs = { [lb] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", bb, "b", GROW_BUF, kind = hir.ARRAY, inputs = { b = { tag = hir.GROW } } }
    emit { "const", j, 0 }
    emit { "loop", nested(function()
      emit { "bin", "lt", c, j, lb, inputs = { [j] = { tag = hir.INT }, [lb] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local di = temp()
        emit { "load", v, bb, j, inputs = { [bb] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
        emit { "bin", "add", di, la, j, inputs = { [la] = { tag = hir.INT }, [j] = { tag = hir.INT } } }
        emit { "store", dst_b, di, v }
        emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  lib.emit_grow_header_with(emit, out, G_VAL, tot, tot, dst_b)
  emit { "ret", out }
  return register(ctx, hname, { "a", "b" }, hbody, {}, false)
end

-- Dynamic call with a pre-packed G_VAL grow `argv` (used when trailing `...` expands dynamically).
function dyn.emit_dyn_call_argv(ctx, emit, nested, temp, callee, argv, dst, multi_dsts, is_pcall)
  local d = (not multi_dsts) and (dst or temp()) or nil
  if multi_dsts then
    local h = get_call_argv_m_helper(ctx, #multi_dsts)
    if is_pcall then
      emit { "mcall", nil, multi_dsts, h, { callee, argv }, pcall = true }
    else
      local nr = temp()
      emit { "mcall", nr, multi_dsts, h, { callee, argv } }
      emit_norm_mrets(emit, nested, temp, nr, multi_dsts)
    end
    return multi_dsts[1]
  elseif is_pcall then
    emit { "mcall", nil, { d }, dyn.get_call_argv_helper(ctx), { callee, argv }, pcall = true }
    return d
  else
    emit { "call", d, dyn.get_call_argv_helper(ctx), { callee, argv } }
    return d
  end
end

-- Dynamic call with inline closure fast-path (`ar == #args`) and cold fallback for mismatch / vararg / __call.
function dyn.emit_dyn_call(ctx, emit, nested, temp, callee, args, dst, multi_dsts, is_pcall)
  local argc = #args
  local d = (not multi_dsts) and (dst or temp()) or nil
  local tg, sh, ar, fp, c = temp(), temp(), temp(), temp(), temp()
  local function emit_call_argv(cb, av)
    if multi_dsts then
      if is_pcall then
        local nr = temp()
        emit { "load", fp, cb, 2, inputs = add_input(nil, cb, hir.TABLE) }
        emit { "mcalli", nr, multi_dsts, fp, { cb, av }, pcall = true }
      else
        local nr = temp()
        emit { "load", fp, cb, 2, inputs = add_input(nil, cb, hir.TABLE) }
        emit { "mcalli", nr, multi_dsts, fp, { cb, av } }
        emit_norm_mrets(emit, nested, temp, nr, multi_dsts)
      end
    elseif is_pcall then
      local nr = temp()
      emit { "load", fp, cb, 2, inputs = add_input(nil, cb, hir.TABLE) }
      emit { "mcalli", nr, { d }, fp, { cb, av }, pcall = true }
    else
      emit { "load", fp, cb, 2, inputs = add_input(nil, cb, hir.TABLE) }
      emit { "calli", d, fp, { cb, av } }
    end
  end
  local function emit_call_table()
    local av = dyn.emit_pack_grow(emit, temp, args)
    if multi_dsts then
      local h = get_call_argv_m_helper(ctx, #multi_dsts)
      if is_pcall then
        emit { "mcall", nil, multi_dsts, h, { callee, av }, pcall = true }
      else
        local nr = temp()
        emit { "mcall", nr, multi_dsts, h, { callee, av } }
        emit_norm_mrets(emit, nested, temp, nr, multi_dsts)
      end
    elseif is_pcall then
      emit { "mcall", nil, { d }, dyn.get_call_argv_helper(ctx), { callee, av }, pcall = true }
    else
      emit { "call", d, dyn.get_call_argv_helper(ctx), { callee, av } }
    end
  end
  local function emit_bad()
    if is_pcall then
      local h = dyn.get_call_argv_helper(ctx)
      local av = dyn.emit_pack_grow(emit, temp, args)
      emit { "mcall", nil, multi_dsts or { d }, h, { callee, av }, pcall = true }
    else
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to call a non-function value")
    end
  end
  emit { "tag", tg, callee }
  emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", sh, callee, SHAPE, inputs = add_input(nil, callee, hir.TABLE) }
    emit { "bin", "eq", c, sh, ctx.dyn.clo_tbaa, inputs = { [sh] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", ar, callee, 1, kind = hir.INT, inputs = add_input(nil, callee, hir.TABLE) }
      emit { "bin", "eq", c, ar, argc, inputs = { [ar] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local cargs = { callee }
        for j = 1, argc do cargs[j + 1] = args[j] end
        emit { "load", fp, callee, 0, inputs = add_input(nil, callee, hir.TABLE) }
        if multi_dsts then
          if is_pcall then
            emit { "mcalli", nil, multi_dsts, fp, cargs, pcall = true }
          else
            local nr = temp()
            emit { "mcalli", nr, multi_dsts, fp, cargs }
            emit_norm_mrets(emit, nested, temp, nr, multi_dsts)
          end
        elseif is_pcall then
          emit { "mcalli", nil, { d }, fp, cargs, pcall = true }
        else
          emit { "calli", d, fp, cargs }
        end
      end), nested(function()
        local av = dyn.emit_pack_grow(emit, temp, args)
        emit_call_argv(callee, av)
      end), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "bin", "le", c, 0, sh, inputs = { [sh] = { tag = hir.INT } } }
      emit { "if", c, nested(emit_call_table), nested(emit_bad), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), nested(emit_bad), inputs = { [c] = { tag = hir.INT } } }
  return multi_dsts and multi_dsts[1] or d
end

function dyn.get_call_mm_helper(ctx, argc)
  local hname = "__dyn_call" .. argc
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local params, args = { "fn" }, {}
  for j = 1, argc do
    local p = "a" .. j
    params[j + 1] = p
    args[j] = p
  end
  local r = dyn.emit_dyn_call(ctx, emit, nested, temp, "fn", args, nil, nil, false)
  emit { "ret", r }
  return register(ctx, hname, params, hbody, {}, false)
end

function dyn.get_call1_3_helper(ctx)
  local hname = "__dyn_call1_3"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local r1, r2, r3 = temp(), temp(), temp()
  dyn.emit_dyn_call(ctx, emit, nested, temp, "fn", { "a1" }, nil, { r1, r2, r3 }, false)
  emit { "mret", { r1, r2, r3 } }
  return register(ctx, hname, { "fn", "a1" }, hbody, {}, false, { false, false, false })
end

-- Cold helper: `__index` lookup (table chain up to 100 or closure `__dyn_call2`).
function dyn.get_index_mm_helper(ctx)
  local hname = "__dyn_index_mm"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_idx = dyn.get_meta_field_helper(ctx, "__index")
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local rawget = dyn.get_rawget_index_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local cur, depth, mm, tg, sh, rv, c = temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "mov", cur, "t" }
  emit { "const", depth, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, depth, 100, inputs = { [depth] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", mm, mm_idx, { cur } }
      emit { "bin", "eq", c, mm, alu.NIL }
      emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "tag", tg, mm }
      emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", sh, mm, SHAPE, inputs = { [mm] = { tag = hir.TABLE } } }
        emit { "bin", "le", c, 0, sh, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "call", rv, rawget, { mm, "k" } }
          emit { "bin", "ne", c, rv, alu.NIL }
          emit { "if", c, { { "ret", rv } }, nested(function()
            emit { "mov", cur, mm }
            emit { "bin", "add", depth, depth, 1, inputs = { [depth] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), nested(function()
          emit { "call", rv, call2, { mm, "t", "k" } }
          emit { "ret", rv }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), nested(function()
        emit { "call", rv, call2, { mm, "t", "k" } }
        emit { "ret", rv }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "'__index' chain too long")
    end), inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "t", "k" }, hbody, {}, false)
end

-- Cold helper: `__newindex` dispatch; returns 1 if handled, 0 if mt.__newindex is nil (caller does raw write).
function dyn.get_newindex_mm_helper(ctx)
  local hname = "__dyn_newindex_mm"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_ni = dyn.get_meta_field_helper(ctx, "__newindex")
  local call3 = dyn.get_call_mm_helper(ctx, 3)
  local hbody, emit, nested, temp = make_builder()
  local mm, tg, sh, c = temp(), temp(), temp(), temp()
  emit { "call", mm, mm_ni, { "t" } }
  emit { "bin", "eq", c, mm, alu.NIL }
  emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "tag", tg, mm }
  emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", sh, mm, SHAPE, inputs = { [mm] = { tag = hir.TABLE } } }
    emit { "bin", "le", c, 0, sh, inputs = { [sh] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", temp(), dyn.get_dyn_setindex_helper(ctx), { mm, "k", "v" }, kind = hir.INT }
      emit { "ret", 1 }
    end), nested(function()
      emit { "call", temp(), call3, { mm, "t", "k", "v" } }
      emit { "ret", 1 }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), nested(function()
    emit { "call", temp(), call3, { mm, "t", "k", "v" } }
    emit { "ret", 1 }
  end), inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", 1 }
  return register(ctx, hname, { "t", "k", "v" }, hbody, {}, true)
end

-- Cold helper: `__index` for a known symbol field (passes string key to `__dyn_index_mm`).
local function get_field_index_mm_helper(ctx, name)
  local hname = "__dyn_fidx_" .. dyn.intern_sym(ctx, name)
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local idx_mm = dyn.get_index_mm_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local k, r = temp(), temp()
  dyn.emit_str_lit(emit, nested, temp, name, k)
  emit { "call", r, idx_mm, { "t", k } }
  emit { "ret", r }
  return register(ctx, hname, { "t" }, hbody, {}, false)
end

local function get_field_set_meta_helper(ctx, name, sym)
  local hname = "__dyn_fsetm_" .. sym
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local nidx_mm = dyn.get_newindex_mm_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local cur, k, handled, c = temp(), temp(), temp(), temp()
  emit_getfield_known_dyn(emit, nested, temp, "t", sym, cur)
  emit { "bin", "eq", c, cur, alu.NIL }
  emit { "if", c, nested(function()
    dyn.emit_str_lit(emit, nested, temp, name, k)
    emit { "call", handled, nidx_mm, { "t", k, "v" }, kind = hir.INT }
    emit { "bin", "eq", c, handled, 0, inputs = { [handled] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit_setfield_known_dyn(ctx, emit, nested, temp, "t", sym, "v")
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end), nested(function()
    emit_setfield_known_dyn(ctx, emit, nested, temp, "t", sym, "v")
  end), inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "t", "v" }, hbody, {}, false)
end

local function get_strict_grow_set_helper(ctx)
  local hname = "__dyn_strict_grow_set"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local gk, tv, buf, off, bv, c = temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", gk, "arr", KIND, inputs = { arr = { tag = hir.GROW } } }
  emit { "tag", tv, "val" }
  emit { "bin", "eq", c, gk, G_VAL, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", buf, "arr", GROW_BUF, kind = hir.ARRAY, inputs = { arr = { tag = hir.GROW } } }
    emit { "store", buf, "idx0", "val", inputs = { [buf] = { tag = hir.ARRAY }, idx0 = { tag = hir.INT } } }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_F64, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", buf, "arr", GROW_BUF, kind = hir.RAW, inputs = { arr = { tag = hir.GROW } } }
    off = lib.byte_off_with(emit, temp, "idx0", 8)
    emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "rstore", "f64", buf, off, "val", inputs = { [buf] = { tag = hir.RAW }, [off] = { tag = hir.INT }, val = { tag = hir.FLOAT } } }
      emit { "ret", 0 }
    end), nested(function()
      emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local fv = temp()
        emit { "bin", "add", fv, "val", alu.float(0.0), inputs = { val = { tag = hir.INT } } }
        emit { "rstore", "f64", buf, off, fv, inputs = { [buf] = { tag = hir.RAW }, [off] = { tag = hir.INT }, [fv] = { tag = hir.FLOAT } } }
        emit { "ret", 0 }
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_I32, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", buf, "arr", GROW_BUF, kind = hir.RAW, inputs = { arr = { tag = hir.GROW } } }
    off = lib.byte_off_with(emit, temp, "idx0", 4)
    emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "rstore", "i32", buf, off, "val", inputs = { [buf] = { tag = hir.RAW }, [off] = { tag = hir.INT }, val = { tag = hir.INT } } }
      emit { "ret", 0 }
    end), nested(function()
      emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_f2i_branch(emit, nested, temp, "val", function(iv)
          emit { "rstore", "i32", buf, off, iv, inputs = { [buf] = { tag = hir.RAW }, [off] = { tag = hir.INT }, [iv] = { tag = hir.INT } } }
          emit { "ret", 0 }
        end, function()
          dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
        end)
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_U8, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.BOOL, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", buf, "arr", GROW_BUF, kind = hir.RAW, inputs = { arr = { tag = hir.GROW } } }
      emit { "if", "val", { { "const", bv, 1 } }, { { "const", bv, 0 } } }
      emit { "rstore", "u8", buf, "idx0", bv, inputs = { [buf] = { tag = hir.RAW }, idx0 = { tag = hir.INT }, [bv] = { tag = hir.INT } } }
      emit { "ret", 0 }
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
  emit { "ret", 0 }
  return register(ctx, hname, { "arr", "idx0", "val" }, hbody, { [2] = true }, true)
end

local function get_strict_grow_push_helper(ctx)
  local hname = "__dyn_strict_grow_push"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local push_i32 = lib.get_push_helper(ctx, { gk = G_I32, ctype = "i32", sz = 4, req = hir.INT })
  local push_f64 = lib.get_push_helper(ctx, { gk = G_F64, ctype = "f64", sz = 8, req = nil })
  local push_u8  = lib.get_push_helper(ctx, { gk = G_U8,  ctype = "u8",  sz = 1, req = hir.INT })
  local push_val = lib.get_push_helper(ctx, { gk = G_VAL })
  local hbody, emit, nested, temp = make_builder()
  local gk, tv, c, bv = temp(), temp(), temp(), temp()
  emit { "load", gk, "arr", KIND, inputs = { arr = { tag = hir.GROW } } }
  emit { "tag", tv, "val" }
  emit { "bin", "eq", c, gk, G_VAL, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "call", temp(), push_val, { "arr", "val" }, kind = hir.INT }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_F64, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", temp(), push_f64, { "arr", "val" }, kind = hir.INT }
      emit { "ret", 0 }
    end), nested(function()
      emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local fv = temp()
        emit { "bin", "add", fv, "val", alu.float(0.0), inputs = { val = { tag = hir.INT } } }
        emit { "call", temp(), push_f64, { "arr", fv }, kind = hir.INT }
        emit { "ret", 0 }
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_I32, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.INT, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", temp(), push_i32, { "arr", "val" }, kind = hir.INT }
      emit { "ret", 0 }
    end), nested(function()
      emit { "bin", "eq", c, tv, hir.FLOAT, inputs = { [tv] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_f2i_branch(emit, nested, temp, "val", function(iv)
          emit { "call", temp(), push_i32, { "arr", iv }, kind = hir.INT }
          emit { "ret", 0 }
        end, function()
          dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
        end)
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, gk, G_U8, inputs = { [gk] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tv, hir.BOOL, inputs = { [tv] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "if", "val", { { "const", bv, 1 } }, { { "const", bv, 0 } } }
      emit { "call", temp(), push_u8, { "arr", bv }, kind = hir.INT }
      emit { "ret", 0 }
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  dyn.emit_throw(ctx, emit, nested, temp, "type mismatch storing into typed Teal array")
  emit { "ret", 0 }
  return register(ctx, hname, { "arr", "val" }, hbody, {}, true)
end

local function emit_is_strict_table(ctx, emit, nested, temp, t, on_strict, on_other)
  if not ctx.dyn.allow_strict then on_other(); return end
  local tg, sh, c = temp(), temp(), temp()
  emit { "tag", tg, t }
  emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", sh, t, SHAPE, inputs = add_input(nil, t, hir.TABLE) }
    emit { "bin", "ne", c, sh, ctx.dyn.clo_tbaa, inputs = { [sh] = { tag = hir.INT } } }
    emit { "if", c, nested(on_strict), nested(on_other), inputs = { [c] = { tag = hir.INT } } }
  end), nested(on_other), inputs = { [c] = { tag = hir.INT } } }
end

local function get_strict_getfield_helper(ctx)
  ctx.dyn.need_strict_getfield = true
  return "__lua_strict_getfield"
end
local function get_strict_setfield_helper(ctx)
  ctx.dyn.need_strict_setfield = true
  return "__lua_strict_setfield"
end
local function get_strict_getindex_helper(ctx)
  ctx.dyn.need_strict_getindex = true
  return "__lua_strict_getindex"
end
local function get_strict_setindex_helper(ctx)
  ctx.dyn.need_strict_setindex = true
  return "__lua_strict_setindex"
end
local function get_strict_len_helper(ctx)
  ctx.dyn.need_strict_len = true
  return "__lua_strict_len"
end

-- Cold helper: look up field name for a symbol ID (used by emit_getfield/setfield when META is set).
function dyn.emit_getfield(ctx, emit, nested, temp, t, sym, dst, name_hint)
  local d = dst or temp()
  local mt, c = temp(), temp()
  local function on_miss()
    if not name_hint then emit { "const", d, alu.NIL }; return end
    emit { "load", mt, t, META, inputs = add_input(nil, t, hir.TABLE) }
    emit { "bin", "ne", c, mt, alu.NIL }
    emit { "if", c, nested(function()
      emit { "call", d, get_field_index_mm_helper(ctx, name_hint), { t } }
    end), { { "const", d, alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
  end
  emit_is_dyn_table(emit, nested, temp, t, function()
    emit_getfield_known_dyn(emit, nested, temp, t, sym, d)
    if name_hint then
      emit { "bin", "eq", c, d, alu.NIL }
      emit { "if", c, nested(on_miss), {}, inputs = { [c] = { tag = hir.INT } } }
    end
  end, function()
    emit_is_strict_table(ctx, emit, nested, temp, t, function()
      emit { "call", d, get_strict_getfield_helper(ctx), { t, sym } }
    end, function()
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a non-table value")
    end)
  end)
  return d
end

function dyn.emit_setfield(ctx, emit, nested, temp, t, sym, val, name_hint)
  emit_is_dyn_table(emit, nested, temp, t, function()
    if name_hint then
      local mt, c = temp(), temp()
      emit { "load", mt, t, META, inputs = add_input(nil, t, hir.TABLE) }
      emit { "bin", "ne", c, mt, alu.NIL }
      emit { "if", c, nested(function()
        emit { "call", temp(), get_field_set_meta_helper(ctx, name_hint, sym), { t, val } }
      end), nested(function()
        emit_setfield_known_dyn(ctx, emit, nested, temp, t, sym, val)
      end), inputs = { [c] = { tag = hir.INT } } }
    else
      emit_setfield_known_dyn(ctx, emit, nested, temp, t, sym, val)
    end
  end, function()
    emit_is_strict_table(ctx, emit, nested, temp, t, function()
      emit { "call", temp(), get_strict_setfield_helper(ctx), { t, sym, val }, kind = hir.INT }
    end, function()
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a non-table value")
    end)
  end)
end

-- Hash border probe for `#t` when EXT_HASH is present.
local function get_hash_border_helper(ctx)
  local hname = "__dyn_hash_border"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local vm = get_val_map(ctx)
  local hbody, emit, nested, temp = make_builder()
  local cur, nxt, v, c = temp(), temp(), temp(), temp()
  emit { "mov", cur, "len" }
  emit { "loop", nested(function()
    emit { "bin", "add", nxt, cur, 1, inputs = { [cur] = { tag = hir.INT } } }
    emit { "call", v, vm.get, { "h", nxt } }
    emit { "bin", "eq", c, v, alu.NIL }
    emit { "if", c, { { "ret", cur } }, { { "mov", cur, nxt } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "ret", cur }
  return register(ctx, hname, { "h", "len" }, hbody, { [2] = true }, true)
end

function dyn.emit_rawlen(ctx, emit, nested, temp, v, dst)
  local d = dst or temp()
  local tg, c, e, arr, h = temp(), temp(), temp(), temp(), temp()
  emit { "tag", tg, v }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", d, v, LEN, inputs = add_input(nil, v, hir.GROW) }
  end), nested(function()
    emit_is_dyn_table(emit, nested, temp, v, function()
      emit { "load", e, v, EXT, inputs = add_input(nil, v, hir.TABLE) }
      emit { "bin", "eq", c, e, alu.NIL }
      emit { "if", c, { { "const", d, 0 } }, nested(function()
        emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
        emit { "bin", "eq", c, arr, alu.NIL }
        emit { "if", c, { { "const", d, 0 } }, nested(function()
          emit { "load", d, arr, LEN, inputs = { [arr] = { tag = hir.GROW } } }
        end), inputs = { [c] = { tag = hir.INT } } }
        emit { "load", h, e, dyn.EXT_HASH, inputs = { [e] = { tag = hir.TABLE } } }
        emit { "bin", "ne", c, h, alu.NIL }
        emit { "if", c, nested(function()
          emit { "call", d, get_hash_border_helper(ctx), { h, d }, kind = hir.INT }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
    end, function()
      emit_is_strict_table(ctx, emit, nested, temp, v, function()
        emit { "call", d, get_strict_len_helper(ctx), { v }, kind = hir.INT }
      end, function()
        dyn.emit_throw(ctx, emit, nested, temp, "attempt to get length of a non-table value")
      end)
    end)
  end), inputs = { [c] = { tag = hir.INT } } }
  return d
end

local function get_len_mm_helper(ctx)
  local hname = "__dyn_len_mm"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_len = dyn.get_meta_field_helper(ctx, "__len")
  local call1 = dyn.get_call_mm_helper(ctx, 1)
  local hbody, emit, nested, temp = make_builder()
  local mm, c, r = temp(), temp(), temp()
  emit { "call", mm, mm_len, { "v" } }
  emit { "bin", "ne", c, mm, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", r, call1, { mm, "v" } }
    emit { "ret", r }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  dyn.emit_rawlen(ctx, emit, nested, temp, "v", r)
  emit { "ret", r }
  return register(ctx, hname, { "v" }, hbody, {}, false)
end

function dyn.emit_len(ctx, emit, nested, temp, v, dst)
  local d = dst or temp()
  local tg, c, mt = temp(), temp(), temp()
  emit { "tag", tg, v }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", d, v, LEN, inputs = add_input(nil, v, hir.GROW) }
  end), nested(function()
    emit_is_dyn_table(emit, nested, temp, v, function()
      emit { "load", mt, v, META, inputs = add_input(nil, v, hir.TABLE) }
      emit { "bin", "ne", c, mt, alu.NIL }
      emit { "if", c, nested(function()
        emit { "call", d, get_len_mm_helper(ctx), { v } }
      end), nested(function()
        dyn.emit_rawlen(ctx, emit, nested, temp, v, d)
      end), inputs = { [c] = { tag = hir.INT } } }
    end, function()
      emit_is_strict_table(ctx, emit, nested, temp, v, function()
        emit { "call", d, get_strict_len_helper(ctx), { v }, kind = hir.INT }
      end, function()
        dyn.emit_throw(ctx, emit, nested, temp, "attempt to get length of a non-table value")
      end)
    end)
  end), inputs = { [c] = { tag = hir.INT } } }
  return d
end

function dyn.get_str_to_sym_helper(ctx)
  ctx.dyn.need_str_to_sym = true
  return "__lua_str_to_sym"
end

function dyn.get_dyn_sym_get_helper(ctx)
  ctx.dyn.need_dyn_sym_get = true
  return "__lua_dyn_sym_get"
end

function dyn.get_dyn_sym_set_helper(ctx)
  ctx.dyn.need_dyn_sym_set = true
  return "__lua_dyn_sym_set"
end

function dyn.get_rawget_index_helper(ctx)
  local hname = "__dyn_rawgetindex"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local vm = get_val_map(ctx)
  local s2sym = dyn.get_str_to_sym_helper(ctx)
  local sym_get = dyn.get_dyn_sym_get_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local tg, kt, gk, e, arr, h, ln, idx0, sym, c, r =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()

  local function read_hash_key(key_v)
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, e, alu.NIL }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "load", h, e, dyn.EXT_HASH, inputs = { [e] = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, h, alu.NIL }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "call", r, vm.get, { h, key_v } }
    emit { "ret", r }
  end

  local function read_int_key(ik)
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, e, alu.NIL }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
    emit { "bin", "ne", c, arr, alu.NIL }
    emit { "if", c, nested(function()
      emit { "bin", "sub", idx0, ik, 1, inputs = add_input(nil, ik, hir.INT) }
      emit { "bin", "le", c, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", ln, arr, LEN, inputs = { [arr] = { tag = hir.GROW } } }
        emit { "bin", "lt", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit_grow_elem_get(emit, nested, temp, arr, idx0, r)
          emit { "ret", r }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    read_hash_key(ik)
  end

  -- Support strict Teal GROW arrays directly in-place.
  emit { "tag", tg, "t" }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", gk, "t", KIND, inputs = { t = { tag = hir.GROW } } }
    emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, nested(function() dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a string value") end), {}, inputs = { [c] = { tag = hir.INT } } }
    local function read_grow_int(ik)
      emit { "bin", "sub", idx0, ik, 1, inputs = add_input(nil, ik, hir.INT) }
      emit { "bin", "le", c, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", ln, "t", LEN, inputs = { t = { tag = hir.GROW } } }
        emit { "bin", "lt", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit_grow_elem_get(emit, nested, temp, "t", idx0, r)
          emit { "ret", r }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end
    emit { "tag", kt, "k" }
    emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function() read_grow_int("k") end), nested(function()
      emit { "bin", "eq", c, kt, hir.FLOAT, inputs = { [kt] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_f2i_branch(emit, nested, temp, "k", function(iv) read_grow_int(iv) end, function() end)
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
    emit { "ret", alu.NIL }
  end), {}, inputs = { [c] = { tag = hir.INT } } }

  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "tag", kt, "k" }
    emit { "bin", "eq", c, kt, hir.NIL, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function() read_int_key("k") end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, kt, hir.FLOAT, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "ne", c, "k", "k", inputs = { k = { tag = hir.FLOAT } } }
      emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit_f2i_branch(emit, nested, temp, "k", function(iv)
        read_int_key(iv)
      end, function()
        read_hash_key("k")
      end)
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit_is_str(emit, nested, temp, "k", function()
      emit { "call", sym, s2sym, { "k" }, kind = hir.INT }
      emit { "bin", "lt", c, 0, sym, inputs = { [sym] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "call", r, sym_get, { "t", sym } }
        emit { "ret", r }
      end), nested(function()
        read_hash_key("k")
      end), inputs = { [c] = { tag = hir.INT } } }
    end, function()
      read_hash_key("k")
    end)
  end, function()
    emit_is_strict_table(ctx, emit, nested, temp, "t", function()
      emit { "call", r, get_strict_getindex_helper(ctx), { "t", "k" } }
      emit { "ret", r }
    end, function()
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a non-table value")
    end)
  end)
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "t", "k" }, hbody, {}, false)
end

function dyn.get_dyn_getindex_helper(ctx)
  local hname = "__dyn_getindex"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local rawget = dyn.get_rawget_index_helper(ctx)
  local idx_mm = dyn.get_index_mm_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local r, mt, c = temp(), temp(), temp()
  emit { "call", r, rawget, { "t", "k" } }
  emit { "bin", "eq", c, r, alu.NIL }
  emit { "if", c, nested(function()
    emit_is_dyn_table(emit, nested, temp, "t", function()
      emit { "load", mt, "t", META, inputs = { t = { tag = hir.TABLE } } }
      emit { "bin", "ne", c, mt, alu.NIL }
      emit { "if", c, nested(function()
        emit { "call", r, idx_mm, { "t", "k" } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end, function() end)
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", r }
  return register(ctx, hname, { "t", "k" }, hbody, {}, false)
end

function dyn.get_rawset_index_helper(ctx)
  local hname = "__dyn_rawsetindex"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local vm = get_val_map(ctx)
  local ensure_hash = dyn.get_ensure_hash_helper(ctx)
  local arr_set_slow = dyn.get_arr_set_slow_helper(ctx)
  local grow_push = get_dyn_grow_push_helper(ctx)
  local arr_init_push = get_arr_init_push_helper(ctx)
  local s2sym = dyn.get_str_to_sym_helper(ctx)
  local sym_set = dyn.get_dyn_sym_set_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local tg, kt, gk, e, arr, h, ln, idx0, sym, c, nxt, hv =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()

  local function write_hash_key(key_v)
    emit { "call", h, ensure_hash, { "t" }, kind = hir.TABLE }
    emit { "call", temp(), vm.set, { h, key_v, "v" }, kind = hir.INT }
    emit { "ret", 0 }
  end

  local function promote_hash_tail(arr_v)
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "load", h, e, dyn.EXT_HASH, inputs = { [e] = { tag = hir.TABLE } } }
    emit { "bin", "ne", c, h, alu.NIL }
    emit { "if", c, nested(function()
      emit { "loop", nested(function()
        emit { "load", ln, arr_v, LEN, inputs = { [arr_v] = { tag = hir.GROW } } }
        emit { "bin", "add", nxt, ln, 1, inputs = { [ln] = { tag = hir.INT } } }
        emit { "call", hv, vm.get, { h, nxt } }
        emit { "bin", "eq", c, hv, alu.NIL }
        emit { "if", c, { { "break" } }, nested(function()
          emit { "call", temp(), vm.set, { h, nxt, alu.NIL }, kind = hir.INT }
          emit { "call", temp(), grow_push, { arr_v, hv }, kind = hir.INT }
        end), inputs = { [c] = { tag = hir.INT } } }
      end) }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end

  local function write_int_key(ik)
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "ne", c, e, alu.NIL }
    emit { "if", c, nested(function()
      emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
      emit { "bin", "ne", c, arr, alu.NIL }
      emit { "if", c, nested(function()
        emit { "load", ln, arr, LEN, inputs = { [arr] = { tag = hir.GROW } } }
        emit { "bin", "sub", idx0, ik, 1, inputs = add_input(nil, ik, hir.INT) }
        emit { "bin", "le", c, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "lt", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "bin", "eq", c, "v", alu.NIL }
            emit { "if", c, nested(function()
              emit { "call", temp(), arr_set_slow, { arr, idx0, alu.NIL }, kind = hir.INT }
            end), nested(function()
              emit_grow_elem_set_inbounds(ctx, emit, nested, temp, arr, idx0, "v", function()
                emit { "call", temp(), arr_set_slow, { arr, idx0, "v" }, kind = hir.INT }
              end)
            end), inputs = { [c] = { tag = hir.INT } } }
            emit { "ret", 0 }
          end), nested(function()
            emit { "bin", "eq", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "bin", "eq", c, "v", alu.NIL }
              emit { "if", c, { { "ret", 0 } }, nested(function()
                emit { "call", temp(), grow_push, { arr, "v" }, kind = hir.INT }
                promote_hash_tail(arr)
                emit { "ret", 0 }
              end), inputs = { [c] = { tag = hir.INT } } }
            end), {}, inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), nested(function()
        emit { "bin", "eq", c, ik, 1, inputs = add_input(nil, ik, hir.INT) }
        emit { "if", c, nested(function()
          emit { "bin", "eq", c, "v", alu.NIL }
          emit { "if", c, { { "ret", 0 } }, nested(function()
            emit { "call", arr, arr_init_push, { "t", "v" }, kind = hir.GROW }
            promote_hash_tail(arr)
            emit { "ret", 0 }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "bin", "eq", c, ik, 1, inputs = add_input(nil, ik, hir.INT) }
      emit { "if", c, nested(function()
        emit { "bin", "eq", c, "v", alu.NIL }
        emit { "if", c, { { "ret", 0 } }, nested(function()
          emit { "call", arr, arr_init_push, { "t", "v" }, kind = hir.GROW }
          emit { "ret", 0 }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, "v", alu.NIL }
    emit { "if", c, nested(function()
      emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
      emit { "bin", "eq", c, e, alu.NIL }
      emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "load", h, e, dyn.EXT_HASH, inputs = { [e] = { tag = hir.TABLE } } }
      emit { "bin", "eq", c, h, alu.NIL }
      emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "call", temp(), vm.set, { h, ik, alu.NIL }, kind = hir.INT }
      emit { "ret", 0 }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    write_hash_key(ik)
  end

  -- Support strict Teal GROW arrays directly in-place (preserving KIND — never widen!).
  local strict_grow_set = get_strict_grow_set_helper(ctx)
  local strict_grow_push = get_strict_grow_push_helper(ctx)
  emit { "tag", tg, "t" }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", gk, "t", KIND, inputs = { t = { tag = hir.GROW } } }
    emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, nested(function() dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a string value") end), {}, inputs = { [c] = { tag = hir.INT } } }
    local function write_grow_int(ik)
      emit { "bin", "sub", idx0, ik, 1, inputs = add_input(nil, ik, hir.INT) }
      emit { "load", ln, "t", LEN, inputs = { t = { tag = hir.GROW } } }
      emit { "bin", "le", c, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "lt", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "call", temp(), strict_grow_set, { "t", idx0, "v" }, kind = hir.INT }
          emit { "ret", 0 }
        end), nested(function()
          emit { "bin", "eq", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "call", temp(), strict_grow_push, { "t", "v" }, kind = hir.INT }
            emit { "ret", 0 }
          end), nested(function() dyn.emit_throw(ctx, emit, nested, temp, "array index out of bounds") end),
          inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), nested(function() dyn.emit_throw(ctx, emit, nested, temp, "array index out of bounds") end),
      inputs = { [c] = { tag = hir.INT } } }
    end
    emit { "tag", kt, "k" }
    emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function() write_grow_int("k") end), nested(function()
      emit { "bin", "eq", c, kt, hir.FLOAT, inputs = { [kt] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_f2i_branch(emit, nested, temp, "k", function(iv) write_grow_int(iv) end, function()
          dyn.emit_throw(ctx, emit, nested, temp, "array index must be integer")
        end)
      end), nested(function() dyn.emit_throw(ctx, emit, nested, temp, "array index must be integer") end),
      inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }

  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "tag", kt, "k" }
    emit { "bin", "eq", c, kt, hir.NIL, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function() dyn.emit_throw(ctx, emit, nested, temp, "table index is nil") end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function() write_int_key("k") end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, kt, hir.FLOAT, inputs = { [kt] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "ne", c, "k", "k", inputs = { k = { tag = hir.FLOAT } } }
      emit { "if", c, nested(function() dyn.emit_throw(ctx, emit, nested, temp, "table index is NaN") end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit_f2i_branch(emit, nested, temp, "k", function(iv)
        write_int_key(iv)
      end, function()
        write_hash_key("k")
      end)
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit_is_str(emit, nested, temp, "k", function()
      emit { "call", sym, s2sym, { "k" }, kind = hir.INT }
      emit { "bin", "lt", c, 0, sym, inputs = { [sym] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "call", temp(), sym_set, { "t", sym, "v" }, kind = hir.INT }
        emit { "ret", 0 }
      end), nested(function()
        write_hash_key("k")
      end), inputs = { [c] = { tag = hir.INT } } }
    end, function()
      write_hash_key("k")
    end)
  end, function()
    emit_is_strict_table(ctx, emit, nested, temp, "t", function()
      emit { "call", temp(), get_strict_setindex_helper(ctx), { "t", "k", "v" }, kind = hir.INT }
      emit { "ret", 0 }
    end, function()
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to index a non-table value")
    end)
  end)
  emit { "ret", 0 }
  return register(ctx, hname, { "t", "k", "v" }, hbody, {}, true)
end

-- Inline fast path for `t[k]` when `t` is DynTable and `k` is INT inside EXT_ARR.
function dyn.get_dyn_setindex_helper(ctx)
  local hname = "__dyn_setindex"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local rawset = dyn.get_rawset_index_helper(ctx)
  local rawget = dyn.get_rawget_index_helper(ctx)
  local nidx_mm = dyn.get_newindex_mm_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local mt, cur, hnd, c = temp(), temp(), temp(), temp()
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", mt, "t", META, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "ne", c, mt, alu.NIL }
    emit { "if", c, nested(function()
      emit { "call", cur, rawget, { "t", "k" } }
      emit { "bin", "eq", c, cur, alu.NIL }
      emit { "if", c, nested(function()
        emit { "call", hnd, nidx_mm, { "t", "k", "v" }, kind = hir.INT }
        emit { "bin", "ne", c, hnd, 0, inputs = { [hnd] = { tag = hir.INT } } }
        emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end, function() end)
  emit { "call", temp(), rawset, { "t", "k", "v" }, kind = hir.INT }
  emit { "ret", 0 }
  return register(ctx, hname, { "t", "k", "v" }, hbody, {}, true)
end

function dyn.emit_getindex(ctx, emit, nested, temp, t, k, dst)
  local get_slow = dyn.get_dyn_getindex_helper(ctx)
  local d = dst or temp()
  local kt, e, arr, idx0, ln, c = temp(), temp(), temp(), temp(), temp(), temp()
  local function slow() emit { "call", d, get_slow, { t, k } } end
  emit { "tag", kt, k }
  emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit_is_dyn_table(emit, nested, temp, t, function()
      emit { "load", e, t, EXT, inputs = add_input(nil, t, hir.TABLE) }
      emit { "bin", "ne", c, e, alu.NIL }
      emit { "if", c, nested(function()
        emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
        emit { "bin", "ne", c, arr, alu.NIL }
        emit { "if", c, nested(function()
          emit { "bin", "sub", idx0, k, 1, inputs = add_input(nil, k, hir.INT) }
          emit { "bin", "le", c, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "load", ln, arr, LEN, inputs = { [arr] = { tag = hir.GROW } } }
            emit { "bin", "lt", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit_grow_elem_get(emit, nested, temp, arr, idx0, d)
              emit { "bin", "eq", c, d, alu.NIL }
              emit { "if", c, nested(function()
                local mt = temp()
                emit { "load", mt, t, META, inputs = add_input(nil, t, hir.TABLE) }
                emit { "bin", "ne", c, mt, alu.NIL }
                emit { "if", c, nested(slow), {}, inputs = { [c] = { tag = hir.INT } } }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
          end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
        end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
      end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
    end, slow)
  end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
  return d
end

function dyn.emit_setindex(ctx, emit, nested, temp, t, k, v)
  local set_slow = dyn.get_dyn_setindex_helper(ctx)
  local arr_set_slow = dyn.get_arr_set_slow_helper(ctx)
  local kt, e, arr, idx0, ln, c = temp(), temp(), temp(), temp(), temp(), temp()
  local function slow() emit { "call", temp(), set_slow, { t, k, v }, kind = hir.INT } end
  emit { "tag", kt, k }
  emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit_is_dyn_table(emit, nested, temp, t, function()
      emit { "load", e, t, EXT, inputs = add_input(nil, t, hir.TABLE) }
      emit { "bin", "ne", c, e, alu.NIL }
      emit { "if", c, nested(function()
        emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
        emit { "bin", "ne", c, arr, alu.NIL }
        emit { "if", c, nested(function()
          emit { "bin", "sub", idx0, k, 1, inputs = add_input(nil, k, hir.INT) }
          emit { "bin", "le", c, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "load", ln, arr, LEN, inputs = { [arr] = { tag = hir.GROW } } }
            emit { "bin", "lt", c, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              local mt, cur = temp(), temp()
              emit { "load", mt, t, META, inputs = add_input(nil, t, hir.TABLE) }
              emit { "bin", "ne", c, mt, alu.NIL }
              emit { "if", c, nested(function()
                emit_grow_elem_get(emit, nested, temp, arr, idx0, cur)
                emit { "bin", "eq", c, cur, alu.NIL }
                emit { "if", c, nested(slow), nested(function()
                  emit_grow_elem_set_inbounds(ctx, emit, nested, temp, arr, idx0, v, function()
                    emit { "call", temp(), arr_set_slow, { arr, idx0, v }, kind = hir.INT }
                  end)
                end), inputs = { [c] = { tag = hir.INT } } }
              end), nested(function()
                emit_grow_elem_set_inbounds(ctx, emit, nested, temp, arr, idx0, v, function()
                  emit { "call", temp(), arr_set_slow, { arr, idx0, v }, kind = hir.INT }
                end)
              end), inputs = { [c] = { tag = hir.INT } } }
            end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
          end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
        end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
      end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
    end, slow)
  end), nested(slow), inputs = { [c] = { tag = hir.INT } } }
end

-- Lua 5.4 string -> number (returns INT for exact 32-bit integer numerals, FLOAT for floats/large ints, else NIL).
function dyn.get_str_to_num_helper(ctx)
  local hname = "__dyn_str_to_num"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local hbody, emit, nested, temp = make_builder()
  local slen, sb, sa, epb, epa, epv, send, c, ch, i, is_float, has_hex, res_f, res_i, iv =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
  emit { "bin", "eq", c, slen, 0, inputs = { [slen] = { tag = hir.INT } } }
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", sb, "s", GROW_BUF, kind = hir.RAW, inputs = { s = { tag = hir.GROW } } }
  -- Scan bytes to detect '.', 'e'/'E' (non-hex), or 'p'/'P' (float literal).
  emit { "const", i, 0 }
  emit { "const", is_float, 0 }
  emit { "const", has_hex, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, i, slen, inputs = { [i] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "rload", ch, "u8", sb, i, inputs = { [sb] = { tag = hir.RAW }, [i] = { tag = hir.INT } } }
      -- 'x' (120) or 'X' (88)
      emit { "bin", "eq", c, ch, 120, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, { { "const", has_hex, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "eq", c, ch, 88, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, { { "const", has_hex, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      -- '.' (46), 'p' (112), 'P' (80)
      emit { "bin", "eq", c, ch, 46, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, { { "const", is_float, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "eq", c, ch, 112, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, { { "const", is_float, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "eq", c, ch, 80, inputs = { [ch] = { tag = hir.INT } } }
      emit { "if", c, { { "const", is_float, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      -- 'e' (101) / 'E' (69) only mark float when not hex
      emit { "bin", "eq", c, has_hex, 0, inputs = { [has_hex] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "eq", c, ch, 101, inputs = { [ch] = { tag = hir.INT } } }
        emit { "if", c, { { "const", is_float, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "eq", c, ch, 69, inputs = { [ch] = { tag = hir.INT } } }
        emit { "if", c, { { "const", is_float, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "add", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "addr", sa, sb }
  emit { "ralloc", epb, 8 }
  emit { "addr", epa, epb }
  emit { "ffi", res_f, "strtod", "ptr,ptr>f64", sa, epa, noescape = true }
  emit { "rload", epv, "i64", epb, 0, inputs = { [epb] = { tag = hir.RAW } } }
  local function emit_bin_num(op, dst, a, b)
    local ca, cb = temp(), temp()
    emit { "tag", ca, a }; emit { "bin", "eq", ca, ca, hir.INT }
    emit { "if", ca, nested(function()
      emit { "tag", cb, b }; emit { "bin", "eq", cb, cb, hir.INT }
      emit { "if", cb,
        { { "bin", op, dst, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) } },
        { { "bin", op, dst, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.FLOAT) } } }
    end), nested(function()
      emit { "tag", cb, b }; emit { "bin", "eq", cb, cb, hir.INT }
      emit { "if", cb,
        { { "bin", op, dst, a, b, inputs = add_input(add_input(nil, a, hir.FLOAT), b, hir.INT) } },
        { { "bin", op, dst, a, b, inputs = add_input(add_input(nil, a, hir.FLOAT), b, hir.FLOAT) } } }
    end) }
  end
  emit_bin_num("eq", c, epv, sa)
  emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
  lib.emit_ptr_add_int_with(emit, nested, temp, sa, slen, send)
  -- Verify trailing bytes are ASCII whitespace only.
  emit { "loop", nested(function()
    emit_bin_num("lt", c, epv, send)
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
      emit { "if", ws, nested(function()
        lib.emit_ptr_add_int_with(emit, nested, temp, epv, 1, epv)
      end), { { "ret", alu.NIL } }, inputs = { [ws] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "bin", "eq", c, is_float, 0, inputs = { [is_float] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, has_hex, 1, inputs = { [has_hex] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "ffi", res_i, "strtol", "ptr,ptr,i32>i64", sa, epa, 16, noescape = true }
      emit { "ret", res_i }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit_f2i_branch(emit, nested, temp, res_f, function(i_val)
      emit { "ret", i_val }
    end, function()
      emit { "ret", res_f }
    end)
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", res_f }
  return register(ctx, hname, { "s" }, hbody, {}, false)
end

function dyn.emit_to_num_coerce(ctx, emit, nested, temp, v, dst, err_msg)
  local s2n = dyn.get_str_to_num_helper(ctx)
  local tg, c, nv = temp(), temp(), temp()
  emit { "tag", tg, v }
  emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, { { "mov", dst, v } }, nested(function()
    emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", dst, v } }, nested(function()
      emit_is_str(emit, nested, temp, v, function()
        emit { "call", nv, s2n, { v } }
        emit { "bin", "eq", c, nv, alu.NIL }
        emit { "if", c, nested(function() dyn.emit_throw(ctx, emit, nested, temp, err_msg) end),
               { { "mov", dst, nv } }, inputs = { [c] = { tag = hir.INT } } }
      end, function()
        dyn.emit_throw(ctx, emit, nested, temp, err_msg)
      end)
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
end
local emit_to_num_coerce = dyn.emit_to_num_coerce

local function emit_num_arith_core(ctx, emit, nested, temp, op, a, b, ta, tb, dst)
  if op == "+" or op == "-" or op == "*" then
    local p = (op == "+") and "add" or ((op == "-") and "sub" or "mul")
    emit { "bin", p, dst, a, b, inputs = add_input(add_input(nil, a, ta), b, tb) }
  elseif op == "/" then
    emit { "bin", "div", dst, a, b, inputs = add_input(add_input(nil, a, ta), b, tb) }
  elseif op == "%" then
    if ta == hir.INT and tb == hir.INT then
      local c = temp()
      emit { "bin", "ne", c, b, 0, inputs = add_input(nil, b, hir.INT) }
      emit { "if", c,
        { { "bin", "mod", dst, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) } },
        nested(function() dyn.emit_throw(ctx, emit, nested, temp, "attempt to perform 'n%0'") end),
        inputs = { [c] = { tag = hir.INT } } }
    else
      local q, fq, pr = temp(), temp(), temp()
      emit { "bin", "div", q, a, b, inputs = add_input(add_input(nil, a, ta), b, tb) }
      emit { "un", "floor", fq, q, inputs = { [q] = { tag = hir.FLOAT } } }
      emit { "bin", "mul", pr, fq, b, inputs = add_input({ [fq] = { tag = hir.FLOAT } }, b, tb) }
      emit { "bin", "sub", dst, a, pr, inputs = add_input({ [pr] = { tag = hir.FLOAT } }, a, ta) }
    end
  elseif op == "//" then
    if ta == hir.INT and tb == hir.INT then
      local c, q, fq = temp(), temp(), temp()
      emit { "bin", "ne", c, b, 0, inputs = add_input(nil, b, hir.INT) }
      emit { "if", c, nested(function()
        emit { "bin", "div", q, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) }
        emit { "un", "floor", fq, q, inputs = { [q] = { tag = hir.FLOAT } } }
        emit_f2i_branch(emit, nested, temp, fq, function(iv)
          emit { "mov", dst, iv }
        end, function()
          emit { "mov", dst, fq }
        end)
      end), nested(function()
        dyn.emit_throw(ctx, emit, nested, temp, "attempt to divide by zero")
      end), inputs = { [c] = { tag = hir.INT } } }
    else
      local q = temp()
      emit { "bin", "div", q, a, b, inputs = add_input(add_input(nil, a, ta), b, tb) }
      emit { "un", "floor", dst, q, inputs = { [q] = { tag = hir.FLOAT } } }
    end
  elseif op == "^" then
    local fa, fb = a, b
    if ta == hir.INT then
      fa = temp(); emit { "bin", "add", fa, a, alu.float(0.0), inputs = add_input(nil, a, hir.INT) }
    end
    if tb == hir.INT then
      fb = temp(); emit { "bin", "add", fb, b, alu.float(0.0), inputs = add_input(nil, b, hir.INT) }
    end
    emit { "ffi", dst, "pow", "f64,f64>f64", fa, fb, noescape = true }
  end
end

function dyn.get_arith_slow_helper(ctx)
  local hname = "__dyn_arith_slow"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local s2n = dyn.get_str_to_num_helper(ctx)
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local hbody, emit, nested, temp = make_builder()
  local na, nb, ta, tb, c, r, mm, ok = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local function try_num(v, dst_n, dst_ok)
    local vt = temp()
    emit { "const", dst_ok, 0 }
    emit { "tag", vt, v }
    emit { "bin", "eq", c, vt, hir.INT, inputs = { [vt] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", dst_n, v }, { "const", dst_ok, 1 } }, nested(function()
      emit { "bin", "eq", c, vt, hir.FLOAT, inputs = { [vt] = { tag = hir.INT } } }
      emit { "if", c, { { "mov", dst_n, v }, { "const", dst_ok, 1 } }, nested(function()
        emit_is_str(emit, nested, temp, v, function()
          emit { "call", dst_n, s2n, { v } }
          emit { "bin", "ne", c, dst_n, alu.NIL }
          emit { "if", c, { { "const", dst_ok, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
        end, function() end)
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end
  local ok_a, ok_b = temp(), temp()
  try_num("a", na, ok_a)
  try_num("b", nb, ok_b)
  emit { "bin", "band", ok, ok_a, ok_b, inputs = { [ok_a] = { tag = hir.INT }, [ok_b] = { tag = hir.INT } } }
  emit { "if", ok, nested(function()
    emit { "tag", ta, na }
    emit { "tag", tb, nb }
    local function dispatch_op(tk_a, tk_b)
      for op, id in pairs(ARITH_OP_ID) do
        emit { "bin", "eq", c, "op", id, inputs = { op = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit_num_arith_core(ctx, emit, nested, temp, op, na, nb, tk_a, tk_b, r)
          emit { "ret", r }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end
    end
    emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "eq", c, tb, hir.INT, inputs = { [tb] = { tag = hir.INT } } }
      emit { "if", c, nested(function() dispatch_op(hir.INT, hir.INT) end),
             nested(function() dispatch_op(hir.INT, hir.FLOAT) end),
             inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "bin", "eq", c, tb, hir.INT, inputs = { [tb] = { tag = hir.INT } } }
      emit { "if", c, nested(function() dispatch_op(hir.FLOAT, hir.INT) end),
             nested(function() dispatch_op(hir.FLOAT, hir.FLOAT) end),
             inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [ok] = { tag = hir.INT } } }
  for op, id in pairs(ARITH_OP_ID) do
    local mm_fn = dyn.get_meta_field_helper(ctx, ARITH_MM[op])
    emit { "bin", "eq", c, "op", id, inputs = { op = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "call", mm, mm_fn, { "a" } }
      emit { "bin", "eq", c, mm, alu.NIL }
      emit { "if", c, nested(function() emit { "call", mm, mm_fn, { "b" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "bin", "ne", c, mm, alu.NIL }
      emit { "if", c, nested(function()
        emit { "call", r, call2, { mm, "a", "b" } }
        emit { "ret", r }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end
  dyn.emit_throw(ctx, emit, nested, temp, "attempt to perform arithmetic on a non-number value")
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "op", "a", "b" }, hbody, { [1] = true }, false)
end

function dyn.emit_arith(ctx, emit, nested, temp, op, a, b, known_ta, known_tb, dst)
  local slow_fn = dyn.get_arith_slow_helper(ctx)
  local op_id = ARITH_OP_ID[op]
  local d = dst or temp()
  local function slow() emit { "call", d, slow_fn, { op_id, a, b } } end
  local function on_tb(tk_a)
    if known_tb then
      emit_num_arith_core(ctx, emit, nested, temp, op, a, b, tk_a, known_tb, d)
      return
    end
    local tb, c = temp(), temp()
    emit { "tag", tb, b }
    emit { "bin", "eq", c, tb, hir.INT, inputs = { [tb] = { tag = hir.INT } } }
    emit { "if", c, nested(function() emit_num_arith_core(ctx, emit, nested, temp, op, a, b, tk_a, hir.INT, d) end),
           nested(function()
             emit { "bin", "eq", c, tb, hir.FLOAT, inputs = { [tb] = { tag = hir.INT } } }
             emit { "if", c, nested(function() emit_num_arith_core(ctx, emit, nested, temp, op, a, b, tk_a, hir.FLOAT, d) end),
                    nested(slow), inputs = { [c] = { tag = hir.INT } } }
           end), inputs = { [c] = { tag = hir.INT } } }
  end
  if known_ta then
    on_tb(known_ta)
  else
    local ta, c = temp(), temp()
    emit { "tag", ta, a }
    emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
    emit { "if", c, nested(function() on_tb(hir.INT) end),
           nested(function()
             emit { "bin", "eq", c, ta, hir.FLOAT, inputs = { [ta] = { tag = hir.INT } } }
             emit { "if", c, nested(function() on_tb(hir.FLOAT) end),
                    nested(slow), inputs = { [c] = { tag = hir.INT } } }
           end), inputs = { [c] = { tag = hir.INT } } }
  end
  return d
end

local function get_unm_slow_helper(ctx)
  local hname = "__dyn_unm_slow"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_unm = dyn.get_meta_field_helper(ctx, "__unm")
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local hbody, emit, nested, temp = make_builder()
  local mm, c, r, na, nta = temp(), temp(), temp(), temp(), temp()
  emit { "call", mm, mm_unm, { "a" } }
  emit { "bin", "ne", c, mm, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", r, call2, { mm, "a", "a" } }
    emit { "ret", r }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_to_num_coerce(ctx, emit, nested, temp, "a", na, "attempt to perform arithmetic on a non-number value")
  emit { "tag", nta, na }
  emit { "bin", "eq", c, nta, hir.INT, inputs = { [nta] = { tag = hir.INT } } }
  emit { "if", c, { { "bin", "mul", r, -1, na, inputs = { [na] = { tag = hir.INT } } } },
         { { "bin", "mul", r, alu.float(-1.0), na, inputs = { [na] = { tag = hir.FLOAT } } } },
         inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", r }
  return register(ctx, hname, { "a" }, hbody, {}, false)
end

function dyn.emit_unm(ctx, emit, nested, temp, a, dst)
  local d = dst or temp()
  local ta, c = temp(), temp()
  emit { "tag", ta, a }
  emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
  emit { "if", c, { { "bin", "mul", d, -1, a, inputs = add_input(nil, a, hir.INT) } }, nested(function()
    emit { "bin", "eq", c, ta, hir.FLOAT, inputs = { [ta] = { tag = hir.INT } } }
    emit { "if", c, { { "bin", "mul", d, alu.float(-1.0), a, inputs = add_input(nil, a, hir.FLOAT) } }, nested(function()
      emit { "call", d, get_unm_slow_helper(ctx), { a } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
  return d
end

local function emit_require_bit_int(ctx, emit, nested, temp, v, known_t, dst)
  if known_t == hir.INT then
    if dst ~= v then emit { alu.is(v) and "const" or "mov", dst, v } end
    return
  end
  local t, c = temp(), temp()
  emit { "tag", t, v }
  emit { "bin", "eq", c, t, hir.INT, inputs = { [t] = { tag = hir.INT } } }
  emit { "if", c, { { "mov", dst, v } }, nested(function()
    emit { "bin", "eq", c, t, hir.FLOAT, inputs = { [t] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit_f2i_branch(emit, nested, temp, v, function(iv)
        emit { "mov", dst, iv }
      end, function()
        dyn.emit_throw(ctx, emit, nested, temp, "number has no integer representation")
      end)
    end), nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to perform bitwise operation on a non-integer")
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
end

local function get_bit_slow_helper(ctx, op_prim)
  local hname = "__dyn_bit_slow_" .. op_prim
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_fn = dyn.get_meta_field_helper(ctx, BIT_MM[op_prim])
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local hbody, emit, nested, temp = make_builder()
  local mm, c, ia, ib, r = temp(), temp(), temp(), temp(), temp()
  emit { "call", mm, mm_fn, { "a" } }
  emit { "bin", "eq", c, mm, alu.NIL }
  emit { "if", c, nested(function() emit { "call", mm, mm_fn, { "b" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "ne", c, mm, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", r, call2, { mm, "a", "b" } }
    emit { "ret", r }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_require_bit_int(ctx, emit, nested, temp, "a", nil, ia)
  emit_require_bit_int(ctx, emit, nested, temp, "b", nil, ib)
  emit { "bin", op_prim, r, ia, ib, inputs = { [ia] = { tag = hir.INT }, [ib] = { tag = hir.INT } } }
  emit { "ret", r }
  return register(ctx, hname, { "a", "b" }, hbody, {}, false)
end

local function get_bnot_slow_helper(ctx)
  local hname = "__dyn_bnot_slow"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_fn = dyn.get_meta_field_helper(ctx, "__bnot")
  local call1 = dyn.get_call_mm_helper(ctx, 1)
  local hbody, emit, nested, temp = make_builder()
  local mm, c, ia, r = temp(), temp(), temp(), temp()
  emit { "call", mm, mm_fn, { "a" } }
  emit { "bin", "ne", c, mm, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", r, call1, { mm, "a" } }
    emit { "ret", r }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_require_bit_int(ctx, emit, nested, temp, "a", nil, ia)
  emit { "bin", "bxor", r, ia, -1, inputs = { [ia] = { tag = hir.INT } } }
  emit { "ret", r }
  return register(ctx, hname, { "a" }, hbody, {}, false)
end

function dyn.emit_bit(ctx, emit, nested, temp, op_prim, a, b, known_ta, known_tb, dst)
  local d = dst or temp()
  if known_ta == hir.INT and known_tb == hir.INT then
    emit { "bin", op_prim, d, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) }
    return d
  end
  local ta, tb, c = temp(), temp(), temp()
  emit { "tag", ta, a }; emit { "tag", tb, b }
  emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, tb, hir.INT, inputs = { [tb] = { tag = hir.INT } } }
    emit { "if", c, { { "bin", op_prim, d, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) } },
           nested(function() emit { "call", d, get_bit_slow_helper(ctx, op_prim), { a, b } } end),
           inputs = { [c] = { tag = hir.INT } } }
  end), nested(function()
    emit { "call", d, get_bit_slow_helper(ctx, op_prim), { a, b } }
  end), inputs = { [c] = { tag = hir.INT } } }
  return d
end

function dyn.emit_bnot(ctx, emit, nested, temp, a, known_ta, dst)
  local d = dst or temp()
  if known_ta == hir.INT then
    emit { "bin", "bxor", d, a, -1, inputs = add_input(nil, a, hir.INT) }
    return d
  end
  local ta, c = temp(), temp()
  emit { "tag", ta, a }
  emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
  emit { "if", c, { { "bin", "bxor", d, a, -1, inputs = add_input(nil, a, hir.INT) } },
         nested(function() emit { "call", d, get_bnot_slow_helper(ctx), { a } } end),
         inputs = { [c] = { tag = hir.INT } } }
  return d
end

local function get_cmp_slow_helper(ctx, p)
  local hname = "__dyn_cmp_slow_" .. p
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_lt = dyn.get_meta_field_helper(ctx, "__lt")
  local mm_le = (p == "le") and dyn.get_meta_field_helper(ctx, "__le") or nil
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local strcmp = lib.get_strcmp_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local mm, r, c, iv = temp(), temp(), temp(), temp()
  emit_is_str(emit, nested, temp, "a", function()
    emit_is_str(emit, nested, temp, "b", function()
      emit { "call", r, strcmp, { "a", "b" }, kind = hir.INT }
      if p == "lt" then emit { "bin", "lt", iv, r, 0, inputs = { [r] = { tag = hir.INT } } }
      else emit { "bin", "le", iv, r, 0, inputs = { [r] = { tag = hir.INT } } } end
      emit { "ret", iv }
    end, function() end)
  end, function() end)
  if p == "le" then
    emit { "call", mm, mm_le, { "a" } }
    emit { "bin", "eq", c, mm, alu.NIL }
    emit { "if", c, nested(function() emit { "call", mm, mm_le, { "b" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "ne", c, mm, alu.NIL }
    emit { "if", c, nested(function()
      emit { "call", r, call2, { mm, "a", "b" } }
      emit { "ret", emit_truth_int(emit, temp, r) }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    -- Lua 5.4 fallback: a <= b  ==>  not (b < a)
    emit { "call", mm, mm_lt, { "b" } }
    emit { "bin", "eq", c, mm, alu.NIL }
    emit { "if", c, nested(function() emit { "call", mm, mm_lt, { "a" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "ne", c, mm, alu.NIL }
    emit { "if", c, nested(function()
      emit { "call", r, call2, { mm, "b", "a" } }
      local t = emit_truth_int(emit, temp, r)
      emit { "bin", "eq", iv, t, 0, inputs = { [t] = { tag = hir.INT } } }
      emit { "ret", iv }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  else
    emit { "call", mm, mm_lt, { "a" } }
    emit { "bin", "eq", c, mm, alu.NIL }
    emit { "if", c, nested(function() emit { "call", mm, mm_lt, { "b" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "ne", c, mm, alu.NIL }
    emit { "if", c, nested(function()
      emit { "call", r, call2, { mm, "a", "b" } }
      emit { "ret", emit_truth_int(emit, temp, r) }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
  end
  dyn.emit_throw(ctx, emit, nested, temp, "attempt to compare non-number values")
  emit { "ret", 0 }
  return register(ctx, hname, { "a", "b" }, hbody, {}, true)
end

function dyn.emit_cmp_int(ctx, emit, nested, temp, op, a, b, known_ta, known_tb)
  local p = (op == "<" or op == ">") and "lt" or "le"
  if op == ">" or op == ">=" then a, b, known_ta, known_tb = b, a, known_tb, known_ta end
  local d = temp()
  local function slow()
    emit { "call", d, get_cmp_slow_helper(ctx, p), { a, b }, kind = hir.INT }
  end
  local function on_tb(tk_a)
    if known_tb then
      emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tk_a), b, known_tb) }
      return
    end
    local tb, c = temp(), temp()
    emit { "tag", tb, b }
    emit { "bin", "eq", c, tb, hir.INT, inputs = { [tb] = { tag = hir.INT } } }
    emit { "if", c, { { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tk_a), b, hir.INT) } },
           nested(function()
             emit { "bin", "eq", c, tb, hir.FLOAT, inputs = { [tb] = { tag = hir.INT } } }
             emit { "if", c, { { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tk_a), b, hir.FLOAT) } },
                    nested(slow), inputs = { [c] = { tag = hir.INT } } }
           end), inputs = { [c] = { tag = hir.INT } } }
  end
  if known_ta then
    on_tb(known_ta)
  else
    local ta, c = temp(), temp()
    emit { "tag", ta, a }
    emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
    emit { "if", c, nested(function() on_tb(hir.INT) end),
           nested(function()
             emit { "bin", "eq", c, ta, hir.FLOAT, inputs = { [ta] = { tag = hir.INT } } }
             emit { "if", c, nested(function() on_tb(hir.FLOAT) end),
                    nested(slow), inputs = { [c] = { tag = hir.INT } } }
           end), inputs = { [c] = { tag = hir.INT } } }
  end
  return d
end

local function get_eq_mm_helper(ctx)
  local hname = "__dyn_eq_mm"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_eq = dyn.get_meta_field_helper(ctx, "__eq")
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local hbody, emit, nested, temp = make_builder()
  local mm, r, c = temp(), temp(), temp()
  emit { "call", mm, mm_eq, { "a" } }
  emit { "bin", "eq", c, mm, alu.NIL }
  emit { "if", c, nested(function() emit { "call", mm, mm_eq, { "b" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "ne", c, mm, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", r, call2, { mm, "a", "b" } }
    emit { "ret", emit_truth_int(emit, temp, r) }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", 0 }
  return register(ctx, hname, { "a", "b" }, hbody, {}, true)
end

local function emit_eq_core(ctx, emit, nested, temp, a, b, is_ne, use_mm)
  local d, ta, tb, c = temp(), temp(), temp(), temp()
  emit { "tag", ta, a }
  emit { "tag", tb, b }
  emit { "bin", "eq", c, ta, tb, inputs = { [ta] = { tag = hir.INT }, [tb] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "bin", "eq", c, ta, hir.GROW, inputs = { [ta] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      local g1, g2 = temp(), temp()
      emit { "load", g1, a, KIND, inputs = add_input(nil, a, hir.GROW) }
      emit { "load", g2, b, KIND, inputs = add_input(nil, b, hir.GROW) }
      emit { "bin", "eq", c, g1, G_STR, inputs = { [g1] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "eq", c, g2, G_STR, inputs = { [g2] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "call", d, lib.get_streq_helper(ctx), { a, b }, kind = hir.INT }
        end), { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
      end), { { "bin", "eq", d, a, b } }, inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "bin", "eq", c, ta, hir.FLOAT, inputs = { [ta] = { tag = hir.INT } } }
      emit { "if", c, { { "bin", "eq", d, a, b, inputs = add_input(add_input(nil, a, hir.FLOAT), b, hir.FLOAT) } },
             nested(function()
               emit { "bin", "eq", d, a, b }
               if use_mm then
                 emit { "bin", "eq", c, d, 0, inputs = { [d] = { tag = hir.INT } } }
                 emit { "if", c, nested(function()
                   emit { "bin", "eq", c, ta, hir.TABLE, inputs = { [ta] = { tag = hir.INT } } }
                   emit { "if", c, nested(function()
                     local m1, m2 = temp(), temp()
                     emit { "load", m1, a, META, inputs = add_input(nil, a, hir.TABLE) }
                     emit { "load", m2, b, META, inputs = add_input(nil, b, hir.TABLE) }
                     emit { "bin", "ne", c, m1, alu.NIL }
                     emit { "if", c, nested(function()
                       emit { "call", d, get_eq_mm_helper(ctx), { a, b }, kind = hir.INT }
                     end), nested(function()
                       emit { "bin", "ne", c, m2, alu.NIL }
                       emit { "if", c, nested(function()
                         emit { "call", d, get_eq_mm_helper(ctx), { a, b }, kind = hir.INT }
                       end), {}, inputs = { [c] = { tag = hir.INT } } }
                     end), inputs = { [c] = { tag = hir.INT } } }
                   end), {}, inputs = { [c] = { tag = hir.INT } } }
                 end), {}, inputs = { [c] = { tag = hir.INT } } }
               end
             end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), nested(function()
    -- Mixed INT and FLOAT numeric equality (1 == 1.0).
    emit { "bin", "eq", c, ta, hir.INT, inputs = { [ta] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "bin", "eq", c, tb, hir.FLOAT, inputs = { [tb] = { tag = hir.INT } } }
      emit { "if", c, { { "bin", "eq", d, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.FLOAT) } },
             { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
    end), nested(function()
      emit { "bin", "eq", c, ta, hir.FLOAT, inputs = { [ta] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "eq", c, tb, hir.INT, inputs = { [tb] = { tag = hir.INT } } }
        emit { "if", c, { { "bin", "eq", d, a, b, inputs = add_input(add_input(nil, a, hir.FLOAT), b, hir.INT) } },
               { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
      end), { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
  if is_ne then
    local nd = temp()
    emit { "bin", "eq", nd, d, 0, inputs = { [d] = { tag = hir.INT } } }
    return nd
  end
  return d
end

function dyn.emit_eq_int(ctx, emit, nested, temp, a, b, is_ne)
  return emit_eq_core(ctx, emit, nested, temp, a, b, is_ne, true)
end

function dyn.emit_raweq_int(ctx, emit, nested, temp, a, b, is_ne)
  return emit_eq_core(ctx, emit, nested, temp, a, b, is_ne, false)
end

-- Dynamic `..` concatenation honoring `__concat`.
function dyn.get_concat_helper(ctx)
  local hname = "__dyn_concat"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_cat = dyn.get_meta_field_helper(ctx, "__concat")
  local call2 = dyn.get_call_mm_helper(ctx, 2)
  local i2s = lib.get_i2s_helper(ctx)
  local f2s = lib.get_f2s_helper(ctx)
  local cat = lib.get_strcat_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local function to_cat_str(v, dst, ok_d)
    local tg, gk, c = temp(), temp(), temp()
    emit { "const", ok_d, 0 }
    emit { "tag", tg, v }
    emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, nested(function() emit { "call", dst, i2s, { v }, kind = hir.GROW }; emit { "const", ok_d, 1 } end),
      nested(function()
        emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
        emit { "if", c, nested(function() emit { "call", dst, f2s, { v }, kind = hir.GROW }; emit { "const", ok_d, 1 } end),
          nested(function()
            emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "load", gk, v, KIND, inputs = add_input(nil, v, hir.GROW) }
              emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
              emit { "if", c, { { "mov", dst, v }, { "const", ok_d, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
            end), {}, inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
  end
  local sa, sb, oka, okb, both, mm, c, r = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  to_cat_str("a", sa, oka)
  to_cat_str("b", sb, okb)
  emit { "bin", "band", both, oka, okb, inputs = { [oka] = { tag = hir.INT }, [okb] = { tag = hir.INT } } }
  emit { "if", both, nested(function()
    emit { "call", r, cat, { sa, sb }, kind = hir.GROW }
    emit { "ret", r }
  end), {}, inputs = { [both] = { tag = hir.INT } } }
  emit { "call", mm, mm_cat, { "a" } }
  emit { "bin", "eq", c, mm, alu.NIL }
  emit { "if", c, nested(function() emit { "call", mm, mm_cat, { "b" } } end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "ne", c, mm, alu.NIL }
  emit { "if", c, nested(function()
    emit { "call", r, call2, { mm, "a", "b" } }
    emit { "ret", r }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  dyn.emit_throw(ctx, emit, nested, temp, "attempt to concatenate a non-string value")
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "a", "b" }, hbody, {}, false)
end

function dyn.emit_concat(ctx, emit, nested, temp, a, b, dst)
  local d = dst or temp()
  emit { "call", d, dyn.get_concat_helper(ctx), { a, b } }
  return d
end

function dyn.emit_type(ctx, emit, nested, temp, v, dst)
  local d = dst or temp()
  local tg, gk, sh, c = temp(), temp(), temp(), temp()
  emit { "tag", tg, v }
  emit { "bin", "eq", c, tg, hir.NIL, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function() dyn.emit_str_lit(emit, nested, temp, "nil", d) end), nested(function()
    emit { "bin", "eq", c, tg, hir.BOOL, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, nested(function() dyn.emit_str_lit(emit, nested, temp, "boolean", d) end), nested(function()
      emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, nested(function() dyn.emit_str_lit(emit, nested, temp, "number", d) end), nested(function()
        emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
        emit { "if", c, nested(function() dyn.emit_str_lit(emit, nested, temp, "number", d) end), nested(function()
          emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "load", gk, v, KIND, inputs = add_input(nil, v, hir.GROW) }
            emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
            emit { "if", c, nested(function() dyn.emit_str_lit(emit, nested, temp, "string", d) end),
                   nested(function() dyn.emit_str_lit(emit, nested, temp, "table", d) end),
                   inputs = { [c] = { tag = hir.INT } } }
          end), nested(function()
            emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "load", sh, v, SHAPE, inputs = add_input(nil, v, hir.TABLE) }
              emit { "bin", "eq", c, sh, ctx.dyn.clo_tbaa, inputs = { [sh] = { tag = hir.INT } } }
              emit { "if", c, nested(function() dyn.emit_str_lit(emit, nested, temp, "function", d) end),
                     nested(function() dyn.emit_str_lit(emit, nested, temp, "table", d) end),
                     inputs = { [c] = { tag = hir.INT } } }
            end), nested(function() dyn.emit_str_lit(emit, nested, temp, "userdata", d) end),
            inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  end), inputs = { [c] = { tag = hir.INT } } }
  return d
end

function dyn.get_tostring_helper(ctx)
  local hname = "__dyn_tostring"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local i2s = lib.get_i2s_helper(ctx)
  local f2s = lib.get_f2s_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local tg, gk, sh, c, d = temp(), temp(), temp(), temp(), temp()
  emit { "tag", tg, "v" }
  emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "call", d, i2s, { "v" }, kind = hir.GROW }; emit { "ret", d }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "call", d, f2s, { "v" }, kind = hir.GROW }; emit { "ret", d }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, tg, hir.NIL, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "ret", dyn.emit_str_lit(emit, nested, temp, "nil") }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, tg, hir.BOOL, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "if", "v", nested(function() emit { "ret", dyn.emit_str_lit(emit, nested, temp, "true") } end),
           nested(function() emit { "ret", dyn.emit_str_lit(emit, nested, temp, "false") } end) }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", gk, "v", KIND, inputs = { v = { tag = hir.GROW } } }
    emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
    emit { "if", c, { { "ret", "v" } },
           nested(function() emit { "ret", dyn.emit_str_lit(emit, nested, temp, "table") } end),
           inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "bin", "eq", c, tg, hir.TABLE, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "load", sh, "v", SHAPE, inputs = { v = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, sh, ctx.dyn.clo_tbaa, inputs = { [sh] = { tag = hir.INT } } }
    emit { "if", c, nested(function() emit { "ret", dyn.emit_str_lit(emit, nested, temp, "function") } end),
           nested(function()
             local mt, mm = temp(), temp()
             emit { "load", mt, "v", META, inputs = { v = { tag = hir.TABLE } } }
             emit { "bin", "ne", c, mt, alu.NIL }
             emit { "if", c, nested(function()
               emit { "call", mm, dyn.get_meta_field_helper(ctx, "__tostring"), { "v" } }
               emit { "bin", "ne", c, mm, alu.NIL }
               emit { "if", c, nested(function()
                 emit { "call", d, dyn.get_call_mm_helper(ctx, 1), { mm, "v" } }
                 emit { "ret", d }
               end), {}, inputs = { [c] = { tag = hir.INT } } }
             end), {}, inputs = { [c] = { tag = hir.INT } } }
             emit { "ret", dyn.emit_str_lit(emit, nested, temp, "table") }
           end),
           inputs = { [c] = { tag = hir.INT } } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "ret", dyn.emit_str_lit(emit, nested, temp, "userdata") }
  return register(ctx, hname, { "v" }, hbody, {}, false)
end

function dyn.emit_tostring(ctx, emit, nested, temp, v, dst)
  local d = dst or temp()
  emit { "call", d, dyn.get_tostring_helper(ctx), { v }, kind = hir.GROW }
  return d
end

function dyn.emit_tonumber(ctx, emit, nested, temp, v, base_v, dst)
  local d = dst or temp()
  local tg, c = temp(), temp()
  if not base_v then
    local s2n = dyn.get_str_to_num_helper(ctx)
    emit { "tag", tg, v }
    emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, { { "mov", d, v } }, nested(function()
      emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
      emit { "if", c, { { "mov", d, v } }, nested(function()
        emit_is_str(emit, nested, temp, v, function()
          emit { "call", d, s2n, { v } }
        end, function()
          emit { "const", d, alu.NIL }
        end)
      end), inputs = { [c] = { tag = hir.INT } } }
    end), inputs = { [c] = { tag = hir.INT } } }
  else
    emit_is_str(emit, nested, temp, v, function()
      local bi = temp()
      emit_require_bit_int(ctx, emit, nested, temp, base_v, nil, bi)
      emit { "call", d, lib.get_tonumber_helper(ctx), { v, bi } }
    end, function()
      emit { "const", d, alu.NIL }
    end)
  end
  return d
end

-- Dynamic table library helpers (operating on DynTable EXT_ARR and strict GROW).
function dyn.get_tinsert_helper(ctx)
  local hname = "__dyn_tinsert"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local grow_push = get_dyn_grow_push_helper(ctx)
  local strict_grow_push = get_strict_grow_push_helper(ctx)
  local arr_init_push = get_arr_init_push_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local tg, e, arr, c = temp(), temp(), temp(), temp()
  emit { "tag", tg, "t" }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function()
    emit { "call", temp(), strict_grow_push, { "t", "v" }, kind = hir.INT }
    emit { "ret", 0 }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "ne", c, e, alu.NIL }
    emit { "if", c, nested(function()
      emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
      emit { "bin", "ne", c, arr, alu.NIL }
      emit { "if", c, nested(function()
        emit { "call", temp(), grow_push, { arr, "v" }, kind = hir.INT }
        emit { "ret", 0 }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "call", arr, arr_init_push, { "t", "v" }, kind = hir.GROW }
    emit { "ret", 0 }
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'insert' (table expected)")
  end)
  emit { "ret", 0 }
  return register(ctx, hname, { "t", "v" }, hbody, {}, true)
end

function dyn.get_tremove_helper(ctx)
  local hname = "__dyn_tremove"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local arr_set_slow = dyn.get_arr_set_slow_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local e, arr, ln, i, last, c, res, nxt, w =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local function remove_from_grow(g)
    emit { "load", ln, g, LEN, inputs = { [g] = { tag = hir.GROW } } }
    emit { "bin", "eq", c, ln, 0, inputs = { [ln] = { tag = hir.INT } } }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, "pos", 0, inputs = { pos = { tag = hir.INT } } }
    emit { "if", c, { { "mov", i, ln } }, { { "mov", i, "pos" } }, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "sub", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
    emit { "bin", "lt", c, i, 0, inputs = { [i] = { tag = hir.INT } } }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "le", c, ln, i, inputs = { [ln] = { tag = hir.INT }, [i] = { tag = hir.INT } } }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit_grow_elem_get(emit, nested, temp, g, i, res)
    emit { "bin", "sub", last, ln, 1, inputs = { [ln] = { tag = hir.INT } } }
    emit { "loop", nested(function()
      emit { "bin", "lt", c, i, last, inputs = { [i] = { tag = hir.INT }, [last] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "add", nxt, i, 1, inputs = { [i] = { tag = hir.INT } } }
        emit_grow_elem_get(emit, nested, temp, g, nxt, w)
        emit_grow_elem_set_inbounds(ctx, emit, nested, temp, g, i, w, function()
          emit { "call", temp(), arr_set_slow, { g, i, w }, kind = hir.INT }
        end)
        emit { "mov", i, nxt }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
    emit { "store", g, LEN, last }
    emit { "ret", res }
  end
  local tg = temp()
  emit { "tag", tg, "t" }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function() remove_from_grow("t") end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, e, alu.NIL }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, arr, alu.NIL }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    remove_from_grow(arr)
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'remove' (table expected)")
  end)
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "t", "pos" }, hbody, { [2] = true }, false)
end

-- Dynamic table.concat(t, sep, i, j) supporting DynTable EXT_ARR and GROW.
function dyn.get_tconcat_helper(ctx)
  local hname = "__dyn_tconcat"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local tos = dyn.get_tostring_helper(ctx)
  local cat = lib.get_strcat_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local e, arr, ln, lo, hi, acc, idx, v, s, c, tg =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local function concat_grow(g)
    emit { "load", ln, g, LEN, inputs = { [g] = { tag = hir.GROW } } }
    emit { "bin", "eq", c, "i", 0, inputs = { i = { tag = hir.INT } } }
    emit { "if", c, { { "const", lo, 1 } }, { { "mov", lo, "i" } }, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, "j", -1, inputs = { j = { tag = hir.INT } } }
    emit { "if", c, { { "mov", hi, ln } }, { { "mov", hi, "j" } }, inputs = { [c] = { tag = hir.INT } } }
    dyn.emit_str_lit(emit, nested, temp, "", acc)
    emit { "bin", "le", c, lo, hi, inputs = { [lo] = { tag = hir.INT }, [hi] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "mov", idx, lo }
      emit { "loop", nested(function()
        emit { "bin", "le", c, idx, hi, inputs = { [idx] = { tag = hir.INT }, [hi] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local idx0 = temp()
          emit { "bin", "sub", idx0, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
          emit { "bin", "lt", c, lo, idx, inputs = { [lo] = { tag = hir.INT }, [idx] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "call", acc, cat, { acc, "sep" }, kind = hir.GROW }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
          emit_grow_elem_get(emit, nested, temp, g, idx0, v)
          emit { "call", s, tos, { v }, kind = hir.GROW }
          emit { "call", acc, cat, { acc, s }, kind = hir.GROW }
          emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "ret", acc }
  end
  emit { "tag", tg, "t" }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function() concat_grow("t") end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, e, alu.NIL }
    emit { "if", c, nested(function() emit { "ret", dyn.emit_str_lit(emit, nested, temp, "") } end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, arr, alu.NIL }
    emit { "if", c, nested(function() emit { "ret", dyn.emit_str_lit(emit, nested, temp, "") } end), {}, inputs = { [c] = { tag = hir.INT } } }
    concat_grow(arr)
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'concat' (table expected)")
  end)
  emit { "ret", dyn.emit_str_lit(emit, nested, temp, "") }
  return register(ctx, hname, { "t", "sep", "i", "j" }, hbody, { [3] = true, [4] = true }, false)
end

-- Dynamic table.sort(t [, cmp]) using heapsort on EXT_ARR / GROW.
function dyn.get_tsort_helper(ctx, has_comp)
  local hname = "__dyn_tsort" .. (has_comp and "_cmp" or "")
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local arr_set_slow = dyn.get_arr_set_slow_helper(ctx)
  local strict_grow_set = get_strict_grow_set_helper(ctx)
  local call2 = has_comp and dyn.get_call_mm_helper(ctx, 2) or nil
  local hbody, emit, nested, temp = make_builder()
  local tg, e, arr, l, c, i, n, root, child, right =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  local function emit_lt(dst, a, bv)
    if has_comp then
      local r = temp()
      emit { "call", r, call2, { "cmp", a, bv } }
      emit { "bin", "ne", c, r, alu.NIL }
      emit { "if", c, { { "bin", "ne", dst, r, alu.FALSE } }, { { "const", dst, 0 } },
             inputs = { [c] = { tag = hir.INT } } }
    else
      local r = dyn.emit_cmp_int(ctx, emit, nested, temp, "<", a, bv)
      emit { "mov", dst, r }
    end
  end
  local function sort_grow(g, is_strict)
    local function set_el(idx0, val)
      if is_strict then
        emit { "call", temp(), strict_grow_set, { g, idx0, val }, kind = hir.INT }
      else
        emit_grow_elem_set_inbounds(ctx, emit, nested, temp, g, idx0, val, function()
          emit { "call", temp(), arr_set_slow, { g, idx0, val }, kind = hir.INT }
        end)
      end
    end
    local function emit_sift(start_var, count_var)
      emit { "mov", root, start_var }
      emit { "loop", nested(function()
        emit { "bin", "mul", child, root, 2, inputs = { [root] = { tag = hir.INT } } }
        emit { "bin", "add", child, child, 1, inputs = { [child] = { tag = hir.INT } } }
        emit { "bin", "lt", c, child, count_var, inputs = add_input({ [child] = { tag = hir.INT } }, count_var, hir.INT) }
        emit { "if", c, nested(function()
          local vc, vr, vroot, lt, lt2 = temp(), temp(), temp(), temp(), temp()
          emit { "bin", "add", right, child, 1, inputs = { [child] = { tag = hir.INT } } }
          emit_grow_elem_get(emit, nested, temp, g, child, vc)
          emit { "bin", "lt", c, right, count_var, inputs = add_input({ [right] = { tag = hir.INT } }, count_var, hir.INT) }
          emit { "if", c, nested(function()
            emit_grow_elem_get(emit, nested, temp, g, right, vr)
            emit_lt(lt, vc, vr)
            emit { "if", lt, { { "mov", child, right }, { "mov", vc, vr } }, {}, inputs = { [lt] = { tag = hir.INT } } }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
          emit_grow_elem_get(emit, nested, temp, g, root, vroot)
          emit_lt(lt2, vroot, vc)
          emit { "if", lt2, nested(function()
            set_el(root, vc)
            set_el(child, vroot)
            emit { "mov", root, child }
          end), { { "break", 0 } }, inputs = { [lt2] = { tag = hir.INT } } }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end
    emit { "load", l, g, LEN, inputs = { [g] = { tag = hir.GROW } } }
    emit { "bin", "le", c, l, 1, inputs = { [l] = { tag = hir.INT } } }
    emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "shr", i, l, 1, inputs = { [l] = { tag = hir.INT } } }
    emit { "bin", "sub", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
    emit { "loop", nested(function()
      emit { "bin", "le", c, 0, i, inputs = { [i] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_sift(i, l)
        emit { "bin", "sub", i, i, 1, inputs = { [i] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
    emit { "bin", "sub", n, l, 1, inputs = { [l] = { tag = hir.INT } } }
    emit { "loop", nested(function()
      emit { "bin", "lt", c, 0, n, inputs = { [n] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        local v0, vn = temp(), temp()
        emit_grow_elem_get(emit, nested, temp, g, 0, v0)
        emit_grow_elem_get(emit, nested, temp, g, n, vn)
        set_el(0, vn)
        set_el(n, v0)
        emit_sift(0, n)
        emit { "bin", "sub", n, n, 1, inputs = { [n] = { tag = hir.INT } } }
      end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
    end) }
    emit { "ret", 0 }
  end
  emit { "tag", tg, "t" }
  emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
  emit { "if", c, nested(function() sort_grow("t", true) end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, e, alu.NIL }
    emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, arr, alu.NIL }
    emit { "if", c, { { "ret", 0 } }, {}, inputs = { [c] = { tag = hir.INT } } }
    sort_grow(arr, false)
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'sort' (table expected)")
  end)
  emit { "ret", 0 }
  local params = has_comp and { "t", "cmp" } or { "t" }
  return register(ctx, hname, params, hbody, {}, true)
end

-- G2 builtins: setmetatable, getmetatable, next, select.
function dyn.get_setmetatable_helper(ctx)
  local hname = "__dyn_setmetatable"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_prot = dyn.get_meta_field_helper(ctx, "__metatable")
  local hbody, emit, nested, temp = make_builder()
  local pv, c = temp(), temp()
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "call", pv, mm_prot, { "t" } }
    emit { "bin", "ne", c, pv, alu.NIL }
    emit { "if", c, nested(function()
      dyn.emit_throw(ctx, emit, nested, temp, "cannot change a protected metatable")
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "bin", "eq", c, "mt", alu.NIL }
    emit { "if", c, { { "store", "t", META, alu.NIL }, { "ret", "t" } }, nested(function()
      emit_is_dyn_table(emit, nested, temp, "mt", function()
        emit { "store", "t", META, "mt" }
        emit { "ret", "t" }
      end, function()
        dyn.emit_throw(ctx, emit, nested, temp, "bad argument #2 to 'setmetatable' (nil or table expected)")
      end)
    end), inputs = { [c] = { tag = hir.INT } } }
  end, function()
    dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'setmetatable' (table expected)")
  end)
  emit { "ret", "t" }
  return register(ctx, hname, { "t", "mt" }, hbody, {}, false)
end

function dyn.get_getmetatable_helper(ctx)
  local hname = "__dyn_getmetatable"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local mm_prot = dyn.get_meta_field_helper(ctx, "__metatable")
  local hbody, emit, nested, temp = make_builder()
  local mt, pv, c = temp(), temp(), temp()
  emit_is_dyn_table(emit, nested, temp, "t", function()
    emit { "load", mt, "t", META, inputs = { t = { tag = hir.TABLE } } }
    emit { "bin", "eq", c, mt, alu.NIL }
    emit { "if", c, { { "ret", alu.NIL } }, {}, inputs = { [c] = { tag = hir.INT } } }
    emit { "call", pv, mm_prot, { "t" } }
    emit { "bin", "ne", c, pv, alu.NIL }
    emit { "if", c, { { "ret", pv } }, { { "ret", mt } }, inputs = { [c] = { tag = hir.INT } } }
  end, function()
    emit { "ret", alu.NIL }
  end)
  emit { "ret", alu.NIL }
  return register(ctx, hname, { "t" }, hbody, {}, false)
end

function dyn.get_next_helper(ctx)
  local hname = "__dyn_next"
  if ctx.dyn.helpers[hname] then return hname end
  ctx.dyn.helpers[hname] = true
  local snap = dyn.get_pairs_snapshot_helper(ctx)
  local hbody, emit, nested, temp = make_builder()
  local ks, vs, ln, kbuf, vbuf, j, c, ek, ev, eq =
    temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
  emit { "mcall", nil, { ks, vs }, snap, { "t" } }
  emit { "load", ln, ks, LEN, inputs = { [ks] = { tag = hir.GROW } } }
  emit { "bin", "eq", c, ln, 0, inputs = { [ln] = { tag = hir.INT } } }
  emit { "if", c, { { "mret", { alu.NIL, alu.NIL } } }, {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "load", kbuf, ks, GROW_BUF, kind = hir.ARRAY, inputs = { [ks] = { tag = hir.GROW } } }
  emit { "load", vbuf, vs, GROW_BUF, kind = hir.ARRAY, inputs = { [vs] = { tag = hir.GROW } } }
  emit { "bin", "eq", c, "k", alu.NIL }
  emit { "if", c, nested(function()
    emit { "load", ek, kbuf, 0, inputs = { [kbuf] = { tag = hir.ARRAY } } }
    emit { "load", ev, vbuf, 0, inputs = { [vbuf] = { tag = hir.ARRAY } } }
    emit { "mret", { ek, ev } }
  end), {}, inputs = { [c] = { tag = hir.INT } } }
  emit { "const", j, 0 }
  emit { "loop", nested(function()
    emit { "bin", "lt", c, j, ln, inputs = { [j] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      emit { "load", ek, kbuf, j, inputs = { [kbuf] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
      eq = dyn.emit_raweq_int(ctx, emit, nested, temp, ek, "k", false)
      emit { "if", eq, nested(function()
        local nj = temp()
        emit { "bin", "add", nj, j, 1, inputs = { [j] = { tag = hir.INT } } }
        emit { "bin", "lt", c, nj, ln, inputs = { [nj] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "load", ek, kbuf, nj, inputs = { [kbuf] = { tag = hir.ARRAY }, [nj] = { tag = hir.INT } } }
          emit { "load", ev, vbuf, nj, inputs = { [vbuf] = { tag = hir.ARRAY }, [nj] = { tag = hir.INT } } }
          emit { "mret", { ek, ev } }
        end), { { "mret", { alu.NIL, alu.NIL } } }, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [eq] = { tag = hir.INT } } }
      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
    end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
  end) }
  emit { "mret", { alu.NIL, alu.NIL } }
  return register(ctx, hname, { "t", "k" }, hbody, {}, false, { false, false })
end

-- Snapshot helper for `pairs(t)` on DynTable (or strict GROW): returns `(keys_grow, vals_grow)`.
function dyn.get_pairs_snapshot_helper(ctx)
  ctx.dyn.need_pairs_fields = true
  return "__lua_dyn_pairs_snap"
end

-- Finalize program-wide dynamic symbol switches after all modules/functions are compiled.
function dyn.finalize(ctx)
  local names = {}
  for name in pairs(ctx.dyn.syms) do names[#names + 1] = name end
  table.sort(names)

  if ctx.dyn.need_str_to_sym or (ctx.dyn.allow_strict and (ctx.dyn.need_strict_getindex or ctx.dyn.need_strict_setindex)) then
    local streq = lib.get_streq_helper(ctx)
    local hbody, emit, nested, temp = make_builder()
    local h, slen, c, eq, lit = temp(), temp(), temp(), temp(), temp()
    emit { "load", h, "s", GROW_CAP, kind = hir.INT, inputs = { s = { tag = hir.GROW } } }
    emit { "load", slen, "s", LEN, inputs = { s = { tag = hir.GROW } } }
    for _, name in ipairs(names) do
      local sym = ctx.dyn.syms[name]
      local nh = lib.fnv1a_32(name)
      emit { "bin", "eq", c, h, nh, inputs = { [h] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "bin", "eq", c, slen, #name, inputs = { [slen] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          dyn.emit_str_lit(emit, nested, temp, name, lit)
          emit { "call", eq, streq, { "s", lit }, kind = hir.INT }
          emit { "if", eq, { { "ret", sym } }, {}, inputs = { [eq] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end
    emit { "ret", 0 }
    register(ctx, "__lua_str_to_sym", { "s" }, hbody, {}, true)
  end

  if ctx.dyn.need_dyn_sym_get then
    local hbody, emit, nested, temp = make_builder()
    local c, r = temp(), temp()
    for _, name in ipairs(names) do
      local sym = ctx.dyn.syms[name]
      emit { "bin", "eq", c, "sym", sym, inputs = { sym = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_getfield_known_dyn(emit, nested, temp, "t", sym, r)
        emit { "ret", r }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end
    emit { "ret", alu.NIL }
    register(ctx, "__lua_dyn_sym_get", { "t", "sym" }, hbody, { [2] = true }, false)
  end

  if ctx.dyn.need_dyn_sym_set then
    local hbody, emit, nested, temp = make_builder()
    local c = temp()
    for _, name in ipairs(names) do
      local sym = ctx.dyn.syms[name]
      emit { "bin", "eq", c, "sym", sym, inputs = { sym = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit_setfield_known_dyn(ctx, emit, nested, temp, "t", sym, "val")
        emit { "ret", 0 }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end
    emit { "ret", 0 }
    register(ctx, "__lua_dyn_sym_set", { "t", "sym", "val" }, hbody, { [2] = true }, true)
  end

  if ctx.dyn.need_pairs_fields then
    local push_val = lib.get_push_helper(ctx, { gk = G_VAL })
    local hbody, emit, nested, temp = make_builder()
    local ks, vs, sh, slot, v, kstr, e, arr, h, ln, j, i1, c, cap, st, mk, mv, stv, ek, ev =
      temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(),
      temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
    lib.emit_grow_header_with(emit, ks, G_VAL, 0, 0, 0)
    lib.emit_grow_header_with(emit, vs, G_VAL, 0, 0, 0)
    local function add_kv(key_v, val_v)
      emit { "call", temp(), push_val, { ks, key_v }, kind = hir.INT }
      emit { "call", temp(), push_val, { vs, val_v }, kind = hir.INT }
    end
    local function dump_grow(g)
      emit { "load", ln, g, LEN, inputs = { [g] = { tag = hir.GROW } } }
      emit { "const", j, 0 }
      emit { "loop", nested(function()
        emit { "bin", "lt", c, j, ln, inputs = { [j] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit_grow_elem_get(emit, nested, temp, g, j, v)
          emit { "bin", "ne", c, v, alu.NIL }
          emit { "if", c, nested(function()
            emit { "bin", "add", i1, j, 1, inputs = { [j] = { tag = hir.INT } } }
            add_kv(i1, v)
          end), {}, inputs = { [c] = { tag = hir.INT } } }
          emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
        end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
      end) }
    end
    local tg = temp()
    emit { "tag", tg, "t" }
    emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
    emit { "if", c, nested(function()
      dump_grow("t")
      emit { "mret", { ks, vs } }
    end), {}, inputs = { [c] = { tag = hir.INT } } }
    emit_is_dyn_table(emit, nested, temp, "t", function()
      -- 1. EXT_ARR (1..len)
      emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
      emit { "bin", "ne", c, e, alu.NIL }
      emit { "if", c, nested(function()
        emit { "load", arr, e, dyn.EXT_ARR, inputs = { [e] = { tag = hir.TABLE } } }
        emit { "bin", "ne", c, arr, alu.NIL }
        emit { "if", c, nested(function() dump_grow(arr) end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      -- 2. SHAPE symbol fields (PE folds every kget per shape into straight-line loads!)
      emit { "promote", sh, "t", SHAPE }
      for _, name in ipairs(names) do
        local sym = ctx.dyn.syms[name]
        emit { "kget", slot, "slots", sh, sym }
        emit { "bin", "le", c, 0, slot, inputs = { [slot] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "lt", c, slot, INLINE, inputs = { [slot] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "load", v, "t", slot, inputs = { t = { tag = hir.TABLE } } }
          end), nested(function()
            local ov, ob, oi = temp(), temp(), temp()
            emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
            emit { "load", ov, e, dyn.EXT_OVER, inputs = { [e] = { tag = hir.TABLE } } }
            emit { "load", ob, ov, GROW_BUF, kind = hir.ARRAY, inputs = { [ov] = { tag = hir.GROW } } }
            emit { "bin", "sub", oi, slot, INLINE, inputs = { [slot] = { tag = hir.INT } } }
            emit { "load", v, ob, oi, inputs = { [ob] = { tag = hir.ARRAY }, [oi] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
          emit { "bin", "ne", c, v, alu.NIL }
          emit { "if", c, nested(function()
            dyn.emit_str_lit(emit, nested, temp, name, kstr)
            add_kv(kstr, v)
          end), {}, inputs = { [c] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end
      -- 3. EXT_HASH open-addressed map entries
      emit { "load", e, "t", EXT, inputs = { t = { tag = hir.TABLE } } }
      emit { "bin", "ne", c, e, alu.NIL }
      emit { "if", c, nested(function()
        emit { "load", h, e, dyn.EXT_HASH, inputs = { [e] = { tag = hir.TABLE } } }
        emit { "bin", "ne", c, h, alu.NIL }
        emit { "if", c, nested(function()
          emit { "load", cap, h, lib.MAP_CAP, inputs = { [h] = { tag = hir.TABLE } } }
          emit { "load", st, h, lib.MAP_STATES, kind = hir.RAW, inputs = { [h] = { tag = hir.TABLE } } }
          emit { "load", mk, h, lib.MAP_KEYS, kind = hir.ARRAY, inputs = { [h] = { tag = hir.TABLE } } }
          emit { "load", mv, h, lib.MAP_VALS, kind = hir.ARRAY, inputs = { [h] = { tag = hir.TABLE } } }
          emit { "const", j, 0 }
          emit { "loop", nested(function()
            emit { "bin", "lt", c, j, cap, inputs = { [j] = { tag = hir.INT }, [cap] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "rload", stv, "u8", st, j, inputs = { [st] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
              emit { "bin", "eq", c, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "load", ek, mk, j, inputs = { [mk] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
                emit { "load", ev, mv, j, inputs = { [mv] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
                add_kv(ek, ev)
              end), {}, inputs = { [c] = { tag = hir.INT } } }
              emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
            end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
          end) }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
      emit { "mret", { ks, vs } }
    end, function()
      if ctx.dyn.allow_strict then
        local tg2, sh2, c2 = temp(), temp(), temp()
        emit { "tag", tg2, "t" }
        emit { "bin", "eq", c2, tg2, hir.TABLE, inputs = { [tg2] = { tag = hir.INT } } }
        emit { "if", c2, nested(function()
          emit { "load", sh2, "t", SHAPE, inputs = { t = { tag = hir.TABLE } } }
          emit { "bin", "ne", c2, sh2, ctx.dyn.clo_tbaa, inputs = { [sh2] = { tag = hir.INT } } }
          emit { "if", c2, nested(function()
            for _, rec in ipairs(ctx.dyn.strict_recs) do
              emit { "bin", "eq", c2, sh2, rec.tbaa, inputs = { [sh2] = { tag = hir.INT } } }
              emit { "if", c2, nested(function()
                if rec.is_tuple then
                  for j = 1, rec.count do
                    local tv = temp()
                    emit { "load", tv, "t", j - 1, inputs = { t = { tag = hir.TABLE } } }
                    emit { "bin", "ne", c2, tv, alu.NIL }
                    emit { "if", c2, nested(function() add_kv(j, tv) end), {}, inputs = { [c2] = { tag = hir.INT } } }
                  end
                else
                  for _, f in ipairs(rec.fields) do
                    local tv, ks2 = temp(), temp()
                    emit { "load", tv, "t", f.slot, inputs = { t = { tag = hir.TABLE } } }
                    emit { "bin", "ne", c2, tv, alu.NIL }
                    emit { "if", c2, nested(function()
                      dyn.emit_str_lit(emit, nested, temp, f.name, ks2)
                      add_kv(ks2, tv)
                    end), {}, inputs = { [c2] = { tag = hir.INT } } }
                  end
                end
                emit { "mret", { ks, vs } }
              end), {}, inputs = { [c2] = { tag = hir.INT } } }
            end
            for _, mp in ipairs(ctx.dyn.strict_maps) do
              emit { "bin", "eq", c2, sh2, mp.tbaa, inputs = { [sh2] = { tag = hir.INT } } }
              emit { "if", c2, nested(function()
                local k_scalar = (mp.kspec == "i32" or mp.kspec == "f64")
                local v_scalar = (mp.vspec ~= "val")
                emit { "load", cap, "t", lib.MAP_CAP, inputs = { t = { tag = hir.TABLE } } }
                emit { "bin", "lt", c2, 0, cap, inputs = { [cap] = { tag = hir.INT } } }
                emit { "if", c2, nested(function()
                  emit { "load", st, "t", lib.MAP_STATES, kind = hir.RAW, inputs = { t = { tag = hir.TABLE } } }
                  emit { "load", mk, "t", lib.MAP_KEYS, kind = k_scalar and hir.RAW or hir.ARRAY, inputs = { t = { tag = hir.TABLE } } }
                  emit { "load", mv, "t", lib.MAP_VALS, kind = v_scalar and hir.RAW or hir.ARRAY, inputs = { t = { tag = hir.TABLE } } }
                  emit { "const", j, 0 }
                  emit { "loop", nested(function()
                    emit { "bin", "lt", c2, j, cap, inputs = { [j] = { tag = hir.INT }, [cap] = { tag = hir.INT } } }
                    emit { "if", c2, nested(function()
                      emit { "rload", stv, "u8", st, j, inputs = { [st] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
                      emit { "bin", "eq", c2, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
                      emit { "if", c2, nested(function()
                        if mp.kspec == "i32" then
                          local off = lib.byte_off_with(emit, temp, j, 4)
                          emit { "rload", ek, "i32", mk, off, inputs = { [mk] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
                        elseif mp.kspec == "f64" then
                          local off = lib.byte_off_with(emit, temp, j, 8)
                          emit { "rload", ek, "f64", mk, off, inputs = { [mk] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
                        else
                          emit { "load", ek, mk, j, inputs = { [mk] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
                        end
                        if mp.vspec == "i32" then
                          local off = lib.byte_off_with(emit, temp, j, 4)
                          emit { "rload", ev, "i32", mv, off, inputs = { [mv] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
                        elseif mp.vspec == "f64" then
                          local off = lib.byte_off_with(emit, temp, j, 8)
                          emit { "rload", ev, "f64", mv, off, inputs = { [mv] = { tag = hir.RAW }, [off] = { tag = hir.INT } } }
                        elseif mp.vspec == "u8" then
                          local rawb = temp()
                          emit { "rload", rawb, "u8", mv, j, inputs = { [mv] = { tag = hir.RAW }, [j] = { tag = hir.INT } } }
                          emit { "if", rawb, { { "const", ev, alu.TRUE } }, { { "const", ev, alu.FALSE } } }
                        else
                          emit { "load", ev, mv, j, inputs = { [mv] = { tag = hir.ARRAY }, [j] = { tag = hir.INT } } }
                        end
                        add_kv(ek, ev)
                      end), {}, inputs = { [c2] = { tag = hir.INT } } }
                      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
                    end), { { "break" } }, inputs = { [c2] = { tag = hir.INT } } }
                  end) }
                end), {}, inputs = { [c2] = { tag = hir.INT } } }
                emit { "mret", { ks, vs } }
              end), {}, inputs = { [c2] = { tag = hir.INT } } }
            end
            emit { "mret", { ks, vs } }
          end), nested(function()
            dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'pairs' (table expected)")
          end), inputs = { [c2] = { tag = hir.INT } } }
        end), nested(function()
          dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'pairs' (table expected)")
        end), inputs = { [c2] = { tag = hir.INT } } }
      else
        dyn.emit_throw(ctx, emit, nested, temp, "bad argument #1 to 'pairs' (table expected)")
      end
    end)
    emit { "mret", { ks, vs } }
    register(ctx, "__lua_dyn_pairs_snap", { "t" }, hbody, {}, false, { false, false })
  end

  if ctx.dyn.allow_strict then
    local function spec_to_tc(sp)
      if sp == "i32" then return "int" end
      if sp == "f64" then return "float" end
      if sp == "u8" then return "bool" end
      if sp == "str" then return "string" end
      return "any"
    end
    local function emit_map_key_guard(emit, nested, temp, kspec, kv, on_ok, on_bad)
      if kspec == "val" then on_ok(kv); return end
      local tg, c = temp(), temp()
      emit { "tag", tg, kv }
      if kspec == "i32" then
        emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
        emit { "if", c, nested(function() on_ok(kv) end), nested(function()
          emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit_f2i_branch(emit, nested, temp, kv, on_ok, on_bad)
          end), nested(on_bad), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      elseif kspec == "f64" then
        emit { "bin", "eq", c, tg, hir.FLOAT, inputs = { [tg] = { tag = hir.INT } } }
        emit { "if", c, nested(function() on_ok(kv) end), nested(function()
          emit { "bin", "eq", c, tg, hir.INT, inputs = { [tg] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            local fv = temp()
            emit { "bin", "add", fv, kv, alu.float(0.0), inputs = add_input(nil, kv, hir.INT) }
            on_ok(fv)
          end), nested(on_bad), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      elseif kspec == "str" then
        emit_is_str(emit, nested, temp, kv, function() on_ok(kv) end, on_bad)
      else
        on_ok(kv)
      end
    end

    local need_sg = ctx.dyn.need_strict_getfield or ctx.dyn.need_strict_getindex
    local need_ss = ctx.dyn.need_strict_setfield or ctx.dyn.need_strict_setindex

    if need_sg then
      local hbody, emit, nested, temp = make_builder()
      local sh, c, r = temp(), temp(), temp()
      emit { "load", sh, "t", SHAPE, inputs = { t = { tag = hir.TABLE } } }
      for _, rec in ipairs(ctx.dyn.strict_recs) do
        if not rec.is_tuple then
          emit { "bin", "eq", c, sh, rec.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            for _, f in ipairs(rec.fields) do
              emit { "bin", "eq", c, "sym", f.sym, inputs = { sym = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "load", r, "t", f.slot, inputs = { t = { tag = hir.TABLE } } }
                emit { "ret", r }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end
            for _, m in ipairs(rec.methods or {}) do
              emit { "bin", "eq", c, "sym", m.sym, inputs = { sym = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                local d, fp, dp = temp(), temp(), temp()
                emit { "alloc", d, 3 }
                emit { "store", d, TAG, hir.TABLE }
                emit { "store", d, SHAPE, ctx.dyn.clo_tbaa }
                emit { "fref", fp, m.wname }
                emit { "store", d, 0, fp }
                emit { "store", d, 1, m.arity }
                emit { "fref", dp, m.dname }
                emit { "store", d, 2, dp }
                emit { "ret", d }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end
            emit { "ret", alu.NIL }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
        end
      end
      for _, mp in ipairs(ctx.dyn.strict_maps) do
        if mp.kspec == "str" then
          emit { "bin", "eq", c, sh, mp.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            for _, name in ipairs(names) do
              local sym = ctx.dyn.syms[name]
              emit { "bin", "eq", c, "sym", sym, inputs = { sym = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                local ks2 = temp()
                dyn.emit_str_lit(emit, nested, temp, name, ks2)
                emit { "call", r, mp.mh.get, { "t", ks2 } }
                emit { "ret", r }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end
            emit { "ret", alu.NIL }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
        end
      end
      emit { "ret", alu.NIL }
      register(ctx, "__lua_strict_getfield", { "t", "sym" }, hbody, { [2] = true }, false)
    end

    if need_ss then
      local hbody, emit, nested, temp = make_builder()
      local sh, c = temp(), temp()
      emit { "load", sh, "t", SHAPE, inputs = { t = { tag = hir.TABLE } } }
      for _, rec in ipairs(ctx.dyn.strict_recs) do
        if not rec.is_tuple then
          emit { "bin", "eq", c, sh, rec.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            for _, f in ipairs(rec.fields) do
              emit { "bin", "eq", c, "sym", f.sym, inputs = { sym = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                local cv = dyn.emit_boundary_coerce(ctx, emit, nested, temp, "val", f.tc)
                emit { "store", "t", f.slot, cv, inputs = { t = { tag = hir.TABLE } } }
                emit { "ret", 0 }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end
            dyn.emit_throw(ctx, emit, nested, temp, "unknown field on typed Teal record")
            emit { "ret", 0 }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
        end
      end
      for _, mp in ipairs(ctx.dyn.strict_maps) do
        if mp.kspec == "str" then
          emit { "bin", "eq", c, sh, mp.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            local vtc = spec_to_tc(mp.vspec)
            for _, name in ipairs(names) do
              local sym = ctx.dyn.syms[name]
              emit { "bin", "eq", c, "sym", sym, inputs = { sym = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                local ks2, cv = temp(), temp()
                dyn.emit_str_lit(emit, nested, temp, name, ks2)
                emit { "bin", "eq", c, "val", alu.NIL }
                emit { "if", c, nested(function()
                  emit { "call", temp(), mp.mh.set, { "t", ks2, alu.NIL }, kind = hir.INT }
                end), nested(function()
                  cv = dyn.emit_boundary_coerce(ctx, emit, nested, temp, "val", vtc)
                  emit { "call", temp(), mp.mh.set, { "t", ks2, cv }, kind = hir.INT }
                end), inputs = { [c] = { tag = hir.INT } } }
                emit { "ret", 0 }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end
            dyn.emit_throw(ctx, emit, nested, temp, "unknown field on typed Teal map")
            emit { "ret", 0 }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
        end
      end
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to modify unsupported typed Teal value")
      emit { "ret", 0 }
      register(ctx, "__lua_strict_setfield", { "t", "sym", "val" }, hbody, { [2] = true }, true)
    end

    if ctx.dyn.need_strict_getindex then
      local s2sym = dyn.get_str_to_sym_helper(ctx)
      local hbody, emit, nested, temp = make_builder()
      local sh, c, r, kt, sym = temp(), temp(), temp(), temp(), temp()
      emit { "load", sh, "t", SHAPE, inputs = { t = { tag = hir.TABLE } } }
      for _, mp in ipairs(ctx.dyn.strict_maps) do
        emit { "bin", "eq", c, sh, mp.tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit_map_key_guard(emit, nested, temp, mp.kspec, "k", function(ck)
            emit { "call", r, mp.mh.get, { "t", ck } }
            emit { "ret", r }
          end, function()
            emit { "ret", alu.NIL }
          end)
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end
      for _, rec in ipairs(ctx.dyn.strict_recs) do
        emit { "bin", "eq", c, sh, rec.tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          if rec.is_tuple then
            local function pick_tuple(ik)
              for j = 1, rec.count do
                emit { "bin", "eq", c, ik, j, inputs = add_input(nil, ik, hir.INT) }
                emit { "if", c, nested(function()
                  emit { "load", r, "t", j - 1, inputs = { t = { tag = hir.TABLE } } }
                  emit { "ret", r }
                end), {}, inputs = { [c] = { tag = hir.INT } } }
              end
              emit { "ret", alu.NIL }
            end
            emit { "tag", kt, "k" }
            emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
            emit { "if", c, nested(function() pick_tuple("k") end), nested(function()
              emit { "bin", "eq", c, kt, hir.FLOAT, inputs = { [kt] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit_f2i_branch(emit, nested, temp, "k", pick_tuple, function() emit { "ret", alu.NIL } end)
              end), { { "ret", alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
            end), inputs = { [c] = { tag = hir.INT } } }
          else
            emit_is_str(emit, nested, temp, "k", function()
              emit { "call", sym, s2sym, { "k" }, kind = hir.INT }
              emit { "bin", "lt", c, 0, sym, inputs = { [sym] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "call", r, "__lua_strict_getfield", { "t", sym } }
                emit { "ret", r }
              end), { { "ret", alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
            end, function()
              emit { "ret", alu.NIL }
            end)
          end
          emit { "ret", alu.NIL }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end
      emit { "ret", alu.NIL }
      register(ctx, "__lua_strict_getindex", { "t", "k" }, hbody, {}, false)
    end

    if ctx.dyn.need_strict_setindex then
      local s2sym = dyn.get_str_to_sym_helper(ctx)
      local hbody, emit, nested, temp = make_builder()
      local sh, c, kt, sym = temp(), temp(), temp(), temp()
      emit { "load", sh, "t", SHAPE, inputs = { t = { tag = hir.TABLE } } }
      for _, mp in ipairs(ctx.dyn.strict_maps) do
        emit { "bin", "eq", c, sh, mp.tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local vtc = spec_to_tc(mp.vspec)
          emit_map_key_guard(emit, nested, temp, mp.kspec, "k", function(ck)
            emit { "bin", "eq", c, "val", alu.NIL }
            emit { "if", c, nested(function()
              emit { "call", temp(), mp.mh.set, { "t", ck, alu.NIL }, kind = hir.INT }
            end), nested(function()
              local cv = dyn.emit_boundary_coerce(ctx, emit, nested, temp, "val", vtc)
              emit { "call", temp(), mp.mh.set, { "t", ck, cv }, kind = hir.INT }
            end), inputs = { [c] = { tag = hir.INT } } }
            emit { "ret", 0 }
          end, function()
            dyn.emit_throw(ctx, emit, nested, temp, "type mismatch for typed Teal map key")
          end)
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end
      for _, rec in ipairs(ctx.dyn.strict_recs) do
        emit { "bin", "eq", c, sh, rec.tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          if rec.is_tuple then
            local function set_tuple(ik)
              for j = 1, rec.count do
                emit { "bin", "eq", c, ik, j, inputs = add_input(nil, ik, hir.INT) }
                emit { "if", c, nested(function()
                  local cv = dyn.emit_boundary_coerce(ctx, emit, nested, temp, "val", rec.fields[j].tc)
                  emit { "store", "t", j - 1, cv, inputs = { t = { tag = hir.TABLE } } }
                  emit { "ret", 0 }
                end), {}, inputs = { [c] = { tag = hir.INT } } }
              end
              dyn.emit_throw(ctx, emit, nested, temp, "tuple index out of bounds")
            end
            emit { "tag", kt, "k" }
            emit { "bin", "eq", c, kt, hir.INT, inputs = { [kt] = { tag = hir.INT } } }
            emit { "if", c, nested(function() set_tuple("k") end), nested(function()
              emit { "bin", "eq", c, kt, hir.FLOAT, inputs = { [kt] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit_f2i_branch(emit, nested, temp, "k", set_tuple, function()
                  dyn.emit_throw(ctx, emit, nested, temp, "tuple index must be integer")
                end)
              end), nested(function()
                dyn.emit_throw(ctx, emit, nested, temp, "tuple index must be integer")
              end), inputs = { [c] = { tag = hir.INT } } }
            end), inputs = { [c] = { tag = hir.INT } } }
          else
            emit_is_str(emit, nested, temp, "k", function()
              emit { "call", sym, s2sym, { "k" }, kind = hir.INT }
              emit { "bin", "lt", c, 0, sym, inputs = { [sym] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "call", temp(), "__lua_strict_setfield", { "t", sym, "val" }, kind = hir.INT }
                emit { "ret", 0 }
              end), nested(function()
                dyn.emit_throw(ctx, emit, nested, temp, "unknown field on typed Teal record")
              end), inputs = { [c] = { tag = hir.INT } } }
            end, function()
              dyn.emit_throw(ctx, emit, nested, temp, "typed Teal record key must be string")
            end)
          end
          emit { "ret", 0 }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
      end
      dyn.emit_throw(ctx, emit, nested, temp, "attempt to modify unsupported typed Teal value")
      emit { "ret", 0 }
      register(ctx, "__lua_strict_setindex", { "t", "k", "val" }, hbody, {}, true)
    end

    if ctx.dyn.need_strict_len then
      local hbody, emit, nested, temp = make_builder()
      local sh, c = temp(), temp()
      emit { "load", sh, "t", SHAPE, inputs = { t = { tag = hir.TABLE } } }
      for _, rec in ipairs(ctx.dyn.strict_recs) do
        if rec.is_tuple then
          emit { "bin", "eq", c, sh, rec.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, { { "ret", rec.count } }, {}, inputs = { [c] = { tag = hir.INT } } }
        end
      end
      emit { "ret", 0 }
      register(ctx, "__lua_strict_len", { "t" }, hbody, {}, true)
    end
  end
end

return dyn
