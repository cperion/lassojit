-- Strict Teal-first frontend: typechecks with third_party/tl.lua (Teal 0.25) and compiles
-- directly to primitive HIR (`expanded = true`), bypassing expand.lua completely:
--   * number / boolean  -> invariant hir.FLOAT / hir.INT (zero tag checks, zero @add hooks)
--   * integer           -> hir.INT with 32-bit overflow-to-FLOAT (2-way INT/FLOAT guard only, folded by PE)
--   * {number}          -> monomorphic f64 grow (zero KIND dispatch, zero widen_to_val)
--   * {integer}         -> monomorphic i32 grow (zero KIND dispatch, zero widen_to_val)
--   * {boolean}         -> monomorphic u8  grow (zero KIND dispatch, zero widen_to_val)
--   * {T}               -> monomorphic val grow (zero KIND dispatch)
--   * record            -> fixed 0-based word slots (zero SHAPE, zero promote, zero kget, zero EXT)
--   * scalar_params     -> tells escape.lua which params are scalars, unlocking S0/S1 zero-GC scopes
--   * entry inputs      -> parameter tags for static PE in image.compile
local alu = require "alu"
local hir = require "hir"

local teal = {}

-- Dynamic module name keeps bundle.lua's static require scanner from embedding 20k lines of tl.lua.
local TL_MOD = "third_party.tl"
local tl

local function get_tl()
  if not tl then tl = require(TL_MOD) end
  return tl
end

local TAG, KIND, META, LEN = hir.TAG, hir.KIND, hir.META, hir.LEN
local GROW_CAP, GROW_BUF = hir.GROW_CAP, hir.GROW_BUF
local G_U8, G_I32, G_F64, G_VAL = hir.G_U8, hir.G_I32, hir.G_F64, hir.G_VAL

local ESCAPES = { n = "\n", t = "\t", r = "\r", a = "\a", b = "\b", f = "\f", v = "\v",
                  ["\\"] = "\\", ['"'] = '"', ["'"] = "'", ["\n"] = "\n" }

local function unquote(tk)
  local eq = tk:match("^%[(=*)%[")
  if eq then
    local s = tk:sub(#eq + 3, -(#eq + 3))
    return (s:gsub("^\r?\n", ""))
  end
  local q = tk:sub(1, 1)
  if q ~= '"' and q ~= "'" then return tk end
  local out, i, n = {}, 2, #tk - 1
  while i <= n do
    local c = tk:sub(i, i)
    if c == "\\" and i < n then
      local x = tk:sub(i + 1, i + 1)
      if ESCAPES[x] then out[#out + 1] = ESCAPES[x]; i = i + 2
      elseif x == "x" then out[#out + 1] = string.char(tonumber(tk:sub(i + 2, i + 3), 16)); i = i + 4
      elseif x:match("%d") then
        local d = tk:match("^%d%d?%d?", i + 1)
        out[#out + 1] = string.char(tonumber(d)); i = i + 1 + #d
      else out[#out + 1] = x; i = i + 2 end
    else
      out[#out + 1] = c; i = i + 1
    end
  end
  return table.concat(out)
end

local function is_const(x) return alu.is(x) end

local CMP_OPS = { ["<"] = "lt", ["<="] = "le", ["=="] = "eq", ["~="] = "ne" }
local ARITH_OPS = { ["+"] = "add", ["-"] = "sub", ["*"] = "mul", ["/"] = "div", ["%"] = "mod" }
local MATH_UN = { sqrt = true, abs = true, floor = true, ceil = true }

-- Typecode bitmasks from third_party/tl.lua (type_reporter.typecodes).
local TC = {
  NIL = 0x00000001, NUMBER = 0x00000002, BOOLEAN = 0x00000004, STRING = 0x00000008,
  FUNCTION = 0x00000020, INTEGER = 0x00010002, ARRAY = 0x00010008, RECORD = 0x00020008,
  POLY = 0x20000020,
}

local function tclass(ti)
  if not ti then return "other" end
  if ti.t == TC.NUMBER then return "float" end
  if ti.t == TC.BOOLEAN then return "bool" end
  if ti.t == TC.INTEGER then return "int" end
  if ti.t == TC.ARRAY or ti.t == TC.STRING then return "grow" end
  if ti.t == TC.RECORD then return "record" end
  return "other"
end

local function add_input(inp, x, tag)
  if type(x) == "string" and tag then
    inp = inp or {}
    inp[x] = { tag = tag }
  end
  return inp
end

function teal.program(src, filename)
  local T = get_tl()
  filename = filename or "<teal>.tl"
  local env = T.new_env({ defaults = { gen_target = "5.4", gen_compat = "off" } })
  env.report_types = true
  -- Expose Luau-style table.create(n, fill) in Teal's prelude for exact-size array allocation.
  T.check_string("global __tc: function<T>(integer, T): {T}", env, "<prelude>.tl")
  local tbl_def = env.globals["table"].t.def
  tbl_def.fields["create"] = env.globals["__tc"].t
  tbl_def.field_order[#tbl_def.field_order + 1] = "create"
  env.globals["__tc"] = nil
  local res = T.check_string(src, env, filename)

  local errs = {}
  for _, e in ipairs(res.syntax_errors or {}) do
    errs[#errs + 1] = ("%s:%d:%d: syntax error: %s"):format(e.filename or filename, e.y or 0, e.x or 0, e.msg)
  end
  for _, e in ipairs(res.type_errors or {}) do
    errs[#errs + 1] = ("%s:%d:%d: type error: %s"):format(e.filename or filename, e.y or 0, e.x or 0, e.msg)
  end
  if #errs > 0 then error(table.concat(errs, "\n"), 0) end

  local tr = env.reporter:get_report()
  local bp = tr.by_pos[filename] or {}
  local types = tr.types

  local function resolve(id)
    local seen
    while id do
      local ti = types[id]
      if not ti then return nil, nil end
      if not ti.ref then return ti, id end
      seen = seen or {}
      if seen[id] then return ti, id end
      seen[id] = true
      id = ti.ref
    end
  end

  local function type_of(node)
    if not node then return nil, nil end
    local row = node.y and bp[node.y]
    return resolve(row and node.x and row[node.x] or nil)
  end

  local function is_scalar(ti)
    local tc = tclass(ti)
    return tc == "int" or tc == "float" or tc == "bool"
  end

  local function hir_tag(ti)
    local tc = tclass(ti)
    if tc == "int" or tc == "bool" then return hir.INT end
    if tc == "float" then return hir.FLOAT end
    if tc == "grow" then return hir.GROW end
    if tc == "record" then return hir.TABLE end
  end

  -- Result tag safe to emit on `loadk` for typed record/val-array reads (nil for `int`, which can overflow).
  local function load_kind(ti)
    local tc = tclass(ti)
    if tc == "float" then return hir.FLOAT end
    if tc == "bool" then return hir.INT end
    if tc == "record" then return hir.TABLE end
    if tc == "grow" then return hir.GROW end
  end

  local function elem_array_spec(elem_ti)
    local tc = tclass(elem_ti)
    if tc == "int" then return { gk = G_I32, ctype = "i32", sz = 4, req = hir.INT, elem = elem_ti } end
    if tc == "float" then return { gk = G_F64, ctype = "f64", sz = 8, req = hir.FLOAT, elem = elem_ti } end
    if tc == "bool" then return { gk = G_U8, ctype = "u8", sz = 1, req = hir.INT, elem = elem_ti } end
    return { gk = G_VAL, ctype = nil, sz = nil, req = nil, elem = elem_ti }
  end

  local function array_spec(arr_ti)
    return elem_array_spec(arr_ti and resolve(arr_ti.elements))
  end

  local function default_val(ti)
    if ti and ti.t == TC.NUMBER then return alu.float(0.0) end
    return 0
  end

  local function fn_return_info(node)
    local tuple = node.rets and node.rets.tuple
    if not tuple or #tuple == 0 then return true, hir.INT end
    local rti = type_of(tuple[1])
    return is_scalar(rti), load_kind(rti)
  end

  local rec_cache, rec_tbaa_next = {}, 0
  local function record_info(ti, id)
    if not (ti and ti.t == TC.RECORD and id) then return nil end
    if rec_cache[id] then return rec_cache[id] end
    local fields, ftypes, slots = {}, {}, {}
    for fname, fid in pairs(ti.fields or {}) do
      local fti = resolve(fid)
      if fti and fti.t ~= TC.FUNCTION and fti.t ~= TC.POLY then
        fields[#fields + 1] = fname
        ftypes[fname] = fti
      end
    end
    table.sort(fields)
    for idx, fname in ipairs(fields) do slots[fname] = idx - 1 end
    rec_tbaa_next = rec_tbaa_next - 1
    local info = { id = id, tbaa = rec_tbaa_next, fields = fields, field_types = ftypes, slots = slots }
    rec_cache[id] = info
    return info
  end

  -- Pass 1: discover records, top-level functions, methods, module-level constants, and entry.
  local rec_by_name, fn_map, rec_methods, fn_list, mod_consts = {}, {}, {}, {}, {}
  local entry_name

  local function eval_const(n)
    if not n then return nil end
    local k = n.kind
    if k == "paren" then return eval_const(n.e1)
    elseif k == "integer" then return alu.int(n.constnum)
    elseif k == "number" then return alu.float(n.constnum)
    elseif k == "boolean" then return n.tk == "true" and 1 or 0
    elseif k == "nil" then return 0
    elseif k == "variable" then return mod_consts[n.tk] and mod_consts[n.tk].val or nil
    elseif k == "op" then
      local op = n.op.op
      if not n.e2 then
        local a = eval_const(n.e1)
        if a and op == "-" then return alu.prim.mul(-1, a) end
        if a and op == "not" then return alu.truth(a) and 0 or 1 end
      else
        local a, b = eval_const(n.e1), eval_const(n.e2)
        if a and b and ARITH_OPS[op] then return alu.prim[ARITH_OPS[op]](a, b) end
        if a and b and CMP_OPS[op] then return alu.prim[CMP_OPS[op]](a, b) end
      end
    end
  end

  for _, st in ipairs(res.ast) do
    local k = st.kind
    if k == "local_type" then
      local ti, id = type_of(st)
      if ti and ti.t == TC.RECORD and st.var and st.var.tk then
        rec_by_name[st.var.tk] = id
        record_info(ti, id)
      end
    elseif k == "local_function" then
      local name = st.name.tk
      local ret_scalar, ret_kind = fn_return_info(st)
      local entry = { hname = name, node = st, is_method = false, returns_scalar = ret_scalar, ret_kind = ret_kind }
      fn_map[name] = entry
      fn_list[#fn_list + 1] = entry
    elseif k == "record_function" then
      local owner = st.fn_owner and st.fn_owner.tk
      local mname = st.name.tk
      local rec_id = owner and rec_by_name[owner]
      if not rec_id then error("teal: unknown record owner " .. tostring(owner), 0) end
      rec_methods[rec_id] = rec_methods[rec_id] or {}
      local ret_scalar, ret_kind = fn_return_info(st)
      local entry = { hname = owner .. "__" .. mname, node = st, is_method = st.is_method, owner_id = rec_id,
                      returns_scalar = ret_scalar, ret_kind = ret_kind }
      rec_methods[rec_id][mname] = entry
      fn_list[#fn_list + 1] = entry
    elseif k == "local_declaration" then
      for j, v in ipairs(st.vars or {}) do
        local exp = st.exps and st.exps[j]
        local c = eval_const(exp)
        if c == nil then error("teal: unsupported non-constant top-level local '" .. v.tk .. "'", 0) end
        mod_consts[v.tk] = { val = c, ti = type_of(v) }
      end
    elseif k == "return" then
      local e = st.exps and st.exps[1]
      if e and e.kind == "variable" and fn_map[e.tk] then entry_name = e.tk end
    end
  end

  if not entry_name and fn_map.main then entry_name = "main" end
  if not entry_name then error("teal: module must return an entry function or define `local function main`", 0) end
  fn_map[entry_name].hname = "main"

  -- Pass 2: lower each function directly to primitive HIR (`expanded = true`).
  local prog, order, push_helpers = {}, {}, {}

  local function var_assigned(stmts, name)
    for _, st in ipairs(stmts or {}) do
      local k = st.kind
      if k == "assignment" then
        for _, v in ipairs(st.vars or {}) do
          if v.kind == "variable" and v.tk == name then return true end
        end
      elseif k == "if" then
        for _, blk in ipairs(st.if_blocks or {}) do
          if var_assigned(blk.body, name) then return true end
        end
      elseif k == "fornum" or k == "while" or k == "repeat" or k == "do" then
        if var_assigned(st.body, name) then return true end
      end
    end
    return false
  end

  local function emit_grow_header_with(emit, dst, gk, len, cap, buf)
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

  local function byte_off_with(emit, temp, idx, sz)
    if sz == 1 then return idx end
    local o = temp()
    emit { "bin", "mul", o, idx, sz, inputs = add_input(nil, idx, hir.INT) }
    return o
  end

  local function emit_raw_store_with(emit, ctype, buf, off, val)
    local inp = add_input(nil, buf, hir.RAW)
    inp = add_input(inp, off, hir.INT)
    inp = add_input(inp, val, ctype == "f64" and hir.FLOAT or hir.INT)
    emit { "rstore", ctype, buf, off, val, inputs = inp }
  end

  local function emit_push_with(emit, nested, temp, with_int, arr, sp, val, vtc)
    local function do_push()
      local l, p, b, c = temp(), temp(), temp(), temp()
      emit { "load", l, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
      emit { "load", p, arr, GROW_CAP, inputs = add_input(nil, arr, hir.GROW) }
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
            bl = byte_off_with(emit, temp, l, sz)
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
        local off = byte_off_with(emit, temp, l, sp.sz)
        emit_raw_store_with(emit, sp.ctype, b, off, val)
      else
        emit { "store", b, l, val }
      end
      emit { "bin", "add", l, l, 1, inputs = { [l] = { tag = hir.INT } } }
      emit { "store", arr, LEN, l }
    end
    if sp.req == hir.INT then with_int(val, vtc, do_push) else do_push() end
  end

  local function get_push_helper(sp)
    local hname = "__tl_push_" .. sp.ctype
    if push_helpers[hname] then return hname end
    push_helpers[hname] = true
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
      if is_const(val) and alu.kind(val) == "int" then return fn() end
      local k, c = temp(), temp()
      emit { "tag", k, val }
      emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(fn), { { "halt", hir.ERR_TYPE } }, inputs = { [c] = { tag = hir.INT } } }
    end
    emit_push_with(emit, nested, temp, with_int, "arr", sp, "val", sp.ctype == "f64" and "float" or "int")
    emit { "ret", 0 }
    prog[hname] = { params = { "arr", "val" }, body = hbody, scalar_params = { [2] = true },
                    returns_scalar = true, expanded = true }
    order[#order + 1] = hname
    return hname
  end

  local function compile_fn(info)
    local st = info.node
    local body, out_stack = {}, {}
    local has_local_alloc = false
    local function emit(s)
      if s[1] == "alloc" or s[1] == "ralloc" then has_local_alloc = true end
      body[#body + 1] = s
    end
    local function nested(fn)
      out_stack[#out_stack + 1] = body
      body = {}
      fn()
      local b = body
      body = out_stack[#out_stack]
      out_stack[#out_stack] = nil
      return b
    end

    local ntmp, sure_int = 0, {}
    local function temp() ntmp = ntmp + 1; return "_t" .. ntmp end
    local function mark_int(v)
      if type(v) == "string" and v:sub(1, 2) == "_t" then sure_int[v] = true end
      return v
    end
    local function move(dst, v) if dst ~= v then emit { is_const(v) and "const" or "mov", dst, v } end end
    local function put(v, dst)
      if dst then move(dst, v); return dst end
      return v
    end

    local function known_num_tag(val, tc)
      if is_const(val) then return alu.kind(val) == "float" and hir.FLOAT or hir.INT end
      if sure_int[val] then return hir.INT end
      if tc == "float" then return hir.FLOAT end
      if tc == "bool" then return hir.INT end
    end

    -- 2-way numeric guard (INT vs FLOAT) only for Teal `integer` variables that may have overflowed.
    local function with_num(val, tc, fn)
      local kt = known_num_tag(val, tc)
      if kt then return fn(kt) end
      local k, c = temp(), temp()
      emit { "tag", k, val }
      emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(function() fn(hir.INT) end), nested(function() fn(hir.FLOAT) end),
             inputs = { [c] = { tag = hir.INT } } }
    end

    local function with_int(val, tc, fn)
      if known_num_tag(val, tc) == hir.INT then return fn() end
      local k, c = temp(), temp()
      emit { "tag", k, val }
      emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(fn), { { "halt", hir.ERR_TYPE } }, inputs = { [c] = { tag = hir.INT } } }
    end

    local function emit_grow_header(dst, gk, len, cap, buf)
      emit_grow_header_with(emit, dst, gk, len, cap, buf)
    end
    local function byte_off(idx, sz) return byte_off_with(emit, temp, idx, sz) end
    local function emit_raw_store(ctype, buf, off, val)
      emit_raw_store_with(emit, ctype, buf, off, val)
    end
    local function emit_raw_load(dst, ctype, buf, off)
      local inp = add_input(nil, buf, hir.RAW)
      inp = add_input(inp, off, hir.INT)
      emit { "rload", dst, ctype, buf, off, inputs = inp }
      if ctype == "i32" or ctype == "u8" then mark_int(dst) end
    end
    local function emit_push(arr, sp, val, vtc)
      emit_push_with(emit, nested, temp, with_int, arr, sp, val, vtc)
    end

    local scopes = { {} }
    local function push_scope() scopes[#scopes + 1] = {} end
    local function pop_scope() scopes[#scopes] = nil end
    local function bind_var(name, hvar, ti, id, shift)
      scopes[#scopes][name] = { var = hvar, ti = ti, id = id, shift = shift }
    end
    local function lookup(name)
      for i = #scopes, 1, -1 do
        local b = scopes[i][name]
        if b then return b end
      end
      return nil
    end

    local params, scalar_params = {}, {}
    local seen_name = {}
    local function param_name(raw)
      if not seen_name[raw] then seen_name[raw] = 1; return raw end
      seen_name[raw] = seen_name[raw] + 1
      return raw .. "_" .. seen_name[raw]
    end
    for k, arg in ipairs(st.args or {}) do
      local pname = param_name(arg.tk)
      local pti, pid
      if k == 1 and info.is_method and info.owner_id then
        pti, pid = resolve(info.owner_id)
      else
        pti, pid = type_of(arg)
      end
      params[k] = pname
      if is_scalar(pti) then scalar_params[k] = true end
      bind_var(arg.tk, pname, pti, pid)
      local tg = hir_tag(pti)
      if tg then emit { "mov", pname, pname, inputs = { [pname] = { tag = tg } } } end
    end

    local expr, stat

    local function expr_type(n)
      if not n then return nil, nil end
      if n.kind == "paren" then return expr_type(n.e1) end
      if n.kind == "variable" then
        local b = lookup(n.tk)
        if b and b.ti then return b.ti, b.id end
        local mc = mod_consts[n.tk]
        if mc and mc.ti then return mc.ti, nil end
      end
      return type_of(n)
    end

    local inline_stack, inline_depth = { [info] = true }, 0
    local function is_pure_leaf_expr(n)
      if not n or type(n) ~= "table" then return true end
      local k = n.kind
      if k == "op" then
        local op = n.op and n.op.op
        if op == "@index" or op == "and" or op == "or" or op == "@funcall" then return false end
        return is_pure_leaf_expr(n.e1) and is_pure_leaf_expr(n.e2)
      elseif k == "paren" then
        return is_pure_leaf_expr(n.e1)
      elseif k == "literal_table" then
        for _, item in ipairs(n) do
          if not is_pure_leaf_expr(item.value) then return false end
        end
      end
      return true
    end
    local function all_pure(list)
      for _, e in ipairs(list or {}) do
        if not is_pure_leaf_expr(e) then return false end
      end
      return true
    end
    local function can_inline(cinfo)
      if not cinfo or inline_stack[cinfo] or inline_depth >= 2 then return false end
      local b = cinfo.node.body
      if not b or #b == 0 or #b > 4 then return false end
      for j = 1, #b do
        local st2 = b[j]
        local sk = st2.kind
        if sk == "local_declaration" then
          if not all_pure(st2.exps) then return false end
        elseif sk == "assignment" then
          if not (all_pure(st2.vars) and all_pure(st2.exps)) then return false end
        elseif j == #b and sk == "return" then
          if st2.exps and #st2.exps > 1 then return false end
          if st2.exps and st2.exps[1] and not is_pure_leaf_expr(st2.exps[1]) then return false end
        else
          return false
        end
      end
      return true
    end

    local function emit_call(call_node, dst, tail)
      local fn_node = call_node.e1
      local arg_nodes = call_node.e2 or {}
      -- math.* unary intrinsics (no @add / ERR_TYPE checks; Teal already proved numeric)
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "math" then
        local mname = fn_node.e2.tk
        if MATH_UN[mname] then
          local a = expr(arg_nodes[1])
          local atc = tclass((expr_type(arg_nodes[1])))
          local d = dst or temp()
          with_num(a, atc, function(tka)
            emit { "un", mname, d, a, inputs = add_input(nil, a, tka) }
          end)
          if tail then emit { "ret", d } end
          return d
        end
        error("teal: unsupported math." .. tostring(mname), 0)
      end
      -- table.insert(a, v) -> monomorphic push; table.create(n, fill) -> exact-size alloc + fill
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "table" then
        local mname = fn_node.e2.tk
        if mname == "insert" and #arg_nodes == 2 then
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local val = expr(arg_nodes[2])
          local vtc = tclass((expr_type(arg_nodes[2])))
          emit_push(arr, sp, val, vtc)
          if tail then emit { "ret", 0 } end
          return put(0, dst)
        elseif mname == "create" and #arg_nodes == 2 then
          local nv = expr(arg_nodes[1])
          local ntc = tclass((expr_type(arg_nodes[1])))
          local fv = expr(arg_nodes[2])
          local ftc = tclass((expr_type(arg_nodes[2])))
          local elem_ti = expr_type(arg_nodes[2])
          local sp = elem_array_spec(elem_ti)
          local d, buf = dst or temp(), temp()
          local is_zero = fv == 0 or (is_const(fv) and alu.lit(fv) == "0x0p+0")
          with_int(nv, ntc, function()
            local c = temp()
            emit { "bin", "le", c, 0, nv, inputs = add_input(nil, nv, hir.INT) }
            emit { "if", c, nested(function()
              if sp.ctype then
                local bs = byte_off(nv, sp.sz)
                local function alloc_and_fill()
                  emit { "ralloc", buf, bs, inputs = add_input(nil, bs, hir.INT) }
                  if not is_zero then
                    if sp.ctype == "u8" then
                      with_int(fv, ftc, function()
                        local c2 = temp()
                        emit { "bin", "lt", c2, 0, nv, inputs = add_input(nil, nv, hir.INT) }
                        emit { "if", c2, nested(function()
                          local da, r = temp(), temp()
                          emit { "addr", da, buf }
                          emit { "ffi", r, "memset", "ptr,i32,u64>ptr", da, fv, nv }
                        end), {}, inputs = { [c2] = { tag = hir.INT } } }
                      end)
                    else
                      local function fill_loop()
                        local j, c2 = temp(), temp()
                        emit { "const", j, 0 }
                        emit { "loop", nested(function()
                          emit { "bin", "lt", c2, j, nv, inputs = add_input({ [j] = { tag = hir.INT } }, nv, hir.INT) }
                          emit { "if", c2, nested(function()
                            local off = byte_off(j, sp.sz)
                            emit_raw_store(sp.ctype, buf, off, fv)
                            emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
                          end), { { "break" } }, inputs = { [c2] = { tag = hir.INT } } }
                        end) }
                      end
                      if sp.req == hir.INT then with_int(fv, ftc, fill_loop) else fill_loop() end
                    end
                  end
                  emit_grow_header(d, sp.gk, nv, nv, buf)
                end
                if sp.sz > 1 then with_int(bs, "int", alloc_and_fill) else alloc_and_fill() end
              else
                emit { "alloc", buf, nv, inputs = add_input(nil, nv, hir.INT) }
                if not is_zero then
                  local j, c2 = temp(), temp()
                  emit { "const", j, 0 }
                  emit { "loop", nested(function()
                    emit { "bin", "lt", c2, j, nv, inputs = add_input({ [j] = { tag = hir.INT } }, nv, hir.INT) }
                    emit { "if", c2, nested(function()
                      emit { "store", buf, j, fv }
                      emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
                    end), { { "break" } }, inputs = { [c2] = { tag = hir.INT } } }
                  end) }
                end
                emit_grow_header(d, G_VAL, nv, nv, buf)
              end
            end), { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
          end)
          if tail then emit { "ret", d } end
          return d
        end
        error("teal: unsupported table." .. tostring(mname), 0)
      end

      local callee_info, args = nil, {}
      if fn_node.kind == "op" and fn_node.op.op == ":" then
        local obj_val = expr(fn_node.e1)
        local _, rid = expr_type(fn_node.e1)
        local m = rid and rec_methods[rid] and rec_methods[rid][fn_node.e2.tk]
        if not m then error("teal: unknown method " .. tostring(fn_node.e2.tk), 0) end
        callee_info = m
        args[1] = obj_val
        for i = 1, #arg_nodes do args[#args + 1] = expr(arg_nodes[i]) end
      elseif fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and rec_by_name[fn_node.e1.tk] then
        local rid = rec_by_name[fn_node.e1.tk]
        local m = rec_methods[rid] and rec_methods[rid][fn_node.e2.tk]
        if not m then error("teal: unknown record function " .. fn_node.e1.tk .. "." .. tostring(fn_node.e2.tk), 0) end
        callee_info = m
        for i = 1, #arg_nodes do args[i] = expr(arg_nodes[i]) end
      elseif fn_node.kind == "variable" and fn_map[fn_node.tk] then
        callee_info = fn_map[fn_node.tk]
        for i = 1, #arg_nodes do args[i] = expr(arg_nodes[i]) end
      else
        error("teal: unsupported call target at line " .. tostring(call_node.y), 0)
      end

      if can_inline(callee_info) then
        local saved_scopes = scopes
        scopes = { {} }
        inline_stack[callee_info] = true
        inline_depth = inline_depth + 1
        for k, arg in ipairs(callee_info.node.args or {}) do
          local pti, pid
          if k == 1 and callee_info.is_method and callee_info.owner_id then
            pti, pid = resolve(callee_info.owner_id)
          else
            pti, pid = type_of(arg)
          end
          local pv = param_name(arg.tk)
          move(pv, args[k] ~= nil and args[k] or default_val(pti))
          bind_var(arg.tk, pv, pti, pid)
        end
        local cb = callee_info.node.body
        for j = 1, #cb - 1 do stat(cb[j]) end
        local last, res = cb[#cb], nil
        if last.kind == "return" then
          local re = last.exps and last.exps[1]
          res = re and expr(re, dst) or put(0, dst)
        else
          stat(last)
          res = put(0, dst)
        end
        inline_depth = inline_depth - 1
        inline_stack[callee_info] = nil
        scopes = saved_scopes
        if tail then emit { "ret", res }; return nil end
        return res
      end

      local target = callee_info.hname
      -- Keep non-recursive calls holding local allocations as call+ret so escape.lua frees them on S0/S1.
      if tail and (target == info.hname or not has_local_alloc) then
        emit { "tail", target, args }
        return nil
      end
      local d = dst or temp()
      emit { "call", d, target, args, kind = callee_info.ret_kind }
      if tail then emit { "ret", d } return nil end
      return d
    end

    local function array_index(i_node)
      while i_node.kind == "paren" do i_node = i_node.e1 end
      if i_node.kind == "variable" then
        local b = lookup(i_node.tk)
        if b and b.shift == 1 then return b.var, "int", true end
      end
      if i_node.kind == "op" and i_node.op.op == "-" and i_node.e2
         and i_node.e2.kind == "integer" and i_node.e2.constnum == 1 then
        local lhs = i_node.e1
        while lhs.kind == "paren" do lhs = lhs.e1 end
        if lhs.kind == "variable" then
          local b = lookup(lhs.tk)
          if b and b.shift == 1 then
            local idx = temp()
            emit { "mov", idx, b.var }
            return idx, "int", true
          end
        end
      end
      local i = expr(i_node)
      local itc = tclass((expr_type(i_node)))
      if is_const(i) and alu.kind(i) == "int" then return alu.int(i - 1), itc, true end
      return i, itc, false
    end

    expr = function(n, dst)
      local k = n.kind
      if k == "paren" then return expr(n.e1, dst)
      elseif k == "integer" then return put(alu.int(n.constnum), dst)
      elseif k == "number" then return put(alu.float(n.constnum), dst)
      elseif k == "boolean" then return put(n.tk == "true" and 1 or 0, dst)
      elseif k == "nil" then return put(0, dst)
      elseif k == "string" then
        local text = unquote(n.tk)
        local d, b, len = dst or temp(), temp(), #text
        emit { "ralloc", b, len + 1 }
        if len > 0 then
          local s, da, sa, r = temp(), temp(), temp(), temp()
          emit { "cstr", s, text }
          emit { "addr", da, b }
          emit { "addr", sa, s }
          emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, len }
        end
        emit_grow_header(d, G_U8, len, len + 1, b)
        return d
      elseif k == "variable" then
        local b = lookup(n.tk)
        if b then
          if b.shift == 1 then
            local d = dst or temp()
            emit { "bin", "add", d, b.var, 1, inputs = { [b.var] = { tag = hir.INT } } }
            return d
          end
          return put(b.var, dst)
        end
        local mc = mod_consts[n.tk]
        if mc then return put(mc.val, dst) end
        error("teal: unknown variable '" .. tostring(n.tk) .. "' at line " .. tostring(n.y), 0)
      elseif k == "literal_table" then
        local ti, id = type_of(n)
        local d = dst or temp()
        if ti and ti.t == TC.ARRAY then
          local sp = array_spec(ti)
          local count = #n
          if count == 0 then
            emit_grow_header(d, sp.gk, 0, 0, 0)
          elseif sp.ctype then
            local buf = temp()
            emit { "ralloc", buf, count * sp.sz }
            for j, item in ipairs(n) do
              local v = expr(item.value)
              local vtc = tclass((expr_type(item.value)))
              if sp.req == hir.INT then
                with_int(v, vtc, function() emit_raw_store(sp.ctype, buf, (j - 1) * sp.sz, v) end)
              else
                emit_raw_store(sp.ctype, buf, (j - 1) * sp.sz, v)
              end
            end
            emit_grow_header(d, sp.gk, count, count, buf)
          else
            local buf = temp()
            emit { "alloc", buf, count }
            for j, item in ipairs(n) do
              emit { "store", buf, j - 1, expr(item.value) }
            end
            emit_grow_header(d, G_VAL, count, count, buf)
          end
          return d
        elseif ti and ti.t == TC.RECORD then
          local ri = record_info(ti, id)
          local provided = {}
          for _, item in ipairs(n) do
            if item.key and item.key.kind == "string" then
              provided[unquote(item.key.tk)] = expr(item.value)
            end
          end
          emit { "alloc", d, #ri.fields }
          emit { "store", d, TAG, hir.TABLE }
          emit { "store", d, hir.SHAPE, ri.tbaa }
          for idx, fname in ipairs(ri.fields) do
            local val = provided[fname] ~= nil and provided[fname] or default_val(ri.field_types[fname])
            emit { "store", d, idx - 1, val }
          end
          return d
        else
          error("teal: unsupported table literal type " .. tostring(ti and ti.str) .. " at line " .. tostring(n.y), 0)
        end
      elseif k == "op" then
        local op = n.op.op
        if not n.e2 then
          if op == "-" then
            local a = expr(n.e1)
            local atc = tclass((expr_type(n.e1)))
            if is_const(a) then return put(alu.prim.mul(-1, a), dst) end
            local d = dst or temp()
            with_num(a, atc, function(tka)
              emit { "bin", "mul", d, -1, a, inputs = add_input(nil, a, tka) }
            end)
            return d
          elseif op == "not" then
            local a = expr(n.e1)
            local d = dst or temp()
            emit { "if", a, { { "const", d, 0 } }, { { "const", d, 1 } } }
            return mark_int(d)
          elseif op == "#" then
            local arr = expr(n.e1)
            local d = dst or temp()
            emit { "load", d, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
            return mark_int(d)
          else
            error("teal: unsupported unary op '" .. tostring(op) .. "'", 0)
          end
        end

        if op == "@funcall" then return emit_call(n, dst, false)
        elseif op == "as" then
          local a = expr(n.e1)
          local target_ti = type_of(n)
          local src_ti = expr_type(n.e1)
          local stc = tclass(src_ti)
          if target_ti and target_ti.t == TC.NUMBER and (stc == "int" or stc == "bool") then
            if is_const(a) then return put(alu.float(alu.double(a)), dst) end
            local d = dst or temp()
            with_num(a, stc, function(tka)
              emit { "bin", "add", d, a, alu.float(0.0), inputs = add_input(nil, a, tka) }
            end)
            return d
          end
          return put(a, dst)
        elseif op == "." then
          local rec = expr(n.e1)
          local rti, rid = expr_type(n.e1)
          local ri = record_info(rti, rid)
          local slot = ri and ri.slots[n.e2.tk]
          if slot == nil then error("teal: unknown record field '" .. tostring(n.e2.tk) .. "' at line " .. tostring(n.y), 0) end
          local d = dst or temp()
          emit { "load", d, rec, slot, kind = load_kind(ri.field_types[n.e2.tk]), inputs = add_input(nil, rec, hir.TABLE) }
          return d
        elseif op == "@index" then
          local arr = expr(n.e1)
          local sp = array_spec((expr_type(n.e1)))
          local i, itc, is_c = array_index(n.e2)
          local d = dst or temp()
          local function do_get(idx)
            local ln, c = temp(), temp()
            local bad = { { "halt", hir.ERR_BOUNDS } }
            emit { "load", ln, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
            emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
            emit { "if", c, nested(function()
              emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
              emit { "if", c, nested(function()
                local buf = temp()
                emit { "load", buf, arr, GROW_BUF, kind = sp.ctype and hir.RAW or hir.ARRAY,
                       inputs = add_input(nil, arr, hir.GROW) }
                if sp.ctype then
                  local off = byte_off(idx, sp.sz)
                  emit_raw_load(d, sp.ctype, buf, off)
                else
                  emit { "load", d, buf, idx, kind = load_kind(sp.elem),
                         inputs = add_input(add_input(nil, buf, hir.ARRAY), idx, hir.INT) }
                end
              end), bad, inputs = { [c] = { tag = hir.INT } } }
            end), bad, inputs = { [c] = { tag = hir.INT } } }
          end
          if is_c then
            do_get(i)
          else
            with_int(i, itc, function()
              local idx = temp()
              emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
              with_int(idx, "int", function() do_get(idx) end)
            end)
          end
          return d
        elseif op == "and" or op == "or" then
          local d = dst or temp()
          expr(n.e1, d)
          local rhs = nested(function() expr(n.e2, d) end)
          if op == "and" then emit { "if", d, rhs, {} } else emit { "if", d, {}, rhs } end
          return d
        elseif op == "//" then
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass((expr_type(n.e1))), tclass((expr_type(n.e2)))
          local q, d = temp(), dst or temp()
          with_num(a, atc, function(tka)
            with_num(b, btc, function(tkb)
              local inp = add_input(add_input(nil, a, tka), b, tkb)
              emit { "bin", "div", q, a, b, inputs = inp }
              emit { "un", "floor", d, q, inputs = { [q] = { tag = hir.FLOAT } } }
            end)
          end)
          return d
        elseif op == "%" then
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass((expr_type(n.e1))), tclass((expr_type(n.e2)))
          if is_const(a) and is_const(b) and b ~= 0 then return put(alu.prim.mod(a, b), dst) end
          local d = dst or temp()
          with_int(a, atc, function()
            with_int(b, btc, function()
              local c = temp()
              emit { "bin", "ne", c, b, 0, inputs = add_input(nil, b, hir.INT) }
              emit { "if", c,
                { { "bin", "mod", d, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) } },
                { { "halt", hir.ERR_ZERO } },
                inputs = { [c] = { tag = hir.INT } } }
            end)
          end)
          return mark_int(d)
        elseif ARITH_OPS[op] then
          if op == "-" and n.e2.kind == "integer" and n.e2.constnum == 1 then
            local lhs = n.e1
            while lhs.kind == "paren" do lhs = lhs.e1 end
            if lhs.kind == "variable" then
              local b = lookup(lhs.tk)
              if b and b.shift == 1 then return put(b.var, dst) end
            end
          end
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass((expr_type(n.e1))), tclass((expr_type(n.e2)))
          local p = ARITH_OPS[op]
          if is_const(a) and is_const(b) then return put(alu.prim[p](a, b), dst) end
          local d = dst or temp()
          with_num(a, atc, function(tka)
            with_num(b, btc, function(tkb)
              emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
            end)
          end)
          return d
        elseif CMP_OPS[op] or op == ">" or op == ">=" then
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass((expr_type(n.e1))), tclass((expr_type(n.e2)))
          local p = CMP_OPS[op]
          if not p then p = op == ">" and "lt" or "le"; a, b, atc, btc = b, a, btc, atc end
          if is_const(a) and is_const(b) then return put(alu.prim[p](a, b), dst) end
          local d = dst or temp()
          if (p == "eq" or p == "ne") and (atc == "record" or atc == "grow" or btc == "record" or btc == "grow") then
            local inp
            if atc == "record" then inp = add_input(inp, a, hir.TABLE)
            elseif atc == "grow" then inp = add_input(inp, a, hir.GROW) end
            if btc == "record" then inp = add_input(inp, b, hir.TABLE)
            elseif btc == "grow" then inp = add_input(inp, b, hir.GROW) end
            emit { "bin", p, d, a, b, inputs = inp }
          else
            with_num(a, atc, function(tka)
              with_num(b, btc, function(tkb)
                emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
              end)
            end)
          end
          return mark_int(d)
        else
          error("teal: unsupported binary op '" .. tostring(op) .. "' at line " .. tostring(n.y), 0)
        end
      end
      error("teal: unsupported expression kind '" .. tostring(k) .. "' at line " .. tostring(n.y), 0)
    end

    local function assign_target(lhs, val, vtc)
      if lhs.kind == "variable" then
        local b = lookup(lhs.tk)
        if not b then error("teal: unknown assignment target '" .. tostring(lhs.tk) .. "'", 0) end
        move(b.var, val)
      elseif lhs.kind == "op" and lhs.op.op == "." then
        local rec = expr(lhs.e1)
        local rti, rid = expr_type(lhs.e1)
        local ri = record_info(rti, rid)
        local slot = ri and ri.slots[lhs.e2.tk]
        if slot == nil then error("teal: unknown record field '" .. tostring(lhs.e2.tk) .. "' at line " .. tostring(lhs.y), 0) end
        local inp = add_input(nil, rec, hir.TABLE)
        local kt = known_num_tag(val, vtc)
        if kt then inp = add_input(inp, val, kt) end
        emit { "store", rec, slot, val, inputs = inp }
      elseif lhs.kind == "op" and lhs.op.op == "@index" then
        local arr = expr(lhs.e1)
        local sp = array_spec((expr_type(lhs.e1)))
        local i, itc, is_c = array_index(lhs.e2)
        local function do_set(idx)
          local ln, c = temp(), temp()
          emit { "load", ln, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
          emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
          emit { "if", c,
            nested(function()
              emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
              emit { "if", c, nested(function()
                local buf = temp()
                emit { "load", buf, arr, GROW_BUF, kind = sp.ctype and hir.RAW or hir.ARRAY,
                       inputs = add_input(nil, arr, hir.GROW) }
                if sp.ctype then
                  local off = byte_off(idx, sp.sz)
                  if sp.req == hir.INT then
                    with_int(val, vtc, function() emit_raw_store(sp.ctype, buf, off, val) end)
                  else
                    emit_raw_store(sp.ctype, buf, off, val)
                  end
                else
                  emit { "store", buf, idx, val, inputs = add_input(add_input(nil, buf, hir.ARRAY), idx, hir.INT) }
                end
              end), { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
            end),
            nested(function()
              emit { "bin", "eq", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
              emit { "if", c,
                     nested(function()
                       if sp.ctype then
                         emit { "call", temp(), get_push_helper(sp), { arr, val }, kind = hir.INT }
                       else
                         emit_push(arr, sp, val, vtc)
                       end
                     end),
                     { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
            end),
            inputs = { [c] = { tag = hir.INT } } }
        end
        if is_c then
          do_set(i)
        else
          with_int(i, itc, function()
            local idx = temp()
            emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
            with_int(idx, "int", function() do_set(idx) end)
          end)
        end
      else
        error("teal: unsupported assignment target kind '" .. tostring(lhs.kind) .. "'", 0)
      end
    end

    local function block(stmts)
      push_scope()
      for _, s in ipairs(stmts) do stat(s) end
      pop_scope()
    end

    stat = function(s)
      local k = s.kind
      if k == "local_declaration" then
        local vars, exps = s.vars or {}, s.exps or {}
        local vals = {}
        for j = 1, #exps do vals[j] = expr(exps[j]) end
        for j, v in ipairs(vars) do
          local ti, id = type_of(v)
          if not ti and s.decltuple and s.decltuple.tuple and s.decltuple.tuple[j] then
            local dt = s.decltuple.tuple[j]
            if dt.typename == "integer" then ti = { t = TC.INTEGER }
            elseif dt.typename == "number" then ti = { t = TC.NUMBER }
            elseif dt.typename == "boolean" then ti = { t = TC.BOOLEAN } end
          end
          local hvar = param_name(v.tk)
          if vals[j] ~= nil then move(hvar, vals[j])
          else move(hvar, default_val(ti)) end
          bind_var(v.tk, hvar, ti, id)
        end
      elseif k == "assignment" then
        local vars, exps = s.vars or {}, s.exps or {}
        local vals, vtcs = {}, {}
        for j = 1, #vars do
          local v = expr(exps[j])
          vtcs[j] = tclass((expr_type(exps[j])))
          if #vars > 1 and not is_const(v) then
            local t = temp(); emit { "mov", t, v }; v = t
          end
          vals[j] = v
        end
        for j = 1, #vars do assign_target(vars[j], vals[j], vtcs[j]) end
      elseif k == "if" then
        local blocks = s.if_blocks
        local cur = {}
        for i = #blocks, 1, -1 do
          local blk = blocks[i]
          if blk.exp then
            local else_b = cur
            cur = nested(function()
              local cond = expr(blk.exp)
              local then_b = nested(function() block(blk.body) end)
              emit { "if", cond, then_b, else_b }
            end)
          else
            cur = nested(function() block(blk.body) end)
          end
        end
        for _, st2 in ipairs(cur) do emit(st2) end
      elseif k == "fornum" then
        local fti = expr_type(s.from)
        local tti = expr_type(s.to)
        local sti = s.step and expr_type(s.step) or fti
        local is_int = fti and fti.t == TC.INTEGER and (not sti or sti.t == TC.INTEGER)
        local step1 = is_int and (not s.step or (s.step.kind == "integer" and s.step.constnum == 1))
        local ltc = tclass(tti)
        if step1 and s.from.kind == "integer" and s.from.constnum == 1 then
          -- Canonical 0-based loop (`idx = 0; idx < lim; idx += 1`) with shifted `i = idx + 1`:
          -- PE proves `idx + 1` fits (no overflow check), `a[i]` reads `idx` directly, and VEC4 matches.
          local idx, lim, c = param_name(s.var.tk), temp(), temp()
          if not var_assigned(s.body, s.var.tk) then sure_int[idx] = true end
          emit { "const", idx, 0 }
          expr(s.to, lim)
          with_int(lim, ltc, function()
            emit { "loop", nested(function()
              emit { "bin", "lt", c, idx, lim, inputs = add_input({ [idx] = { tag = hir.INT } }, lim, hir.INT) }
              emit { "if", c, nested(function()
                push_scope()
                bind_var(s.var.tk, idx, { t = TC.INTEGER }, nil, 1)
                for _, bs in ipairs(s.body) do stat(bs) end
                pop_scope()
                emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
              end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
            end) }
          end)
          return
        elseif step1 then
          -- Bottom-tested step-1 loop: `iv < lim` right before `iv + 1` proves `fits()` even for INT_MAX.
          local iv, lim, c = param_name(s.var.tk), temp(), temp()
          expr(s.from, iv)
          expr(s.to, lim)
          with_int(iv, "int", function()
            with_int(lim, ltc, function()
              if not var_assigned(s.body, s.var.tk) then sure_int[iv] = true end
              emit { "bin", "le", c, iv, lim, inputs = add_input({ [iv] = { tag = hir.INT } }, lim, hir.INT) }
              emit { "if", c, nested(function()
                emit { "loop", nested(function()
                  push_scope()
                  bind_var(s.var.tk, iv, { t = TC.INTEGER }, nil)
                  for _, bs in ipairs(s.body) do stat(bs) end
                  pop_scope()
                  emit { "bin", "lt", c, iv, lim, inputs = add_input({ [iv] = { tag = hir.INT } }, lim, hir.INT) }
                  emit { "if", c,
                    { { "bin", "add", iv, iv, 1, inputs = { [iv] = { tag = hir.INT } } } },
                    { { "break" } },
                    inputs = { [c] = { tag = hir.INT } } }
                end) }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            end)
          end)
          return
        end
        local iv = param_name(s.var.tk)
        local lim, stp = temp(), temp()
        expr(s.from, iv)
        expr(s.to, lim)
        if s.step then expr(s.step, stp) else move(stp, is_int and 1 or alu.float(1.0)) end
        local down = s.step and s.step.kind == "op" and s.step.op.op == "-" and not s.step.e2
          and s.step.e1 and (s.step.e1.kind == "integer" or s.step.e1.kind == "number")
        local itc = is_int and "int" or "float"
        local c = temp()
        emit { "loop", nested(function()
          with_num(iv, itc, function(tki)
            with_num(lim, ltc, function(tkl)
              local inp = add_input(add_input(nil, iv, tki), lim, tkl)
              if down then emit { "bin", "le", c, lim, iv, inputs = inp }
              else emit { "bin", "le", c, iv, lim, inputs = inp } end
            end)
          end)
          emit { "if", c, nested(function()
            push_scope()
            bind_var(s.var.tk, iv, fti or { t = is_int and TC.INTEGER or TC.NUMBER }, nil)
            for _, bs in ipairs(s.body) do stat(bs) end
            pop_scope()
            with_num(iv, itc, function(tki)
              with_num(stp, itc, function(tks)
                emit { "bin", "add", iv, iv, stp, inputs = add_input(add_input(nil, iv, tki), stp, tks) }
              end)
            end)
          end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
        end) }
      elseif k == "while" then
        emit { "loop", nested(function()
          local c = expr(s.exp)
          emit { "if", c, nested(function() block(s.body) end), { { "break" } } }
        end) }
      elseif k == "repeat" then
        emit { "loop", nested(function()
          push_scope()
          for _, bs in ipairs(s.body) do stat(bs) end
          local c = expr(s.exp)
          pop_scope()
          emit { "if", c, { { "break" } }, {} }
        end) }
      elseif k == "do" then
        block(s.body)
      elseif k == "break" then
        emit { "break" }
      elseif k == "return" then
        local e = s.exps and s.exps[1]
        if not e then emit { "ret", 0 }
        elseif e.kind == "op" and e.op.op == "@funcall" then emit_call(e, nil, true)
        else emit { "ret", expr(e) } end
      elseif k == "op" and s.op.op == "@funcall" then
        emit_call(s, nil, false)
      else
        error("teal: unsupported statement kind '" .. tostring(k) .. "' at line " .. tostring(s.y), 0)
      end
    end

    for _, bs in ipairs(st.body) do stat(bs) end
    if #body == 0 or (body[#body][1] ~= "ret" and body[#body][1] ~= "tail") then
      emit { "ret", 0 }
    end

    prog[info.hname] = { params = params, body = body, scalar_params = scalar_params,
                         returns_scalar = info.returns_scalar, expanded = true }
    order[#order + 1] = info.hname
  end

  for _, info in ipairs(fn_list) do
    if info.hname ~= "main" then compile_fn(info) end
  end
  compile_fn(fn_map[entry_name])
  return prog, order
end

return teal
