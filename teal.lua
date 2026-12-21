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
local lib = require "teal_lib"
local dyn = require "teal_dyn"

local teal = {}

-- Dynamic module name keeps bundle.lua's static require scanner from embedding 20k lines of tl.lua.
local TL_MOD = "third_party.tl"
local tl

local function get_tl()
  if not tl then tl = require(TL_MOD) end
  return tl
end

local TAG, KIND, META, LEN = hir.TAG, hir.KIND, hir.META, hir.LEN
local CLO_HDR = 3
local GROW_CAP, GROW_BUF = hir.GROW_CAP, hir.GROW_BUF
local G_U8, G_I32, G_F64, G_VAL, G_STR = hir.G_U8, hir.G_I32, hir.G_F64, hir.G_VAL, hir.G_STR
local fnv1a_32 = lib.fnv1a_32

local LUA_BUILTINS = {
  print = true, type = true, tostring = true, tonumber = true,
  pairs = true, ipairs = true, next = true, pcall = true, error = true,
  assert = true, select = true, setmetatable = true, getmetatable = true,
  rawget = true, rawset = true, rawequal = true, rawlen = true, unpack = true,
  math = true, string = true, table = true, io = true, os = true,
  ffi = true, require = true, coroutine = true, utf8 = true, debug = true,
}

local function scan_max_rets(stmts)
  local mx = 1
  local function walk(ss)
    for _, s in ipairs(ss or {}) do
      local k = s.kind
      if k == "return" then
        local exps = s.exps or {}
        if #exps > 0 and exps[#exps].kind == "..." then
          mx = math.max(mx, 8)
        elseif #exps > mx then
          mx = #exps
        end
      elseif k == "if" then
        for _, b in ipairs(s.if_blocks or {}) do walk(b.body) end
      elseif k == "fornum" or k == "forin" or k == "while" or k == "repeat" or k == "do" then
        walk(s.body)
      end
    end
  end
  walk(stmts)
  return mx
end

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
local BIT_OPS = { ["&"] = "band", ["|"] = "bor", ["~"] = "bxor", ["<<"] = "shl", [">>"] = "shr" }
local MATH_UN = { sqrt = true, abs = true, floor = true, ceil = true }

-- Typecode bitmasks from third_party/tl.lua (type_reporter.typecodes).
local TC = {
  NIL = 0x00000001, NUMBER = 0x00000002, BOOLEAN = 0x00000004, STRING = 0x00000008,
  FUNCTION = 0x00000020, INTEGER = 0x00010002, ENUM = 0x00010004, ARRAY = 0x00010008,
  RECORD = 0x00020008, MAP = 0x00040008, TUPLE = 0x00080008, INTERFACE = 0x00100008,
  SELF = 0x00200008, TYPEVAR = 0x08000000, POLY = 0x20000020, UNION = 0x40000000, ANY = 0xffffffff,
}

local function tclass(ti)
  if not ti then return "other" end
  local t = ti.t
  if t == TC.NUMBER then return "float" end
  if t == TC.BOOLEAN then return "bool" end
  if t == TC.INTEGER then return "int" end
  if t == TC.NIL then return "nil" end
  if t == TC.ENUM or (t == TC.STRING and not ti.elements and not ti.fields and ti.str == "string") then
    return "string"
  end
  if t == TC.ARRAY then return "grow" end
  if t == TC.RECORD then return "record" end
  if t == TC.MAP then return "map" end
  if t == TC.TUPLE then return "tuple" end
  if t == TC.INTERFACE then return "interface" end
  if t == TC.FUNCTION then return "function" end
  if t == TC.UNION then return "union" end
  if t == TC.ANY then return "any" end
  return "other"
end

local function add_input(inp, x, tag)
  if type(x) == "string" and tag then
    inp = inp or {}
    inp[x] = { tag = tag }
  end
  return inp
end

function teal.file(path, opts)
  local f = assert(io.open(path, "rb"))
  local src = f:read("*a")
  f:close()
  local o = {}
  if opts then for k, v in pairs(opts) do o[k] = v end end
  if not o.search_dirs then
    local dir = path:match("^(.*/)")
    if dir then o.search_dirs = { dir } end
  end
  return teal.program(src, path, o)
end

function teal.program(src, filename, opts)
  local T = get_tl()
  filename = filename or "<teal>.tl"
  local orig_filename = filename
  local track_debug = opts and (opts.debug or opts.inspect) or false
  local collect_errs = opts and opts.collect_errors or false
  local file_meta = {}
  local diag_warnings = {}
  local function map_line(fname, y)
    local m = file_meta[fname]
    if m and m.line_map and y and m.line_map[y] then return m.line_map[y] end
    return y or 1
  end
  local function orig_file_of(fname)
    local m = file_meta[fname]
    return (m and m.orig_file) or fname
  end
  local is_tul = filename:match("%.tul$") ~= nil
  if is_tul or (opts and opts.sugar) then
    local sugar = require("sugar")
    local tgt, smeta
    if collect_errs then
      local ok_s, res_src, res_tgt, res_meta = pcall(sugar.compile, src, {
        target = (opts and opts.lua) and "lua" or nil, filename = filename,
      })
      if not ok_s then
        local err_s = tostring(res_src)
        local ln, cl, msg = err_s:match(":(%d+):(%d+):%s*(.*)$")
        return nil, nil, {
          filename = orig_filename,
          diagnostics = { {
            file = orig_filename,
            line = tonumber(ln) or 1,
            col = tonumber(cl) or 1,
            msg = msg or err_s,
            severity = "error",
          } },
        }
      end
      src, tgt, smeta = res_src, res_tgt, res_meta
    else
      src, tgt, smeta = sugar.compile(src, { target = (opts and opts.lua) and "lua" or nil, filename = filename })
    end
    local gen_name = filename
    if is_tul then gen_name = filename:gsub("%.tul$", tgt == "lua" and ".lua" or ".tl")
    elseif tgt == "lua" and not filename:match("%.lua$") then gen_name = filename .. ".lua"
    elseif tgt == "tl" and not filename:match("%.tl$") then gen_name = filename .. ".tl" end
    filename = gen_name
    file_meta[filename] = {
      orig_file = orig_filename,
      line_map = smeta and smeta.line_map or nil,
      expansions = smeta and smeta.expansions or {},
      gen_src = src,
      target = tgt,
    }
  end
  local search_dirs = opts and opts.search_dirs
  if not search_dirs then
    local dir = filename:match("^(.*/)")
    if dir then search_dirs = { dir } end
  end
  local saved_path = package.path
  if search_dirs and #search_dirs > 0 then
    local extra = {}
    for _, d in ipairs(search_dirs) do
      local p = d:sub(-1) == "/" and d or (d .. "/")
      extra[#extra + 1] = p .. "?.tl"
      extra[#extra + 1] = p .. "?.lua"
    end
    package.path = table.concat(extra, ";") .. ";" .. saved_path
  end

  local function search_mod_file(req_name, ext, dirs)
    local rel = req_name:gsub("%.", "/")
    for _, d in ipairs(dirs or {}) do
      local p = (d:sub(-1) == "/" and d or (d .. "/")) .. rel .. ext
      local f = io.open(p, "rb")
      if f then local c = f:read("*a"); f:close(); return p, c end
    end
    for tpl in saved_path:gmatch("[^;]+") do
      local base = tpl:gsub("%.lua$", ext):gsub("%.tl$", ext)
      if base:sub(-#ext) == ext then
        local p = base:gsub("%?", rel)
        local f = io.open(p, "rb")
        if f then local c = f:read("*a"); f:close(); return p, c end
      end
    end
    return nil, nil
  end

  local function is_req_node(exp)
    if exp and exp.kind == "op" and exp.op.op == "@funcall"
       and exp.e1.kind == "variable" and exp.e1.tk == "require"
       and exp.e2 and exp.e2[1] and exp.e2[1].kind == "string" then
      return unquote(exp.e2[1].tk)
    end
    return nil
  end

  local function scan_ast_requires(ast)
    local out, seen, seen_tbl = {}, {}, {}
    local function walk(n)
      if type(n) ~= "table" or seen_tbl[n] then return end
      seen_tbl[n] = true
      local rq = is_req_node(n)
      if rq and not seen[rq] then seen[rq] = true; out[#out + 1] = rq end
      for k, v in pairs(n) do
        if k ~= "f" and type(v) == "table" then walk(v) end
      end
    end
    walk(ast)
    return out
  end

  local is_lua = (opts and opts.lua == true) or (filename:match("%.lua$") ~= nil)
  local root_parse_ast
  do
    local ok_p, ast, syn_errs = pcall(T.parse, src, filename)
    if not ok_p then package.path = saved_path; error(ast, 0) end
    if syn_errs and #syn_errs > 0 then
      if collect_errs then
        local diags = {}
        for _, e in ipairs(syn_errs) do
          local ef = e.filename or filename
          diags[#diags + 1] = {
            file = orig_file_of(ef), line = map_line(ef, e.y), col = e.x or 1,
            msg = e.msg, severity = "error",
          }
        end
        package.path = saved_path
        local fm = file_meta[filename]
        return nil, nil, {
          filename = orig_filename, target = is_lua and "lua" or "tl",
          generated_src = fm and fm.gen_src or src,
          line_map = fm and fm.line_map or nil,
          expansions = fm and fm.expansions or {},
          diagnostics = diags,
        }
      end
      local errs = {}
      for _, e in ipairs(syn_errs) do
        errs[#errs + 1] = ("%s:%d:%d: syntax error: %s"):format(e.filename or filename, e.y or 0, e.x or 0, e.msg)
      end
      package.path = saved_path; error(table.concat(errs, "\n"), 0)
    end
    root_parse_ast = ast
  end

  local disc, disc_order, disc_vis = {}, {}, {}
  local function discover_req(req_name)
    if disc_vis[req_name] then return end
    disc_vis[req_name] = true
    local dtl_p, dtl_s = search_mod_file(req_name, ".d.tl", search_dirs)
    local lua_p, lua_s = search_mod_file(req_name, ".lua", search_dirs)
    local tl_p, tl_s = search_mod_file(req_name, ".tl", search_dirs)
    local tul_p, tul_s = search_mod_file(req_name, ".tul", search_dirs)
    if tul_p then
      local sugar = require("sugar")
      local compiled, tgt = sugar.compile(tul_s, { filename = tul_p })
      if tgt == "lua" and not lua_p then
        lua_s = compiled
        lua_p = tul_p:gsub("%.tul$", ".lua")
      elseif tgt == "tl" and not tl_p then
        tl_s = compiled
        tl_p = tul_p:gsub("%.tul$", ".tl")
      end
    end
    local entry
    if dtl_p and lua_p then
      local ok_p, ast, syn_errs = pcall(T.parse, lua_s, lua_p)
      if not ok_p then package.path = saved_path; error(ast, 0) end
      if syn_errs and #syn_errs > 0 then
        package.path = saved_path
        error(("%s:%d:%d: syntax error: %s"):format(lua_p, syn_errs[1].y or 0, syn_errs[1].x or 0, syn_errs[1].msg), 0)
      end
      entry = { req = req_name, kind = "d_tl_lua", file = lua_p, src = lua_s, ast = ast, d_tl_file = dtl_p, d_tl_src = dtl_s }
    elseif tl_p then
      local ok_p, ast, syn_errs = pcall(T.parse, tl_s, tl_p)
      if not ok_p then package.path = saved_path; error(ast, 0) end
      if syn_errs and #syn_errs > 0 then
        package.path = saved_path
        error(("%s:%d:%d: syntax error: %s"):format(tl_p, syn_errs[1].y or 0, syn_errs[1].x or 0, syn_errs[1].msg), 0)
      end
      entry = { req = req_name, kind = "tl", file = tl_p, src = tl_s, ast = ast }
    elseif lua_p then
      local ok_p, ast, syn_errs = pcall(T.parse, lua_s, lua_p)
      if not ok_p then package.path = saved_path; error(ast, 0) end
      if syn_errs and #syn_errs > 0 then
        package.path = saved_path
        error(("%s:%d:%d: syntax error: %s"):format(lua_p, syn_errs[1].y or 0, syn_errs[1].x or 0, syn_errs[1].msg), 0)
      end
      entry = { req = req_name, kind = "lua", file = lua_p, src = lua_s, ast = ast }
    else
      return
    end
    for _, sub in ipairs(scan_ast_requires(entry.ast)) do discover_req(sub) end
    disc[req_name] = entry
    disc_order[#disc_order + 1] = entry
  end
  for _, rq in ipairs(scan_ast_requires(root_parse_ast)) do discover_req(rq) end

  local has_tl_mod = not is_lua
  local has_lua_mod = is_lua
  for _, e in ipairs(disc_order) do
    if e.kind == "tl" or e.kind == "d_tl_lua" then has_tl_mod = true end
    if e.kind == "lua" or e.kind == "d_tl_lua" then has_lua_mod = true end
  end

  local env, res, tr
  if not has_tl_mod then
    env = { loaded_order = {}, loaded = {} }
    res = { ast = root_parse_ast, filename = filename, is_lua = true }
    tr = { by_pos = {}, types = {} }
  else
    env = T.new_env({ defaults = { gen_target = "5.4", gen_compat = "off" } })
    env.report_types = true
    -- Expose Luau-style table.create(n, fill), typed C FFI declarations, and capture `any` type object.
    local ok_pre, pre_res = pcall(T.check_string,
      "global __tc: function<T>(integer, T): {T}\nglobal __any_t: any\n" .. lib.FFI_PRELUDE, env, "<prelude>.tl")
    if not ok_pre then package.path = saved_path; error(pre_res, 0) end
    if #(pre_res.syntax_errors or {}) > 0 or #(pre_res.type_errors or {}) > 0 then
      package.path = saved_path; error("teal: internal prelude error", 0)
    end
    local tbl_def = env.globals["table"].t.def
    tbl_def.fields["create"] = env.globals["__tc"].t
    tbl_def.field_order[#tbl_def.field_order + 1] = "create"
    local any_type = env.globals["__any_t"].t
    env.globals["__tc"] = nil
    env.globals["__any_t"] = nil

    -- Pre-populate plain `.lua` modules (without `.d.tl`) as `any` with a non-`.lua` sentinel filename
    -- so strict Teal accepts `require("plain_mod")` with zero edits to third_party/tl.lua.
    for _, e in ipairs(disc_order) do
      if e.kind == "lua" then
        env.modules[e.req] = any_type
        env.module_filenames[e.req] = e.file .. ".any"
      end
    end

    -- Typecheck all discovered `.tl` modules (in dependency order) and the root if `.tl`.
    local checked_res = {}
    for _, e in ipairs(disc_order) do
      if e.kind == "tl" and not env.loaded[e.file] then
        local ok_c, mr = pcall(T.check_string, e.src, env, e.file)
        if not ok_c then package.path = saved_path; error(mr, 0) end
        checked_res[#checked_res + 1] = { mr, e.file }
      end
    end
    if not is_lua then
      local ok_chk, chk_res = pcall(T.check_string, src, env, filename)
      if not ok_chk then package.path = saved_path; error(chk_res, 0) end
      res = chk_res
      checked_res[#checked_res + 1] = { res, filename }
    else
      res = { ast = root_parse_ast, filename = filename, is_lua = true }
    end

    local errs, seen_err = {}, {}
    local diags, seen_diag = {}, {}
    local function add_errs(r, fallback_name)
      if not r then return end
      for _, e in ipairs(r.syntax_errors or {}) do
        local ef = e.filename or fallback_name
        local msg = ("%s:%d:%d: syntax error: %s"):format(ef, e.y or 0, e.x or 0, e.msg)
        if not seen_err[msg] then seen_err[msg] = true; errs[#errs + 1] = msg end
        if collect_errs and not seen_diag[msg] then
          seen_diag[msg] = true
          diags[#diags + 1] = { file = orig_file_of(ef), line = map_line(ef, e.y), col = e.x or 1, msg = e.msg, severity = "error" }
        end
      end
      for _, e in ipairs(r.type_errors or {}) do
        local ef = e.filename or fallback_name
        local msg = ("%s:%d:%d: type error: %s"):format(ef, e.y or 0, e.x or 0, e.msg)
        if not seen_err[msg] then seen_err[msg] = true; errs[#errs + 1] = msg end
        if collect_errs and not seen_diag[msg] then
          seen_diag[msg] = true
          diags[#diags + 1] = { file = orig_file_of(ef), line = map_line(ef, e.y), col = e.x or 1, msg = e.msg, severity = "error" }
        end
      end
      if track_debug then
        for _, w in ipairs(r.warnings or {}) do
          local wf = w.filename or fallback_name
          local key = wf .. ":" .. tostring(w.y) .. ":" .. tostring(w.msg)
          if not seen_diag[key] then
            seen_diag[key] = true
            diag_warnings[#diag_warnings + 1] = {
              file = orig_file_of(wf), line = map_line(wf, w.y), col = w.x or 1,
              msg = w.msg, severity = "warning",
            }
          end
        end
      end
    end
    for _, cr in ipairs(checked_res) do add_errs(cr[1], cr[2]) end
    for _, mod_key in ipairs(env.loaded_order or {}) do
      if mod_key ~= "<prelude>.tl" then
        local mr = env.loaded[mod_key]
        add_errs(mr, mr and mr.filename or mod_key)
      end
    end
    if #errs > 0 then
      package.path = saved_path
      if collect_errs then
        local fm = file_meta[filename]
        for _, w in ipairs(diag_warnings) do diags[#diags + 1] = w end
        return nil, nil, {
          filename = orig_filename, target = is_lua and "lua" or "tl",
          generated_src = fm and fm.gen_src or src,
          line_map = fm and fm.line_map or nil,
          expansions = fm and fm.expansions or {},
          diagnostics = diags,
        }
      end
      error(table.concat(errs, "\n"), 0)
    end

    tr = env.reporter:get_report()
  end
  local TI_ANY = { t = TC.ANY, str = "any" }
  local function is_dyn_ti(ti) return ti == nil or ti.t == TC.ANY end
  local cur_filename = filename
  local cur_mod_ref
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
    if cur_mod_ref and cur_mod_ref.is_lua then return TI_ANY, nil end
    local fbp = (node.f and tr.by_pos[node.f]) or bp
    local row = node.y and fbp and fbp[node.y]
    return resolve(row and node.x and row[node.x] or nil)
  end

  local function raw_type_of(node)
    if not node then return nil, nil end
    local fbp = (node.f and tr.by_pos[node.f]) or bp
    local row = node.y and fbp and fbp[node.y]
    local id = row and node.x and row[node.x] or nil
    return id and types[id] or nil, id
  end

  local function is_cptr_type(ti)
    if not ti or not ti.str then return false end
    local s = ti.str
    return s == "CPtr" or s == "CStr" or s == "Ptr" or s:sub(1, 4) == "Ptr<"
  end

  local function is_cstruct(ti)
    return ti ~= nil and ti._cstruct ~= nil
  end

  local function union_members(ti)
    if not ti or ti.t ~= TC.UNION then return nil end
    local out = {}
    for _, mid in ipairs(ti.types or {}) do
      local mti = resolve(mid)
      if mti then out[#out + 1] = { ti = mti, id = mid } end
    end
    return out
  end

  local function union_strip_nil(ti)
    local ms = union_members(ti)
    if not ms then return ti end
    local kept, kept_ids = {}, {}
    for _, m in ipairs(ms) do
      if m.ti.t ~= TC.NIL then kept[#kept + 1] = m.ti; kept_ids[#kept_ids + 1] = m.id end
    end
    if #kept == 1 then return kept[1], kept_ids[1] end
    if #kept == 0 then return { t = TC.NIL, str = "nil" }, nil end
    return { t = TC.UNION, types = kept_ids, str = ti.str }, nil
  end

  local function union_has(ti, pred)
    local ms = union_members(ti)
    if not ms then return false end
    for _, m in ipairs(ms) do if pred(m.ti) then return true end end
    return false
  end

  local function is_scalar(ti)
    if is_cptr_type(ti) or is_cstruct(ti) then return false end
    local tc = tclass(ti)
    if tc == "int" or tc == "float" or tc == "bool" or tc == "nil" then return true end
    if tc == "union" then
      local ms = union_members(ti)
      if not ms or #ms == 0 then return false end
      for _, m in ipairs(ms) do if not is_scalar(m.ti) then return false end end
      return true
    end
    return false
  end

  local flat_recs = {}
  local function flat_array_spec(arr_ti)
    if not (arr_ti and arr_ti.t == TC.ARRAY and not arr_ti._elem_ti) then return nil end
    local _, eid = resolve(arr_ti.elements)
    return eid and flat_recs[eid] or nil
  end

  local function hir_tag(ti)
    if is_cptr_type(ti) or is_cstruct(ti) then return nil end
    if flat_array_spec(ti) then return hir.TABLE end
    local tc = tclass(ti)
    if tc == "int" then return hir.INT end
    if tc == "bool" then return hir.BOOL end
    if tc == "nil" then return hir.NIL end
    if tc == "float" then return hir.FLOAT end
    if tc == "grow" or tc == "string" then return hir.GROW end
    if tc == "record" or tc == "tuple" or tc == "interface" or tc == "map" or tc == "function" then
      return hir.TABLE
    end
  end

  -- Result tag safe to emit on `loadk` for typed record/tuple/val-array reads (nil for `int`, which can overflow).
  local function load_kind(ti)
    if is_cptr_type(ti) or is_cstruct(ti) then return nil end
    if flat_array_spec(ti) then return hir.TABLE end
    local tc = tclass(ti)
    if tc == "float" then return hir.FLOAT end
    if tc == "bool" then return hir.BOOL end
    if tc == "nil" then return hir.NIL end
    if tc == "record" or tc == "tuple" or tc == "interface" or tc == "map" or tc == "function" then
      return hir.TABLE
    end
    if tc == "grow" or tc == "string" then return hir.GROW end
  end

  local function map_key_spec(k_ti)
    local tc = tclass(k_ti)
    if tc == "int" then return "i32" end
    if tc == "float" then return "f64" end
    if tc == "string" then return "str" end
    return "val"
  end

  local function map_val_spec(v_ti)
    local tc = tclass(v_ti)
    if tc == "float" then return "f64" end
    if tc == "int" then return "i32" end
    if tc == "bool" then return "u8" end
    return "val"
  end

  local function elem_array_spec(elem_ti)
    local tc = tclass(elem_ti)
    if tc == "int" then return { gk = G_I32, ctype = "i32", sz = 4, req = hir.INT, elem = elem_ti } end
    if tc == "float" then return { gk = G_F64, ctype = "f64", sz = 8, req = hir.FLOAT, elem = elem_ti } end
    if tc == "bool" then return { gk = G_U8, ctype = "u8", sz = 1, req = hir.INT, is_bool = true, elem = elem_ti } end
    return { gk = G_VAL, ctype = nil, sz = nil, req = nil, elem = elem_ti }
  end

  local function array_spec(arr_ti)
    return elem_array_spec(arr_ti and (arr_ti._elem_ti or resolve(arr_ti.elements)))
  end

  local function default_val(ti)
    local tc = tclass(ti)
    if tc == "float" then return alu.float(0.0) end
    if tc == "int" then return 0 end
    if tc == "bool" then return alu.FALSE end
    return alu.NIL
  end

  local function fn_return_info(node)
    local tuple = node.rets and node.rets.tuple
    if not tuple or #tuple == 0 then
      return { nrets = 0, returns_scalar = true, ret_scalars = { [1] = true },
               ret_kind = hir.NIL, ret_kinds = {}, ret_types = {} }
    end
    local nrets = #tuple
    local ret_scalars, ret_kinds, ret_types = {}, {}, {}
    for j = 1, nrets do
      local rti = type_of(tuple[j])
      ret_types[j] = rti
      ret_scalars[j] = is_scalar(rti)
      ret_kinds[j] = load_kind(rti)
    end
    return { nrets = nrets, returns_scalar = ret_scalars[1] == true, ret_scalars = ret_scalars,
             ret_kind = ret_kinds[1], ret_kinds = ret_kinds, ret_types = ret_types }
  end

  local rec_cache, rec_tbaa_next = {}, 0
  local function record_info(ti, id)
    if not (ti and (ti.t == TC.RECORD or ti.t == TC.TUPLE) and id) then return nil end
    if rec_cache[id] then return rec_cache[id] end
    if ti.t == TC.TUPLE then
      local ftypes, slots = {}, {}
      for j, eid in ipairs(ti.types or {}) do
        ftypes[j] = resolve(eid)
        slots[j] = j - 1
      end
      rec_tbaa_next = rec_tbaa_next - 1
      local info = { id = id, tbaa = rec_tbaa_next, is_tuple = true, count = #ftypes,
                     field_types = ftypes, slots = slots }
      rec_cache[id] = info
      return info
    end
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

  -- Pass 1: discover records, interfaces, top-level functions, methods, module constants, and entry.
  local rec_by_name, iface_by_name, iface_supers, rec_ifaces = {}, {}, {}, {}
  local fn_map, rec_methods, fn_list, mod_consts = {}, {}, {}, {}
  local entry_name

  local function teal_truth_const(v)
    return v ~= alu.NIL and v ~= alu.FALSE
  end

  local function eval_const(n)
    if not n then return nil end
    local k = n.kind
    if k == "paren" then return eval_const(n.e1)
    elseif k == "integer" then return alu.int(n.constnum)
    elseif k == "number" then return alu.float(n.constnum)
    elseif k == "boolean" then return alu.bool(n.tk == "true")
    elseif k == "nil" then return alu.NIL
    elseif k == "variable" then return mod_consts[n.tk] and mod_consts[n.tk].val or nil
    elseif k == "op" then
      local op = n.op.op
      if not n.e2 then
        local a = eval_const(n.e1)
        if a and op == "-" and alu.is_number(a) then return alu.prim.mul(-1, a) end
        if a and op == "not" then return alu.bool(not teal_truth_const(a)) end
        if a and op == "~" and alu.kind(a) == "int" then return alu.prim.bxor(a, -1) end
      else
        local a, b = eval_const(n.e1), eval_const(n.e2)
        if a and b and ARITH_OPS[op] then return alu.prim[ARITH_OPS[op]](a, b) end
        if a and b and BIT_OPS[op] and alu.kind(a) == "int" and alu.kind(b) == "int" then
          return alu.prim[BIT_OPS[op]](a, b)
        end
        if a and b and CMP_OPS[op] then return alu.bool(alu.prim[CMP_OPS[op]](a, b) ~= 0) end
      end
    end
  end

  local function collect_ifaces(st)
    local def = st.value and st.value.newtype and st.value.newtype.def
    local list = def and def.interface_list
    if not list then return nil end
    local names = {}
    for _, item in ipairs(list) do
      if item.names and item.names[1] then names[#names + 1] = item.names[1] end
    end
    return names
  end

  local prog, order = {}, {}
  local function alloc_tbaa()
    rec_tbaa_next = rec_tbaa_next - 1
    return rec_tbaa_next
  end
  local lib_ctx = { prog = prog, order = order, helpers = {}, maps = {}, alloc_tbaa = alloc_tbaa }
  local cell_tbaa = alloc_tbaa()
  local clo_tbaa = alloc_tbaa()
  dyn.init(lib_ctx, clo_tbaa)

  -- Collect module list from env.loaded_order (excluding <prelude>.tl); root module is always last.
  local mod_list, mod_by_file, mod_by_req = {}, {}, {}
  local function add_module(mr, mkey, mfile, is_lua_flag)
    if mod_by_file[mfile] then return mod_by_file[mfile] end
    local mid = #mod_list + 1
    local m = {
      mid = mid, key = mkey, filename = mfile, res = mr, ast = mr.ast or {},
      is_lua = (is_lua_flag ~= nil) and is_lua_flag or (mr.is_lua or (mfile:match("%.lua$") ~= nil)),
      bp = tr.by_pos[mfile] or {},
      rec_by_name = {}, iface_by_name = {}, iface_supers = {}, rec_ifaces = {},
      fn_map = {}, rec_methods = {}, fn_list = {}, global_fns = {},
      consts = {}, state_vars = {}, state_order = {}, state_slots = {}, state_types = {},
      state_tbaa = alloc_tbaa(), init_stmts = {}, imports = {},
      cstructs = {}, ffi_libs = {}, ffi_fns = {}, export_ffi = {},
      export_consts = {}, export_var = nil, export_rec_id = nil, export_fn = nil,
      needs_state = false,
    }
    mod_list[mid] = m
    mod_by_file[mfile] = m
    return m
  end
  -- Build module list in DFS post-order (dependencies before dependents, root module last).
  for _, e in ipairs(disc_order) do
    if e.kind == "tl" then
      local mr = env.loaded[e.file] or env.loaded[e.req]
      if mr and mr.ast then
        local m = add_module(mr, e.file, e.file, false)
        mod_by_req[e.req] = m
      end
    else
      local m = add_module({ ast = e.ast, filename = e.file, is_lua = true }, e.file, e.file, true)
      m.is_lua_dep = true
      m.d_tl_file = e.d_tl_file
      mod_by_req[e.req] = m
    end
  end
  for _, mkey in ipairs(env.loaded_order or {}) do
    if mkey ~= "<prelude>.tl" and not mkey:match("%.d%.tl$") then
      local mr = env.loaded[mkey]
      if mr and mr.ast then
        local mfile = mr.filename or mkey
        if mfile ~= filename and not mod_by_file[mfile] then
          add_module(mr, mkey, mfile, false)
        end
      end
    end
  end
  local root_mod = mod_by_file[filename] or add_module(res, filename, filename, is_lua)
  package.path = saved_path

  if has_tl_mod then
    local need_strict = has_lua_mod
    if not need_strict then
      for _, ti in pairs(tr.types or {}) do
        if ti and ti.t == TC.ANY then need_strict = true; break end
      end
    end
    if need_strict then dyn.enable_strict(lib_ctx) end
  end

  local function resolve_require_mod(req_name)
    if mod_by_req[req_name] ~= nil then return mod_by_req[req_name] or nil end
    local prev = package.path
    if search_dirs and #search_dirs > 0 then
      local extra = {}
      for _, d in ipairs(search_dirs) do
        local p = d:sub(-1) == "/" and d or (d .. "/")
        extra[#extra + 1] = p .. "?.tl"
        extra[#extra + 1] = p .. "?.lua"
      end
      package.path = table.concat(extra, ";") .. ";" .. prev
    end
    local found = T.search_module(req_name, true)
    package.path = prev
    local m = found and mod_by_file[found] or nil
    mod_by_req[req_name] = m or false
    return m
  end

  local function collect_ifaces(st)
    local def = st.value and st.value.newtype and st.value.newtype.def
    local list = def and def.interface_list
    if not list then return nil end
    local names = {}
    for _, item in ipairs(list) do
      if item.names and item.names[1] then names[#names + 1] = item.names[1] end
    end
    return names
  end

  local function var_assigned_in_stmts(stmts, name)
    for _, st in ipairs(stmts or {}) do
      local k = st.kind
      if k == "assignment" then
        for _, v in ipairs(st.vars or {}) do
          if v.kind == "variable" and v.tk == name then return true end
        end
      elseif k == "if" then
        for _, blk in ipairs(st.if_blocks or {}) do
          if var_assigned_in_stmts(blk.body, name) then return true end
        end
      elseif k == "fornum" or k == "forin" or k == "while" or k == "repeat" or k == "do" then
        if var_assigned_in_stmts(st.body, name) then return true end
      end
    end
    return false
  end

  local function var_assigned_in_fn(fn_node, name)
    return var_assigned_in_stmts(fn_node and fn_node.body, name)
  end

  local function is_require_call(exp)
    if exp and exp.kind == "op" and exp.op.op == "@funcall"
       and exp.e1.kind == "variable" and exp.e1.tk == "require"
       and exp.e2 and exp.e2[1] and exp.e2[1].kind == "string" then
      return unquote(exp.e2[1].tk)
    end
    return nil
  end

  local all_fns = {}
  local rec_ifaces = {}
  local rec_typeargs = {}
  local iface_supers = {}
  local iface_by_name = {}
  local rec_methods = {}
  local cstruct_info, cstruct_by_name = {}, {}
  local ffi_wrap_cache, ffi_wrap_next = {}, 0

  local FFI_CTYPE_MAP = {
    ["ffi.i8"] = "i8", ["ffi.u8"] = "u8", ["ffi.i16"] = "i16", ["ffi.u16"] = "u16",
    ["ffi.i32"] = "i32", ["ffi.u32"] = "u32", ["ffi.i64"] = "i64", ["ffi.u64"] = "u64",
    ["ffi.f32"] = "f32", ["ffi.f64"] = "f64", ["ffi.cbool"] = "bool",
    i8 = "i8", u8 = "u8", i16 = "i16", u16 = "u16",
    i32 = "i32", u32 = "u32", i64 = "i64", u64 = "u64",
    f32 = "f32", f64 = "f64", cbool = "bool",
    ["ffi.cptr"] = "ptr", CPtr = "ptr", CStr = "ptr", Ptr = "ptr",
  }

  local function c_scalar_spec(cname)
    local ct = hir.ctype(cname)
    return { ctype = cname, size = ct.size, align = ct.align,
             is_bool = (cname == "bool"), is_ptr = (cname == "ptr" or cname == "cstr") }
  end

  local function c_field_spec(ast_t, fti, m)
    if ast_t and ast_t.names then
      local full = table.concat(ast_t.names, ".")
      local mapped = FFI_CTYPE_MAP[full]
      if mapped then return c_scalar_spec(mapped) end
      if #ast_t.names == 1 then
        local cs = (m and m.cstructs[full]) or cstruct_by_name[full]
        if cs then return { sub_cstruct = cs, size = cs.size, align = cs.align } end
      end
    end
    if fti then
      if fti._cstruct then return { sub_cstruct = fti._cstruct, size = fti._cstruct.size, align = fti._cstruct.align } end
      if is_cptr_type(fti) then return c_scalar_spec("ptr") end
      local tc = tclass(fti)
      if tc == "float" then return c_scalar_spec("f64") end
      if tc == "int" then return c_scalar_spec("i32") end
      if tc == "bool" then return c_scalar_spec("bool") end
    end
    error("teal: unsupported CStruct field type '" .. tostring(fti and fti.str or ast_t and ast_t.typename) .. "'", 0)
  end

  local function build_cstruct_info(st, ti, id, m)
    local tname = st.var.tk
    local def = st.value and st.value.newtype and st.value.newtype.def
    local field_order = (def and def.field_order) or {}
    local specs, offsets, ftypes, order_list = {}, {}, {}, {}
    local off, max_align = 0, 1
    for _, fname in ipairs(field_order) do
      local fid = ti.fields and ti.fields[fname]
      local fti = fid and resolve(fid) or nil
      if not (fti and (fti.t == TC.FUNCTION or fti.t == TC.POLY)) then
        local spec = c_field_spec(def.fields[fname], fti, m)
        local rem = off % spec.align
        if rem ~= 0 then off = off + (spec.align - rem) end
        offsets[fname] = off
        specs[fname] = spec
        ftypes[fname] = fti
        order_list[#order_list + 1] = fname
        off = off + spec.size
        if spec.align > max_align then max_align = spec.align end
      end
    end
    local rem = off % max_align
    if rem ~= 0 then off = off + (max_align - rem) end
    local total_size = math.max(1, off)
    local cs = { id = id, name = tname, fields = order_list, specs = specs,
                 offsets = offsets, field_types = ftypes, size = total_size, align = max_align }
    ti._cstruct = cs
    cstruct_info[id] = cs
    m.cstructs[tname] = cs
    cstruct_by_name[tname] = cs
    return cs
  end

  local function ptr_elem_spec(raw_str, cur_m)
    if not raw_str or raw_str == "CStr" or raw_str == "CPtr" or raw_str == "Ptr"
       or raw_str == "Ptr<any>" or raw_str == "Ptr<<any type>>" then
      return c_scalar_spec("u8")
    end
    local inner = raw_str:match("^Ptr<(.+)>$")
    if not inner then return c_scalar_spec("u8") end
    local mapped = FFI_CTYPE_MAP[inner]
    if mapped then return c_scalar_spec(mapped) end
    if inner == "integer" then return c_scalar_spec("i32") end
    if inner == "number" then return c_scalar_spec("f64") end
    if inner == "boolean" then return c_scalar_spec("bool") end
    if inner == "CPtr" or inner == "CStr" or inner == "ffi.cptr" or inner:sub(1, 4) == "Ptr<" then
      return c_scalar_spec("ptr")
    end
    local cs = (cur_m and cur_m.cstructs[inner]) or cstruct_by_name[inner]
    if cs then return { cstruct = cs, size = cs.size } end
    return c_scalar_spec("u8")
  end

  local function unwrap_ffi_expr(n)
    while n and (n.kind == "paren" or (n.kind == "op" and n.op.op == "as")) do
      n = n.e1
    end
    return n
  end

  local function parse_ffi_load(exp)
    exp = unwrap_ffi_expr(exp)
    if not (exp and exp.kind == "op" and exp.op.op == "@funcall"
            and exp.e1.kind == "op" and exp.e1.op.op == "."
            and exp.e1.e1.kind == "variable" and exp.e1.e1.tk == "ffi"
            and exp.e1.e2.tk == "load"
            and exp.e2 and exp.e2[1] and exp.e2[1].kind == "string") then
      return nil
    end
    return unquote(exp.e2[1].tk)
  end

  local function parse_ffi_bind(exp, resolve_lib)
    exp = unwrap_ffi_expr(exp)
    if not (exp and exp.kind == "op" and exp.op.op == "@funcall"
            and exp.e1.kind == "op" and exp.e1.op.op == "."
            and exp.e1.e1.kind == "variable" and exp.e1.e1.tk == "ffi"
            and exp.e1.e2.tk == "bind"
            and exp.e2 and #exp.e2 >= 3) then
      return nil
    end
    local lib_e, sym_e, sig_e, opts_e = exp.e2[1], exp.e2[2], exp.e2[3], exp.e2[4]
    lib_e = unwrap_ffi_expr(lib_e)
    local soname
    if lib_e.kind == "op" and lib_e.op.op == "." and lib_e.e1.kind == "variable"
       and lib_e.e1.tk == "ffi" and lib_e.e2.tk == "C" then
      soname = ""
    elseif lib_e.kind == "string" then
      soname = unquote(lib_e.tk)
    elseif lib_e.kind == "variable" then
      soname = resolve_lib and resolve_lib(lib_e.tk)
      if soname == nil then
        error("teal: ffi.bind library '" .. tostring(lib_e.tk) .. "' must be from ffi.load(...) or ffi.C", 0)
      end
    else
      error("teal: ffi.bind first argument must be ffi.C or a library from ffi.load(...)", 0)
    end
    if sym_e.kind ~= "string" then error("teal: ffi.bind symbol name must be a string literal", 0) end
    if sig_e.kind ~= "string" then error("teal: ffi.bind signature must be a string literal", 0) end
    local sym = unquote(sym_e.tk)
    local sig = unquote(sig_e.tk)
    hir.signature(sig)
    local noescape = false
    if opts_e and opts_e.kind == "literal_table" then
      for _, it in ipairs(opts_e) do
        if it.key and it.key.kind == "string" and unquote(it.key.tk) == "noescape"
           and it.value and it.value.kind == "boolean" then
          noescape = (it.value.tk == "true")
        end
      end
    end
    return { sym = (soname ~= "" and (soname .. ":" .. sym) or sym), sig = sig, noescape = noescape }
  end

  local function add_mod_state(m, name, ti, id)
    if m.state_slots[name] ~= nil then return m.state_slots[name] end
    local slot = #m.state_order
    m.state_order[slot + 1] = name
    m.state_slots[name] = slot
    m.state_types[name] = { ti = ti, id = id }
    m.needs_state = true
    return slot
  end

  local function make_fn_entry(m, st, hname, is_method, owner_id)
    local rinfo = fn_return_info(st)
    local args = st.args or {}
    local is_va = (#args > 0 and args[#args].tk == "...")
    local va_ti = is_va and type_of(args[#args]) or nil
    local typeargs, seen_ta = {}, {}
    if is_method and owner_id and rec_typeargs[owner_id] then
      for _, ta in ipairs(rec_typeargs[owner_id]) do
        if ta.typearg and not seen_ta[ta.typearg] then
          seen_ta[ta.typearg] = true
          typeargs[#typeargs + 1] = ta
        end
      end
    end
    for _, ta in ipairs(st.typeargs or {}) do
      if ta.typearg and not seen_ta[ta.typearg] then
        seen_ta[ta.typearg] = true
        typeargs[#typeargs + 1] = ta
      end
    end
    local entry = {
      hname = hname, node = st, mod = m, is_method = is_method, owner_id = owner_id,
      typeargs = #typeargs > 0 and typeargs or nil, is_generic = #typeargs > 0 or nil,
      is_vararg = is_va, fixed_argc = is_va and (#args - 1) or #args, va_ti = va_ti,
      nrets = rinfo.nrets, returns_scalar = rinfo.returns_scalar,
      ret_scalars = rinfo.ret_scalars, ret_kind = rinfo.ret_kind,
      ret_kinds = rinfo.ret_kinds, ret_types = rinfo.ret_types,
      direct_mods = {}, mod_params = {},
    }
    all_fns[#all_fns + 1] = entry
    m.fn_list[#m.fn_list + 1] = entry
    return entry
  end

  -- Pass 1 over every loaded module.
  for _, m in ipairs(mod_list) do
    cur_filename, bp, cur_mod_ref = m.filename, m.bp, m
    mod_consts = m.consts
    local prefix = (#mod_list == 1 and m == root_mod) and "" or ("m" .. m.mid .. "__")
    if m.is_lua_dep then
      local TI_ANY_MOD = { t = TC.ANY, str = "any" }
      add_mod_state(m, "__export", TI_ANY_MOD, nil)
      m.state_vars["__export"] = { ti = TI_ANY_MOD, id = nil }
      local init_node = { args = {}, body = m.ast }
      local fe = make_fn_entry(m, init_node, "__mod_init_" .. m.mid, false, nil)
      fe.nrets = 1; fe.returns_scalar = false; fe.ret_scalars = { [1] = false }; fe.ret_kind = nil
      m.init_finfo = fe
      m.init_hname = fe.hname
      for _, rq in ipairs(scan_ast_requires(m.ast)) do
        local dep = resolve_require_mod(rq)
        if dep and not dep.is_lua and not dep.exported_to_lua then
          dep.exported_to_lua = true
          add_mod_state(dep, "__export_dyn", TI_ANY_MOD, nil)
          dep.state_vars["__export_dyn"] = { ti = TI_ANY_MOD, id = nil }
        end
      end
    else
    -- Plain .lua script chunk (no top-level `return fn` or `main`): wrap entire chunk as `main`.
    local lua_wrap_chunk = false
    if m.is_lua and m == root_mod then
      local has_entry = false
      for _, st in ipairs(m.ast) do
        if (st.kind == "local_function" or st.kind == "global_function") and st.name and st.name.tk == "main" then
          has_entry = true; break
        elseif st.kind == "return" and st.exps and st.exps[1] and st.exps[1].kind == "variable" then
          for _, st2 in ipairs(m.ast) do
            if (st2.kind == "local_function" or st2.kind == "global_function")
               and st2.name and st2.name.tk == st.exps[1].tk then
              has_entry = true; break
            end
          end
          if has_entry then break end
        end
      end
      if not has_entry then lua_wrap_chunk = true end
    end
    if lua_wrap_chunk then
      local chunk_node = { args = {}, body = m.ast }
      local e = make_fn_entry(m, chunk_node, "main", false, nil)
      local mr = scan_max_rets(m.ast)
      local rsc = {}
      for j = 1, mr do rsc[j] = false end
      e.nrets = mr; e.returns_scalar = false; e.ret_scalars = rsc; e.ret_kind = nil
      m.fn_map["main"] = e
      entry_name = "main"
    else
    for _, st in ipairs(m.ast) do
      local k = st.kind
      if k == "local_type" then
        local ti, id = type_of(st)
        local tname = st.var and st.var.tk
        if ti and ti.t == TC.RECORD and tname then
          m.rec_by_name[tname] = id
          local ifaces = collect_ifaces(st)
          local is_cs = false
          if ifaces then
            for _, iname in ipairs(ifaces) do
              if iname == "CStruct" then is_cs = true; break end
            end
          end
          if is_cs then
            build_cstruct_info(st, ti, id, m)
          else
            local def = st.value and st.value.newtype and st.value.newtype.def
            if def and def.typeargs and #def.typeargs > 0 then rec_typeargs[id] = def.typeargs end
            record_info(ti, id)
            rec_ifaces[id] = ifaces
          end
        elseif ti and ti.t == TC.INTERFACE and tname then
          m.iface_by_name[tname] = id
          iface_by_name[tname] = id
          iface_supers[id] = collect_ifaces(st)
        end
      elseif k == "local_function" or (m.is_lua and k == "global_function") then
        local name = st.name.tk
        local fe = make_fn_entry(m, st, prefix .. name, false, nil)
        if m.is_lua then
          local mr = scan_max_rets(st.body)
          local rsc = {}
          for j = 1, mr do rsc[j] = false end
          fe.nrets = mr; fe.returns_scalar = false; fe.ret_scalars = rsc; fe.ret_kind = nil
          if fe.is_vararg then fe.is_dyn_vararg = true; fe.is_vararg = false end
          if k == "global_function" and m == root_mod and name ~= "main" then
            m.global_fns[name] = fe
          end
        end
        m.fn_map[name] = fe
      elseif k == "record_function" then
        local owner = st.fn_owner and st.fn_owner.tk
        local mname = st.name.tk
        local rec_id = owner and m.rec_by_name[owner]
        if m.is_lua and not rec_id then
          m.needs_state = true
          m.init_stmts[#m.init_stmts + 1] = st
        else
          if not rec_id then error("teal: unknown record owner " .. tostring(owner), 0) end
          rec_methods[rec_id] = rec_methods[rec_id] or {}
          m.rec_methods[rec_id] = m.rec_methods[rec_id] or {}
          local entry = make_fn_entry(m, st, prefix .. owner .. "__" .. mname, st.is_method, rec_id)
          rec_methods[rec_id][mname] = entry
          m.rec_methods[rec_id][mname] = entry
        end
      elseif k == "local_declaration" then
        for j, v in ipairs(st.vars or {}) do
          local exp = st.exps and st.exps[j]
          local req = is_require_call(exp)
          local fload = not req and parse_ffi_load(exp)
          local fbind = (not req and not fload) and parse_ffi_bind(exp, function(n) return m.ffi_libs[n] end)
          if req then
            local dep = resolve_require_mod(req)
            if dep then
              m.imports[v.tk] = dep
              if m.is_lua and not dep.is_lua and not dep.exported_to_lua then
                dep.exported_to_lua = true
                local TI_ANY_MOD = { t = TC.ANY, str = "any" }
                add_mod_state(dep, "__export_dyn", TI_ANY_MOD, nil)
                dep.state_vars["__export_dyn"] = { ti = TI_ANY_MOD, id = nil }
              end
            end
          elseif fload then
            m.ffi_libs[v.tk] = fload
          elseif fbind then
            m.ffi_fns[v.tk] = fbind
          else
            local c = eval_const(exp)
            local reassigned = false
            for _, st2 in ipairs(m.ast) do
              if (st2.kind == "local_function" or st2.kind == "global_function" or st2.kind == "record_function")
                 and var_assigned_in_fn(st2, v.tk) then
                reassigned = true; break
              elseif st2.kind == "assignment" then
                for _, lv in ipairs(st2.vars or {}) do
                  if lv.kind == "variable" and lv.tk == v.tk then reassigned = true; break end
                end
              end
            end
            if c ~= nil and not reassigned then
              m.consts[v.tk] = { val = c, ti = type_of(v) }
            else
              local vti, vid = type_of(v)
              add_mod_state(m, v.tk, vti, vid)
              m.state_vars[v.tk] = { ti = vti, id = vid }
              m.init_stmts[#m.init_stmts + 1] = { kind = "init_local", var = v, exp = exp, ti = vti, id = vid }
            end
          end
        end
      elseif k == "assignment" then
        -- Record constant module table field exports (e.g. `M.SCALE = 2`) and skip emitting init for them.
        local has_nonconst = false
        for j, lv in ipairs(st.vars or {}) do
          if not m.is_lua and lv.kind == "op" and lv.op.op == "." and lv.e1.kind == "variable" then
            local rhs = st.exps and st.exps[j]
            local c = eval_const(rhs)
            local fbind = (c == nil) and parse_ffi_bind(rhs, function(n) return m.ffi_libs[n] end)
            if c ~= nil then
              m.export_consts[lv.e1.tk] = m.export_consts[lv.e1.tk] or {}
              m.export_consts[lv.e1.tk][lv.e2.tk] = { val = c, ti = type_of(rhs) }
            elseif fbind then
              m.export_ffi[lv.e1.tk] = m.export_ffi[lv.e1.tk] or {}
              m.export_ffi[lv.e1.tk][lv.e2.tk] = fbind
            else
              has_nonconst = true
              m.needs_state = true
            end
          else
            has_nonconst = true
          end
        end
        if has_nonconst then m.init_stmts[#m.init_stmts + 1] = st end
      elseif k == "return" then
        local e = st.exps and st.exps[1]
        if e and e.kind == "variable" then
          if m.fn_map[e.tk] then
            m.export_fn = m.fn_map[e.tk]
            if m == root_mod then entry_name = e.tk end
          elseif m.rec_by_name[e.tk] then
            m.export_var = e.tk
            m.export_rec_id = m.rec_by_name[e.tk]
            if m.export_consts[e.tk] then
              m.export_consts["__export"] = m.export_consts[e.tk]
            end
            if m.export_ffi[e.tk] then
              m.export_ffi["__export"] = m.export_ffi[e.tk]
            end
            -- Check if exported record has non-const fields requiring a runtime record instance.
            local ri = rec_cache[m.export_rec_id]
            local need_exp_obj = false
            for _, fname in ipairs(ri and ri.fields or {}) do
              if not (m.export_consts[e.tk] and m.export_consts[e.tk][fname])
                 and not (m.export_ffi[e.tk] and m.export_ffi[e.tk][fname]) then
                need_exp_obj = true; break
              end
            end
            if need_exp_obj or #m.init_stmts > 0 then
              -- Only allocate __export slot if there are non-const fields written by init_stmts.
              if need_exp_obj then add_mod_state(m, "__export", types[m.export_rec_id], m.export_rec_id) end
            end
          elseif m.state_vars[e.tk] then
            m.export_var = e.tk
            m.export_rec_id = m.state_vars[e.tk].id
          end
        end
      end
    end
    end
    end
  end

  -- Also ensure any .lua root chunk's inline require("tl_mod") marks `exported_to_lua`.
  if root_mod.is_lua then
    local TI_ANY_MOD = { t = TC.ANY, str = "any" }
    for _, rq in ipairs(scan_ast_requires(root_mod.ast)) do
      local dep = resolve_require_mod(rq)
      if dep and not dep.is_lua and not dep.exported_to_lua then
        dep.exported_to_lua = true
        add_mod_state(dep, "__export_dyn", TI_ANY_MOD, nil)
        dep.state_vars["__export_dyn"] = { ti = TI_ANY_MOD, id = nil }
      end
    end
  end

  cur_filename, bp, cur_mod_ref = root_mod.filename, root_mod.bp, root_mod
  rec_by_name, fn_map, fn_list, mod_consts = root_mod.rec_by_name, root_mod.fn_map, root_mod.fn_list, root_mod.consts

  -- Build transitive closure: iface_impls[iface_id] = sorted concrete rec_ids implementing iface_id.
  local iface_impls = {}
  local function add_impl(iid, rid)
    if not iid then return end
    local set = iface_impls[iid]
    if not set then set = {}; iface_impls[iid] = set end
    if set[rid] then return end
    set[rid] = true
    for _, sup_name in ipairs(iface_supers[iid] or {}) do
      add_impl(iface_by_name[sup_name], rid)
    end
  end
  for rid, iflist in pairs(rec_ifaces) do
    for _, iname in ipairs(iflist or {}) do
      add_impl(iface_by_name[iname], rid)
    end
  end
  for iid, set in pairs(iface_impls) do
    local list = {}
    for rid in pairs(set) do list[#list + 1] = rid end
    table.sort(list, function(a, b) return rec_cache[a].tbaa > rec_cache[b].tbaa end)
    iface_impls[iid] = list
  end

  if not entry_name and root_mod.fn_map.main then entry_name = "main" end
  if not entry_name then error("teal: module must return an entry function or define `local function main`", 0) end
  root_mod.fn_map[entry_name].hname = "main"

  -- Compute direct & transitive module-state dependencies for every function.
  -- Stateless functions keep `mod_params = {}` (zero hidden parameters!).
  local fn_callees = {}
  local TI_ANY_GLOBAL = { t = TC.ANY, str = "any" }
  local function mark_globals_used(target_fn)
    if not root_mod.use_globals then
      root_mod.use_globals = true
      add_mod_state(root_mod, "_G", TI_ANY_GLOBAL, nil)
      root_mod.state_vars["_G"] = { ti = TI_ANY_GLOBAL, id = nil }
    end
    if target_fn then target_fn.direct_mods[root_mod.mid] = true end
  end

  local function is_lua_global_name(m, local_shadow, name)
    if not name or local_shadow[name] then return false end
    if name == "_G" or name == "_ENV" then return true end
    if local_shadow["_ENV"] then return false end
    if m.state_vars[name] or m.fn_map[name] or m.consts[name] or m.imports[name]
       or m.ffi_libs[name] or m.ffi_fns[name] or LUA_BUILTINS[name] then
      return false
    end
    return true
  end

  for _, finfo in ipairs(all_fns) do
    local m = finfo.mod
    local callees = {}
    fn_callees[finfo] = callees
    local local_shadow = {}
    for _, a in ipairs(finfo.node.args or {}) do local_shadow[a.tk] = true end
    local function scan_expr(n)
      if not n or type(n) ~= "table" then return end
      local k = n.kind
      if k == "variable" then
        if not local_shadow[n.tk] and m.state_vars[n.tk] then
          finfo.direct_mods[m.mid] = true
        elseif not local_shadow[n.tk] and m.fn_map[n.tk] then
          callees[m.fn_map[n.tk]] = true
        elseif not local_shadow[n.tk] and m.imports[n.tk] then
          local dep = m.imports[n.tk]
          if dep.is_lua_dep or (m.is_lua and not dep.is_lua) then
            finfo.direct_mods[dep.mid] = true
          end
        elseif m.is_lua and is_lua_global_name(m, local_shadow, n.tk) then
          mark_globals_used(finfo)
        end
      elseif k == "op" then
        local op = n.op and n.op.op
        if op == "@funcall" then
          local rq = is_require_call(n)
          if rq then
            local dep = resolve_require_mod(rq)
            if dep then
              finfo.direct_mods[dep.mid] = true
              if m.is_lua and not dep.is_lua and not dep.exported_to_lua then
                dep.exported_to_lua = true
                add_mod_state(dep, "__export_dyn", TI_ANY_GLOBAL, nil)
                dep.state_vars["__export_dyn"] = { ti = TI_ANY_GLOBAL, id = nil }
              end
            end
            return
          end
          local fn_n = n.e1
          if fn_n.kind == "variable" and not local_shadow[fn_n.tk] and m.fn_map[fn_n.tk] then
            callees[m.fn_map[fn_n.tk]] = true
          elseif fn_n.kind == "op" and fn_n.op.op == "." and fn_n.e1.kind == "variable" then
            local imp = not local_shadow[fn_n.e1.tk] and m.imports[fn_n.e1.tk]
            if imp and imp.is_lua_dep then
              finfo.direct_mods[imp.mid] = true
            elseif imp and imp.export_rec_id and rec_methods[imp.export_rec_id] then
              local cm = rec_methods[imp.export_rec_id][fn_n.e2.tk]
              if cm then callees[cm] = true end
            elseif m.rec_by_name[fn_n.e1.tk] and rec_methods[m.rec_by_name[fn_n.e1.tk]] then
              local cm = rec_methods[m.rec_by_name[fn_n.e1.tk]][fn_n.e2.tk]
              if cm then callees[cm] = true end
            end
          elseif fn_n.kind == "op" and fn_n.op.op == ":" then
            local oti, rid = type_of(fn_n.e1)
            if rid and rec_methods[rid] and rec_methods[rid][fn_n.e2.tk] then
              callees[rec_methods[rid][fn_n.e2.tk]] = true
            end
          end
          scan_expr(fn_n)
          for _, a in ipairs(n.e2 or {}) do scan_expr(a) end
          return
        elseif op == "." and n.e1.kind == "variable" and not local_shadow[n.e1.tk] and m.imports[n.e1.tk] then
          local dep = m.imports[n.e1.tk]
          if dep.is_lua_dep or (m.is_lua and not dep.is_lua) then
            finfo.direct_mods[dep.mid] = true
          elseif dep.state_slots["__export"] ~= nil and not (dep.export_consts["__export"] and dep.export_consts["__export"][n.e2.tk]) then
            finfo.direct_mods[dep.mid] = true
          end
        end
        scan_expr(n.e1); scan_expr(n.e2)
      elseif k == "paren" then
        scan_expr(n.e1)
      elseif k == "literal_table" then
        for _, it in ipairs(n) do scan_expr(it.key); scan_expr(it.value) end
      elseif k == "function" then
        local saved = {}
        for _, a in ipairs(n.args or {}) do saved[a.tk] = local_shadow[a.tk]; local_shadow[a.tk] = true end
        local function scan_inner(ss)
          for _, s in ipairs(ss or {}) do
            if s.kind == "local_declaration" then
              for _, e in ipairs(s.exps or {}) do scan_expr(e) end
              for _, v in ipairs(s.vars or {}) do local_shadow[v.tk] = true end
            elseif s.kind == "assignment" then
              for _, e in ipairs(s.exps or {}) do scan_expr(e) end
              for _, v in ipairs(s.vars or {}) do scan_expr(v) end
            elseif s.kind == "if" then
              for _, b in ipairs(s.if_blocks or {}) do scan_expr(b.exp); scan_inner(b.body) end
            elseif s.kind == "fornum" then
              scan_expr(s.from); scan_expr(s.to); scan_expr(s.step)
              local prev = local_shadow[s.var.tk]; local_shadow[s.var.tk] = true
              scan_inner(s.body); local_shadow[s.var.tk] = prev
            elseif s.kind == "forin" then
              for _, e in ipairs(s.exps or {}) do scan_expr(e) end
              local prev = {}
              for _, v in ipairs(s.vars or {}) do prev[v.tk] = local_shadow[v.tk]; local_shadow[v.tk] = true end
              scan_inner(s.body)
              for _, v in ipairs(s.vars or {}) do local_shadow[v.tk] = prev[v.tk] end
            elseif s.kind == "while" or s.kind == "repeat" or s.kind == "do" then
              scan_expr(s.exp); scan_inner(s.body)
            elseif s.kind == "return" then
              for _, e in ipairs(s.exps or {}) do scan_expr(e) end
            elseif s.kind == "local_function" then
              local_shadow[s.name.tk] = true
              scan_expr(s)
            else
              scan_expr(s)
            end
          end
        end
        scan_inner(n.body)
        for _, a in ipairs(n.args or {}) do local_shadow[a.tk] = saved[a.tk] end
      end
    end
    local function scan_stmts(ss)
      local saved = {}
      for _, s in ipairs(ss or {}) do
        if s.kind == "local_declaration" then
          for _, e in ipairs(s.exps or {}) do scan_expr(e) end
          for _, v in ipairs(s.vars or {}) do saved[v.tk] = saved[v.tk] or local_shadow[v.tk] or false; local_shadow[v.tk] = true end
        elseif s.kind == "local_function" then
          saved[s.name.tk] = saved[s.name.tk] or local_shadow[s.name.tk] or false
          local_shadow[s.name.tk] = true
          scan_expr(s)
        elseif s.kind == "assignment" then
          for _, e in ipairs(s.exps or {}) do scan_expr(e) end
          for _, v in ipairs(s.vars or {}) do scan_expr(v) end
        elseif s.kind == "if" then
          for _, b in ipairs(s.if_blocks or {}) do scan_expr(b.exp); scan_stmts(b.body) end
        elseif s.kind == "fornum" then
          scan_expr(s.from); scan_expr(s.to); scan_expr(s.step)
          local prev = local_shadow[s.var.tk]; local_shadow[s.var.tk] = true
          scan_stmts(s.body); local_shadow[s.var.tk] = prev
        elseif s.kind == "forin" then
          for _, e in ipairs(s.exps or {}) do scan_expr(e) end
          local prev = {}
          for _, v in ipairs(s.vars or {}) do prev[v.tk] = local_shadow[v.tk]; local_shadow[v.tk] = true end
          scan_stmts(s.body)
          for _, v in ipairs(s.vars or {}) do local_shadow[v.tk] = prev[v.tk] end
        elseif s.kind == "while" or s.kind == "repeat" or s.kind == "do" then
          scan_expr(s.exp); scan_stmts(s.body)
        elseif s.kind == "return" then
          for _, e in ipairs(s.exps or {}) do scan_expr(e) end
        else
          scan_expr(s)
        end
      end
      for k, v in pairs(saved) do local_shadow[k] = v or nil end
    end
    scan_stmts(finfo.node.body)
  end
  -- Also scan top-level init_stmts in .lua modules so top-level `x = 1` / `_G.x = 1` activates lazy `_G`.
  for _, m in ipairs(mod_list) do
    if m.is_lua and #m.init_stmts > 0 then
      local local_shadow = {}
      local function scan_ie(n)
        if not n or type(n) ~= "table" then return end
        local k = n.kind
        if k == "variable" then
          if is_lua_global_name(m, local_shadow, n.tk) then
            mark_globals_used(nil)
            m.init_uses_globals = true
          end
        elseif k == "op" then
          if n.op and n.op.op == "@funcall" then
            scan_ie(n.e1)
            for _, a in ipairs(n.e2 or {}) do scan_ie(a) end
          else
            scan_ie(n.e1); scan_ie(n.e2)
          end
        elseif k == "paren" then
          scan_ie(n.e1)
        elseif k == "literal_table" then
          for _, it in ipairs(n) do scan_ie(it.key); scan_ie(it.value) end
        elseif k == "function" or k == "record_function" then
          local saved = {}
          for _, a in ipairs(n.args or {}) do saved[a.tk] = local_shadow[a.tk]; local_shadow[a.tk] = true end
          for _, s in ipairs(n.body or {}) do scan_ie(s) end
          for _, a in ipairs(n.args or {}) do local_shadow[a.tk] = saved[a.tk] end
        elseif k == "local_declaration" then
          for _, e in ipairs(n.exps or {}) do scan_ie(e) end
          for _, v in ipairs(n.vars or {}) do local_shadow[v.tk] = true end
        elseif k == "assignment" then
          for _, e in ipairs(n.exps or {}) do scan_ie(e) end
          for _, v in ipairs(n.vars or {}) do scan_ie(v) end
        elseif k == "if" then
          for _, b in ipairs(n.if_blocks or {}) do scan_ie(b.exp); for _, bs in ipairs(b.body or {}) do scan_ie(bs) end end
        elseif k == "fornum" then
          scan_ie(n.from); scan_ie(n.to); scan_ie(n.step)
          local prev = local_shadow[n.var.tk]; local_shadow[n.var.tk] = true
          for _, bs in ipairs(n.body or {}) do scan_ie(bs) end
          local_shadow[n.var.tk] = prev
        elseif k == "forin" then
          for _, e in ipairs(n.exps or {}) do scan_ie(e) end
          local prev = {}
          for _, v in ipairs(n.vars or {}) do prev[v.tk] = local_shadow[v.tk]; local_shadow[v.tk] = true end
          for _, bs in ipairs(n.body or {}) do scan_ie(bs) end
          for _, v in ipairs(n.vars or {}) do local_shadow[v.tk] = prev[v.tk] end
        elseif k == "while" or k == "repeat" or k == "do" then
          scan_ie(n.exp); for _, bs in ipairs(n.body or {}) do scan_ie(bs) end
        elseif k == "return" then
          for _, e in ipairs(n.exps or {}) do scan_ie(e) end
        elseif k == "init_local" then
          scan_ie(n.exp)
        end
      end
      for _, s in ipairs(m.init_stmts) do scan_ie(s) end
    end
  end
  local mod_changed = true
  while mod_changed do
    mod_changed = false
    for _, finfo in ipairs(all_fns) do
      for callee in pairs(fn_callees[finfo] or {}) do
        for mid in pairs(callee.direct_mods) do
          if not finfo.direct_mods[mid] then
            finfo.direct_mods[mid] = true
            mod_changed = true
          end
        end
      end
    end
  end
  for _, finfo in ipairs(all_fns) do
    local list = {}
    for mid in pairs(finfo.direct_mods) do
      if mod_list[mid].needs_state then list[#list + 1] = mid end
    end
    table.sort(list)
    finfo.mod_params = (finfo.hname == "main") and {} or list
  end

  local wrapper_cache, va_cache, gen_cache, next_clo_id = {}, {}, {}, 0

  -- Whole-program eligibility analysis for flat {PrimRec} SoA arrays over contiguous RAW buffers.
  do
    local cand = {}
    for rid, ri in pairs(rec_cache) do
      local ok = not ri.is_tuple and not cstruct_info[rid] and not rec_typeargs[rid]
                 and (not rec_ifaces[rid] or #rec_ifaces[rid] == 0)
                 and ri.fields and #ri.fields >= 1
      if ok and rec_methods[rid] then
        for mname, minfo in pairs(rec_methods[rid]) do
          if minfo.is_method or mname:sub(1, 2) == "__" then ok = false; break end
        end
      end
      if ok then
        for _, fname in ipairs(ri.fields) do
          local ftc = tclass(ri.field_types[fname])
          if ftc ~= "float" and ftc ~= "int" and ftc ~= "bool" then ok = false; break end
        end
      end
      if ok then cand[rid] = true end
    end

    local function cand_arr_id(ti)
      if not (ti and ti.t == TC.ARRAY and not ti._elem_ti) then return nil end
      local _, eid = resolve(ti.elements)
      return eid and cand[eid] and eid or nil
    end

    local function cand_rec_id(ti)
      if not (ti and ti.t == TC.RECORD) then return nil end
      for rid, ri in pairs(rec_cache) do
        if cand[rid] and types[rid] == ti then return rid end
      end
      return nil
    end

    local function fn_mutates_arr(stmts, aname)
      local function scan(ss)
        for _, st in ipairs(ss or {}) do
          local k = st.kind
          if k == "assignment" then
            for _, v in ipairs(st.vars or {}) do
              if v.kind == "variable" and v.tk == aname then return true end
              if v.kind == "op" and v.op.op == "@index" and v.e1.kind == "variable" and v.e1.tk == aname then
                return true
              end
            end
          elseif k == "if" then
            for _, b in ipairs(st.if_blocks or {}) do if scan(b.body) then return true end end
          elseif k == "fornum" or k == "forin" or k == "while" or k == "repeat" or k == "do" then
            if scan(st.body) then return true end
          end
        end
        return false
      end
      return scan(stmts)
    end

    local function check_stmts(stmts, view_vars, inside_clo)
      local function check_expr(n, is_dot_base, is_assign_lhs, is_view_init)
        if not n or type(n) ~= "table" then return end
        local k = n.kind
        if k == "paren" then check_expr(n.e1, is_dot_base, is_assign_lhs, is_view_init); return end
        if k == "variable" then
          local rid = view_vars[n.tk]
          if rid and (inside_clo or is_assign_lhs or not is_dot_base) then
            cand[rid] = nil
          end
          return
        end
        if k == "function" then
          check_stmts(n.body, view_vars, true)
          return
        end
        if k == "literal_table" then
          for _, it in ipairs(n) do
            check_expr(it.key, false, false, false)
            check_expr(it.value, false, false, false)
          end
          return
        end
        if k == "op" then
          local op = n.op and n.op.op
          if op == "." then
            check_expr(n.e1, true, false, false)
            return
          elseif op == "@index" then
            local rid = cand_arr_id(type_of(n.e1))
            if rid and not is_dot_base and not is_assign_lhs and not is_view_init then
              cand[rid] = nil
            end
            check_expr(n.e1, false, false, false)
            check_expr(n.e2, false, false, false)
            return
          elseif op == "as" then
            local rid = cand_arr_id(type_of(n.e1)) or cand_rec_id(type_of(n.e1))
            local target = type_of(n)
            if rid and target and (target.t == TC.ANY or target.t == TC.UNION) then
              cand[rid] = nil
            end
            check_expr(n.e1, false, false, false)
            return
          elseif op == "@funcall" then
            local f = n.e1
            local forbid = false
            if f.kind == "variable" then
              local fn = f.tk
              if fn == "tostring" or fn == "print" or fn == "pcall" or fn == "error" then
                forbid = true
              elseif fn_map[fn] and fn_map[fn].is_generic then
                forbid = true
              end
            elseif f.kind == "op" and f.op.op == "." and f.e1.kind == "variable" then
              local pkg, mn = f.e1.tk, f.e2.tk
              if (pkg == "table" and mn ~= "create") or pkg == "ffi" then forbid = true end
              local imp = cur_mod_ref and cur_mod_ref.imports and cur_mod_ref.imports[pkg]
              if imp and imp.is_lua_dep then forbid = true end
            end
            if forbid then
              for _, a in ipairs(n.e2 or {}) do
                local rid = cand_arr_id(type_of(a))
                if rid then cand[rid] = nil end
              end
            end
            check_expr(f, false, false, false)
            for _, a in ipairs(n.e2 or {}) do check_expr(a, false, false, false) end
            return
          end
          check_expr(n.e1, false, false, false)
          check_expr(n.e2, false, false, false)
        end
      end

      for _, st in ipairs(stmts or {}) do
        local k = st.kind
        if k == "local_declaration" then
          local vars, exps = st.vars or {}, st.exps or {}
          local next_views = view_vars
          for j, v in ipairs(vars) do
            local e = exps[j]
            while e and e.kind == "paren" do e = e.e1 end
            local rid = (not inside_clo) and e and e.kind == "op" and e.op.op == "@index"
              and cand_arr_id(type_of(e.e1)) or nil
            if rid then
              if e.e1.kind == "variable" and fn_mutates_arr(stmts, e.e1.tk) then
                cand[rid] = nil
              end
              if next_views == view_vars then
                next_views = {}
                for vn, vr in pairs(view_vars) do next_views[vn] = vr end
              end
              next_views[v.tk] = rid
              check_expr(e, false, false, true)
            else
              check_expr(e, false, false, false)
            end
          end
          view_vars = next_views
        elseif k == "assignment" then
          for _, v in ipairs(st.vars or {}) do
            if v.kind == "variable" and view_vars[v.tk] then cand[view_vars[v.tk]] = nil end
            check_expr(v, false, true, false)
          end
          for _, e in ipairs(st.exps or {}) do check_expr(e, false, false, false) end
        elseif k == "if" then
          for _, b in ipairs(st.if_blocks or {}) do
            check_expr(b.exp, false, false, false)
            check_stmts(b.body, view_vars, inside_clo)
          end
        elseif k == "fornum" then
          check_expr(st.from, false, false, false)
          check_expr(st.to, false, false, false)
          check_expr(st.step, false, false, false)
          check_stmts(st.body, view_vars, inside_clo)
        elseif k == "forin" then
          local call = st.exps and st.exps[1]
          local next_views = view_vars
          if call and call.kind == "op" and call.op.op == "@funcall"
             and call.e1.kind == "variable" and call.e1.tk == "ipairs" then
            local rid = cand_arr_id(type_of(call.e2 and call.e2[1]))
            local vv = st.vars and st.vars[2]
            if rid and vv and vv.tk ~= "_" then
              if call.e2[1].kind == "variable" and fn_mutates_arr(st.body, call.e2[1].tk) then
                cand[rid] = nil
              end
              next_views = {}
              for vn, vr in pairs(view_vars) do next_views[vn] = vr end
              next_views[vv.tk] = rid
            end
          else
            for _, e in ipairs(st.exps or {}) do check_expr(e, false, false, false) end
          end
          check_stmts(st.body, next_views, inside_clo)
        elseif k == "while" or k == "repeat" or k == "do" then
          check_expr(st.exp, false, false, false)
          check_stmts(st.body, view_vars, inside_clo)
        elseif k == "return" then
          for _, e in ipairs(st.exps or {}) do check_expr(e, false, false, false) end
        elseif k == "local_function" or k == "record_function" then
          check_stmts(st.body, {}, false)
        elseif k == "op" and st.op.op == "@funcall" then
          check_expr(st, false, false, false)
        end
      end
    end

    if next(cand) then
      for _, m in ipairs(mod_list) do
        local saved_cf, saved_bp, saved_fm, saved_cm = cur_filename, bp, fn_map, cur_mod_ref
        cur_filename, bp, fn_map, cur_mod_ref = m.filename, m.bp, m.fn_map, m
        if m.exported_to_lua then
          local function disqual_ti(ti)
            local rid = cand_arr_id(ti) or cand_rec_id(ti)
            if rid then cand[rid] = nil end
          end
          local function disqual_fn(fe)
            if not fe or not fe.node then return end
            for _, a in ipairs(fe.node.args or {}) do disqual_ti(type_of(a)) end
            for _, rt in ipairs(fe.ret_types or {}) do disqual_ti(rt) end
          end
          if m.export_fn then disqual_fn(m.export_fn) end
          if m.export_rec_id and rec_methods[m.export_rec_id] then
            for _, mfe in pairs(rec_methods[m.export_rec_id]) do disqual_fn(mfe) end
          end
        end
        for _, st in ipairs(m.ast) do
          if st.kind == "local_function" or st.kind == "record_function" then
            check_stmts(st.body, {}, false)
          end
        end
        cur_filename, bp, fn_map, cur_mod_ref = saved_cf, saved_bp, saved_fm, saved_cm
      end
    end

    for rid in pairs(cand) do
      local ri = rec_cache[rid]
      local ctypes, szs, is_bool = {}, {}, {}
      for _, fname in ipairs(ri.fields) do
        local ftc = tclass(ri.field_types[fname])
        if ftc == "float" then ctypes[fname], szs[fname] = "f64", 8
        elseif ftc == "int" then ctypes[fname], szs[fname] = "i32", 4
        else ctypes[fname], szs[fname], is_bool[fname] = "u8", 1, true end
      end
      flat_recs[rid] = { rid = rid, ri = ri, tbaa = alloc_tbaa(),
                         fields = ri.fields, slots = ri.slots,
                         ctypes = ctypes, szs = szs, is_bool = is_bool }
    end
  end
  local TI_INT  = { t = TC.INTEGER, str = "integer" }
  local TI_NUM  = { t = TC.NUMBER, str = "number" }
  local TI_BOOL = { t = TC.BOOLEAN, str = "boolean" }
  local TI_STR  = { t = TC.STRING, str = "string" }
  local TI_NIL  = { t = TC.NIL, str = "nil" }
  local TI_ANY  = { t = TC.ANY, str = "any" }
  local function get_streq_helper() return lib.get_streq_helper(lib_ctx) end
  local function get_push_helper(sp) return lib.get_push_helper(lib_ctx, sp) end
  local function get_map_helpers(m_ti)
    local k_ti = m_ti and (m_ti._key_ti or resolve(m_ti.keys))
    local v_ti = m_ti and (m_ti._val_ti or resolve(m_ti.values))
    return lib.get_map_helpers(lib_ctx, map_key_spec(k_ti), map_val_spec(v_ti))
  end

  local function is_map_index_node(n)
    if not n then return false end
    while n.kind == "paren" do n = n.e1 end
    if n.kind ~= "op" or n.op.op ~= "@index" then return false end
    local ti = type_of(n.e1)
    return ti ~= nil and ti.t == TC.MAP
  end

  -- Closure capture analysis: returns (free_list, assigned_set) of outer locals referenced by `fn_node`.
  local function analyze_captures(fn_node, outer_set)
    local free_list, free_seen, assigned = {}, {}, {}
    local own = {}
    for _, a in ipairs(fn_node.args or {}) do own[a.tk] = true end
    local function mark_use(name)
      if not own[name] and outer_set[name] and not free_seen[name] then
        free_seen[name] = true
        free_list[#free_list + 1] = name
      elseif cur_mod_ref and cur_mod_ref.is_lua and not own[name] and not own["_ENV"] and outer_set["_ENV"]
             and not cur_mod_ref.state_vars[name] and not cur_mod_ref.fn_map[name]
             and not cur_mod_ref.consts[name] and not cur_mod_ref.imports[name]
             and not cur_mod_ref.ffi_libs[name] and not cur_mod_ref.ffi_fns[name]
             and not LUA_BUILTINS[name] then
        if not free_seen["_ENV"] then
          free_seen["_ENV"] = true
          free_list[#free_list + 1] = "_ENV"
        end
      end
    end
    local function mark_assign(name)
      if not own[name] and outer_set[name] then
        mark_use(name)
        assigned[name] = true
      elseif cur_mod_ref and cur_mod_ref.is_lua and not own[name] and not own["_ENV"] and outer_set["_ENV"]
             and not cur_mod_ref.state_vars[name] and not cur_mod_ref.fn_map[name]
             and not cur_mod_ref.consts[name] and not cur_mod_ref.imports[name]
             and not cur_mod_ref.ffi_libs[name] and not cur_mod_ref.ffi_fns[name]
             and not LUA_BUILTINS[name] then
        if not free_seen["_ENV"] then
          free_seen["_ENV"] = true
          free_list[#free_list + 1] = "_ENV"
        end
      end
    end
    local scan_s, scan_e
    scan_e = function(n)
      if not n or type(n) ~= "table" then return end
      local k = n.kind
      if k == "variable" then mark_use(n.tk)
      elseif k == "paren" then scan_e(n.e1)
      elseif k == "op" then
        if n.op.op == "@funcall" then
          scan_e(n.e1)
          for _, a in ipairs(n.e2 or {}) do scan_e(a) end
        else
          scan_e(n.e1); scan_e(n.e2)
        end
      elseif k == "literal_table" then
        for _, it in ipairs(n) do scan_e(it.key); scan_e(it.value) end
      elseif k == "function" then
        local saved = {}
        for _, a in ipairs(n.args or {}) do saved[a.tk] = own[a.tk]; own[a.tk] = true end
        scan_s(n.body)
        for _, a in ipairs(n.args or {}) do own[a.tk] = saved[a.tk] end
      end
    end
    scan_s = function(ss)
      local saved = {}
      for _, s in ipairs(ss or {}) do
        local k = s.kind
        if k == "local_declaration" then
          for _, e in ipairs(s.exps or {}) do scan_e(e) end
          for _, v in ipairs(s.vars or {}) do saved[v.tk] = saved[v.tk] or own[v.tk] or false; own[v.tk] = true end
        elseif k == "local_function" then
          saved[s.name.tk] = saved[s.name.tk] or own[s.name.tk] or false
          own[s.name.tk] = true
          local fs = {}
          for _, a in ipairs(s.args or {}) do fs[a.tk] = own[a.tk]; own[a.tk] = true end
          scan_s(s.body)
          for _, a in ipairs(s.args or {}) do own[a.tk] = fs[a.tk] end
        elseif k == "assignment" then
          for _, e in ipairs(s.exps or {}) do scan_e(e) end
          for _, v in ipairs(s.vars or {}) do
            if v.kind == "variable" then mark_assign(v.tk) else scan_e(v) end
          end
        elseif k == "if" then
          for _, b in ipairs(s.if_blocks or {}) do scan_e(b.exp); scan_s(b.body) end
        elseif k == "fornum" then
          scan_e(s.from); scan_e(s.to); scan_e(s.step)
          local prev = own[s.var.tk]; own[s.var.tk] = true
          scan_s(s.body); own[s.var.tk] = prev
        elseif k == "forin" then
          for _, e in ipairs(s.exps or {}) do scan_e(e) end
          local prev = {}
          for _, v in ipairs(s.vars or {}) do prev[v.tk] = own[v.tk]; own[v.tk] = true end
          scan_s(s.body)
          for _, v in ipairs(s.vars or {}) do own[v.tk] = prev[v.tk] end
        elseif k == "while" or k == "repeat" or k == "do" then
          scan_e(s.exp); scan_s(s.body)
        elseif k == "return" then
          for _, e in ipairs(s.exps or {}) do scan_e(e) end
        else
          scan_e(s)
        end
      end
      for k, v in pairs(saved) do own[k] = v or nil end
    end
    scan_s(fn_node.body)
    return free_list, assigned
  end

  -- Mark locals declared in `stmts` (or `init_set`) that are captured by a nested closure AND mutated.
  local function find_boxed_vars(stmts, outer_set)
    local boxed, captured = {}, {}
    local function visit_e(n)
      if not n or type(n) ~= "table" then return end
      if n.kind == "function" then
        local fl, asg = analyze_captures(n, outer_set)
        for _, v in ipairs(fl) do captured[v] = true end
        for v in pairs(asg) do boxed[v] = true end
      elseif n.kind == "paren" then visit_e(n.e1)
      elseif n.kind == "op" then
        if n.op.op == "@funcall" then
          visit_e(n.e1); for _, a in ipairs(n.e2 or {}) do visit_e(a) end
        else visit_e(n.e1); visit_e(n.e2) end
      elseif n.kind == "literal_table" then
        for _, it in ipairs(n) do visit_e(it.key); visit_e(it.value) end
      end
    end
    local function visit_s(ss)
      for _, s in ipairs(ss or {}) do
        if s.kind == "local_function" then
          local fl, asg = analyze_captures(s, outer_set)
          for _, v in ipairs(fl) do captured[v] = true end
          for v in pairs(asg) do boxed[v] = true end
        elseif s.kind == "local_declaration" then
          for _, e in ipairs(s.exps or {}) do visit_e(e) end
        elseif s.kind == "assignment" then
          for _, e in ipairs(s.exps or {}) do visit_e(e) end
          for _, v in ipairs(s.vars or {}) do visit_e(v) end
        elseif s.kind == "if" then
          for _, b in ipairs(s.if_blocks or {}) do visit_e(b.exp); visit_s(b.body) end
        elseif s.kind == "fornum" then
          visit_e(s.from); visit_e(s.to); visit_e(s.step); visit_s(s.body)
        elseif s.kind == "forin" then
          for _, e in ipairs(s.exps or {}) do visit_e(e) end; visit_s(s.body)
        elseif s.kind == "while" or s.kind == "repeat" or s.kind == "do" then
          visit_e(s.exp); visit_s(s.body)
        elseif s.kind == "return" then
          for _, e in ipairs(s.exps or {}) do visit_e(e) end
        else visit_e(s) end
      end
    end
    visit_s(stmts)
    local out = {}
    for v in pairs(captured) do
      if boxed[v] or var_assigned_in_stmts(stmts, v) then out[v] = true end
    end
    return out
  end

  -- Generate a uniform `(env, argv)` adapter for slot 2 of the 3-word closure header.
  local function make_dyn_adapter(dname, target_hname, fixed_argc, is_dyn_va, nrets, has_env, mod_params, param_tcs)
    if wrapper_cache[dname] then return dname end
    wrapper_cache[dname] = true
    local dbody, cargs = {}, {}
    local tmp_n = 0
    local function dtmp() tmp_n = tmp_n + 1; return "_d" .. tmp_n end
    local function demit(st) dbody[#dbody + 1] = st end
    local function dnested(fn)
      local saved = dbody
      local sub = {}
      dbody = sub
      fn()
      dbody = saved
      return sub
    end
    if has_env then
      cargs[1] = "_env"
    elseif mod_params then
      for k, mid in ipairs(mod_params) do
        local mv = "_m" .. mid
        demit { "load", mv, "_env", CLO_HDR + k - 1, inputs = { _env = { tag = hir.TABLE } } }
        cargs[#cargs + 1] = mv
      end
    end
    local ln, buf = "_ln", "_buf"
    if fixed_argc > 0 then
      demit { "load", ln, "_argv", LEN, inputs = { _argv = { tag = hir.GROW } } }
      demit { "load", buf, "_argv", GROW_BUF, kind = hir.ARRAY, inputs = { _argv = { tag = hir.GROW } } }
      for j = 1, fixed_argc do
        local p, c = "p" .. j, dtmp()
        demit { "bin", "lt", c, j - 1, ln, inputs = { [ln] = { tag = hir.INT } } }
        demit { "if", c,
          { { "load", p, buf, j - 1, inputs = { [buf] = { tag = hir.ARRAY } } } },
          { { "const", p, alu.NIL } },
          inputs = { [c] = { tag = hir.INT } } }
        local tc = param_tcs and param_tcs[j]
        if tc == "int" or tc == "float" or tc == "bool" or tc == "string" then
          p = dyn.emit_boundary_coerce(lib_ctx, demit, dnested, dtmp, p, tc)
        end
        cargs[#cargs + 1] = p
      end
    end
    if is_dyn_va then
      local va = "_va"
      demit { "call", va, dyn.get_slice_argv_helper(lib_ctx), { "_argv", fixed_argc }, kind = hir.GROW }
      cargs[#cargs + 1] = va
    end
    local nr_max = nrets or 1
    local rsc = {}
    if nr_max > 1 then
      local rs = {}
      for j = 1, nr_max do rs[j] = "_r" .. j; rsc[j] = false end
      local nr = "_nr"
      demit { "mcall", nr, rs, target_hname, cargs }
      local function emit_ret_n(k)
        if k <= 1 then
          demit { "ret", rs[1] }
          return
        end
        local c = dtmp()
        local sub = {}
        for j = 1, k do sub[j] = rs[j] end
        local else_b = dnested(function() emit_ret_n(k - 1) end)
        demit { "bin", "le", c, k, nr, inputs = { [nr] = { tag = hir.INT } } }
        demit { "if", c, { { "mret", sub } }, else_b, inputs = { [c] = { tag = hir.INT } } }
      end
      emit_ret_n(nr_max)
    else
      demit { "call", "_r", target_hname, cargs }
      demit { "ret", "_r" }
      rsc[1] = false
    end
    prog[dname] = { params = { "_env", "_argv" }, body = dbody, scalar_params = {},
                    returns_scalar = false, returns_scalars = rsc, expanded = true }
    order[#order + 1] = dname
    return dname
  end

  local function fn_param_tcs(finfo)
    if not finfo.mod or finfo.mod.is_lua then return nil, false end
    local saved_cf, saved_bp = cur_filename, bp
    cur_filename, bp = finfo.mod.filename, finfo.mod.bp
    local tcs, needs_coerce = {}, false
    for k, a in ipairs(finfo.node.args or {}) do
      if a.tk == "..." then break end
      local pti
      if k == 1 and finfo.is_method and finfo.owner_id then pti = resolve(finfo.owner_id)
      else pti = type_of(a) end
      local tc = tclass(pti)
      tcs[k] = tc
      if tc == "int" or tc == "float" or tc == "bool" or tc == "string" then needs_coerce = true end
    end
    cur_filename, bp = saved_cf, saved_bp
    return tcs, needs_coerce
  end

  -- Lazy wrappers for escaping top-level/module functions: direct `_clo` (slot 0) and `_dyn` (slot 2).
  local function get_fn_wrapper(finfo)
    local wname = finfo.hname .. "__clo"
    local dname = wname .. "__dyn"
    local param_tcs, needs_coerce = fn_param_tcs(finfo)
    finfo._needs_dyn_coerce = needs_coerce
    if wrapper_cache[wname] then return wname, dname end
    wrapper_cache[wname] = true
    local rsc = {}
    if finfo.nrets > 1 then
      for j = 1, finfo.nrets do rsc[j] = finfo.ret_scalars and finfo.ret_scalars[j] or false end
    else
      rsc[1] = finfo.returns_scalar
    end
    if not finfo.is_dyn_vararg then
      local wbody, wparams, wargs, sp = {}, { "_env" }, {}, {}
      for k, mid in ipairs(finfo.mod_params) do
        local mv = "_m" .. mid
        wbody[#wbody + 1] = { "load", mv, "_env", CLO_HDR + k - 1, inputs = { _env = { tag = hir.TABLE } } }
        wargs[#wargs + 1] = mv
      end
      for k, a in ipairs(finfo.node.args or {}) do
        local p = "p" .. k
        wparams[#wparams + 1] = p
        wargs[#wargs + 1] = p
        local pti
        if k == 1 and finfo.is_method and finfo.owner_id then pti = resolve(finfo.owner_id)
        else pti = type_of(a) end
        if is_scalar(pti) then sp[k + 1] = true end
      end
      if finfo.nrets > 1 then
        local rs = {}
        for j = 1, finfo.nrets do rs[j] = "_r" .. j end
        wbody[#wbody + 1] = { "mcall", nil, rs, finfo.hname, wargs }
        wbody[#wbody + 1] = { "mret", rs }
      else
        wbody[#wbody + 1] = { "call", "_r", finfo.hname, wargs, kind = finfo.ret_kind }
        wbody[#wbody + 1] = { "ret", "_r" }
      end
      prog[wname] = { params = wparams, body = wbody, scalar_params = sp,
                      returns_scalar = finfo.returns_scalar, returns_scalars = finfo.ret_scalars,
                      expanded = true }
      order[#order + 1] = wname
    end
    make_dyn_adapter(dname, finfo.hname, finfo.fixed_argc, finfo.is_dyn_vararg, finfo.nrets, false, finfo.mod_params, param_tcs)
    return finfo.is_dyn_vararg and dname or wname, dname
  end

  local compile_fn
  local function rep_key(ti)
    local tc = tclass(ti)
    if tc == "float" then return "f64" end
    if tc == "int" then return "i32" end
    if tc == "bool" then return "bool" end
    return "val"
  end

  local function parse_typearg_str(s, cur_m)
    s = s and s:match("^%s*(.-)%s*$") or ""
    if s == "number" then return TI_NUM, nil end
    if s == "integer" then return TI_INT, nil end
    if s == "boolean" then return TI_BOOL, nil end
    if s == "string" then return TI_STR, nil end
    if s == "nil" then return TI_NIL, nil end
    if s:sub(1, 1) == "{" and s:sub(-1) == "}" then
      local eti, eid = parse_typearg_str(s:sub(2, -2), cur_m)
      return { t = TC.ARRAY, _elem_ti = eti, _elem_id = eid, str = s }, nil
    end
    local rid = cur_m and cur_m.rec_by_name[s]
    if rid then return types[rid], rid end
    local iid = (cur_m and cur_m.iface_by_name[s]) or iface_by_name[s]
    if iid then return types[iid], iid end
    return TI_ANY, nil
  end

  local function split_generic_args(raw_str)
    local inner = raw_str and raw_str:match("<(.+)>$")
    if not inner then return nil end
    local out, depth, start = {}, 0, 1
    for i = 1, #inner do
      local ch = inner:sub(i, i)
      if ch == "<" or ch == "{" or ch == "(" then depth = depth + 1
      elseif ch == ">" or ch == "}" or ch == ")" then depth = depth - 1
      elseif ch == "," and depth == 0 then
        out[#out + 1] = inner:sub(start, i - 1)
        start = i + 1
      end
    end
    out[#out + 1] = inner:sub(start)
    return out
  end

  local function unify_type(pti, ati, out)
    if not (pti and ati) then return end
    if pti.t == TC.TYPEVAR and pti.str and not out[pti.str] then
      out[pti.str] = ati
      return
    end
    if pti.t == TC.ARRAY and ati.t == TC.ARRAY then
      unify_type(pti._elem_ti or resolve(pti.elements), ati._elem_ti or resolve(ati.elements), out)
    elseif pti.t == TC.MAP and ati.t == TC.MAP then
      unify_type(pti._key_ti or resolve(pti.keys), ati._key_ti or resolve(ati.keys), out)
      unify_type(pti._val_ti or resolve(pti.values), ati._val_ti or resolve(ati.values), out)
    elseif pti.t == TC.FUNCTION and ati.t == TC.FUNCTION then
      local function id_of(e) return type(e) == "table" and e[1] or e end
      local pa, aa = pti.args and (pti.args.tuple or pti.args) or {}, ati.args and (ati.args.tuple or ati.args) or {}
      for j = 1, math.min(#pa, #aa) do unify_type(resolve(id_of(pa[j])), resolve(id_of(aa[j])), out) end
      local pr, ar = pti.rets and (pti.rets.tuple or pti.rets) or {}, ati.rets and (ati.rets.tuple or ati.rets) or {}
      for j = 1, math.min(#pr, #ar) do unify_type(resolve(id_of(pr[j])), resolve(id_of(ar[j])), out) end
    end
  end

  local function apply_type_subst(ti, id, tsub, tsub_id)
    if not (ti and tsub) then return ti, id end
    local t = ti.t
    if t == TC.TYPEVAR and tsub[ti.str] then
      return tsub[ti.str], tsub_id[ti.str]
    end
    if t == TC.ARRAY then
      local eti, eid = ti._elem_ti or resolve(ti.elements), ti._elem_id or ti.elements
      local seti, seid = apply_type_subst(eti, eid, tsub, tsub_id)
      if seti ~= eti or seid ~= eid then
        return { t = TC.ARRAY, _elem_ti = seti, _elem_id = seid, elements = seid or ti.elements,
                 str = "{" .. (seti and seti.str or "any") .. "}" }, nil
      end
    elseif t == TC.MAP then
      local kti, kid = ti._key_ti or resolve(ti.keys), ti._key_id or ti.keys
      local vti, vid = ti._val_ti or resolve(ti.values), ti._val_id or ti.values
      local skti, skid = apply_type_subst(kti, kid, tsub, tsub_id)
      local svti, svid = apply_type_subst(vti, vid, tsub, tsub_id)
      if skti ~= kti or svti ~= vti then
        return { t = TC.MAP, _key_ti = skti, _val_ti = svti, _key_id = skid, _val_id = svid,
                 keys = skid or ti.keys, values = svid or ti.values,
                 str = "{" .. (skti and skti.str or "any") .. ":" .. (svti and svti.str or "any") .. "}" }, nil
      end
    end
    return ti, id
  end

  local function get_generic_spec(finfo, arg_tis, recv_raw_str, cur_m, call_ti)
    local raw_subst = {}
    if finfo.is_method and finfo.owner_id and rec_typeargs[finfo.owner_id] and recv_raw_str then
      local parts = split_generic_args(recv_raw_str)
      if parts then
        for j, ta in ipairs(rec_typeargs[finfo.owner_id]) do
          if parts[j] then raw_subst[ta.typearg] = (parse_typearg_str(parts[j], cur_m)) end
        end
      end
    end
    local saved_cf, saved_bp = cur_filename, bp
    cur_filename, bp = finfo.mod.filename, finfo.mod.bp
    for k, a in ipairs(finfo.node.args or {}) do
      if a.tk == "..." then break end
      local pti = type_of(a)
      if pti and arg_tis[k] then unify_type(pti, arg_tis[k], raw_subst) end
    end
    if call_ti and finfo.node.rets and finfo.node.rets.tuple and finfo.node.rets.tuple[1] then
      unify_type(type_of(finfo.node.rets.tuple[1]), call_ti, raw_subst)
    end
    local rks, tsub, tsub_id = {}, {}, {}
    for _, ta in ipairs(finfo.typeargs or {}) do
      local tn = ta.typearg
      local rk = rep_key(raw_subst[tn])
      rks[#rks + 1] = rk
      if rk == "f64" then tsub[tn] = TI_NUM
      elseif rk == "i32" then tsub[tn] = TI_INT
      elseif rk == "bool" then tsub[tn] = TI_BOOL
      else
        local cname = ta.constraint and ta.constraint.names and ta.constraint.names[1]
        local iid = cname and ((finfo.mod and finfo.mod.iface_by_name[cname]) or iface_by_name[cname])
        if iid then tsub[tn], tsub_id[tn] = types[iid], iid
        else tsub[tn] = TI_ANY end
      end
    end
    local key = finfo.hname .. "__" .. table.concat(rks, "_")
    if gen_cache[key] then
      cur_filename, bp = saved_cf, saved_bp
      return gen_cache[key]
    end
    local spec = {}
    for k, v in pairs(finfo) do spec[k] = v end
    spec.hname = key
    spec.is_generic = false
    spec.type_subst = tsub
    spec.type_subst_id = tsub_id
    -- Recompute return metadata under substituted representation types.
    local tuple = finfo.node.rets and finfo.node.rets.tuple
    if tuple and #tuple > 0 then
      local ret_scalars, ret_kinds, ret_types = {}, {}, {}
      for j = 1, #tuple do
        local rti, rid = type_of(tuple[j])
        rti, rid = apply_type_subst(rti, rid, tsub, tsub_id)
        ret_types[j] = rti
        ret_scalars[j] = is_scalar(rti)
        ret_kinds[j] = load_kind(rti)
      end
      spec.nrets = #tuple
      spec.returns_scalar = ret_scalars[1] == true
      spec.ret_scalars = ret_scalars
      spec.ret_kind = ret_kinds[1]
      spec.ret_kinds = ret_kinds
      spec.ret_types = ret_types
    end
    gen_cache[key] = spec
    cur_filename, bp = saved_cf, saved_bp
    compile_fn(spec)
    return spec
  end

  local function get_vararg_spec(finfo, va_n)
    local key = finfo.hname .. "__va" .. va_n
    if va_cache[key] then return va_cache[key] end
    local spec = {}
    for k, v in pairs(finfo) do spec[k] = v end
    spec.hname = key
    spec.is_vararg = false
    spec.va_n = va_n
    spec.va_ti = finfo.va_ti
    va_cache[key] = spec
    compile_fn(spec)
    return spec
  end

  local function var_assigned(stmts, name)
    return var_assigned_in_stmts(stmts, name)
  end

  local function arr_mutated_in(stmts, name)
    for _, st in ipairs(stmts or {}) do
      local k = st.kind
      if k == "assignment" then
        for _, v in ipairs(st.vars or {}) do
          if v.kind == "variable" and v.tk == name then return true end
          if v.kind == "op" and v.op.op == "@index" and v.e1.kind == "variable" and v.e1.tk == name then
            return true
          end
        end
      elseif k == "op" and st.op.op == "@funcall" and st.e1.kind == "op" and st.e1.op.op == "."
             and st.e1.e1.kind == "variable" and st.e1.e1.tk == "table" and st.e1.e2.tk == "insert" then
        if st.e2 and st.e2[1] and st.e2[1].kind == "variable" and st.e2[1].tk == name then return true end
      elseif k == "if" then
        for _, blk in ipairs(st.if_blocks or {}) do
          if arr_mutated_in(blk.body, name) then return true end
        end
      elseif k == "fornum" or k == "forin" or k == "while" or k == "repeat" or k == "do" then
        if arr_mutated_in(st.body, name) then return true end
      end
    end
    return false
  end

  local emit_grow_header_with = lib.emit_grow_header_with
  local byte_off_with = lib.byte_off_with
  local emit_raw_store_with = lib.emit_raw_store_with
  local emit_push_with = lib.emit_push_with

  compile_fn = function(info)
    local saved_cf, saved_bp, saved_mc, saved_rn, saved_fm, saved_cm = cur_filename, bp, mod_consts, rec_by_name, fn_map, cur_mod_ref
    local cur_mod = info.mod or root_mod
    cur_filename, bp, cur_mod_ref = cur_mod.filename, cur_mod.bp, cur_mod
    mod_consts = cur_mod.consts
    rec_by_name, fn_map = cur_mod.rec_by_name, cur_mod.fn_map
    local outer_type_of = type_of
    local function subst_type(ti, id)
      return apply_type_subst(ti, id, info.type_subst, info.type_subst_id)
    end
    local function type_of(node)
      local ti, id = outer_type_of(node)
      return subst_type(ti, id)
    end
    local st = info.node
    local body, out_stack = {}, {}
    local has_local_alloc = false
    local cur_line = track_debug and map_line(cur_filename, st and st.y) or nil
    local fn_vars = track_debug and {} or nil
    local function emit(s)
      if s[1] == "alloc" or s[1] == "ralloc" then has_local_alloc = true end
      if track_debug and cur_line then s.loc = cur_line end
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
      if is_const(val) then
        local k = alu.kind(val)
        if k == "float" then return hir.FLOAT elseif k == "int" then return hir.INT end
        return nil
      end
      if sure_int[val] then return hir.INT end
      if tc == "float" then return hir.FLOAT end
    end

    -- 2-way numeric guard (INT vs FLOAT) only for Teal `integer` variables that may have overflowed.
    local function with_num(val, tc, fn)
      local kt = known_num_tag(val, tc)
      if kt then return fn(kt) end
      if tc == "any" or tc == "other" then
        local nv = temp()
        dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, val, nv, "attempt to perform arithmetic on a non-number value")
        local k, c = temp(), temp()
        emit { "tag", k, nv }
        emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          if not is_const(val) then move(val, nv) end
          fn(hir.INT)
        end), nested(function()
          if not is_const(val) then move(val, nv) end
          fn(hir.FLOAT)
        end), inputs = { [c] = { tag = hir.INT } } }
        return
      end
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

    local function int_to_bool(iv, dst)
      if is_const(iv) then return put(alu.bool(alu.truth(iv)), dst) end
      local d = dst or temp()
      emit { "if", iv, { { "const", d, alu.TRUE } }, { { "const", d, alu.FALSE } } }
      return d
    end

    local function bool_to_int(bv)
      if is_const(bv) then return alu.truth(bv) and 1 or 0 end
      local d = temp()
      emit { "if", bv, { { "const", d, 1 } }, { { "const", d, 0 } } }
      return mark_int(d)
    end

    local function emit_grow_header(dst, gk, len, cap, buf)
      emit_grow_header_with(emit, dst, gk, len, cap, buf)
    end
    local function emit_str_lit(text, dst)
      local d, b, len = dst or temp(), temp(), #text
      emit { "ralloc", b, len + 1 }
      if len > 0 then
        local s, da, sa, r = temp(), temp(), temp(), temp()
        emit { "cstr", s, text }
        emit { "addr", da, b }
        emit { "addr", sa, s }
        emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, sa, len }
      end
      emit { "rstore", "u8", b, len, 0, inputs = { [b] = { tag = hir.RAW } } }
      emit_grow_header(d, G_STR, len, fnv1a_32(text), b)
      return d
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

    local scopes, narrow_stack, mod_vars = { {} }, {}, {}
    local scoped_fns = {}
    local function push_scope() scopes[#scopes + 1] = {} end
    local function pop_scope() scopes[#scopes] = nil end
    local function bind_var(name, hvar, ti, id, shift, extra)
      local b = { var = hvar, ti = ti, id = id, shift = shift }
      if extra then for ek, ev in pairs(extra) do b[ek] = ev end end
      scopes[#scopes][name] = b
      if track_debug and hvar then
        fn_vars[hvar] = { name = name, line = cur_line, type_str = ti and ti.str or nil }
      end
      return b
    end
    local function lookup(name)
      for i = #scopes, 1, -1 do
        local b = scopes[i][name]
        if b then return b end
      end
      return nil
    end
    local function outer_var_set()
      local s = {}
      for i = 1, #scopes do
        for k in pairs(scopes[i]) do s[k] = true end
      end
      return s
    end
    local function push_narrow(name, ti, id)
      narrow_stack[#narrow_stack + 1] = { name = name, ti = ti, id = id }
    end
    local function pop_narrow() narrow_stack[#narrow_stack] = nil end
    local function lookup_narrow(name)
      for i = #narrow_stack, 1, -1 do
        if narrow_stack[i].name == name then return narrow_stack[i].ti, narrow_stack[i].id end
      end
    end

    local function emit_box_cell(val, dst)
      local c = dst or temp()
      emit { "alloc", c, 1 }
      emit { "store", c, TAG, hir.TABLE }
      emit { "store", c, hir.SHAPE, cell_tbaa }
      emit { "store", c, 0, val }
      return c
    end

    local function emit_read_binding(b, dst)
      if b.boxed then
        local d = dst or temp()
        emit { "load", d, b.var, 0, kind = load_kind(b.ti), inputs = add_input(nil, b.var, hir.TABLE) }
        return d
      end
      if b.shift == 1 then
        local d = dst or temp()
        emit { "bin", "add", d, b.var, 1, inputs = { [b.var] = { tag = hir.INT } } }
        return d
      end
      if b.raw_bool then return int_to_bool(b.var, dst) end
      return put(b.var, dst)
    end

    local function emit_write_binding(b, val)
      if b.boxed then
        emit { "store", b.var, 0, val, inputs = add_input(nil, b.var, hir.TABLE) }
      else
        move(b.var, val)
      end
    end

    local function emit_escape_ffi(bind, dst)
      local key = bind.sym .. "|" .. bind.sig .. "|" .. tostring(bind.noescape)
      local wname = ffi_wrap_cache[key]
      if not wname then
        ffi_wrap_next = ffi_wrap_next + 1
        wname = "__ffi_wrap_" .. ffi_wrap_next
        ffi_wrap_cache[key] = wname
        local arg_ts, ret_t = hir.signature(bind.sig)
        local wparams, wbody, cargs, sp = { "_env" }, {}, {}, {}
        local ffi_st = { "ffi", "_r", bind.sym, bind.sig, noescape = bind.noescape }
        for k, at in ipairs(arg_ts) do
          local p = "p" .. k
          wparams[#wparams + 1] = p
          if at == "bool" then
            local iv = "_b" .. k
            wbody[#wbody + 1] = { "if", p, { { "const", iv, 1 } }, { { "const", iv, 0 } } }
            ffi_st[#ffi_st + 1] = iv
          else
            ffi_st[#ffi_st + 1] = p
          end
        end
        wbody[#wbody + 1] = ffi_st
        if ret_t == "void" then
          wbody[#wbody + 1] = { "ret", alu.NIL }
        elseif ret_t == "bool" then
          wbody[#wbody + 1] = { "if", "_r", { { "ret", alu.TRUE } }, { { "ret", alu.FALSE } } }
        else
          wbody[#wbody + 1] = { "ret", "_r" }
        end
        prog[wname] = { params = wparams, body = wbody, scalar_params = sp,
                        returns_scalar = false, expanded = true }
        order[#order + 1] = wname
      end
      local dname = make_dyn_adapter(wname .. "__dyn", wname, #arg_ts, false, 1, true, nil)
      local d = dst or temp()
      emit { "alloc", d, CLO_HDR }
      emit { "store", d, TAG, hir.TABLE }
      emit { "store", d, hir.SHAPE, clo_tbaa }
      local fp, dp = temp(), temp()
      emit { "fref", fp, wname }
      emit { "store", d, 0, fp }
      emit { "store", d, 1, #arg_ts }
      emit { "fref", dp, dname }
      emit { "store", d, 2, dp }
      return d
    end

    local function emit_escape_fn(finfo, dst)
      local wname, dname = get_fn_wrapper(finfo)
      local mp = finfo.mod_params or {}
      local arity = (finfo.is_dyn_vararg or finfo._needs_dyn_coerce) and -(finfo.fixed_argc + 1) or finfo.fixed_argc
      local d = dst or temp()
      emit { "alloc", d, CLO_HDR + #mp }
      emit { "store", d, TAG, hir.TABLE }
      emit { "store", d, hir.SHAPE, clo_tbaa }
      local fp, dp = temp(), temp()
      emit { "fref", fp, wname }
      emit { "store", d, 0, fp }
      emit { "store", d, 1, arity }
      emit { "fref", dp, dname }
      emit { "store", d, 2, dp }
      for k, mid in ipairs(mp) do
        local mv = mod_vars[mid]
        if not mv then error("teal: missing module state for escaping function " .. finfo.hname, 0) end
        emit { "store", d, CLO_HDR + k - 1, mv }
      end
      return d
    end

    local params, scalar_params = {}, {}
    local seen_name = {}
    local function param_name(raw)
      if not seen_name[raw] then seen_name[raw] = 1; return raw end
      seen_name[raw] = seen_name[raw] + 1
      return raw .. "_" .. seen_name[raw]
    end
    local function add_param(pname, scalar, tag)
      local idx = #params + 1
      params[idx] = pname
      if scalar then scalar_params[idx] = true end
      if tag then emit { "mov", pname, pname, inputs = { [pname] = { tag = tag } } } end
      return idx
    end

    -- 1. Closure `_env` parameter (0 = direct_fn, 1 = arity, 2 = dyn_fn, 3.. = captures + module states).
    local va_vars = {}
    if info.is_closure then
      local env_p = param_name("_env")
      add_param(env_p, false, hir.TABLE)
      local caps = info.cap_list or {}
      for j, cap in ipairs(caps) do
        local cv = param_name(cap.name)
        emit { "load", cv, env_p, CLO_HDR + j - 1, kind = cap.boxed and hir.TABLE or load_kind(cap.ti),
               inputs = add_input(nil, env_p, hir.TABLE) }
        bind_var(cap.name, cv, cap.ti, cap.id, nil, { boxed = cap.boxed, nullable = cap.nullable })
      end
      if info.rec_self_name then
        bind_var(info.rec_self_name, env_p, info.rec_self_ti, nil, nil, { is_clo_self = true })
      end
      for j, mid in ipairs(info.mod_params or {}) do
        local mv = param_name("_mod_" .. mid)
        emit { "load", mv, env_p, CLO_HDR + #caps + j - 1, kind = hir.TABLE, inputs = add_input(nil, env_p, hir.TABLE) }
        mod_vars[mid] = mv
      end
    else
      -- 2. Implicit module state parameters (ONLY for functions transitively touching mutable state!).
      for _, mid in ipairs(info.mod_params or {}) do
        local mv = param_name("_mod_" .. mid)
        add_param(mv, false, hir.TABLE)
        mod_vars[mid] = mv
      end
    end

    -- Collect all locals visible in this function's body to determine which need ref-cell boxing.
    local body_locals = {}
    for _, arg in ipairs(st.args or {}) do
      if arg.tk ~= "..." then body_locals[arg.tk] = true end
    end
    local function collect_local_names(ss)
      for _, s2 in ipairs(ss or {}) do
        if s2.kind == "local_declaration" then
          for _, v in ipairs(s2.vars or {}) do body_locals[v.tk] = true end
        elseif s2.kind == "local_function" then
          body_locals[s2.name.tk] = true
        elseif s2.kind == "if" then
          for _, b in ipairs(s2.if_blocks or {}) do collect_local_names(b.body) end
        elseif s2.kind == "fornum" then
          body_locals[s2.var.tk] = true; collect_local_names(s2.body)
        elseif s2.kind == "forin" then
          for _, v in ipairs(s2.vars or {}) do body_locals[v.tk] = true end
          collect_local_names(s2.body)
        elseif s2.kind == "while" or s2.kind == "repeat" or s2.kind == "do" then
          collect_local_names(s2.body)
        end
      end
    end
    collect_local_names(st.body)
    local boxed_vars = find_boxed_vars(st.body, body_locals)

    -- 3. User parameters (and specialized vararg `_va1.._vaN` parameters).
    for k, arg in ipairs(st.args or {}) do
      if arg.tk == "..." then break end
      local pname = param_name(arg.tk)
      local pti, pid
      if k == 1 and info.is_method and info.owner_id then
        pti, pid = resolve(info.owner_id)
      else
        pti, pid = type_of(arg)
      end
      add_param(pname, is_scalar(pti), hir_tag(pti))
      local rt = raw_type_of(arg)
      local pstr = rt and rt.str or nil
      if boxed_vars[arg.tk] then
        local cell = emit_box_cell(pname)
        bind_var(arg.tk, cell, pti, pid, nil, { boxed = true, ptr_str = pstr })
      else
        bind_var(arg.tk, pname, pti, pid, nil, { ptr_str = pstr })
      end
    end
    if info.is_dyn_vararg then
      local vp = param_name("_va")
      add_param(vp, false, hir.GROW)
      info.dyn_va_var = vp
    elseif info.va_n and info.va_n > 0 then
      for j = 1, info.va_n do
        local vp = param_name("_va" .. j)
        add_param(vp, is_scalar(info.va_ti), hir_tag(info.va_ti))
        va_vars[j] = vp
      end
    end

    -- 4. In `main`, allocate module state records, lazy `_G`, and run __mod_init_<mid> in dependency order.
    if info.hname == "main" then
      for _, m in ipairs(mod_list) do
        if m.needs_state then
          local mv = param_name("_mod_" .. m.mid)
          local nslots = #m.state_order
          if nslots > 0 then
            emit { "alloc", mv, nslots }
            emit { "store", mv, TAG, hir.TABLE }
            emit { "store", mv, hir.SHAPE, m.state_tbaa }
          else
            emit { "const", mv, alu.NIL }
          end
          mod_vars[m.mid] = mv
        end
      end
      if root_mod.use_globals then
        local gv = param_name("_G_tbl")
        dyn.emit_new(emit, gv)
        dyn.emit_setfield(lib_ctx, emit, nested, temp, gv, dyn.intern_sym(lib_ctx, "_G"), gv)
        emit { "store", mod_vars[root_mod.mid], root_mod.state_slots["_G"], gv,
               inputs = add_input(nil, mod_vars[root_mod.mid], hir.TABLE) }
        for gname, gfe in pairs(root_mod.global_fns) do
          local gclo = emit_escape_fn(gfe)
          dyn.emit_setfield(lib_ctx, emit, nested, temp, gv, dyn.intern_sym(lib_ctx, gname), gclo)
        end
      end
      for _, m in ipairs(mod_list) do
        if m.is_lua_dep and m.init_hname then
          local iargs = {}
          for _, dmid in ipairs(m.init_finfo.mod_params or {}) do iargs[#iargs + 1] = mod_vars[dmid] end
          local ev = temp()
          emit { "call", ev, m.init_hname, iargs }
          emit { "store", mod_vars[m.mid], m.state_slots["__export"], ev,
                 inputs = add_input(nil, mod_vars[m.mid], hir.TABLE) }
        elseif m.init_hname then
          local iargs = {}
          for _, dmid in ipairs(m.init_mod_params or {}) do iargs[#iargs + 1] = mod_vars[dmid] end
          emit { "call", temp(), m.init_hname, iargs, kind = hir.INT }
        end
        if m.exported_to_lua then
          local exp_dyn = temp()
          if m.export_fn then
            emit_escape_fn(m.export_fn, exp_dyn)
          else
            dyn.emit_new(emit, exp_dyn)
            for fname, ec in pairs(m.export_consts["__export"] or {}) do
              dyn.emit_setfield(lib_ctx, emit, nested, temp, exp_dyn, dyn.intern_sym(lib_ctx, fname), ec.val)
            end
            for fname, ef in pairs(m.export_ffi["__export"] or {}) do
              local fclo = emit_escape_ffi(ef)
              dyn.emit_setfield(lib_ctx, emit, nested, temp, exp_dyn, dyn.intern_sym(lib_ctx, fname), fclo)
            end
            if m.export_rec_id and rec_methods[m.export_rec_id] then
              for mname, mfe in pairs(rec_methods[m.export_rec_id]) do
                local mclo = emit_escape_fn(mfe)
                dyn.emit_setfield(lib_ctx, emit, nested, temp, exp_dyn, dyn.intern_sym(lib_ctx, mname), mclo)
              end
            end
            if m.state_slots["__export"] ~= nil then
              -- Live proxy metatable forwarding mutable Teal module fields zero-copy.
              if not wrapper_cache["__tl_mod_proxy_get"] then
                wrapper_cache["__tl_mod_proxy_get"] = true
                dyn.get_rawget_index_helper(lib_ctx)
                dyn.get_rawset_index_helper(lib_ctx)
                prog["__tl_mod_proxy_get"] = {
                  params = { "_env", "_t", "_k" },
                  body = {
                    { "load", "_rec", "_env", CLO_HDR, kind = hir.TABLE, inputs = { _env = { tag = hir.TABLE } } },
                    { "call", "_r", "__lua_strict_getindex", { "_rec", "_k" } },
                    { "ret", "_r" },
                  },
                  scalar_params = {}, returns_scalar = false, returns_scalars = { false }, expanded = true,
                }
                order[#order + 1] = "__tl_mod_proxy_get"
                make_dyn_adapter("__tl_mod_proxy_get__dyn", "__tl_mod_proxy_get", 2, false, 1, true, nil)
                prog["__tl_mod_proxy_set"] = {
                  params = { "_env", "_t", "_k", "_v" },
                  body = {
                    { "load", "_rec", "_env", CLO_HDR, kind = hir.TABLE, inputs = { _env = { tag = hir.TABLE } } },
                    { "call", "_r", "__lua_strict_setindex", { "_rec", "_k", "_v" }, kind = hir.INT },
                    { "ret", alu.NIL },
                  },
                  scalar_params = {}, returns_scalar = false, returns_scalars = { false }, expanded = true,
                }
                order[#order + 1] = "__tl_mod_proxy_set"
                make_dyn_adapter("__tl_mod_proxy_set__dyn", "__tl_mod_proxy_set", 3, false, 1, true, nil)
              end
              local rec_obj = temp()
              emit { "load", rec_obj, mod_vars[m.mid], m.state_slots["__export"], kind = hir.TABLE,
                     inputs = add_input(nil, mod_vars[m.mid], hir.TABLE) }
              local function mk_proxy(fn_name, arity)
                local c = temp()
                emit { "alloc", c, CLO_HDR + 1 }
                emit { "store", c, TAG, hir.TABLE }
                emit { "store", c, hir.SHAPE, clo_tbaa }
                local fp, dp = temp(), temp()
                emit { "fref", fp, fn_name }
                emit { "store", c, 0, fp }
                emit { "store", c, 1, arity }
                emit { "fref", dp, fn_name .. "__dyn" }
                emit { "store", c, 2, dp }
                emit { "store", c, CLO_HDR, rec_obj }
                return c
              end
              local mt = temp()
              dyn.emit_new(emit, mt)
              dyn.emit_setfield(lib_ctx, emit, nested, temp, mt, dyn.intern_sym(lib_ctx, "__index"), mk_proxy("__tl_mod_proxy_get", 2))
              dyn.emit_setfield(lib_ctx, emit, nested, temp, mt, dyn.intern_sym(lib_ctx, "__newindex"), mk_proxy("__tl_mod_proxy_set", 3))
              emit { "store", exp_dyn, META, mt }
            end
          end
          emit { "store", mod_vars[m.mid], m.state_slots["__export_dyn"], exp_dyn,
                 inputs = add_input(nil, mod_vars[m.mid], hir.TABLE) }
        end
      end
    end

    -- Compile an anonymous `function(...)` or nested `local function` into a flat closure record.
    local function emit_closure(fn_node, name_hint, is_rec_local, dst)
      local oset = outer_var_set()
      local free_list = analyze_captures(fn_node, oset)
      local caps = {}
      local cap_mods_set = {}
      for _, fname in ipairs(free_list) do
        local b = lookup(fname)
        if b then
          caps[#caps + 1] = { name = fname, b = b, ti = b.ti, id = b.id, boxed = b.boxed, nullable = b.nullable }
        end
      end
      -- Any module state referenced directly or indirectly inside the closure body.
      for mid, mv in pairs(mod_vars) do
        if mv then cap_mods_set[mid] = true end
      end
      local cap_mods = {}
      for mid in pairs(cap_mods_set) do cap_mods[#cap_mods + 1] = mid end
      table.sort(cap_mods)

      next_clo_id = next_clo_id + 1
      local hname = (name_hint or "clo") .. "__clo" .. next_clo_id
      local rinfo = fn_return_info(fn_node)
      local fargs = fn_node.args or {}
      local is_va = (#fargs > 0 and fargs[#fargs].tk == "...")
      local cinfo = {
        hname = hname, node = fn_node, mod = cur_mod,
        is_closure = true, cap_list = caps, mod_params = cap_mods,
        rec_self_name = is_rec_local and fn_node.name and fn_node.name.tk or nil,
        rec_self_ti = is_rec_local and type_of(fn_node) or nil,
        is_vararg = is_va, fixed_argc = is_va and (#fargs - 1) or #fargs,
        va_ti = is_va and type_of(fargs[#fargs]) or nil,
        nrets = rinfo.nrets, returns_scalar = rinfo.returns_scalar,
        ret_scalars = rinfo.ret_scalars, ret_kind = rinfo.ret_kind,
        ret_kinds = rinfo.ret_kinds, ret_types = rinfo.ret_types,
      }
      if cur_mod.is_lua then
        local mr = scan_max_rets(fn_node.body)
        local rsc = {}
        for j = 1, mr do rsc[j] = false end
        cinfo.nrets = mr; cinfo.returns_scalar = false; cinfo.ret_scalars = rsc; cinfo.ret_kind = nil
        if is_va then cinfo.is_dyn_vararg = true; cinfo.is_vararg = false end
      end
      compile_fn(cinfo)
      local dname = make_dyn_adapter(hname .. "__dyn", hname, cinfo.fixed_argc, cinfo.is_dyn_vararg, cinfo.nrets, true, nil)
      local arity = cinfo.is_dyn_vararg and -(cinfo.fixed_argc + 1) or cinfo.fixed_argc

      local d = dst or temp()
      emit { "alloc", d, CLO_HDR + #caps + #cap_mods }
      emit { "store", d, TAG, hir.TABLE }
      emit { "store", d, hir.SHAPE, clo_tbaa }
      local fp, dp = temp(), temp()
      emit { "fref", fp, cinfo.is_dyn_vararg and dname or hname }
      emit { "store", d, 0, fp }
      emit { "store", d, 1, arity }
      emit { "fref", dp, dname }
      emit { "store", d, 2, dp }
      for j, cap in ipairs(caps) do
        local cv = cap.b.boxed and cap.b.var or emit_read_binding(cap.b)
        emit { "store", d, CLO_HDR + j - 1, cv }
      end
      for j, mid in ipairs(cap_mods) do
        emit { "store", d, CLO_HDR + #caps + j - 1, mod_vars[mid] }
      end
      return d, cinfo
    end

    local expr, stat, emit_cond

    local TI_INT  = { t = TC.INTEGER, str = "integer" }
    local TI_NUM  = { t = TC.NUMBER, str = "number" }
    local TI_BOOL = { t = TC.BOOLEAN, str = "boolean" }
    local TI_STR  = { t = TC.STRING, str = "string" }
    local TI_NIL  = { t = TC.NIL, str = "nil" }

    local function stamped_pos(a, b)
      return a and b and a.y == b.y and a.x == b.x
    end

    local function field_type_of(rti, rid, fname)
      if not rti then return nil, nil end
      if rti.t == TC.RECORD and rid then
        local fid = rti.fields and rti.fields[fname]
        if fid then return subst_type(resolve(fid)) end
      elseif rti.t == TC.INTERFACE and rid then
        local fid = rti.fields and rti.fields[fname]
        if fid then return subst_type(resolve(fid)) end
        for _, impl_rid in ipairs(iface_impls[rid] or {}) do
          local ir = rec_cache[impl_rid]
          if ir and ir.field_types[fname] then return subst_type(ir.field_types[fname], nil) end
        end
      end
      return nil, nil
    end

    local function expr_type(n)
      if not n then return nil, nil end
      local k = n.kind
      if k == "paren" then return expr_type(n.e1) end
      if k == "integer" then return TI_INT, nil end
      if k == "number" then return TI_NUM, nil end
      if k == "boolean" then return TI_BOOL, nil end
      if k == "string" then return TI_STR, nil end
      if k == "nil" then return TI_NIL, nil end
      if k == "function" then return TI_ANY, nil end
      if cur_mod.is_lua then
        if k == "variable" then return TI_ANY, nil end
        if k == "op" then
          local op = n.op.op
          if op == "==" or op == "~=" or op == "<" or op == "<=" or op == ">" or op == ">="
             or op == "not" or op == "is" then
            return TI_BOOL, nil
          elseif op == "@funcall" and n.e1.kind == "variable" then
            if n.e1.tk == "type" or n.e1.tk == "tostring" then return TI_STR, nil end
          elseif op == "@funcall" and n.e1.kind == "op" and n.e1.op.op == "." and n.e1.e1.kind == "variable" then
            if n.e1.e1.tk == "math" and (n.e1.e2.tk == "sqrt" or n.e1.e2.tk == "sin" or n.e1.e2.tk == "cos" or n.e1.e2.tk == "tan") then
              return TI_NUM, nil
            elseif n.e1.e1.tk == "table" and n.e1.e2.tk == "concat" then
              return TI_STR, nil
            end
          elseif op == "+" or op == "-" or op == "*" or op == "%" or op == "//" or op == "^" then
            if not n.e2 then return TI_ANY, nil end
            local ati, bti = expr_type(n.e1), expr_type(n.e2)
            if ati and bti and ati.t == TC.INTEGER and bti.t == TC.INTEGER and op ~= "^" then return TI_INT, nil end
          end
          return TI_ANY, nil
        end
        return TI_ANY, nil
      end
      if k == "variable" then
        local nt, nid = lookup_narrow(n.tk)
        if nt then return nt, nid end
        local b = lookup(n.tk)
        local ti, id = type_of(n)
        if b and b.ti then
          if ti and (tclass(ti) == tclass(b.ti)
                     or (b.ti.t == TC.UNION and ti.t ~= TC.BOOLEAN)
                     or (b.ti.t == TC.INTERFACE and (ti.t == TC.RECORD or ti.t == TC.INTERFACE))
                     or b.ti.t == TC.ANY) then
            return ti, id
          end
          return b.ti, b.id
        end
        if ti then return ti, id end
        local mc = mod_consts[n.tk]
        if mc and mc.ti then return mc.ti, nil end
        return nil, nil
      elseif k == "op" then
        local op = n.op.op
        local ti, id = type_of(n)
        local is_stamped = stamped_pos(n, n.e1) or stamped_pos(n, n.e2)
        if op == "@funcall" then
          -- math.min/max preserve INT when all arguments are INT (matching emit_math_call).
          if n.e1.kind == "op" and n.e1.op.op == "." and n.e1.e1.kind == "variable"
             and n.e1.e1.tk == "math" and (n.e1.e2.tk == "min" or n.e1.e2.tk == "max") then
            local all_i = true
            for _, an in ipairs(n.e2 or {}) do
              local ati = expr_type(an)
              if not (ati and ati.t == TC.INTEGER) then all_i = false; break end
            end
            return all_i and TI_INT or TI_NUM, nil
          end
          if ti and not is_stamped then return ti, id end
          if n.e1.kind == "variable" then
            local lb = lookup(n.e1.tk)
            local fb = (lb and lb.ffi_bind) or (not lb and cur_mod.ffi_fns[n.e1.tk])
            if fb then
              local _, rt = hir.signature(fb.sig)
              if rt == "f32" or rt == "f64" then return TI_NUM, nil
              elseif rt == "bool" then return TI_BOOL, nil
              elseif rt == "void" then return TI_NIL, nil
              elseif rt ~= "ptr" and rt ~= "cstr" then return TI_INT, nil end
            end
            if fn_map[n.e1.tk] and fn_map[n.e1.tk].nrets >= 1 then
              return fn_map[n.e1.tk].ret_types[1], nil
            end
            if n.e1.tk == "tostring" then return TI_STR, nil end
          end
          if not ti then
            local fti = outer_type_of(n.e1)
            if fti and fti.t == TC.FUNCTION and fti.rets then
              local r1 = (fti.rets.tuple and fti.rets.tuple[1]) or fti.rets[1]
              local rid = type(r1) == "table" and r1[1] or r1
              if rid then return subst_type(resolve(rid)) end
            end
          end
          if n.e1.kind == "op" and n.e1.op.op == ":" and tclass(expr_type(n.e1.e1)) == "string" then
            local fn = n.e1.e2.tk
            if fn == "sub" or fn == "rep" or fn == "lower" or fn == "upper" or fn == "reverse" or fn == "format" then
              return TI_STR, nil
            elseif fn == "len" then
              return TI_INT, nil
            end
          end
          if n.e1.kind == "op" and n.e1.op.op == "." and n.e1.e1.kind == "variable" then
            local pkg, fn = n.e1.e1.tk, n.e1.e2.tk
            if pkg == "math" then
              if fn == "random" then
                return (#(n.e2 or {}) == 0) and TI_NUM or TI_INT, nil
              elseif fn == "tointeger" or fn == "type" then
                return ti, id
              elseif fn ~= "randomseed" then
                return TI_NUM, nil
              end
            elseif pkg == "table" and fn == "concat" then
              return TI_STR, nil
            elseif pkg == "string" and (fn == "sub" or fn == "rep" or fn == "char"
                   or fn == "lower" or fn == "upper" or fn == "reverse" or fn == "format") then
              return TI_STR, nil
            elseif pkg == "string" and fn == "len" then
              return TI_INT, nil
            elseif pkg == "ffi" and (fn == "sizeof" or fn == "offsetof") then
              return TI_INT, nil
            elseif pkg == "ffi" and fn == "string" then
              return TI_STR, nil
            end
          end
          if ti then return ti, id end
        elseif op == "." then
          if ti and not is_stamped then return ti, id end
          if n.e1.kind == "variable" and n.e1.tk == "math" then
            local fn = n.e2.tk
            if fn == "maxinteger" or fn == "mininteger" then return TI_INT, nil end
            if fn == "pi" or fn == "huge" then return TI_NUM, nil end
          end
          local rti, rid = expr_type(n.e1)
          local fti, fid = field_type_of(rti, rid, n.e2.tk)
          if fti then return fti, fid end
          if ti then return ti, id end
        elseif op == "@index" then
          if ti and not is_stamped then return ti, id end
          local ati = expr_type(n.e1)
          if ati then
            if ati.t == TC.ARRAY then
              if ati._elem_ti then return ati._elem_ti, ati._elem_id end
              if ati.elements then return resolve(ati.elements) end
            end
            if ati.t == TC.MAP and ati.values then return resolve(ati.values) end
            if ati.t == TC.TUPLE and ati.types and n.e2.kind == "integer" then
              return resolve(ati.types[n.e2.constnum])
            end
          end
          if ti then return ti, id end
        elseif op == "==" or op == "~=" or op == "<" or op == "<=" or op == ">" or op == ">="
               or op == "not" or op == "is" then
          return TI_BOOL, nil
        elseif op == "#" then
          return TI_INT, nil
        elseif op == ".." then
          return TI_STR, nil
        elseif op == "^" or op == "/" then
          return TI_NUM, nil
        elseif op == "//" or op == "&" or op == "|" or op == "~" or op == "<<" or op == ">>" then
          return TI_INT, nil
        elseif op == "+" or op == "-" or op == "*" or op == "%" then
          if not n.e2 then
            local eti = expr_type(n.e1)
            return (eti and eti.t == TC.INTEGER) and TI_INT or TI_NUM, nil
          end
          if ti and not is_stamped then return ti, id end
          local ati, bti = expr_type(n.e1), expr_type(n.e2)
          if ati and bti and ati.t == TC.INTEGER and bti.t == TC.INTEGER then return TI_INT, nil end
          if (ati and ati.t == TC.NUMBER) or (bti and bti.t == TC.NUMBER) then return TI_NUM, nil end
          if ti then return ti, id end
        elseif op == "as" then
          if ti and not is_stamped then return ti, id end
          local ct = n.e2 and n.e2.casttype
          if ct then
            if ct.typename == "integer" then return TI_INT, nil end
            if ct.typename == "number" then return TI_NUM, nil end
            if ct.typename == "boolean" then return TI_BOOL, nil end
            if ct.typename == "string" then return TI_STR, nil end
            if ct.typename == "nil" then return TI_NIL, nil end
          end
          if ti then return ti, id end
        end
      end
      return type_of(n)
    end

    -- Emit `promote sh, obj_val, SHAPE` + static HIR dispatch tree over known implementors of `iface_id`.
    local function emit_iface_dispatch(obj_val, iface_id, emit_arm)
      local impls = iface_impls[iface_id] or {}
      if #impls == 0 then emit { "halt", hir.ERR_TYPE }; return end
      local sh = temp()
      emit { "promote", sh, obj_val, hir.SHAPE, inputs = add_input(nil, obj_val, hir.TABLE) }
      if #impls == 1 then
        local ri = rec_cache[impls[1]]
        local c = temp()
        emit { "bin", "eq", c, sh, ri.tbaa, inputs = { [sh] = { tag = hir.INT } } }
        emit { "if", c, nested(function() emit_arm(impls[1], ri) end), { { "halt", hir.ERR_TYPE } },
               inputs = { [c] = { tag = hir.INT } } }
        return
      end
      local function emit_range(lo, hi)
        if lo > hi then emit { "halt", hir.ERR_TYPE }; return end
        if lo == hi then
          local ri = rec_cache[impls[lo]]
          local c = temp()
          emit { "bin", "eq", c, sh, ri.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function() emit_arm(impls[lo], ri) end), { { "halt", hir.ERR_TYPE } },
                 inputs = { [c] = { tag = hir.INT } } }
          return
        end
        if hi - lo + 1 <= 4 then
          local ri = rec_cache[impls[lo]]
          local c = temp()
          emit { "bin", "eq", c, sh, ri.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function() emit_arm(impls[lo], ri) end),
                 nested(function() emit_range(lo + 1, hi) end),
                 inputs = { [c] = { tag = hir.INT } } }
        else
          local mid = (lo + hi) // 2
          local ri = rec_cache[impls[mid]]
          local c = temp()
          emit { "bin", "le", c, sh, ri.tbaa, inputs = { [sh] = { tag = hir.INT } } }
          emit { "if", c, nested(function() emit_range(mid, hi) end),
                 nested(function() emit_range(lo, mid - 1) end),
                 inputs = { [c] = { tag = hir.INT } } }
        end
      end
      emit_range(1, #impls)
    end

    local function find_metamethod(ti, id, mname)
      if ti and ti.t == TC.RECORD and id and rec_methods[id] then
        return rec_methods[id][mname], false, id
      end
      if ti and ti.t == TC.INTERFACE and id then
        for _, rid in ipairs(iface_impls[id] or {}) do
          if rec_methods[rid] and rec_methods[rid][mname] then return nil, true, id end
        end
      end
    end
    local function has_metamethod(ti, id, mname)
      local mm, is_if = find_metamethod(ti, id, mname)
      return mm ~= nil or is_if == true
    end

    local function prepend_mod_args(cinfo, args)
      local mp = cinfo.mod_params
      if not mp or #mp == 0 then return args end
      local full = {}
      for k, mid in ipairs(mp) do
        local mv = mod_vars[mid]
        if not mv then error("teal: missing module state _mod_" .. mid .. " calling " .. cinfo.hname, 0) end
        full[k] = mv
      end
      for k = 1, #args do full[#mp + k] = args[k] end
      return full
    end

    local function call_target_info(callee_info, args, dst, tail)
      args = prepend_mod_args(callee_info, args)
      local target = callee_info.hname
      if callee_info.nrets > 1 then
        local d = dst or temp()
        emit { "mcall", nil, { d }, target, args }
        if tail then emit { "ret", d }; return nil end
        return d
      end
      if tail and (target == info.hname or not has_local_alloc) then
        emit { "tail", target, args }
        return nil
      end
      local d = dst or temp()
      emit { "call", d, target, args, kind = callee_info.ret_kind }
      if tail then emit { "ret", d }; return nil end
      return d
    end

    local function emit_meta_call(ti, id, mname, args, dst)
      local mm, is_if = find_metamethod(ti, id, mname)
      if mm then return call_target_info(mm, args, dst, false) end
      if is_if then
        local d = dst or temp()
        emit_iface_dispatch(args[1], id, function(rid)
          local m = rec_methods[rid] and rec_methods[rid][mname]
          if not m then emit { "halt", hir.ERR_TYPE }; return end
          call_target_info(m, args, d, false)
        end)
        return d
      end
    end

    local function emit_type_str(val, ti, dst)
      local tc = tclass(ti)
      if tc == "any" then return dyn.emit_type(lib_ctx, emit, nested, temp, val, dst) end
      if tc == "nil" then return emit_str_lit("nil", dst) end
      if tc == "bool" then return emit_str_lit("boolean", dst) end
      if tc == "int" or tc == "float" then return emit_str_lit("number", dst) end
      if tc == "string" then return emit_str_lit("string", dst) end
      if tc == "record" or tc == "tuple" or tc == "interface" or tc == "grow" then
        return emit_str_lit("table", dst)
      end
      local d, k, c = dst or temp(), temp(), temp()
      emit { "tag", k, val }
      emit { "bin", "eq", c, k, hir.NIL, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(function() emit_str_lit("nil", d) end), nested(function()
        emit { "bin", "eq", c, k, hir.BOOL, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, nested(function() emit_str_lit("boolean", d) end), nested(function()
          emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
          emit { "if", c, nested(function() emit_str_lit("number", d) end), nested(function()
            emit { "bin", "eq", c, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } }
            emit { "if", c, nested(function() emit_str_lit("number", d) end), nested(function()
              emit { "bin", "eq", c, k, hir.GROW, inputs = { [k] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                local gk = temp()
                emit { "load", gk, val, KIND, inputs = add_input(nil, val, hir.GROW) }
                emit { "bin", "eq", c, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
                emit { "if", c, nested(function() emit_str_lit("string", d) end),
                       nested(function() emit_str_lit("table", d) end), inputs = { [c] = { tag = hir.INT } } }
              end), nested(function() emit_str_lit("table", d) end), inputs = { [c] = { tag = hir.INT } } }
            end), inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
      return d
    end

    -- Emit `x is T` returning INT 0/1.
    local function emit_is(val, src_ti, target_node, dst)
      local d = dst or temp()
      local tti, tid = type_of(target_node)
      local ct = target_node.casttype
      local tn = ct and ct.typename
      if tn == "nil" or (tti and tti.t == TC.NIL) then
        emit { "bin", "eq", d, val, alu.NIL }
        return mark_int(d)
      elseif tn == "boolean" or (tti and tti.t == TC.BOOLEAN) then
        local k = temp()
        emit { "tag", k, val }
        emit { "bin", "eq", d, k, hir.BOOL, inputs = { [k] = { tag = hir.INT } } }
        return mark_int(d)
      elseif tn == "integer" or (tti and tti.t == TC.INTEGER) then
        local k, c = temp(), temp()
        local has_num = union_has(src_ti, function(m) return m.t == TC.NUMBER end) or (src_ti and src_ti.t == TC.ANY)
        emit { "tag", k, val }
        if has_num then
          emit { "bin", "eq", d, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
        else
          emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
          emit { "if", c, { { "const", d, 1 } },
                 { { "bin", "eq", d, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } } },
                 inputs = { [c] = { tag = hir.INT } } }
        end
        return mark_int(d)
      elseif tn == "number" or (tti and tti.t == TC.NUMBER) then
        local k, c = temp(), temp()
        emit { "tag", k, val }
        emit { "bin", "eq", c, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, { { "const", d, 1 } },
               { { "bin", "eq", d, k, hir.INT, inputs = { [k] = { tag = hir.INT } } } },
               inputs = { [c] = { tag = hir.INT } } }
        return mark_int(d)
      elseif tn == "string" or (tti and tclass(tti) == "string") then
        local k, c = temp(), temp()
        emit { "tag", k, val }
        emit { "bin", "eq", c, k, hir.GROW, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local gk = temp()
          emit { "load", gk, val, KIND, inputs = add_input(nil, val, hir.GROW) }
          emit { "bin", "eq", d, gk, G_STR, inputs = { [gk] = { tag = hir.INT } } }
        end), { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
        return mark_int(d)
      elseif tti and (tti.t == TC.RECORD or tti.t == TC.TUPLE) and tid then
        local ri = record_info(tti, tid)
        local k, c = temp(), temp()
        emit { "tag", k, val }
        emit { "bin", "eq", c, k, hir.TABLE, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local sh = temp()
          emit { "load", sh, val, hir.SHAPE, inputs = add_input(nil, val, hir.TABLE) }
          emit { "bin", "eq", d, sh, ri.tbaa, inputs = { [sh] = { tag = hir.INT } } }
        end), { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
        return mark_int(d)
      elseif tti and tti.t == TC.INTERFACE and tid then
        local impls = iface_impls[tid] or {}
        local k, c = temp(), temp()
        emit { "tag", k, val }
        emit { "bin", "eq", c, k, hir.TABLE, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          local sh = temp()
          emit { "load", sh, val, hir.SHAPE, inputs = add_input(nil, val, hir.TABLE) }
          local function check_i(idx)
            if idx > #impls then emit { "const", d, 0 }; return end
            local ri = rec_cache[impls[idx]]
            local cc = temp()
            emit { "bin", "eq", cc, sh, ri.tbaa, inputs = { [sh] = { tag = hir.INT } } }
            emit { "if", cc, { { "const", d, 1 } }, nested(function() check_i(idx + 1) end),
                   inputs = { [cc] = { tag = hir.INT } } }
          end
          check_i(1)
        end), { { "const", d, 0 } }, inputs = { [c] = { tag = hir.INT } } }
        return mark_int(d)
      end
      error("teal: unsupported `is` target '" .. tostring(tn or (tti and tti.str)) .. "' at line " .. tostring(target_node.y), 0)
    end

    -- Emit `==` / `~=` returning INT 0/1 across all 5 tags, strings, unions, and metamethods.
    local function emit_eq(a, ati, aid, b, bti, bid, negate, dst)
      local d = dst or temp()
      local atc, btc = tclass(ati), tclass(bti)
      local p = negate and "ne" or "eq"
      if atc == "any" or btc == "any" then
        local r = dyn.emit_eq_int(lib_ctx, emit, nested, temp, a, b, negate)
        if dst and r ~= dst then move(dst, r); return mark_int(dst) end
        return mark_int(r)
      end
      if is_cptr_type(ati) or is_cptr_type(bti) then
        if (is_cptr_type(ati) and btc == "nil") or (is_cptr_type(bti) and atc == "nil") then
          emit { "const", d, negate and 1 or 0 }
          return mark_int(d)
        end
        with_num(a, "other", function(tka)
          with_num(b, "other", function(tkb)
            emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
          end)
        end)
        return mark_int(d)
      end
      if is_cstruct(ati) or is_cstruct(bti) then
        emit { "bin", p, d, a, b }
        return mark_int(d)
      end
      -- Metamethod __eq on concrete records / interfaces.
      if atc == "record" and btc == "record" and aid == bid and find_metamethod(ati, aid, "__eq") then
        local res = emit_meta_call(ati, aid, "__eq", { a, b }, d)
        if negate then
          local inv = temp()
          emit { "if", res, { { "const", inv, 0 } }, { { "const", inv, 1 } } }
          return mark_int(inv)
        end
        return bool_to_int(res)
      end
      local a_num = atc == "int" or atc == "float"
      local b_num = btc == "int" or btc == "float"
      if atc == "string" and btc == "string" then
        local eq = temp()
        emit { "call", eq, get_streq_helper(), { a, b }, kind = hir.INT }
        if negate then
          emit { "bin", "eq", d, eq, 0, inputs = { [eq] = { tag = hir.INT } } }
          return mark_int(d)
        end
        move(d, eq)
        return mark_int(d)
      elseif atc == "nil" or btc == "nil" or atc == "bool" or btc == "bool"
             or ((atc == "record" or atc == "tuple" or atc == "interface" or atc == "grow") and atc == btc)
             or (atc == "string" and btc ~= "union" and btc ~= "any" and btc ~= "other")
             or (btc == "string" and atc ~= "union" and atc ~= "any" and atc ~= "other") then
        local inp
        local ta, tb = hir_tag(ati), hir_tag(bti)
        if ta then inp = add_input(inp, a, ta) end
        if tb then inp = add_input(inp, b, tb) end
        emit { "bin", p, d, a, b, inputs = inp }
        return mark_int(d)
      elseif a_num and b_num then
        if is_const(a) and is_const(b) then return put(alu.prim[p](a, b), dst) end
        with_num(a, atc, function(tka)
          with_num(b, btc, function(tkb)
            emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
          end)
        end)
        return mark_int(d)
      elseif (atc == "union" or atc == "any" or atc == "other"
              or btc == "union" or btc == "any" or btc == "other") then
        local ka, kb, c1, c2 = temp(), temp(), temp(), temp()
        local function num_or_id()
          emit { "tag", ka, a }
          emit { "tag", kb, b }
          emit { "bin", "eq", c1, ka, hir.INT, inputs = { [ka] = { tag = hir.INT } } }
          local function do_num_cmp(tka)
            emit { "bin", "eq", c2, kb, hir.INT, inputs = { [kb] = { tag = hir.INT } } }
            emit { "if", c2,
                   { { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, hir.INT) } },
                   nested(function()
                     emit { "bin", "eq", c2, kb, hir.FLOAT, inputs = { [kb] = { tag = hir.INT } } }
                     emit { "if", c2,
                            { { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, hir.FLOAT) } },
                            { { "const", d, negate and 1 or 0 } },
                            inputs = { [c2] = { tag = hir.INT } } }
                   end),
                   inputs = { [c2] = { tag = hir.INT } } }
          end
          emit { "if", c1, nested(function() do_num_cmp(hir.INT) end), nested(function()
            emit { "bin", "eq", c1, ka, hir.FLOAT, inputs = { [ka] = { tag = hir.INT } } }
            emit { "if", c1, nested(function() do_num_cmp(hir.FLOAT) end), nested(function()
              emit { "bin", "eq", c1, ka, hir.GROW, inputs = { [ka] = { tag = hir.INT } } }
              emit { "if", c1, nested(function()
                emit { "bin", "eq", c2, kb, hir.GROW, inputs = { [kb] = { tag = hir.INT } } }
                emit { "if", c2, nested(function()
                  local gka, gkb = temp(), temp()
                  emit { "load", gka, a, KIND, inputs = add_input(nil, a, hir.GROW) }
                  emit { "load", gkb, b, KIND, inputs = add_input(nil, b, hir.GROW) }
                  emit { "bin", "eq", c1, gka, G_STR, inputs = { [gka] = { tag = hir.INT } } }
                  emit { "if", c1, nested(function()
                    emit { "bin", "eq", c2, gkb, G_STR, inputs = { [gkb] = { tag = hir.INT } } }
                    emit { "if", c2, nested(function()
                      local eq = temp()
                      emit { "call", eq, get_streq_helper(), { a, b }, kind = hir.INT }
                      if negate then emit { "bin", "eq", d, eq, 0, inputs = { [eq] = { tag = hir.INT } } }
                      else move(d, eq) end
                    end), { { "const", d, negate and 1 or 0 } }, inputs = { [c2] = { tag = hir.INT } } }
                  end), { { "bin", p, d, a, b } }, inputs = { [c1] = { tag = hir.INT } } }
                end), { { "const", d, negate and 1 or 0 } }, inputs = { [c2] = { tag = hir.INT } } }
              end), { { "bin", p, d, a, b } }, inputs = { [c1] = { tag = hir.INT } } }
            end), inputs = { [c1] = { tag = hir.INT } } }
          end), inputs = { [c1] = { tag = hir.INT } } }
        end
        num_or_id()
        return mark_int(d)
      else
        emit { "bin", p, d, a, b }
        return mark_int(d)
      end
    end

    -- Teal truthiness for a value `v` of static type `ti`: only `nil` and `false` are falsy!
    local function emit_truth(v, ti, node)
      while node and node.kind == "paren" do node = node.e1 end
      local is_logic = node and node.kind == "op" and (node.op.op == "and" or node.op.op == "or")
      local is_nullable = is_map_index_node(node)
      if not is_nullable and node and node.kind == "variable" then
        local b = lookup(node.tk)
        if b and b.nullable then is_nullable = true end
      end
      if not is_logic and not is_nullable then
        local tc = tclass(ti)
        if tc == "bool" then return v end
        if tc == "nil" then return 0 end
        if tc == "int" or tc == "float" or tc == "string" or tc == "record"
           or tc == "tuple" or tc == "interface" or tc == "grow" or tc == "map" or tc == "function" then
          return 1
        end
        if tc == "union" and not union_has(ti, function(m) return m.t == TC.BOOLEAN or m.t == TC.ANY end) then
          if not union_has(ti, function(m) return m.t == TC.NIL end) then return 1 end
          local c = temp()
          emit { "bin", "ne", c, v, alu.NIL }
          return mark_int(c)
        end
      end
      -- `any`, union containing `boolean`, map lookup, or `and`/`or` result:
      -- truthy iff v ~= nil and v ~= false (0 / 0.0 stay truthy!).
      local c, c2 = temp(), temp()
      emit { "bin", "ne", c, v, alu.NIL }
      emit { "if", c, { { "bin", "ne", c2, v, alu.FALSE } }, { { "const", c2, 0 } },
             inputs = { [c] = { tag = hir.INT } } }
      return mark_int(c2)
    end

    local inline_stack, inline_depth = { [info] = true }, 0
    local function is_pure_leaf_expr(n)
      if not n or type(n) ~= "table" then return true end
      local k = n.kind
      if k == "function" then return false end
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
      if not cinfo or cinfo.is_vararg or cinfo.is_closure or cinfo.nrets > 1
         or (cinfo.mod_params and #cinfo.mod_params > 0)
         or inline_stack[cinfo] or inline_depth >= 2 then return false end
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

    local function expand_call_args(arg_nodes)
      local out = {}
      for i = 1, #arg_nodes do
        local an = arg_nodes[i]
        if i == #arg_nodes and an.kind == "..." then
          for j = 1, #va_vars do out[#out + 1] = va_vars[j] end
        else
          out[#out + 1] = expr(an)
        end
      end
      return out
    end

    local function to_float_val(v, tc)
      if tc == "float" then return v end
      if is_const(v) then
        if alu.kind(v) == "float" then return v end
        if alu.kind(v) == "int" then return alu.float(alu.double(v)) end
      end
      local d = temp()
      with_num(v, tc, function(tk)
        emit { "bin", "add", d, v, alu.float(0.0), inputs = add_input(nil, v, tk) }
      end)
      return d
    end

    local function emit_tostring_val(v, ti, id, dst)
      local tc = tclass(ti)
      if tc == "any" then return dyn.emit_tostring(lib_ctx, emit, nested, temp, v, dst) end
      if tc == "string" then return put(v, dst) end
      if tc == "nil" then return emit_str_lit("nil", dst) end
      if tc == "bool" then
        local d = dst or temp()
        emit { "if", v, nested(function() emit_str_lit("true", d) end),
               nested(function() emit_str_lit("false", d) end) }
        return d
      end
      if tc == "int" then
        if is_const(v) and alu.kind(v) == "int" then return emit_str_lit(tostring(v), dst) end
        local d = dst or temp()
        emit { "call", d, lib.get_i2s_helper(lib_ctx), { v } }
        return d
      end
      if tc == "float" then
        if is_const(v) and alu.kind(v) == "float" then
          return emit_str_lit(string.format("%.14g", v.float), dst)
        end
        local d = dst or temp()
        emit { "call", d, lib.get_f2s_helper(lib_ctx), { v } }
        return d
      end
      if (tc == "record" or tc == "interface") and has_metamethod(ti, id, "__tostring") then
        return emit_meta_call(ti, id, "__tostring", { v }, dst)
      end
      -- Dynamic fallback for union / any / unknown.
      local d, k, c = dst or temp(), temp(), temp()
      emit { "tag", k, v }
      emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "call", d, lib.get_i2s_helper(lib_ctx), { v } }
      end), nested(function()
        emit { "bin", "eq", c, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "call", d, lib.get_f2s_helper(lib_ctx), { v } }
        end), nested(function()
          emit { "bin", "eq", c, k, hir.BOOL, inputs = { [k] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "if", v, nested(function() emit_str_lit("true", d) end),
                   nested(function() emit_str_lit("false", d) end) }
          end), nested(function()
            emit { "bin", "eq", c, k, hir.NIL, inputs = { [k] = { tag = hir.INT } } }
            emit { "if", c, nested(function() emit_str_lit("nil", d) end),
                   nested(function() move(d, v) end), inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
      end), inputs = { [c] = { tag = hir.INT } } }
      return d
    end

    local function emit_str_write_fd(fd, sv)
      local l, c, b, ba, r = temp(), temp(), temp(), temp(), temp()
      emit { "load", l, sv, LEN, inputs = add_input(nil, sv, hir.GROW) }
      emit { "bin", "lt", c, 0, l, inputs = { [l] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", b, sv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, sv, hir.GROW) }
        emit { "addr", ba, b }
        emit { "ffi", r, "write", "i32,ptr,u64>i64", fd, ba, l, noescape = true }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end

    local function emit_file_write_str(fp, sv)
      local l, c, b, ba, r = temp(), temp(), temp(), temp(), temp()
      emit { "load", l, sv, LEN, inputs = add_input(nil, sv, hir.GROW) }
      emit { "bin", "lt", c, 0, l, inputs = { [l] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", b, sv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, sv, hir.GROW) }
        emit { "addr", ba, b }
        emit { "ffi", r, "fwrite", "ptr,u64,u64,ptr>i64", ba, 1, l, fp, noescape = true }
      end), {}, inputs = { [c] = { tag = hir.INT } } }
    end

    local function emit_single_byte_str(cv, dst)
      local d, buf = dst or temp(), temp()
      emit { "ralloc", buf, 2 }
      emit { "rstore", "u8", buf, 0, cv, inputs = add_input({ [buf] = { tag = hir.RAW } }, cv, hir.INT) }
      lib.emit_finish_str_with(emit, nested, temp, d, buf, 1)
      return d
    end

    local function emit_concat_pair(a, b, dst)
      local d = dst or temp()
      emit { "call", d, lib.get_strcat_helper(lib_ctx), { a, b } }
      return d
    end

    local function expr_ptr_str(n)
      if not n then return nil end
      while n.kind == "paren" do n = n.e1 end
      if n.kind == "variable" then
        local b = lookup(n.tk)
        if b and b.ptr_str then return b.ptr_str end
      elseif n.kind == "op" and n.op.op == "as" then
        local rt = raw_type_of(n)
        if rt and rt.str then return rt.str end
      elseif n.kind == "op" and n.op.op == "@funcall" and n.e1.kind == "op"
             and n.e1.op.op == "." and n.e1.e1.kind == "variable" and n.e1.e1.tk == "ffi" then
        local fn = n.e1.e2.tk
        if fn == "cstr" then return "CStr"
        elseif fn == "ptr_add" and n.e2 and n.e2[1] then return expr_ptr_str(n.e2[1])
        elseif fn == "data" and n.e2 and n.e2[1] then
          local ati = expr_type(n.e2[1])
          if tclass(ati) == "string" then return "CStr" end
          if ati and ati.t == TC.ARRAY and ati.elements then
            local eti = resolve(ati.elements)
            if eti then return "Ptr<" .. (eti.str or "u8") .. ">" end
          end
        end
      end
      local rt = raw_type_of(n)
      return rt and rt.str or nil
    end

    local function flatten_cstruct_chain(node)
      local chain = {}
      local cur = node
      while cur.kind == "op" and cur.op.op == "." do
        local prti = expr_type(cur.e1)
        if not (prti and prti._cstruct) then break end
        chain[#chain + 1] = { cs = prti._cstruct, fname = cur.e2.tk }
        cur = cur.e1
      end
      if #chain == 0 then return nil end
      local total_off, last_spec = 0, nil
      for j = #chain, 1, -1 do
        local entry = chain[j]
        local off = entry.cs.offsets[entry.fname]
        local spec = entry.cs.specs[entry.fname]
        if off == nil or not spec then
          error("teal: unknown CStruct field '" .. tostring(entry.fname) .. "' on " .. entry.cs.name, 0)
        end
        total_off = total_off + off
        last_spec = spec
      end
      return cur, total_off, last_spec
    end

    local function emit_cstruct_load_at(spec, base, off, dst)
      local d = dst or temp()
      if spec.sub_cstruct then
        if off == 0 then return put(base, dst) end
        local bp = temp()
        emit { "addr", bp, base }
        return lib.emit_ptr_add_int_with(emit, nested, temp, bp, off, d)
      end
      if spec.is_bool then
        local iv = temp()
        emit { "rload", iv, "bool", base, off }
        return int_to_bool(iv, d)
      end
      emit { "rload", d, spec.ctype, base, off }
      if spec.ctype == "i8" or spec.ctype == "u8" or spec.ctype == "i16"
         or spec.ctype == "u16" or spec.ctype == "i32" then
        mark_int(d)
      end
      return d
    end

    local function emit_cstruct_store_at(spec, base, off, val)
      if spec.sub_cstruct then
        local bp, sp = temp(), temp()
        emit { "addr", bp, base }
        local da = (off == 0) and bp or lib.emit_ptr_add_int_with(emit, nested, temp, bp, off)
        emit { "addr", sp, val }
        emit { "ffi", temp(), "memmove", "ptr,ptr,u64>ptr", da, sp, spec.size, noescape = true }
      else
        local v = spec.is_bool and bool_to_int(val) or val
        emit { "rstore", spec.ctype, base, off, v }
      end
    end

    local function resolve_cstruct_arg(an)
      if an.kind == "variable" and not lookup(an.tk) then
        local rid = cur_mod.rec_by_name[an.tk]
        if rid and cstruct_info[rid] then return cstruct_info[rid] end
      end
      local ti = expr_type(an)
      if ti and ti._cstruct then return ti._cstruct end
      return nil
    end

    local function emit_ffi_call(bind, a_nodes, dst, tail, multi_dsts)
      local arg_types, ret_t = hir.signature(bind.sig)
      local ffi_st = { "ffi", nil, bind.sym, bind.sig, noescape = bind.noescape }
      for k, at in ipairs(arg_types) do
        local an = a_nodes[k]
        local av = an and expr(an) or 0
        if at == "bool" then
          av = bool_to_int(av)
        elseif at == "cstr" and an and tclass(expr_type(an)) == "string" then
          local sb, sp = temp(), temp()
          emit { "load", sb, av, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, av, hir.GROW) }
          emit { "addr", sp, sb }
          av = sp
        end
        ffi_st[#ffi_st + 1] = av
      end
      local raw_d = temp()
      ffi_st[2] = raw_d
      emit(ffi_st)
      local res_d
      if ret_t == "void" then
        res_d = put(alu.NIL, dst)
      elseif ret_t == "bool" then
        res_d = int_to_bool(raw_d, dst)
      elseif ret_t == "i8" or ret_t == "u8" or ret_t == "i16" or ret_t == "u16" or ret_t == "i32" then
        res_d = put(mark_int(raw_d), dst)
      else
        res_d = put(raw_d, dst)
      end
      if multi_dsts then
        if multi_dsts[1] then move(multi_dsts[1], res_d) end
        for k = 2, #multi_dsts do emit { "const", multi_dsts[k], alu.NIL } end
        return multi_dsts[1]
      end
      if tail then emit { "ret", res_d }; return nil end
      return res_d
    end

    local function emit_soa_load(fspec, arr, idx, fname, dst)
      local slot = fspec.slots[fname]
      if slot == nil then error("teal: unknown flat record field '" .. tostring(fname) .. "'", 0) end
      local buf = temp()
      emit { "load", buf, arr, 2 + slot, kind = hir.RAW, inputs = add_input(nil, arr, hir.TABLE) }
      local off = byte_off(idx, fspec.szs[fname])
      local d = dst or temp()
      if fspec.is_bool[fname] then
        local iv = temp()
        emit_raw_load(iv, "u8", buf, off)
        return int_to_bool(iv, d)
      end
      emit_raw_load(d, fspec.ctypes[fname], buf, off)
      return d
    end

    local function emit_soa_store(fspec, arr, idx, fname, val)
      local slot = fspec.slots[fname]
      if slot == nil then error("teal: unknown flat record field '" .. tostring(fname) .. "'", 0) end
      local buf = temp()
      emit { "load", buf, arr, 2 + slot, kind = hir.RAW, inputs = add_input(nil, arr, hir.TABLE) }
      local off = byte_off(idx, fspec.szs[fname])
      if fspec.is_bool[fname] then val = bool_to_int(val) end
      emit_raw_store(fspec.ctypes[fname], buf, off, val)
    end

    local function emit_soa_alloc(fspec, count_val, dst)
      local d = dst or temp()
      local bufs = {}
      local is_c0 = (is_const(count_val) and count_val == 0)
      for k, fname in ipairs(fspec.fields) do
        if is_c0 then
          bufs[k] = 0
        else
          local b = temp()
          local bs = is_const(count_val) and (count_val * fspec.szs[fname]) or byte_off(count_val, fspec.szs[fname])
          emit { "ralloc", b, bs, inputs = add_input(nil, bs, hir.INT) }
          bufs[k] = b
        end
      end
      emit { "alloc", d, 2 + #fspec.fields }
      emit { "store", d, TAG, hir.TABLE }
      emit { "store", d, hir.SHAPE, fspec.tbaa }
      emit { "store", d, 0, count_val, inputs = add_input(nil, count_val, hir.INT) }
      emit { "store", d, 1, count_val, inputs = add_input(nil, count_val, hir.INT) }
      for k = 1, #fspec.fields do
        emit { "store", d, 1 + k, bufs[k] }
      end
      return d, bufs
    end

    local function emit_dyn_va_first(dst)
      local d = dst or temp()
      local va = info.dyn_va_var
      local ln, buf, c = temp(), temp(), temp()
      emit { "load", ln, va, LEN, inputs = add_input(nil, va, hir.GROW) }
      emit { "bin", "lt", c, 0, ln, inputs = { [ln] = { tag = hir.INT } } }
      emit { "if", c, nested(function()
        emit { "load", buf, va, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, va, hir.GROW) }
        emit { "load", d, buf, 0, inputs = { [buf] = { tag = hir.ARRAY } } }
      end), { { "const", d, alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
      return d
    end

    local function pack_dyn_call_argv(prefix_nodes, prepended_vals)
      local vals = {}
      if prepended_vals then
        for i = 1, #prepended_vals do vals[#vals + 1] = prepended_vals[i] end
      end
      local pn = #prefix_nodes
      for i = 1, pn - 1 do vals[#vals + 1] = expr(prefix_nodes[i]) end
      local pre = dyn.emit_pack_grow(emit, temp, vals)
      local out = temp()
      emit { "call", out, dyn.get_append_argv_helper(lib_ctx), { pre, info.dyn_va_var }, kind = hir.GROW }
      return out
    end

    local function emit_global_tbl_load(dst)
      local d = dst or temp()
      local mv = mod_vars[root_mod.mid]
      emit { "load", d, mv, root_mod.state_slots["_G"], kind = hir.TABLE,
             inputs = add_input(nil, mv, hir.TABLE) }
      return d
    end

    local function emit_env_load(dst)
      local eb = lookup("_ENV")
      if eb then return emit_read_binding(eb, dst) end
      return emit_global_tbl_load(dst)
    end

    local function emit_next_closure(dst)
      local nh = dyn.get_next_helper(lib_ctx)
      local wname = nh .. "__clo"
      if not wrapper_cache[wname] then
        wrapper_cache[wname] = true
        prog[wname] = { params = { "_env", "t", "k" },
                        body = { { "mcall", "_nr", { "_r1", "_r2" }, nh, { "t", "k" } },
                                 { "mret", { "_r1", "_r2" } } },
                        scalar_params = {}, returns_scalar = false, returns_scalars = { false, false },
                        expanded = true }
        order[#order + 1] = wname
      end
      local dname = make_dyn_adapter(nh .. "__dyn", nh, 2, false, 2, false, {})
      local d = dst or temp()
      emit { "alloc", d, CLO_HDR }
      emit { "store", d, TAG, hir.TABLE }
      emit { "store", d, hir.SHAPE, clo_tbaa }
      local fp, dp = temp(), temp()
      emit { "fref", fp, wname }
      emit { "store", d, 0, fp }
      emit { "store", d, 1, 2 }
      emit { "fref", dp, dname }
      emit { "store", d, 2, dp }
      return d
    end

    local function emit_dyn_table_unpack(arg_nodes, dst, tail, multi_dsts)
      local arr = expr(arg_nodes[1])
      local i1 = #arg_nodes >= 2 and expr(arg_nodes[2]) or 1
      local jlim = #arg_nodes >= 3 and expr(arg_nodes[3]) or dyn.emit_len(lib_ctx, emit, nested, temp, arr)
      local targets = multi_dsts or { dst or temp() }
      local ii, jj = temp(), temp()
      dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, i1, ii, "bad argument #2 to 'unpack' (number expected)")
      dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, jlim, jj, "bad argument #3 to 'unpack' (number expected)")
      for k = 1, #targets do
        local idx1 = (k == 1) and ii or temp()
        if k > 1 then
          emit { "bin", "add", idx1, ii, k - 1, inputs = { [ii] = { tag = hir.INT } } }
        end
        local c = dyn.emit_cmp_int(lib_ctx, emit, nested, temp, "<=", idx1, jj)
        emit { "if", c, nested(function()
          dyn.emit_getindex(lib_ctx, emit, nested, temp, arr, idx1, targets[k])
        end), { { "const", targets[k], alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
      end
      if tail and not multi_dsts then emit { "ret", targets[1] }; return nil end
      return targets[1]
    end

    local function emit_call(call_node, dst, tail, multi_dsts)
      local fn_node = call_node.e1
      local arg_nodes = call_node.e2 or {}
      -- Inline require("lit") inside function bodies / .lua chunks
      local rq = is_req_node(call_node)
      if rq and not lookup("require") then
        local dep = resolve_require_mod(rq)
        if not dep then error("teal: cannot resolve require('" .. rq .. "') at line " .. tostring(call_node.y), 0) end
        local d = dst or temp()
        if dep.is_lua_dep then
          local mv = mod_vars[dep.mid]
          emit { "load", d, mv, dep.state_slots["__export"], inputs = add_input(nil, mv, hir.TABLE) }
        elseif cur_mod.is_lua and dep.exported_to_lua then
          local mv = mod_vars[dep.mid]
          emit { "load", d, mv, dep.state_slots["__export_dyn"], inputs = add_input(nil, mv, hir.TABLE) }
        elseif dep.state_slots["__export"] ~= nil then
          local mv = mod_vars[dep.mid]
          emit { "load", d, mv, dep.state_slots["__export"], kind = hir.TABLE, inputs = add_input(nil, mv, hir.TABLE) }
        else
          emit { "const", d, alu.NIL }
        end
        if tail then emit { "ret", d }; return nil end
        return d
      end
      local has_dyn_va_tail = info.dyn_va_var and #arg_nodes > 0 and arg_nodes[#arg_nodes].kind == "..."
      -- select("#", ...) / select(i, ...) intrinsic (specialized varargs, dynamic varargs, or general args)
      if fn_node.kind == "variable" and fn_node.tk == "select" and #arg_nodes >= 1 and not lookup("select") then
        local sel = arg_nodes[1]
        if #arg_nodes == 2 and arg_nodes[2].kind == "..." and info.dyn_va_var then
          local va = info.dyn_va_var
          local ln, buf = temp(), temp()
          emit { "load", ln, va, LEN, inputs = add_input(nil, va, hir.GROW) }
          if sel.kind == "string" and unquote(sel.tk) == "#" then
            local d = put(ln, dst)
            if tail then emit { "ret", d }; return nil end
            return d
          end
          local sv = expr(sel)
          local targets = multi_dsts or { dst or temp() }
          local function do_select_idx(iv)
            local neg, base, c = temp(), temp(), temp()
            emit { "bin", "lt", neg, iv, 0, inputs = { [iv] = { tag = hir.INT } } }
            emit { "if", neg, nested(function()
              emit { "bin", "add", base, ln, iv, inputs = { [ln] = { tag = hir.INT }, [iv] = { tag = hir.INT } } }
              emit { "bin", "add", base, base, 1, inputs = { [base] = { tag = hir.INT } } }
            end), { { "mov", base, iv } }, inputs = { [neg] = { tag = hir.INT } } }
            emit { "bin", "lt", c, 0, ln, inputs = { [ln] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "load", buf, va, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, va, hir.GROW) }
              for k = 1, #targets do
                local idx0, ok1, ok2 = temp(), temp(), temp()
                emit { "bin", "add", idx0, base, k - 2, inputs = { [base] = { tag = hir.INT } } }
                emit { "bin", "le", ok1, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
                emit { "if", ok1, nested(function()
                  emit { "bin", "lt", ok2, idx0, ln, inputs = { [idx0] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
                  emit { "if", ok2, nested(function()
                    emit { "load", targets[k], buf, idx0, inputs = { [buf] = { tag = hir.ARRAY }, [idx0] = { tag = hir.INT } } }
                  end), { { "const", targets[k], alu.NIL } }, inputs = { [ok2] = { tag = hir.INT } } }
                end), { { "const", targets[k], alu.NIL } }, inputs = { [ok1] = { tag = hir.INT } } }
              end
            end), nested(function()
              for k = 1, #targets do emit { "const", targets[k], alu.NIL } end
            end), inputs = { [c] = { tag = hir.INT } } }
          end
          local tg, c = temp(), temp()
          emit { "tag", tg, sv }
          emit { "bin", "eq", c, tg, hir.GROW, inputs = { [tg] = { tag = hir.INT } } }
          emit { "if", c, { { "mov", targets[1], ln } }, nested(function()
            local iv = temp()
            dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, sv, iv, "bad argument #1 to 'select' (number expected)")
            do_select_idx(iv)
          end), inputs = { [c] = { tag = hir.INT } } }
          if tail and not multi_dsts then emit { "ret", targets[1] }; return nil end
          return targets[1]
        elseif #arg_nodes == 2 and arg_nodes[2].kind == "..." then
          if sel.kind == "string" and unquote(sel.tk) == "#" then
            local d = put(alu.int(#va_vars), dst)
            if tail then emit { "ret", d }; return nil end
            return d
          end
          local iv = expr(sel)
          if is_const(iv) and alu.kind(iv) == "int" then
            local v = (iv >= 1 and iv <= #va_vars) and va_vars[iv] or alu.NIL
            local d = put(v, dst)
            if tail then emit { "ret", d }; return nil end
            return d
          end
          local d = dst or temp()
          local function sel_arm(j)
            if j > #va_vars then emit { "const", d, alu.NIL }; return end
            local c = temp()
            emit { "bin", "eq", c, iv, j }
            emit { "if", c, { { "mov", d, va_vars[j] } }, nested(function() sel_arm(j + 1) end),
                   inputs = { [c] = { tag = hir.INT } } }
          end
          sel_arm(1)
          if tail then emit { "ret", d }; return nil end
          return d
        else
          local avs = {}
          for k = 2, #arg_nodes do avs[k - 1] = expr(arg_nodes[k]) end
          local n = #avs
          if sel.kind == "string" and unquote(sel.tk) == "#" then
            local d = put(alu.int(n), dst)
            if tail then emit { "ret", d }; return nil end
            return d
          end
          local targets = multi_dsts or { dst or temp() }
          local iv = expr(sel)
          local nv = temp()
          dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, iv, nv, "bad argument #1 to 'select' (number expected)")
          local neg, base = temp(), temp()
          emit { "bin", "lt", neg, nv, 0, inputs = { [nv] = { tag = hir.INT } } }
          emit { "if", neg, nested(function()
            emit { "bin", "add", base, n + 1, nv, inputs = { [nv] = { tag = hir.INT } } }
          end), { { "mov", base, nv } }, inputs = { [neg] = { tag = hir.INT } } }
          for k = 1, #targets do
            local function pick(j)
              if j > n then emit { "const", targets[k], alu.NIL }; return end
              local want, c = temp(), temp()
              emit { "bin", "add", want, base, k - 1, inputs = { [base] = { tag = hir.INT } } }
              emit { "bin", "eq", c, want, j, inputs = { [want] = { tag = hir.INT } } }
              emit { "if", c, { { "mov", targets[k], avs[j] } }, nested(function() pick(j + 1) end),
                     inputs = { [c] = { tag = hir.INT } } }
            end
            pick(1)
          end
          if tail and not multi_dsts then emit { "ret", targets[1] }; return nil end
          return targets[1]
        end
      end

    local function emit_string_format(fmt_node, val_nodes, dst)
      if fmt_node.kind ~= "string" then
        error("teal: string.format requires a literal format string at line " .. tostring(fmt_node.y), 0)
      end
      local fmt_str = unquote(fmt_node.tk)
      local parts, lit, i, ai, flen = {}, "", 1, 1, #fmt_str
      local function flush_lit()
        if #lit > 0 then
          parts[#parts + 1] = emit_str_lit(lit)
          lit = ""
        end
      end
      while i <= flen do
        local ch = fmt_str:sub(i, i)
        if ch == "%" and i < flen then
          if fmt_str:sub(i + 1, i + 1) == "%" then
            lit = lit .. "%"; i = i + 2
          else
            local s, e, flags, conv = fmt_str:find("^%%([%-%+% #0]*%d*%.?%d*)([diuxXofgeGsc])", i)
            if not s then
              error("teal: unsupported format specifier in string.format at line " .. tostring(fmt_node.y), 0)
            end
            flush_lit()
            local an = val_nodes[ai]; ai = ai + 1
            if not an then error("teal: missing argument for string.format", 0) end
            local av = expr(an)
            local ati, aid = expr_type(an)
            local atc = tclass(ati)
            if conv == "s" then
              parts[#parts + 1] = emit_tostring_val(av, ati, aid)
            elseif conv == "c" then
              local b = temp()
              with_int(av, atc, function() emit { "bin", "band", b, av, 0xff, inputs = add_input(nil, av, hir.INT) } end)
              parts[#parts + 1] = emit_single_byte_str(b)
            else
              local spec = "%" .. flags .. conv
              local is_int_spec = conv == "d" or conv == "i" or conv == "u" or conv == "x" or conv == "X" or conv == "o"
              local tmp, ta, fm, n, n1, buf, da, r, seg = temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp(), temp()
              emit { "ralloc", tmp, 64 }
              emit { "addr", ta, tmp }
              emit { "cstr", fm, spec }
              if is_int_spec then
                with_int(av, atc, function()
                  emit { "ffi", n, "snprintf", "ptr,u64,cstr,i32>i32", ta, 64, fm, av, noescape = true }
                end)
              else
                local fv = to_float_val(av, atc)
                emit { "ffi", n, "snprintf", "ptr,u64,cstr,f64>i32", ta, 64, fm, fv, noescape = true }
              end
              emit { "bin", "add", n1, n, 1, inputs = { [n] = { tag = hir.INT } } }
              emit { "ralloc", buf, n1, inputs = { [n1] = { tag = hir.INT } } }
              emit { "addr", da, buf }
              emit { "ffi", r, "memcpy", "ptr,ptr,u64>ptr", da, ta, n, noescape = true }
              lib.emit_finish_str_with(emit, nested, temp, seg, buf, n)
              parts[#parts + 1] = seg
            end
            i = e + 1
          end
        else
          lit = lit .. ch; i = i + 1
        end
      end
      flush_lit()
      if #parts == 0 then return emit_str_lit("", dst) end
      local acc = parts[1]
      for k = 2, #parts do acc = emit_concat_pair(acc, parts[k], k == #parts and dst or nil) end
      if dst and acc ~= dst then move(dst, acc); return dst end
      return acc
    end

    local function emit_string_call(mname, a_nodes, dst, tail, multi_dsts)
      if mname == "len" and #a_nodes == 1 then
        local sv = expr(a_nodes[1])
        local d = dst or temp()
        emit { "load", d, sv, LEN, inputs = add_input(nil, sv, hir.GROW) }
        if tail then emit { "ret", d }; return nil end
        return mark_int(d)
      elseif mname == "byte" and (#a_nodes == 1 or #a_nodes == 2) then
        local sv = expr(a_nodes[1])
        local slen, sb, idx, c, d = temp(), temp(), temp(), temp(), dst or temp()
        emit { "load", slen, sv, LEN, inputs = add_input(nil, sv, hir.GROW) }
        if #a_nodes == 2 then
          local iv = expr(a_nodes[2])
          with_int(iv, tclass((expr_type(a_nodes[2]))), function() move(idx, iv) end)
        else
          emit { "const", idx, 1 }
        end
        emit { "bin", "lt", c, idx, 0, inputs = { [idx] = { tag = hir.INT } } }
        emit { "if", c, nested(function()
          emit { "bin", "add", idx, idx, slen, inputs = { [idx] = { tag = hir.INT }, [slen] = { tag = hir.INT } } }
          emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
        end), {}, inputs = { [c] = { tag = hir.INT } } }
        emit { "bin", "lt", c, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
        emit { "if", c, { { "const", d, alu.NIL } }, nested(function()
          emit { "bin", "lt", c, slen, idx, inputs = { [slen] = { tag = hir.INT }, [idx] = { tag = hir.INT } } }
          emit { "if", c, { { "const", d, alu.NIL } }, nested(function()
            local idx0 = temp()
            emit { "bin", "sub", idx0, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
            emit { "load", sb, sv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, sv, hir.GROW) }
            emit { "rload", d, "u8", sb, idx0, inputs = { [sb] = { tag = hir.RAW }, [idx0] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end), inputs = { [c] = { tag = hir.INT } } }
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "sub" and (#a_nodes == 2 or #a_nodes == 3) then
        local sv, iv = expr(a_nodes[1]), expr(a_nodes[2])
        local jv = #a_nodes == 3 and expr(a_nodes[3]) or -1
        local d = dst or temp()
        with_int(iv, tclass((expr_type(a_nodes[2]))), function()
          with_int(jv, #a_nodes == 3 and tclass((expr_type(a_nodes[3]))) or "int", function()
            emit { "call", d, lib.get_strsub_helper(lib_ctx), { sv, iv, jv } }
          end)
        end)
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "rep" and (#a_nodes == 2 or #a_nodes == 3) then
        local sv, nv = expr(a_nodes[1]), expr(a_nodes[2])
        local sepv = #a_nodes == 3 and expr(a_nodes[3]) or alu.NIL
        local d = dst or temp()
        with_int(nv, tclass((expr_type(a_nodes[2]))), function()
          emit { "call", d, lib.get_strrep_helper(lib_ctx), { sv, nv, sepv } }
        end)
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "char" then
        local n = #a_nodes
        local d, buf = dst or temp(), temp()
        emit { "ralloc", buf, n + 1 }
        for k = 1, n do
          local v = expr(a_nodes[k])
          with_int(v, tclass((expr_type(a_nodes[k]))), function()
            emit { "rstore", "u8", buf, k - 1, v, inputs = add_input({ [buf] = { tag = hir.RAW } }, v, hir.INT) }
          end)
        end
        lib.emit_finish_str_with(emit, nested, temp, d, buf, n)
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "lower" or mname == "upper" then
        local sv = expr(a_nodes[1])
        local d = dst or temp()
        emit { "call", d, lib.get_strcase_helper(lib_ctx, mname == "upper"), { sv } }
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "reverse" and #a_nodes == 1 then
        local sv = expr(a_nodes[1])
        local d = dst or temp()
        emit { "call", d, lib.get_strrev_helper(lib_ctx), { sv } }
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "find" and #a_nodes >= 2 then
        local sv, pv = expr(a_nodes[1]), expr(a_nodes[2])
        local initv = #a_nodes >= 3 and expr(a_nodes[3]) or 1
        local plainv = 0
        if #a_nodes >= 4 then
          local pv4 = expr(a_nodes[4])
          plainv = emit_truth(pv4, expr_type(a_nodes[4]), a_nodes[4])
          if type(plainv) == "string" then plainv = bool_to_int(plainv) end
        end
        local fn = lib.get_strfind_helper(lib_ctx)
        if multi_dsts then
          with_int(initv, #a_nodes >= 3 and tclass((expr_type(a_nodes[3]))) or "int", function()
            emit { "mcall", nil, multi_dsts, fn, { sv, pv, initv, plainv } }
          end)
          return multi_dsts[1]
        end
        local st, en = dst or temp(), temp()
        with_int(initv, #a_nodes >= 3 and tclass((expr_type(a_nodes[3]))) or "int", function()
          emit { "mcall", nil, { st, en }, fn, { sv, pv, initv, plainv } }
        end)
        if tail then emit { "ret", st }; return nil end
        return st
      elseif mname == "match" and #a_nodes >= 2 then
        local sv, pv = expr(a_nodes[1]), expr(a_nodes[2])
        local initv = #a_nodes >= 3 and expr(a_nodes[3]) or 1
        local d = dst or temp()
        with_int(initv, #a_nodes >= 3 and tclass((expr_type(a_nodes[3]))) or "int", function()
          emit { "call", d, lib.get_strmatch_helper(lib_ctx), { sv, pv, initv } }
        end)
        if tail then emit { "ret", d }; return nil end
        return d
      elseif mname == "format" and #a_nodes >= 1 then
        local vnodes = {}
        for k = 2, #a_nodes do vnodes[#vnodes + 1] = a_nodes[k] end
        local d = emit_string_format(a_nodes[1], vnodes, dst)
        if tail then emit { "ret", d }; return nil end
        return d
      end
      error("teal: unsupported string." .. tostring(mname), 0)
    end

    local MATH_FFI1 = {
      sin = true, cos = true, tan = true, asin = true, acos = true,
      exp = true, sinh = true, cosh = true, tanh = true,
    }

    local function emit_math_call(mname, a_nodes, dst, tail)
      local d = dst or temp()
      if MATH_UN[mname] and #a_nodes == 1 then
        local a = expr(a_nodes[1])
        local atc = cur_mod.is_lua and "any" or tclass((expr_type(a_nodes[1])))
        with_num(a, atc, function(tka)
          emit { "un", mname, d, a, inputs = add_input(nil, a, tka) }
        end)
      elseif MATH_FFI1[mname] and #a_nodes == 1 then
        local fv = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
        emit { "ffi", d, mname, "f64>f64", fv }
      elseif mname == "atan" and (#a_nodes == 1 or #a_nodes == 2) then
        local y = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
        if #a_nodes == 2 then
          local x = to_float_val(expr(a_nodes[2]), tclass((expr_type(a_nodes[2]))))
          emit { "ffi", d, "atan2", "f64,f64>f64", y, x }
        else
          emit { "ffi", d, "atan", "f64>f64", y }
        end
      elseif mname == "log" and (#a_nodes == 1 or #a_nodes == 2) then
        local x = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
        if #a_nodes == 2 then
          local base = to_float_val(expr(a_nodes[2]), tclass((expr_type(a_nodes[2]))))
          local lx, lb = temp(), temp()
          emit { "ffi", lx, "log", "f64>f64", x }
          emit { "ffi", lb, "log", "f64>f64", base }
          emit { "bin", "div", d, lx, lb, inputs = { [lx] = { tag = hir.FLOAT }, [lb] = { tag = hir.FLOAT } } }
        else
          emit { "ffi", d, "log", "f64>f64", x }
        end
      elseif (mname == "pow" or mname == "fmod") and #a_nodes == 2 then
        local a = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
        local b = to_float_val(expr(a_nodes[2]), tclass((expr_type(a_nodes[2]))))
        emit { "ffi", d, mname, "f64,f64>f64", a, b }
      elseif mname == "deg" and #a_nodes == 1 then
        local x = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
        emit { "bin", "mul", d, x, alu.float(180.0 / math.pi), inputs = add_input(nil, x, hir.FLOAT) }
      elseif mname == "rad" and #a_nodes == 1 then
        local x = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
        emit { "bin", "mul", d, x, alu.float(math.pi / 180.0), inputs = add_input(nil, x, hir.FLOAT) }
      elseif (mname == "min" or mname == "max") and #a_nodes >= 1 then
        local acc = expr(a_nodes[1])
        local acc_tc = tclass((expr_type(a_nodes[1])))
        move(d, acc)
        for k = 2, #a_nodes do
          local v = expr(a_nodes[k])
          local vtc = tclass((expr_type(a_nodes[k])))
          local c = temp()
          with_num(d, acc_tc, function(tka)
            with_num(v, vtc, function(tkb)
              local op = mname == "min" and "lt" or "lt"
              local lhs, rhs = mname == "min" and v or d, mname == "min" and d or v
              local inp = add_input(add_input(nil, lhs, mname == "min" and tkb or tka), rhs, mname == "min" and tka or tkb)
              emit { "bin", op, c, lhs, rhs, inputs = inp }
              emit { "if", c, { { "mov", d, v } }, {}, inputs = { [c] = { tag = hir.INT } } }
            end)
          end)
          if acc_tc == "int" and vtc == "int" then acc_tc = "int" else acc_tc = "float" end
        end
      elseif mname == "tointeger" and #a_nodes == 1 then
        local v = expr(a_nodes[1])
        local tc = tclass((expr_type(a_nodes[1])))
        if tc == "int" then
          move(d, v)
        else
          local k, c = temp(), temp()
          emit { "tag", k, v }
          emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
          emit { "if", c, { { "mov", d, v } }, nested(function()
            emit { "bin", "eq", c, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              local fl = temp()
              emit { "un", "floor", fl, v, inputs = add_input(nil, v, hir.FLOAT) }
              emit { "bin", "eq", c, fl, v, inputs = add_input({ [fl] = { tag = hir.FLOAT } }, v, hir.FLOAT) }
              emit { "if", c, { { "mov", d, fl } }, { { "const", d, alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
            end), { { "const", d, alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end
      elseif mname == "type" and #a_nodes == 1 then
        local v = expr(a_nodes[1])
        local tc = tclass((expr_type(a_nodes[1])))
        if tc == "int" then emit_str_lit("integer", d)
        elseif tc == "float" then emit_str_lit("float", d)
        else
          local k, c = temp(), temp()
          emit { "tag", k, v }
          emit { "bin", "eq", c, k, hir.INT, inputs = { [k] = { tag = hir.INT } } }
          emit { "if", c, nested(function() emit_str_lit("integer", d) end), nested(function()
            emit { "bin", "eq", c, k, hir.FLOAT, inputs = { [k] = { tag = hir.INT } } }
            emit { "if", c, nested(function() emit_str_lit("float", d) end),
                   { { "const", d, alu.NIL } }, inputs = { [c] = { tag = hir.INT } } }
          end), inputs = { [c] = { tag = hir.INT } } }
        end
      elseif mname == "random" then
        local r = temp()
        emit { "ffi", r, "drand48", ">f64" }
        if #a_nodes == 0 then
          move(d, r)
        elseif #a_nodes == 1 then
          local m = to_float_val(expr(a_nodes[1]), tclass((expr_type(a_nodes[1]))))
          local p, fl = temp(), temp()
          emit { "bin", "mul", p, r, m, inputs = { [r] = { tag = hir.FLOAT }, [m] = { tag = hir.FLOAT } } }
          emit { "un", "floor", fl, p, inputs = { [p] = { tag = hir.FLOAT } } }
          emit { "bin", "add", d, fl, 1, inputs = { [fl] = { tag = hir.INT } } }
        else
          local lo = expr(a_nodes[1])
          local hi = expr(a_nodes[2])
          local span, p, fl = temp(), temp(), temp()
          emit { "bin", "sub", span, hi, lo }
          emit { "bin", "add", span, span, 1 }
          local spanf = to_float_val(span, "other")
          emit { "bin", "mul", p, r, spanf, inputs = { [r] = { tag = hir.FLOAT }, [spanf] = { tag = hir.FLOAT } } }
          emit { "un", "floor", fl, p, inputs = { [p] = { tag = hir.FLOAT } } }
          emit { "bin", "add", d, fl, lo }
        end
      elseif mname == "randomseed" and #a_nodes == 1 then
        local s = expr(a_nodes[1])
        local r = temp()
        with_int(s, tclass((expr_type(a_nodes[1]))), function()
          emit { "ffi", r, "srand48", "i64>void", s }
        end)
        emit { "const", d, alu.NIL }
      else
        error("teal: unsupported math." .. tostring(mname), 0)
      end
      if tail then emit { "ret", d }; return nil end
      return d
    end

      -- ffi.* compile-time intrinsics
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable"
         and not lookup(fn_node.e1.tk) and fn_node.e1.tk == "ffi" then
        local mname = fn_node.e2.tk
        local d = dst or temp()
        if mname == "data" and #arg_nodes == 1 then
          local av = expr(arg_nodes[1])
          local ati = expr_type(arg_nodes[1])
          local atc = tclass(ati)
          local buf = temp()
          if atc == "string" then
            emit { "load", buf, av, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, av, hir.GROW) }
            emit { "addr", d, buf }
          elseif ati and ati.t == TC.ARRAY and array_spec(ati).ctype then
            -- Omit kind = hir.RAW so empty arrays (GROW_BUF = 0) safely yield NULL (0).
            emit { "load", buf, av, GROW_BUF, inputs = add_input(nil, av, hir.GROW) }
            emit { "addr", d, buf }
          else
            error("teal: ffi.data requires string or typed primitive array at line " .. tostring(call_node.y), 0)
          end
        elseif mname == "cstr" and #arg_nodes == 1 then
          local an = arg_nodes[1]
          if an.kind == "string" then
            emit { "cstr", d, unquote(an.tk) }
          else
            local sv = expr(an)
            local buf = temp()
            emit { "load", buf, sv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, sv, hir.GROW) }
            emit { "addr", d, buf }
          end
        elseif mname == "addr" and #arg_nodes == 1 then
          local xv = expr(arg_nodes[1])
          emit { "addr", d, xv }
        elseif mname == "string" and #arg_nodes >= 1 then
          local pv = expr(arg_nodes[1])
          if #arg_nodes >= 2 then
            local lv = expr(arg_nodes[2])
            with_int(lv, tclass((expr_type(arg_nodes[2]))), function()
              emit { "call", d, lib.get_cbytes_to_str_helper(lib_ctx), { pv, lv }, kind = hir.GROW }
            end)
          else
            emit { "call", d, lib.get_cstr_to_str_helper(lib_ctx), { pv }, kind = hir.GROW }
          end
        elseif mname == "sizeof" and #arg_nodes == 1 then
          local an = arg_nodes[1]
          local sz
          if an.kind == "string" then
            local cn = unquote(an.tk)
            local cs = cur_mod.cstructs[cn] or cstruct_by_name[cn]
            sz = cs and cs.size or hir.ctype(cn).size
          else
            local cs = resolve_cstruct_arg(an)
            if cs then
              sz = cs.size
            else
              local ti = expr_type(an)
              local tc = tclass(ti)
              if tc == "float" then sz = 8
              elseif tc == "int" then sz = 4
              elseif tc == "bool" then sz = 1
              elseif is_cptr_type(ti) then sz = 8
              else error("teal: ffi.sizeof requires CStruct or C type name at line " .. tostring(call_node.y), 0) end
            end
          end
          d = put(alu.int(sz), dst)
        elseif mname == "offsetof" and #arg_nodes == 2 then
          local cs = resolve_cstruct_arg(arg_nodes[1])
          if not cs or arg_nodes[2].kind ~= "string" then
            error("teal: ffi.offsetof requires (CStruct, \"field\") at line " .. tostring(call_node.y), 0)
          end
          local off = cs.offsets[unquote(arg_nodes[2].tk)]
          if off == nil then
            error("teal: unknown CStruct field '" .. unquote(arg_nodes[2].tk) .. "' on " .. cs.name, 0)
          end
          d = put(alu.int(off), dst)
        elseif mname == "new" and #arg_nodes == 1 then
          local cs = resolve_cstruct_arg(arg_nodes[1])
          if not cs then error("teal: ffi.new requires a CStruct type at line " .. tostring(call_node.y), 0) end
          emit { "ralloc", d, cs.size }
        elseif mname == "malloc" and #arg_nodes == 1 then
          local nv = expr(arg_nodes[1])
          emit { "ffi", d, "malloc", "u64>ptr", nv }
        elseif mname == "free" and #arg_nodes == 1 then
          emit { "ffi", temp(), "free", "ptr>void", expr(arg_nodes[1]), noescape = true }
          d = put(alu.NIL, dst)
        elseif mname == "copy" and #arg_nodes == 3 then
          emit { "ffi", temp(), "memmove", "ptr,ptr,u64>ptr",
                 expr(arg_nodes[1]), expr(arg_nodes[2]), expr(arg_nodes[3]), noescape = true }
          d = put(alu.NIL, dst)
        elseif mname == "fill" and #arg_nodes == 3 then
          emit { "ffi", temp(), "memset", "ptr,i32,u64>ptr",
                 expr(arg_nodes[1]), expr(arg_nodes[2]), expr(arg_nodes[3]), noescape = true }
          d = put(alu.NIL, dst)
        elseif mname == "cast" and #arg_nodes == 2 then
          d = expr(arg_nodes[1], dst)
        elseif mname == "ptr_add" and #arg_nodes == 2 then
          local pv = expr(arg_nodes[1])
          local nv = expr(arg_nodes[2])
          local elem = ptr_elem_spec(expr_ptr_str(arg_nodes[1]), cur_mod)
          with_int(nv, tclass((expr_type(arg_nodes[2]))), function()
            local off = byte_off(nv, elem.size)
            lib.emit_ptr_add_int_with(emit, nested, temp, pv, off, d)
          end)
        else
          error("teal: unsupported ffi." .. tostring(mname) .. " at line " .. tostring(call_node.y), 0)
        end
        if tail then emit { "ret", d }; return nil end
        return d
      end
      -- Direct ffi.bind call (local binding, module-level binding, or imported module binding).
      if fn_node.kind == "variable" then
        local lb = lookup(fn_node.tk)
        if lb and lb.ffi_bind then return emit_ffi_call(lb.ffi_bind, arg_nodes, dst, tail, multi_dsts) end
        if not lb and cur_mod.ffi_fns[fn_node.tk] then
          return emit_ffi_call(cur_mod.ffi_fns[fn_node.tk], arg_nodes, dst, tail, multi_dsts)
        end
      elseif fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable"
             and not lookup(fn_node.e1.tk) and cur_mod.imports[fn_node.e1.tk] then
        local dep = cur_mod.imports[fn_node.e1.tk]
        local ef = dep.export_ffi["__export"] and dep.export_ffi["__export"][fn_node.e2.tk]
        if ef then return emit_ffi_call(ef, arg_nodes, dst, tail, multi_dsts) end
      end

      -- type(x) intrinsic -> G_STR
    if fn_node.kind == "variable" and fn_node.tk == "type" and #arg_nodes == 1 then
        local v = expr(arg_nodes[1])
        local vti = expr_type(arg_nodes[1])
        local d = emit_type_str(v, vti, dst)
        if tail then emit { "ret", d }; return nil end
        return d
      end
      -- assert(cond [, msg])
      if fn_node.kind == "variable" and fn_node.tk == "assert" and #arg_nodes >= 1 then
        local cv = expr(arg_nodes[1])
        local cti = expr_type(arg_nodes[1])
        local cond = emit_truth(cv, cti, arg_nodes[1])
        emit { "if", cond, {}, nested(function()
          local msg = #arg_nodes >= 2 and expr(arg_nodes[2]) or emit_str_lit("assertion failed!")
          emit { "throw", msg }
        end) }
        if multi_dsts then
          if multi_dsts[1] then move(multi_dsts[1], cv) end
          for k = 2, #multi_dsts do
            local v = arg_nodes[k] and expr(arg_nodes[k]) or alu.NIL
            move(multi_dsts[k], v)
          end
          return multi_dsts[1]
        end
        if tail then emit { "ret", cv }; return nil end
        return put(cv, dst)
      end
      -- error([msg])
      if fn_node.kind == "variable" and fn_node.tk == "error" then
        local msg = #arg_nodes >= 1 and expr(arg_nodes[1]) or emit_str_lit("error")
        emit { "throw", msg }
        return put(alu.NIL, dst)
      end
      -- pcall(f, ...)
      if fn_node.kind == "variable" and fn_node.tk == "pcall" and #arg_nodes >= 1 then
        local f_node = arg_nodes[1]
        local cargs_nodes = {}
        for k = 2, #arg_nodes do cargs_nodes[#cargs_nodes + 1] = arg_nodes[k] end
        local rets = multi_dsts or { dst or temp() }
        local va_tail = info.dyn_va_var and #cargs_nodes > 0 and cargs_nodes[#cargs_nodes].kind == "..."
        if f_node.kind == "variable" and not lookup(f_node.tk) and fn_map[f_node.tk]
           and not cur_mod.is_lua and not va_tail then
          local cinfo = fn_map[f_node.tk]
          local p_args = expand_call_args(cargs_nodes)
          local margs = prepend_mod_args(cinfo, p_args)
          emit { "mcall", nil, rets, cinfo.hname, margs, pcall = true }
        elseif cur_mod.is_lua or is_dyn_ti(expr_type(f_node)) or va_tail then
          local cb = expr(f_node)
          local r1
          if va_tail then
            local av = pack_dyn_call_argv(cargs_nodes)
            r1 = dyn.emit_dyn_call_argv(lib_ctx, emit, nested, temp, cb, av, dst, multi_dsts, true)
          else
            local ea = expand_call_args(cargs_nodes)
            r1 = dyn.emit_dyn_call(lib_ctx, emit, nested, temp, cb, ea, dst, multi_dsts, true)
          end
          if tail and not multi_dsts then emit { "ret", r1 }; return nil end
          return r1
        else
          local cb = expr(f_node)
          local fn_ptr = temp()
          emit { "load", fn_ptr, cb, 0, inputs = add_input(nil, cb, hir.TABLE) }
          local p_args = { cb }
          local ea = expand_call_args(cargs_nodes)
          for k = 1, #ea do p_args[#p_args + 1] = ea[k] end
          emit { "mcalli", nil, rets, fn_ptr, p_args, pcall = true }
        end
        if tail and not multi_dsts then emit { "ret", rets[1] }; return nil end
        return rets[1]
      end
      -- G2 metatable / raw / iterator builtins
      if fn_node.kind == "variable" and not lookup(fn_node.tk) then
        local bname = fn_node.tk
        if bname == "setmetatable" and #arg_nodes == 2 then
          local d = dst or temp()
          emit { "call", d, dyn.get_setmetatable_helper(lib_ctx), { expr(arg_nodes[1]), expr(arg_nodes[2]) } }
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "getmetatable" and #arg_nodes == 1 then
          local d = dst or temp()
          emit { "call", d, dyn.get_getmetatable_helper(lib_ctx), { expr(arg_nodes[1]) } }
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "rawget" and #arg_nodes == 2 then
          local d = dst or temp()
          emit { "call", d, dyn.get_rawget_index_helper(lib_ctx), { expr(arg_nodes[1]), expr(arg_nodes[2]) } }
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "rawset" and #arg_nodes == 3 then
          local tv = expr(arg_nodes[1])
          local kv = expr(arg_nodes[2])
          local vv = expr(arg_nodes[3])
          emit { "call", temp(), dyn.get_rawset_index_helper(lib_ctx), { tv, kv, vv } }
          local d = put(tv, dst)
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "rawequal" and #arg_nodes == 2 then
          local eq = dyn.emit_raweq_int(lib_ctx, emit, nested, temp, expr(arg_nodes[1]), expr(arg_nodes[2]), false)
          local d = dst or temp()
          int_to_bool(eq, d)
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "rawlen" and #arg_nodes == 1 then
          local d = dyn.emit_rawlen(lib_ctx, emit, nested, temp, expr(arg_nodes[1]), dst)
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "next" and #arg_nodes >= 1 then
          local tv = expr(arg_nodes[1])
          local kv = #arg_nodes >= 2 and expr(arg_nodes[2]) or alu.NIL
          if multi_dsts then
            local nr = temp()
            emit { "mcall", nr, multi_dsts, dyn.get_next_helper(lib_ctx), { tv, kv } }
            dyn.emit_norm_mrets(emit, nested, temp, nr, multi_dsts)
            return multi_dsts[1]
          end
          local d = dst or temp()
          emit { "call", d, dyn.get_next_helper(lib_ctx), { tv, kv } }
          if tail then emit { "ret", d }; return nil end
          return d
        elseif bname == "unpack" and #arg_nodes >= 1 then
          return emit_dyn_table_unpack(arg_nodes, dst, tail, multi_dsts)
        end
      end
      -- tostring(x)
      if fn_node.kind == "variable" and fn_node.tk == "tostring" and #arg_nodes == 1 then
        local v = expr(arg_nodes[1])
        local ti, id = expr_type(arg_nodes[1])
        local d = emit_tostring_val(v, ti, id, dst)
        if tail then emit { "ret", d }; return nil end
        return d
      end
      -- tonumber(x [, base])
      if fn_node.kind == "variable" and fn_node.tk == "tonumber" and #arg_nodes >= 1 then
        local v = expr(arg_nodes[1])
        local ati = expr_type(arg_nodes[1])
        local tc = tclass(ati)
        local d = dst or temp()
        if tc == "any" then
          local bv = #arg_nodes >= 2 and expr(arg_nodes[2]) or nil
          dyn.emit_tonumber(lib_ctx, emit, nested, temp, v, bv, d)
        elseif tc == "int" or tc == "float" then
          move(d, v)
        else
          local base = #arg_nodes >= 2 and expr(arg_nodes[2]) or 0
          with_int(base, #arg_nodes >= 2 and tclass((expr_type(arg_nodes[2]))) or "int", function()
            emit { "call", d, lib.get_tonumber_helper(lib_ctx), { v, base } }
          end)
        end
        if tail then emit { "ret", d }; return nil end
        return d
      end
      -- print(...)
      if fn_node.kind == "variable" and fn_node.tk == "print" then
        local tab_s = #arg_nodes > 1 and emit_str_lit("\t") or nil
        local nl_s = emit_str_lit("\n")
        for k = 1, #arg_nodes do
          if k > 1 then emit_str_write_fd(1, tab_s) end
          local v = expr(arg_nodes[k])
          local ti, id = expr_type(arg_nodes[k])
          emit_str_write_fd(1, emit_tostring_val(v, ti, id))
        end
        emit_str_write_fd(1, nl_s)
        if tail then emit { "ret", alu.NIL }; return nil end
        return put(alu.NIL, dst)
      end
      -- math.* intrinsics (Layer 0 + Layer 2 libm)
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "math" then
        return emit_math_call(fn_node.e2.tk, arg_nodes, dst, tail)
      end
      -- string.* intrinsics (Layer 0 + Layer 1 pure HIR + snprintf format)
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "string" then
        return emit_string_call(fn_node.e2.tk, arg_nodes, dst, tail, multi_dsts)
      end
      -- os.* intrinsics (Layer 2 libc)
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "os" then
        local mname = fn_node.e2.tk
        local d = dst or temp()
        if mname == "clock" then
          local ck = temp()
          emit { "ffi", ck, "clock", ">i64" }
          local ckf = to_float_val(ck, "other")
          emit { "bin", "div", d, ckf, alu.float(1000000.0), inputs = { [ckf] = { tag = hir.FLOAT } } }
        elseif mname == "time" then
          emit { "ffi", d, "time", "i64>i64", 0 }
        elseif mname == "getenv" and #arg_nodes == 1 then
          local sv = expr(arg_nodes[1])
          local sb, sa, p = temp(), temp(), temp()
          emit { "load", sb, sv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, sv, hir.GROW) }
          emit { "addr", sa, sb }
          emit { "ffi", p, "getenv", "ptr>ptr", sa, noescape = true }
          emit { "call", d, lib.get_cstr_to_str_helper(lib_ctx), { p } }
        elseif mname == "exit" then
          local code = #arg_nodes >= 1 and expr(arg_nodes[1]) or 0
          local r = temp()
          emit { "ffi", r, "exit", "i32>void", code }
          emit { "const", d, alu.NIL }
        else
          error("teal: unsupported os." .. tostring(mname), 0)
        end
        if tail then emit { "ret", d }; return nil end
        return d
      end
      -- io.* intrinsics (Layer 2 libc)
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "io" then
        local mname = fn_node.e2.tk
        local d = dst or temp()
        if mname == "write" then
          for k = 1, #arg_nodes do
            local v = expr(arg_nodes[k])
            local ti, id = expr_type(arg_nodes[k])
            emit_str_write_fd(1, emit_tostring_val(v, ti, id))
          end
          emit { "const", d, alu.NIL }
        elseif mname == "flush" then
          local r = temp()
          emit { "ffi", r, "fflush", "ptr>i32", 0, noescape = true }
          emit { "const", d, alu.TRUE }
        elseif mname == "open" and #arg_nodes >= 1 then
          local pv = expr(arg_nodes[1])
          local mv = #arg_nodes >= 2 and expr(arg_nodes[2]) or emit_str_lit("r")
          local pb, pa, mb, ma, fp, c = temp(), temp(), temp(), temp(), temp(), temp()
          emit { "load", pb, pv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, pv, hir.GROW) }
          emit { "addr", pa, pb }
          emit { "load", mb, mv, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, mv, hir.GROW) }
          emit { "addr", ma, mb }
          emit { "ffi", fp, "fopen", "ptr,ptr>ptr", pa, ma, noescape = true }
          local kfp, cfp = temp(), temp()
          emit { "tag", kfp, fp }
          emit { "bin", "eq", cfp, kfp, hir.INT, inputs = { [kfp] = { tag = hir.INT } } }
          emit { "if", cfp,
            { { "bin", "eq", c, fp, 0, inputs = { [fp] = { tag = hir.INT } } } },
            { { "bin", "eq", c, fp, 0, inputs = { [fp] = { tag = hir.FLOAT } } } },
            inputs = { [cfp] = { tag = hir.INT } } }
          emit { "if", c, { { "const", d, alu.NIL } }, { { "mov", d, fp } }, inputs = { [c] = { tag = hir.INT } } }
        else
          error("teal: unsupported io." .. tostring(mname), 0)
        end
        if tail then emit { "ret", d }; return nil end
        return d
      end
      -- table.* intrinsics (monomorphic over G_F64 / G_I32 / G_U8 / G_VAL, plus DynTable in any/.lua)
      if fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and fn_node.e1.tk == "table" then
        local mname = fn_node.e2.tk
        local a1_ti = arg_nodes[1] and expr_type(arg_nodes[1]) or nil
        if is_dyn_ti(a1_ti) and mname ~= "create" then
          local t = expr(arg_nodes[1])
          if mname == "insert" and #arg_nodes == 2 then
            local val = expr(arg_nodes[2])
            emit { "call", temp(), dyn.get_tinsert_helper(lib_ctx), { t, val }, kind = hir.INT }
            if tail then emit { "ret", alu.NIL }; return nil end
            return put(alu.NIL, dst)
          elseif mname == "remove" and (#arg_nodes == 1 or #arg_nodes == 2) then
            local pos = #arg_nodes == 2 and expr(arg_nodes[2]) or 0
            local d = dst or temp()
            with_int(pos, #arg_nodes == 2 and tclass((expr_type(arg_nodes[2]))) or "int", function()
              emit { "call", d, dyn.get_tremove_helper(lib_ctx), { t, pos } }
            end)
            if tail then emit { "ret", d }; return nil end
            return d
          elseif mname == "concat" and #arg_nodes >= 1 then
            local sep = #arg_nodes >= 2 and expr(arg_nodes[2]) or emit_str_lit("")
            local iv = #arg_nodes >= 3 and expr(arg_nodes[3]) or 0
            local jv = #arg_nodes >= 4 and expr(arg_nodes[4]) or -1
            local d = dst or temp()
            with_int(iv, #arg_nodes >= 3 and tclass((expr_type(arg_nodes[3]))) or "int", function()
              with_int(jv, #arg_nodes >= 4 and tclass((expr_type(arg_nodes[4]))) or "int", function()
                emit { "call", d, dyn.get_tconcat_helper(lib_ctx), { t, sep, iv, jv }, kind = hir.GROW }
              end)
            end)
            if tail then emit { "ret", d }; return nil end
            return d
          elseif mname == "sort" and (#arg_nodes == 1 or #arg_nodes == 2) then
            if #arg_nodes == 2 then
              emit { "call", temp(), dyn.get_tsort_helper(lib_ctx, true), { t, expr(arg_nodes[2]) }, kind = hir.INT }
            else
              emit { "call", temp(), dyn.get_tsort_helper(lib_ctx, false), { t }, kind = hir.INT }
            end
            if tail then emit { "ret", alu.NIL }; return nil end
            return put(alu.NIL, dst)
          end
        end
        if mname == "insert" and #arg_nodes == 2 then
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local val = expr(arg_nodes[2])
          local vtc = tclass((expr_type(arg_nodes[2])))
          if sp.is_bool then val = bool_to_int(val); vtc = "int" end
          emit_push(arr, sp, val, vtc)
          if tail then emit { "ret", alu.NIL } end
          return put(alu.NIL, dst)
        elseif mname == "create" and #arg_nodes == 2 then
          local nv = expr(arg_nodes[1])
          local ntc = tclass((expr_type(arg_nodes[1])))
          local fv = expr(arg_nodes[2])
          local ftc = tclass((expr_type(arg_nodes[2])))
          local elem_ti, elem_id = expr_type(arg_nodes[2])
          local fspec = elem_id and flat_recs[elem_id]
          if fspec then
            local d = dst or temp()
            with_int(nv, ntc, function()
              local c = temp()
              emit { "bin", "le", c, 0, nv, inputs = add_input(nil, nv, hir.INT) }
              emit { "if", c, nested(function()
                local _, bufs = emit_soa_alloc(fspec, nv, d)
                local fvals = {}
                for k, fname in ipairs(fspec.fields) do
                  local v = temp()
                  emit { "load", v, fv, fspec.slots[fname], kind = load_kind(fspec.ri.field_types[fname]),
                         inputs = add_input(nil, fv, hir.TABLE) }
                  if fspec.is_bool[fname] then v = bool_to_int(v) end
                  fvals[k] = v
                end
                local j, c2 = temp(), temp()
                emit { "const", j, 0 }
                emit { "loop", nested(function()
                  emit { "bin", "lt", c2, j, nv, inputs = add_input({ [j] = { tag = hir.INT } }, nv, hir.INT) }
                  emit { "if", c2, nested(function()
                    for k, fname in ipairs(fspec.fields) do
                      local off = byte_off(j, fspec.szs[fname])
                      emit_raw_store(fspec.ctypes[fname], bufs[k], off, fvals[k])
                    end
                    emit { "bin", "add", j, j, 1, inputs = { [j] = { tag = hir.INT } } }
                  end), { { "break" } }, inputs = { [c2] = { tag = hir.INT } } }
                end) }
              end), { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
            end)
            if tail then emit { "ret", d }; return nil end
            return d
          end
          local sp = elem_array_spec(elem_ti)
          local d, buf = dst or temp(), temp()
          local is_zero = fv == 0 or fv == alu.FALSE or (is_const(fv) and alu.lit(fv) == "0x0p+0")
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
                      local iv = sp.is_bool and bool_to_int(fv) or fv
                      with_int(iv, sp.is_bool and "int" or ftc, function()
                        local c2 = temp()
                        emit { "bin", "lt", c2, 0, nv, inputs = add_input(nil, nv, hir.INT) }
                        emit { "if", c2, nested(function()
                          local da, r = temp(), temp()
                          emit { "addr", da, buf }
                          emit { "ffi", r, "memset", "ptr,i32,u64>ptr", da, iv, nv }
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
        elseif mname == "insert" and #arg_nodes == 3 then
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local pos = expr(arg_nodes[2])
          local val = expr(arg_nodes[3])
          if sp.is_bool then val = bool_to_int(val) end
          with_int(pos, tclass((expr_type(arg_nodes[2]))), function()
            local call_fn = function()
              emit { "call", temp(), lib.get_tinsert_at_helper(lib_ctx, sp), { arr, pos, val } }
            end
            if sp.req == hir.INT then with_int(val, sp.is_bool and "int" or tclass((expr_type(arg_nodes[3]))), call_fn)
            else call_fn() end
          end)
          if tail then emit { "ret", alu.NIL }; return nil end
          return put(alu.NIL, dst)
        elseif mname == "remove" and (#arg_nodes == 1 or #arg_nodes == 2) then
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local pos = #arg_nodes == 2 and expr(arg_nodes[2]) or 0
          local d = dst or temp()
          with_int(pos, #arg_nodes == 2 and tclass((expr_type(arg_nodes[2]))) or "int", function()
            emit { "call", d, lib.get_tremove_helper(lib_ctx, sp), { arr, pos } }
          end)
          if tail then emit { "ret", d }; return nil end
          return d
        elseif mname == "move" and (#arg_nodes == 4 or #arg_nodes == 5) then
          local a1 = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local fv = expr(arg_nodes[2])
          local ev = expr(arg_nodes[3])
          local tv = expr(arg_nodes[4])
          local a2 = #arg_nodes == 5 and expr(arg_nodes[5]) or a1
          local d = dst or temp()
          with_int(fv, tclass((expr_type(arg_nodes[2]))), function()
            with_int(ev, tclass((expr_type(arg_nodes[3]))), function()
              with_int(tv, tclass((expr_type(arg_nodes[4]))), function()
                emit { "call", d, lib.get_tmove_helper(lib_ctx, sp), { a1, fv, ev, tv, a2 } }
              end)
            end)
          end)
          if tail then emit { "ret", d }; return nil end
          return d
        elseif mname == "concat" and #arg_nodes >= 1 then
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local ekind = sp.ctype == "i32" and "i32" or (sp.ctype == "f64" and "f64" or "str")
          local sep = #arg_nodes >= 2 and expr(arg_nodes[2]) or emit_str_lit("")
          local iv = #arg_nodes >= 3 and expr(arg_nodes[3]) or 1
          local jv = #arg_nodes >= 4 and expr(arg_nodes[4]) or -1
          local d = dst or temp()
          with_int(iv, #arg_nodes >= 3 and tclass((expr_type(arg_nodes[3]))) or "int", function()
            with_int(jv, #arg_nodes >= 4 and tclass((expr_type(arg_nodes[4]))) or "int", function()
              emit { "call", d, lib.get_tconcat_helper(lib_ctx, ekind), { arr, sep, iv, jv } }
            end)
          end)
          if tail then emit { "ret", d }; return nil end
          return d
        elseif mname == "sort" and (#arg_nodes == 1 or #arg_nodes == 2) then
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          if #arg_nodes == 2 then
            local cmp = expr(arg_nodes[2])
            emit { "call", temp(), lib.get_tsort_helper(lib_ctx, sp, true), { arr, cmp } }
          else
            emit { "call", temp(), lib.get_tsort_helper(lib_ctx, sp, false), { arr } }
          end
          if tail then emit { "ret", alu.NIL }; return nil end
          return put(alu.NIL, dst)
        elseif mname == "unpack" and #arg_nodes >= 1 then
          if cur_mod.is_lua or is_dyn_ti(expr_type(arg_nodes[1])) then
            return emit_dyn_table_unpack(arg_nodes, dst, tail, multi_dsts)
          end
          local arr = expr(arg_nodes[1])
          local sp = array_spec((expr_type(arg_nodes[1])))
          local i1 = #arg_nodes >= 2 and expr(arg_nodes[2]) or 1
          local alen, buf = temp(), temp()
          emit { "load", alen, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
          emit { "load", buf, arr, GROW_BUF, kind = sp.ctype and hir.RAW or hir.ARRAY,
                 inputs = add_input(nil, arr, hir.GROW) }
          local jlim = #arg_nodes >= 3 and expr(arg_nodes[3]) or alen
          local targets = multi_dsts or { dst or temp() }
          local function load_at(td, idx1)
            local idx0, c1, c2 = temp(), temp(), temp()
            emit { "bin", "sub", idx0, idx1, 1, inputs = add_input(nil, idx1, hir.INT) }
            emit { "bin", "le", c1, 0, idx0, inputs = { [idx0] = { tag = hir.INT } } }
            emit { "if", c1, nested(function()
              emit { "bin", "lt", c2, idx0, alen, inputs = { [idx0] = { tag = hir.INT }, [alen] = { tag = hir.INT } } }
              emit { "if", c2, nested(function()
                emit { "bin", "le", c2, idx1, jlim, inputs = add_input({ [idx1] = { tag = hir.INT } }, jlim, hir.INT) }
                emit { "if", c2, nested(function()
                  if sp.ctype then
                    local off = byte_off(idx0, sp.sz)
                    if sp.is_bool then
                      local iv = temp()
                      emit_raw_load(iv, "u8", buf, off)
                      int_to_bool(iv, td)
                    else
                      emit_raw_load(td, sp.ctype, buf, off)
                    end
                  else
                    emit { "load", td, buf, idx0, inputs = add_input(add_input(nil, buf, hir.ARRAY), idx0, hir.INT) }
                  end
                end), { { "const", td, alu.NIL } }, inputs = { [c2] = { tag = hir.INT } } }
              end), { { "const", td, alu.NIL } }, inputs = { [c2] = { tag = hir.INT } } }
            end), { { "const", td, alu.NIL } }, inputs = { [c1] = { tag = hir.INT } } }
          end
          with_int(i1, #arg_nodes >= 2 and tclass((expr_type(arg_nodes[2]))) or "int", function()
            for k = 1, #targets do
              local idx1 = k == 1 and i1 or temp()
              if k > 1 then emit { "bin", "add", idx1, i1, k - 1, inputs = add_input(nil, i1, hir.INT) } end
              load_at(targets[k], idx1)
            end
          end)
          if tail and not multi_dsts then emit { "ret", targets[1] }; return nil end
          return targets[1]
        end
        error("teal: unsupported table." .. tostring(mname), 0)
      end

      local callee_info, args = nil, {}
      local function emit_indirect(cb, fn_ti)
        if cur_mod.is_lua or is_dyn_ti(fn_ti) then
          local r
          if has_dyn_va_tail then
            local av = pack_dyn_call_argv(arg_nodes)
            r = dyn.emit_dyn_call_argv(lib_ctx, emit, nested, temp, cb, av, dst, multi_dsts, false)
          else
            local exp_args = expand_call_args(arg_nodes)
            r = dyn.emit_dyn_call(lib_ctx, emit, nested, temp, cb, exp_args, dst, multi_dsts, false)
          end
          if tail and not multi_dsts then emit { "ret", r }; return nil end
          return r
        end
        local cargs = { cb }
        local exp_args = expand_call_args(arg_nodes)
        for i = 1, #exp_args do cargs[#cargs + 1] = exp_args[i] end
        local fn_ptr = temp()
        emit { "load", fn_ptr, cb, 0, inputs = add_input(nil, cb, hir.TABLE) }
        if multi_dsts then
          emit { "mcalli", nil, multi_dsts, fn_ptr, cargs }
          return multi_dsts[1]
        end
        if tail and not has_local_alloc then
          emit { "taili", fn_ptr, cargs }
          return nil
        end
        local d = dst or temp()
        emit { "calli", d, fn_ptr, cargs }
        if tail then emit { "ret", d }; return nil end
        return d
      end

      if fn_node.kind == "op" and fn_node.op.op == ":" then
        local oti, rid = expr_type(fn_node.e1)
        local mname = fn_node.e2.tk
        if is_dyn_ti(oti) then
          local obj_val = expr(fn_node.e1)
          local fn_val = dyn.emit_getfield(lib_ctx, emit, nested, temp, obj_val, dyn.intern_sym(lib_ctx, mname), nil, mname)
          local r
          if has_dyn_va_tail then
            local av = pack_dyn_call_argv(arg_nodes, { obj_val })
            r = dyn.emit_dyn_call_argv(lib_ctx, emit, nested, temp, fn_val, av, dst, multi_dsts, false)
          else
            local cargs = { obj_val }
            local exp_args = expand_call_args(arg_nodes)
            for i = 1, #exp_args do cargs[#cargs + 1] = exp_args[i] end
            r = dyn.emit_dyn_call(lib_ctx, emit, nested, temp, fn_val, cargs, dst, multi_dsts, false)
          end
          if tail and not multi_dsts then emit { "ret", r }; return nil end
          return r
        end
        if oti and tclass(oti) == "string" then
          local sargs = { fn_node.e1 }
          for k = 1, #arg_nodes do sargs[#sargs + 1] = arg_nodes[k] end
          return emit_string_call(mname, sargs, dst, tail, multi_dsts)
        end
        if oti and oti.str == "FILE" then
          local fp = expr(fn_node.e1)
          local d = dst or temp()
          if mname == "write" then
            for k = 1, #arg_nodes do
              local v = expr(arg_nodes[k])
              local ti, id = expr_type(arg_nodes[k])
              emit_file_write_str(fp, emit_tostring_val(v, ti, id))
            end
            move(d, fp)
          elseif mname == "flush" then
            local r = temp()
            emit { "ffi", r, "fflush", "ptr>i32", fp, noescape = true }
            emit { "const", d, alu.TRUE }
          elseif mname == "close" then
            local r = temp()
            emit { "ffi", r, "fclose", "ptr>i32", fp, noescape = true }
            emit { "const", d, alu.TRUE }
          elseif mname == "read" then
            local farg = arg_nodes[1]
            if farg and farg.kind == "string" then
              local mode = unquote(farg.tk)
              if mode == "a" or mode == "*a" then
                emit { "call", d, lib.get_file_read_all_helper(lib_ctx), { fp } }
              elseif mode == "l" or mode == "*l" then
                emit { "call", d, lib.get_file_read_line_helper(lib_ctx), { fp } }
              else
                error("teal: unsupported file:read mode '" .. mode .. "'", 0)
              end
            elseif farg then
              local nv = expr(farg)
              with_int(nv, tclass((expr_type(farg))), function()
                emit { "call", d, lib.get_file_read_n_helper(lib_ctx), { fp, nv } }
              end)
            else
              emit { "call", d, lib.get_file_read_line_helper(lib_ctx), { fp } }
            end
          else
            error("teal: unsupported FILE:" .. tostring(mname), 0)
          end
          if tail then emit { "ret", d }; return nil end
          return d
        end
        local obj_val = expr(fn_node.e1)
        if oti and oti.t == TC.INTERFACE and rid then
          args[1] = obj_val
          local exp_args = expand_call_args(arg_nodes)
          for i = 1, #exp_args do args[#args + 1] = exp_args[i] end
          local d = multi_dsts and nil or (dst or temp())
          local rets = multi_dsts
          emit_iface_dispatch(obj_val, rid, function(impl_rid)
            local m = rec_methods[impl_rid] and rec_methods[impl_rid][mname]
            if not m then emit { "halt", hir.ERR_TYPE }; return end
            local margs = prepend_mod_args(m, args)
            if rets then
              emit { "mcall", nil, rets, m.hname, margs }
            else
              call_target_info(m, args, d, false)
            end
          end)
          if rets then return rets[1] end
          if tail then emit { "ret", d }; return nil end
          return d
        end
        local m = rid and rec_methods[rid] and rec_methods[rid][mname]
        if not m then error("teal: unknown method " .. tostring(mname), 0) end
        callee_info = m
        args[1] = obj_val
        local exp_args = expand_call_args(arg_nodes)
        for i = 1, #exp_args do args[#args + 1] = exp_args[i] end
      elseif fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable"
             and not lookup(fn_node.e1.tk) and cur_mod.imports[fn_node.e1.tk] then
        local dep = cur_mod.imports[fn_node.e1.tk]
        if dep.is_lua_dep then
          local mv = mod_vars[dep.mid]
          local mod_val = temp()
          emit { "load", mod_val, mv, dep.state_slots["__export"], inputs = add_input(nil, mv, hir.TABLE) }
          local fname = fn_node.e2.tk
          local fn_val = dyn.emit_getfield(lib_ctx, emit, nested, temp, mod_val, dyn.intern_sym(lib_ctx, fname), nil, fname)
          local raw_r
          if has_dyn_va_tail then
            local av = pack_dyn_call_argv(arg_nodes)
            raw_r = dyn.emit_dyn_call_argv(lib_ctx, emit, nested, temp, fn_val, av, multi_dsts and nil or dst, multi_dsts, false)
          else
            local ea = expand_call_args(arg_nodes)
            raw_r = dyn.emit_dyn_call(lib_ctx, emit, nested, temp, fn_val, ea, multi_dsts and nil or dst, multi_dsts, false)
          end
          if not cur_mod.is_lua then
            if multi_dsts then
              local rti = type_of(call_node)
              local tup = rti and rti.t == TC.TUPLE and rti.types
              if tup then
                for j = 1, math.min(#multi_dsts, #tup) do
                  local et = resolve(tup[j])
                  local tc = tclass(et)
                  if tc == "int" or tc == "float" or tc == "bool" or tc == "string" then
                    dyn.emit_boundary_coerce(lib_ctx, emit, nested, temp, multi_dsts[j], tc, multi_dsts[j])
                  end
                end
              end
              return multi_dsts[1]
            end
            local rti = type_of(call_node)
            local tc = tclass(rti)
            if tc == "int" or tc == "float" or tc == "bool" or tc == "string" then
              raw_r = dyn.emit_boundary_coerce(lib_ctx, emit, nested, temp, raw_r, tc, dst)
            end
          end
          if tail and not multi_dsts then emit { "ret", raw_r }; return nil end
          return raw_r
        end
        if cur_mod.is_lua and dep.exported_to_lua then
          local mv = mod_vars[dep.mid]
          local mod_val = temp()
          emit { "load", mod_val, mv, dep.state_slots["__export_dyn"], inputs = add_input(nil, mv, hir.TABLE) }
          local fname = fn_node.e2.tk
          local fn_val = dyn.emit_getfield(lib_ctx, emit, nested, temp, mod_val, dyn.intern_sym(lib_ctx, fname), nil, fname)
          local ea = expand_call_args(arg_nodes)
          local r = dyn.emit_dyn_call(lib_ctx, emit, nested, temp, fn_val, ea, multi_dsts and nil or dst, multi_dsts, false)
          if tail and not multi_dsts then emit { "ret", r }; return nil end
          return r
        end
        local m = dep.export_rec_id and rec_methods[dep.export_rec_id] and rec_methods[dep.export_rec_id][fn_node.e2.tk]
        if not m then error("teal: unknown module function " .. fn_node.e1.tk .. "." .. tostring(fn_node.e2.tk), 0) end
        callee_info = m
        args = expand_call_args(arg_nodes)
      elseif fn_node.kind == "op" and fn_node.op.op == "." and fn_node.e1.kind == "variable" and rec_by_name[fn_node.e1.tk] then
        local rid = rec_by_name[fn_node.e1.tk]
        local m = rec_methods[rid] and rec_methods[rid][fn_node.e2.tk]
        if not m then error("teal: unknown record function " .. fn_node.e1.tk .. "." .. tostring(fn_node.e2.tk), 0) end
        callee_info = m
        args = expand_call_args(arg_nodes)
      elseif fn_node.kind == "variable" and lookup(fn_node.tk) and lookup(fn_node.tk).ti
             and lookup(fn_node.tk).ti.t == TC.FUNCTION then
        local b = lookup(fn_node.tk)
        return emit_indirect(emit_read_binding(b), b.ti)
      elseif fn_node.kind == "variable" and not lookup(fn_node.tk) and fn_map[fn_node.tk] then
        callee_info = fn_map[fn_node.tk]
        args = expand_call_args(arg_nodes)
      else
        -- Check __call metamethod on a record/interface variable or expression, else indirect closure call.
        local oti, oid
        if fn_node.kind == "variable" then
          local b = lookup(fn_node.tk)
          if b then oti, oid = b.ti, b.id end
        else
          oti, oid = expr_type(fn_node)
        end
        local mm, is_if = find_metamethod(oti, oid, "__call")
        if mm or is_if then
          local obj_val = expr(fn_node)
          args[1] = obj_val
          local exp_args = expand_call_args(arg_nodes)
          for i = 1, #exp_args do args[#args + 1] = exp_args[i] end
          if mm then
            local margs = prepend_mod_args(mm, args)
            if multi_dsts then emit { "mcall", nil, multi_dsts, mm.hname, margs }; return multi_dsts[1] end
            return call_target_info(mm, args, dst, tail)
          else
            local d = multi_dsts and nil or (dst or temp())
            emit_iface_dispatch(obj_val, oid, function(impl_rid)
              local m = rec_methods[impl_rid] and rec_methods[impl_rid]["__call"]
              if not m then emit { "halt", hir.ERR_TYPE }; return end
              local margs = prepend_mod_args(m, args)
              if multi_dsts then emit { "mcall", nil, multi_dsts, m.hname, margs }
              else call_target_info(m, args, d, false) end
            end)
            if multi_dsts then return multi_dsts[1] end
            if tail then emit { "ret", d }; return nil end
            return d
          end
        end
        -- Fallback: indirect closure call on any function-typed expression.
        return emit_indirect(expr(fn_node), oti)
      end

      if callee_info.is_generic then
        local arg_tis = {}
        local recv_raw_str
        if callee_info.is_method and fn_node.kind == "op" and fn_node.op.op == ":" then
          arg_tis[1] = (expr_type(fn_node.e1))
          recv_raw_str = expr_ptr_str(fn_node.e1)
          for k = 1, #arg_nodes do arg_tis[k + 1] = (expr_type(arg_nodes[k])) end
        else
          for k = 1, #arg_nodes do arg_tis[k] = (expr_type(arg_nodes[k])) end
        end
        callee_info = get_generic_spec(callee_info, arg_tis, recv_raw_str, cur_mod, type_of(call_node))
      end

      if callee_info.is_vararg then
        local va_n = math.max(0, #args - callee_info.fixed_argc)
        callee_info = get_vararg_spec(callee_info, va_n)
      elseif callee_info.is_dyn_vararg then
        if has_dyn_va_tail and #arg_nodes - 1 == callee_info.fixed_argc then
          args[#args + 1] = info.dyn_va_var
        elseif has_dyn_va_tail then
          local cb = emit_escape_fn(callee_info)
          local av = pack_dyn_call_argv(arg_nodes)
          local r = dyn.emit_dyn_call_argv(lib_ctx, emit, nested, temp, cb, av, dst, multi_dsts, false)
          if tail and not multi_dsts then emit { "ret", r }; return nil end
          return r
        else
          local want = callee_info.fixed_argc
          local fixed, extra = {}, {}
          for j = 1, want do fixed[j] = args[j] ~= nil and args[j] or alu.NIL end
          for j = want + 1, #args do extra[#extra + 1] = args[j] end
          fixed[want + 1] = dyn.emit_pack_grow(emit, temp, extra)
          args = fixed
        end
      elseif cur_mod.is_lua then
        if has_dyn_va_tail then
          local cb = emit_escape_fn(callee_info)
          local av = pack_dyn_call_argv(arg_nodes)
          local r = dyn.emit_dyn_call_argv(lib_ctx, emit, nested, temp, cb, av, dst, multi_dsts, false)
          if tail and not multi_dsts then emit { "ret", r }; return nil end
          return r
        end
        local want = callee_info.fixed_argc
        while #args < want do args[#args + 1] = alu.NIL end
        while #args > want do args[#args] = nil end
      end

      if multi_dsts then
        local margs = prepend_mod_args(callee_info, args)
        if callee_info.nrets > 1 then
          if cur_mod.is_lua then
            local nr = temp()
            emit { "mcall", nr, multi_dsts, callee_info.hname, margs }
            dyn.emit_norm_mrets(emit, nested, temp, nr, multi_dsts)
          else
            emit { "mcall", nil, multi_dsts, callee_info.hname, margs }
          end
        else
          local d = multi_dsts[1] or temp()
          emit { "call", d, callee_info.hname, margs, kind = callee_info.ret_kind }
          for j = 2, #multi_dsts do emit { "const", multi_dsts[j], alu.NIL } end
        end
        return multi_dsts[1]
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
          res = re and expr(re, dst) or put(alu.NIL, dst)
        else
          stat(last)
          res = put(alu.NIL, dst)
        end
        inline_depth = inline_depth - 1
        inline_stack[callee_info] = nil
        scopes = saved_scopes
        if tail then emit { "ret", res }; return nil end
        return res
      end

      return call_target_info(callee_info, args, dst, tail)
    end

    local function expr_min_int(n)
      if not n then return nil end
      while n.kind == "paren" do n = n.e1 end
      if n.kind == "integer" then return n.constnum >= 0 and n.constnum or nil end
      if n.kind == "variable" then
        local b = lookup(n.tk)
        if b and not b.boxed then
          if b.shift == 1 then return 1 end
          return b.min_val
        end
        return nil
      end
      if n.kind == "op" and n.e2 then
        local op = n.op.op
        if op == "+" then
          local a, b = expr_min_int(n.e1), expr_min_int(n.e2)
          if a and b and a >= 0 and b >= 0 and a + b <= 0x7fffffff then return a + b end
        elseif op == "-" and n.e2.kind == "integer" and n.e2.constnum >= 0 then
          local a = expr_min_int(n.e1)
          if a and a - n.e2.constnum >= 0 then return a - n.e2.constnum end
        end
      end
      return nil
    end

    local function while_is_monotone_inc(stmts, name)
      local saw_assign = false
      local function scan(ss)
        for _, st2 in ipairs(ss or {}) do
          local k2 = st2.kind
          if k2 == "assignment" then
            for j, v in ipairs(st2.vars or {}) do
              if v.kind == "variable" and v.tk == name then
                saw_assign = true
                local e = st2.exps and st2.exps[j]
                while e and e.kind == "paren" do e = e.e1 end
                if not (e and e.kind == "op" and e.op.op == "+" and e.e1 and e.e2) then return false end
                local l, r = e.e1, e.e2
                while l.kind == "paren" do l = l.e1 end
                while r.kind == "paren" do r = r.e1 end
                local other
                if l.kind == "variable" and l.tk == name then other = r
                elseif r.kind == "variable" and r.tk == name then other = l
                else return false end
                local m = expr_min_int(other)
                if not (m and m >= 1) then return false end
              end
            end
          elseif k2 == "if" then
            for _, blk in ipairs(st2.if_blocks or {}) do
              if not scan(blk.body) then return false end
            end
          elseif k2 == "fornum" or k2 == "forin" or k2 == "while" or k2 == "repeat" or k2 == "do" then
            if not scan(st2.body) then return false end
          end
        end
        return true
      end
      return scan(stmts) and saw_assign
    end

    -- Returns (idx_val, tc, is_0based, nonneg).
    -- Folds 1-based `- 1` with constant `±c` offsets and proves `>= 0` when `min_val` guarantees it.
    local function array_index(i_node)
      while i_node.kind == "paren" do i_node = i_node.e1 end
      if i_node.kind == "integer" and i_node.constnum >= 1 then
        return alu.int(i_node.constnum - 1), "sure_int", true, true
      end
      if i_node.kind == "variable" then
        local b = lookup(i_node.tk)
        if b and b.shift == 1 then return b.var, "sure_int", true, true end
        if b and not b.boxed and b.min_val and b.min_val >= 1 then
          local idx = temp()
          with_int(b.var, sure_int[b.var] and "sure_int" or "int", function()
            emit { "bin", "sub", idx, b.var, 1, inputs = add_input(nil, b.var, hir.INT) }
          end)
          return mark_int(idx), "sure_int", true, true
        end
      end
      if i_node.kind == "op" and (i_node.op.op == "-" or i_node.op.op == "+") and i_node.e2
         and i_node.e2.kind == "integer" then
        local c = i_node.op.op == "+" and i_node.e2.constnum or -i_node.e2.constnum
        local lhs = i_node.e1
        while lhs.kind == "paren" do lhs = lhs.e1 end
        if lhs.kind == "variable" then
          local b = lookup(lhs.tk)
          if b and b.shift == 1 then
            if c == 0 then return b.var, "sure_int", true, true end
            local idx = temp()
            if c > 0 then emit { "bin", "add", idx, b.var, c, inputs = add_input(nil, b.var, hir.INT) }
            else emit { "bin", "sub", idx, b.var, -c, inputs = add_input(nil, b.var, hir.INT) } end
            return mark_int(idx), "sure_int", true, (c >= 0)
          end
          local delta0 = c - 1
          if b and not b.boxed and b.min_val and b.min_val + delta0 >= 0
             and delta0 >= -0x7fffffff and delta0 <= 0x7fffffff then
            local idx = temp()
            with_int(b.var, sure_int[b.var] and "sure_int" or "int", function()
              if delta0 == 0 then move(idx, b.var)
              elseif delta0 > 0 then emit { "bin", "add", idx, b.var, delta0, inputs = add_input(nil, b.var, hir.INT) }
              else emit { "bin", "sub", idx, b.var, -delta0, inputs = add_input(nil, b.var, hir.INT) } end
            end)
            return mark_int(idx), "sure_int", true, true
          end
        end
        local delta0 = c - 1
        if delta0 >= -0x7fffffff and delta0 <= 0x7fffffff then
          local base = expr(lhs)
          local btc = tclass((expr_type(lhs)))
          local idx = temp()
          with_int(base, btc, function()
            if delta0 == 0 then move(idx, base)
            elseif delta0 > 0 then emit { "bin", "add", idx, base, delta0, inputs = add_input(nil, base, hir.INT) }
            else emit { "bin", "sub", idx, base, -delta0, inputs = add_input(nil, base, hir.INT) } end
          end)
          return idx, "int", true, false
        end
      end
      local i = expr(i_node)
      local itc = tclass((expr_type(i_node)))
      if is_const(i) and alu.kind(i) == "int" then return alu.int(i - 1), itc, true, (i >= 1) end
      return i, itc, false, false
    end

    local function emit_cond_core(n)
      if n.kind == "paren" then return emit_cond_core(n.e1) end
      if n.kind == "boolean" then return n.tk == "true" and 1 or 0 end
      if n.kind == "nil" then return 0 end
      if n.kind == "op" then
        local op = n.op.op
        if not n.e2 and op == "not" then
          local c = emit_cond_core(n.e1)
          local d = temp()
          emit { "if", c, { { "const", d, 0 } }, { { "const", d, 1 } } }
          return mark_int(d)
        elseif op == "is" then
          local v = expr(n.e1)
          local vti = expr_type(n.e1)
          return emit_is(v, vti, n.e2, nil)
        elseif op == "==" or op == "~=" then
          local a, b = expr(n.e1), expr(n.e2)
          local ati, aid = expr_type(n.e1)
          local bti, bid = expr_type(n.e2)
          return emit_eq(a, ati, aid, b, bti, bid, op == "~=", nil)
        elseif (op == "<" or op == "<=" or op == ">" or op == ">=") then
          local ati, aid = expr_type(n.e1)
          local bti, bid = expr_type(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            local a, b = expr(n.e1), expr(n.e2)
            return mark_int(dyn.emit_cmp_int(lib_ctx, emit, nested, temp, op, a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti))))
          end
          if (tclass(ati) == "record" or tclass(ati) == "interface")
             and has_metamethod(ati, aid, (op == "<" or op == ">") and "__lt" or "__le") then
            local a, b = expr(n.e1), expr(n.e2)
            local mname = (op == "<" or op == ">") and "__lt" or "__le"
            local args = (op == ">" or op == ">=") and { b, a } or { a, b }
            return bool_to_int(emit_meta_call(ati, aid, mname, args, nil))
          end
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass(ati), tclass(bti)
          local p = CMP_OPS[op]
          if not p then p = op == ">" and "lt" or "le"; a, b, atc, btc = b, a, btc, atc end
          if is_const(a) and is_const(b) then return alu.prim[p](a, b) end
          local d = temp()
          with_num(a, atc, function(tka)
            with_num(b, btc, function(tkb)
              emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
            end)
          end)
          return mark_int(d)
        elseif op == "@index" then
          local arr_ti = expr_type(n.e1)
          if arr_ti and arr_ti.t == TC.ARRAY then
            local sp = array_spec(arr_ti)
            if sp.is_bool then
              local arr = expr(n.e1)
              local i, itc, is_c, nonneg = array_index(n.e2)
              local d = temp()
              local function do_get_b(idx)
                local ln, c = temp(), temp()
                local bad = { { "halt", hir.ERR_BOUNDS } }
                emit { "load", ln, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
                emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
                emit { "if", c, nested(function()
                  local function load_b()
                    local buf = temp()
                    emit { "load", buf, arr, GROW_BUF, kind = hir.RAW, inputs = add_input(nil, arr, hir.GROW) }
                    emit_raw_load(d, "u8", buf, idx)
                  end
                  if nonneg then load_b()
                  else
                    emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                    emit { "if", c, nested(load_b), bad, inputs = { [c] = { tag = hir.INT } } }
                  end
                end), bad, inputs = { [c] = { tag = hir.INT } } }
              end
              if is_c then
                if itc == "sure_int" then do_get_b(i)
                else with_int(i, itc, function() do_get_b(i) end) end
              else
                with_int(i, itc, function()
                  local idx = temp()
                  emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
                  with_int(idx, "int", function() do_get_b(idx) end)
                end)
              end
              return mark_int(d)
            end
          end
        end
      elseif n.kind == "variable" then
        local b = lookup(n.tk)
        if b and b.raw_bool then return b.var end
      end
      local v = expr(n)
      local vti = expr_type(n)
      return emit_truth(v, vti, n)
    end
    emit_cond = emit_cond_core

    expr = function(n, dst)
      local k = n.kind
      if k == "paren" then return expr(n.e1, dst)
      elseif k == "integer" then return put(alu.int(n.constnum), dst)
      elseif k == "number" then return put(alu.float(n.constnum), dst)
      elseif k == "boolean" then return put(alu.bool(n.tk == "true"), dst)
      elseif k == "nil" then return put(alu.NIL, dst)
      elseif k == "string" then
        return emit_str_lit(unquote(n.tk), dst)
      elseif k == "function" then
        local c = emit_closure(n, "anon", false, dst)
        return c
      elseif k == "..." then
        if info.dyn_va_var then return emit_dyn_va_first(dst) end
        return put(#va_vars > 0 and va_vars[1] or alu.NIL, dst)
      elseif k == "variable" then
        local b = lookup(n.tk)
        if b then
          if b.ffi_bind then return emit_escape_ffi(b.ffi_bind, dst) end
          return emit_read_binding(b, dst)
        end
        if cur_mod.ffi_fns[n.tk] then return emit_escape_ffi(cur_mod.ffi_fns[n.tk], dst) end
        if n.tk == "next" then return emit_next_closure(dst) end
        if cur_mod.is_lua and root_mod.use_globals and (n.tk == "_G" or n.tk == "_ENV") then
          return emit_global_tbl_load(dst)
        end
        if cur_mod.state_slots[n.tk] ~= nil then
          local mv = mod_vars[cur_mod.mid]
          local sv = cur_mod.state_vars[n.tk]
          local d = dst or temp()
          emit { "load", d, mv, cur_mod.state_slots[n.tk], kind = sv and load_kind(sv.ti) or nil,
                 inputs = add_input(nil, mv, hir.TABLE) }
          return d
        end
        if cur_mod.imports[n.tk] then
          local dep = cur_mod.imports[n.tk]
          if dep.is_lua_dep then
            local mv = mod_vars[dep.mid]
            local d = dst or temp()
            emit { "load", d, mv, dep.state_slots["__export"], inputs = add_input(nil, mv, hir.TABLE) }
            return d
          elseif cur_mod.is_lua and dep.exported_to_lua then
            local mv = mod_vars[dep.mid]
            local d = dst or temp()
            emit { "load", d, mv, dep.state_slots["__export_dyn"], inputs = add_input(nil, mv, hir.TABLE) }
            return d
          end
        end
        local mc = mod_consts[n.tk]
        if mc then return put(mc.val, dst) end
        if fn_map[n.tk] then return emit_escape_fn(fn_map[n.tk], dst) end
        if cur_mod.is_lua and (lookup("_ENV") ~= nil or root_mod.use_globals) then
          local gv = emit_env_load()
          return dyn.emit_getfield(lib_ctx, emit, nested, temp, gv, dyn.intern_sym(lib_ctx, n.tk), dst, n.tk)
        end
        error("teal: unknown variable '" .. tostring(n.tk) .. "' at line " .. tostring(n.y), 0)
      elseif k == "literal_table" then
        local ti, id = type_of(n)
        local d = dst or temp()
        if is_dyn_ti(ti) then
          dyn.emit_new(emit, d)
          local arr_i = 0
          for j, item in ipairs(n) do
            if j == #n and item.value and item.value.kind == "..." and info.dyn_va_var
               and (not item.key or item.key.kind == "integer") then
              local va = info.dyn_va_var
              local ln, buf, vi, c, vv, idx1 = temp(), temp(), temp(), temp(), temp(), temp()
              emit { "load", ln, va, LEN, inputs = add_input(nil, va, hir.GROW) }
              emit { "bin", "lt", c, 0, ln, inputs = { [ln] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "load", buf, va, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, va, hir.GROW) }
                emit { "const", vi, 0 }
                emit { "loop", nested(function()
                  emit { "bin", "lt", c, vi, ln, inputs = { [vi] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
                  emit { "if", c, nested(function()
                    emit { "load", vv, buf, vi, inputs = { [buf] = { tag = hir.ARRAY }, [vi] = { tag = hir.INT } } }
                    emit { "bin", "add", idx1, vi, (item.key and item.key.constnum) or (arr_i + 1), inputs = { [vi] = { tag = hir.INT } } }
                    dyn.emit_setindex(lib_ctx, emit, nested, temp, d, idx1, vv)
                    emit { "bin", "add", vi, vi, 1, inputs = { [vi] = { tag = hir.INT } } }
                  end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
                end) }
              end), {}, inputs = { [c] = { tag = hir.INT } } }
            elseif not item.key then
              arr_i = arr_i + 1
              dyn.emit_setindex(lib_ctx, emit, nested, temp, d, arr_i, expr(item.value))
            elseif item.key.kind == "string" then
              local sym = dyn.intern_sym(lib_ctx, unquote(item.key.tk))
              dyn.emit_setfield(lib_ctx, emit, nested, temp, d, sym, expr(item.value))
            else
              local kv = expr(item.key)
              local vv = expr(item.value)
              dyn.emit_setindex(lib_ctx, emit, nested, temp, d, kv, vv)
            end
          end
          return d
        end
        if ti and ti.t == TC.ARRAY then
          local fspec = flat_array_spec(ti)
          if fspec then
            local vals = {}
            for _, item in ipairs(n) do vals[#vals + 1] = expr(item.value) end
            local count = #vals
            local _, bufs = emit_soa_alloc(fspec, count, d)
            for j = 1, count do
              for k, fname in ipairs(fspec.fields) do
                local v = temp()
                emit { "load", v, vals[j], fspec.slots[fname], kind = load_kind(fspec.ri.field_types[fname]),
                       inputs = add_input(nil, vals[j], hir.TABLE) }
                if fspec.is_bool[fname] then v = bool_to_int(v) end
                emit_raw_store(fspec.ctypes[fname], bufs[k], (j - 1) * fspec.szs[fname], v)
              end
            end
            return d
          end
          local sp = array_spec(ti)
          local vals, vtcs = {}, {}
          for j, item in ipairs(n) do
            if j == #n and item.value and item.value.kind == "..." then
              local vtc = tclass(info.va_ti)
              for q = 1, #va_vars do vals[#vals + 1] = va_vars[q]; vtcs[#vtcs + 1] = vtc end
            else
              vals[#vals + 1] = expr(item.value)
              vtcs[#vtcs + 1] = tclass((expr_type(item.value)))
            end
          end
          local count = #vals
          if count == 0 then
            emit_grow_header(d, sp.gk, 0, 0, 0)
          elseif sp.ctype then
            local buf = temp()
            emit { "ralloc", buf, count * sp.sz }
            for j = 1, count do
              local v, vtc = vals[j], vtcs[j]
              if sp.is_bool then v = bool_to_int(v); vtc = "int" end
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
            for j = 1, count do
              emit { "store", buf, j - 1, vals[j] }
            end
            emit_grow_header(d, G_VAL, count, count, buf)
          end
          return d
        elseif ti and ti.t == TC.MAP then
          local mh = get_map_helpers(ti)
          local init_cap = #n > 0 and math.max(8, #n * 2) or 0
          emit { "call", d, mh.new, { init_cap }, kind = hir.TABLE }
          for _, item in ipairs(n) do
            local kv
            if item.key and item.key.kind == "string" then
              kv = emit_str_lit(unquote(item.key.tk))
            else
              kv = expr(item.key)
            end
            local vv = expr(item.value)
            emit { "call", temp(), mh.set, { d, kv, vv }, kind = hir.INT }
          end
          return d
        elseif ti and ti.t == TC.TUPLE then
          local ri = record_info(ti, id)
          local vals = {}
          for j, item in ipairs(n) do
            local idx = (item.key and item.key.kind == "integer" and item.key.constnum) or j
            vals[idx] = expr(item.value)
          end
          emit { "alloc", d, ri.count }
          emit { "store", d, TAG, hir.TABLE }
          emit { "store", d, hir.SHAPE, ri.tbaa }
          for j = 1, ri.count do
            local val = vals[j] ~= nil and vals[j] or default_val(ri.field_types[j])
            emit { "store", d, j - 1, val }
          end
          return d
        elseif ti and ti._cstruct then
          local cs = ti._cstruct
          emit { "ralloc", d, cs.size }
          for _, item in ipairs(n) do
            if item.key and item.key.kind == "string" then
              local fname = unquote(item.key.tk)
              local spec = cs.specs[fname]
              local off = cs.offsets[fname]
              if off == nil or not spec then
                error("teal: unknown CStruct field '" .. fname .. "' on " .. cs.name, 0)
              end
              emit_cstruct_store_at(spec, d, off, expr(item.value))
            end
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
            local ati, aid = expr_type(n.e1)
            local a = expr(n.e1)
            if cur_mod.is_lua or is_dyn_ti(ati) then return dyn.emit_unm(lib_ctx, emit, nested, temp, a, dst) end
            if has_metamethod(ati, aid, "__unm") then return emit_meta_call(ati, aid, "__unm", { a }, dst) end
            local atc = tclass(ati)
            if is_const(a) then return put(alu.prim.mul(-1, a), dst) end
            local d = dst or temp()
            with_num(a, atc, function(tka)
              emit { "bin", "mul", d, -1, a, inputs = add_input(nil, a, tka) }
            end)
            return d
          elseif op == "~" then
            local a = expr(n.e1)
            local ati = expr_type(n.e1)
            if cur_mod.is_lua or is_dyn_ti(ati) then
              return mark_int(dyn.emit_bnot(lib_ctx, emit, nested, temp, a, known_num_tag(a, tclass(ati)), dst))
            end
            local atc = tclass(ati)
            if is_const(a) and alu.kind(a) == "int" then return put(alu.prim.bxor(a, -1), dst) end
            local d = dst or temp()
            with_int(a, atc, function()
              emit { "bin", "bxor", d, a, -1, inputs = add_input(nil, a, hir.INT) }
            end)
            return mark_int(d)
          elseif op == "not" then
            local c = emit_cond(n.e1)
            local d = dst or temp()
            emit { "if", c, { { "const", d, alu.FALSE } }, { { "const", d, alu.TRUE } } }
            return d
          elseif op == "#" then
            local ati, aid = expr_type(n.e1)
            local arr = expr(n.e1)
            if is_dyn_ti(ati) then return mark_int(dyn.emit_len(lib_ctx, emit, nested, temp, arr, dst)) end
            if flat_array_spec(ati) then
              local d = dst or temp()
              emit { "load", d, arr, 0, inputs = add_input(nil, arr, hir.TABLE) }
              return mark_int(d)
            end
            if has_metamethod(ati, aid, "__len") then return emit_meta_call(ati, aid, "__len", { arr }, dst) end
            local d = dst or temp()
            emit { "load", d, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
            return mark_int(d)
          else
            error("teal: unsupported unary op '" .. tostring(op) .. "'", 0)
          end
        end

        if op == "@funcall" then return emit_call(n, dst, false)
        elseif op == "is" then
          local v = expr(n.e1)
          local vti = expr_type(n.e1)
          local iv = emit_is(v, vti, n.e2, nil)
          return int_to_bool(iv, dst)
        elseif op == "as" then
          local a = expr(n.e1)
          local target_ti = type_of(n)
          local src_ti = expr_type(n.e1)
          local stc = tclass(src_ti)
          local ttc = tclass(target_ti)
          if stc == "any" and (ttc == "int" or ttc == "float" or ttc == "bool" or ttc == "string") then
            return dyn.emit_boundary_coerce(lib_ctx, emit, nested, temp, a, ttc, dst)
          end
          if target_ti and target_ti.t == TC.NUMBER and stc == "int" then
            if is_const(a) then return put(alu.float(alu.double(a)), dst) end
            local d = dst or temp()
            with_num(a, stc, function(tka)
              emit { "bin", "add", d, a, alu.float(0.0), inputs = add_input(nil, a, tka) }
            end)
            return d
          end
          return put(a, dst)
        elseif op == "." then
          if n.e1.kind == "variable" and not lookup(n.e1.tk) and n.e1.tk == "ffi" and n.e2.tk == "null" then
            return put(0, dst)
          end
          if n.e1.kind == "variable" and not lookup(n.e1.tk) and n.e1.tk == "math" then
            local fn = n.e2.tk
            if fn == "pi" then return put(alu.float(math.pi), dst)
            elseif fn == "huge" then return put(alu.float(math.huge), dst)
            elseif fn == "maxinteger" then return put(2147483647, dst)
            elseif fn == "mininteger" then return put(-2147483648, dst) end
          end
          if n.e1.kind == "variable" and not lookup(n.e1.tk) and cur_mod.imports[n.e1.tk] then
            local dep = cur_mod.imports[n.e1.tk]
            local fname = n.e2.tk
            if dep.is_lua_dep then
              local mv = mod_vars[dep.mid]
              local mod_val = temp()
              emit { "load", mod_val, mv, dep.state_slots["__export"], inputs = add_input(nil, mv, hir.TABLE) }
              local v = dyn.emit_getfield(lib_ctx, emit, nested, temp, mod_val, dyn.intern_sym(lib_ctx, fname), nil, fname)
              if not cur_mod.is_lua then
                local fti = type_of(n)
                local tc = tclass(fti)
                if tc == "int" or tc == "float" or tc == "bool" or tc == "string" then
                  return dyn.emit_boundary_coerce(lib_ctx, emit, nested, temp, v, tc, dst)
                end
              end
              return put(v, dst)
            end
            if cur_mod.is_lua and dep.exported_to_lua then
              local mv = mod_vars[dep.mid]
              local mod_val = temp()
              emit { "load", mod_val, mv, dep.state_slots["__export_dyn"], inputs = add_input(nil, mv, hir.TABLE) }
              return dyn.emit_getfield(lib_ctx, emit, nested, temp, mod_val, dyn.intern_sym(lib_ctx, fname), dst, fname)
            end
            local ec = dep.export_consts["__export"] and dep.export_consts["__export"][fname]
            if ec then return put(ec.val, dst) end
            local ef = dep.export_ffi["__export"] and dep.export_ffi["__export"][fname]
            if ef then return emit_escape_ffi(ef, dst) end
            if dep.export_rec_id and rec_methods[dep.export_rec_id] and rec_methods[dep.export_rec_id][fname] then
              return emit_escape_fn(rec_methods[dep.export_rec_id][fname], dst)
            end
            local eslot = dep.state_slots["__export"]
            if eslot ~= nil then
              local mv = mod_vars[dep.mid]
              local obj = temp()
              emit { "load", obj, mv, eslot, kind = hir.TABLE, inputs = add_input(nil, mv, hir.TABLE) }
              local ri = rec_cache[dep.export_rec_id]
              local fslot = ri and ri.slots[fname]
              if fslot ~= nil then
                local d = dst or temp()
                emit { "load", d, obj, fslot, kind = load_kind(ri.field_types[fname]),
                       inputs = add_input(nil, obj, hir.TABLE) }
                return d
              end
            end
            error("teal: unknown module field '" .. n.e1.tk .. "." .. tostring(fname) .. "' at line " .. tostring(n.y), 0)
          end
          if n.e1.kind == "variable" and not lookup(n.e1.tk) and rec_by_name[n.e1.tk] then
            local rid = rec_by_name[n.e1.tk]
            if rec_methods[rid] and rec_methods[rid][n.e2.tk] then
              return emit_escape_fn(rec_methods[rid][n.e2.tk], dst)
            end
          end
          if n.e1.kind == "variable" then
            local vb = lookup(n.e1.tk)
            if vb and vb.soa_spec then
              return emit_soa_load(vb.soa_spec, vb.soa_arr, vb.soa_idx, n.e2.tk, dst)
            end
          elseif n.e1.kind == "op" and n.e1.op.op == "@index" then
            local fspec = flat_array_spec(expr_type(n.e1.e1))
            if fspec then
              local arr = expr(n.e1.e1)
              local i, itc, is_c, nonneg = array_index(n.e1.e2)
              local d = dst or temp()
              local function do_get_soa(idx)
                local ln, c = temp(), temp()
                local bad = { { "halt", hir.ERR_BOUNDS } }
                emit { "load", ln, arr, 0, inputs = add_input(nil, arr, hir.TABLE) }
                emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
                emit { "if", c, nested(function()
                  if nonneg then emit_soa_load(fspec, arr, idx, n.e2.tk, d)
                  else
                    emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                    emit { "if", c, nested(function() emit_soa_load(fspec, arr, idx, n.e2.tk, d) end), bad,
                           inputs = { [c] = { tag = hir.INT } } }
                  end
                end), bad, inputs = { [c] = { tag = hir.INT } } }
              end
              if is_c then
                if itc == "sure_int" then do_get_soa(i)
                else with_int(i, itc, function() do_get_soa(i) end) end
              else
                with_int(i, itc, function()
                  local idx = temp()
                  emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
                  with_int(idx, "int", function() do_get_soa(idx) end)
                end)
              end
              return d
            end
          end
          local base_n, cs_off, cs_spec = flatten_cstruct_chain(n)
          if base_n then
            local base = expr(base_n)
            return emit_cstruct_load_at(cs_spec, base, cs_off, dst)
          end
          local rec = expr(n.e1)
          local rti, rid = expr_type(n.e1)
          if is_dyn_ti(rti) then
            return dyn.emit_getfield(lib_ctx, emit, nested, temp, rec, dyn.intern_sym(lib_ctx, n.e2.tk), dst, n.e2.tk)
          end
          if rti and rti.t == TC.INTERFACE and rid then
            local fname = n.e2.tk
            local d = dst or temp()
            emit_iface_dispatch(rec, rid, function(_, ri)
              local slot = ri.slots[fname]
              if slot == nil then emit { "halt", hir.ERR_TYPE }; return end
              emit { "load", d, rec, slot, kind = load_kind(ri.field_types[fname]),
                     inputs = add_input(nil, rec, hir.TABLE) }
            end)
            return d
          end
          local ri = record_info(rti, rid)
          local slot = ri and ri.slots[n.e2.tk]
          if slot == nil then error("teal: unknown record field '" .. tostring(n.e2.tk) .. "' at line " .. tostring(n.y), 0) end
          local d = dst or temp()
          emit { "load", d, rec, slot, kind = load_kind(ri.field_types[n.e2.tk]), inputs = add_input(nil, rec, hir.TABLE) }
          return d
        elseif op == "@index" then
          local ati, aid = expr_type(n.e1)
          if ati and ati.t == TC.FUNCTION and n.e1.kind == "variable" then
            local b = lookup(n.e1.tk)
            if b then ati, aid = b.ti, b.id end
          end
          local arr = expr(n.e1)
          if is_dyn_ti(ati) then
            local kn = n.e2
            while kn.kind == "paren" do kn = kn.e1 end
            if kn.kind == "string" then
              local sname = unquote(kn.tk)
              return dyn.emit_getfield(lib_ctx, emit, nested, temp, arr, dyn.intern_sym(lib_ctx, sname), dst, sname)
            end
            return dyn.emit_getindex(lib_ctx, emit, nested, temp, arr, expr(n.e2), dst)
          end
          if is_cptr_type(ati) then
            local elem = ptr_elem_spec(expr_ptr_str(n.e1), cur_mod)
            local iv = expr(n.e2)
            local itc = tclass((expr_type(n.e2)))
            local d = dst or temp()
            if elem.cstruct then
              if is_const(iv) and alu.kind(iv) == "int" then
                if iv == 0 then return put(arr, dst) end
                return lib.emit_ptr_add_int_with(emit, nested, temp, arr, iv * elem.size, d)
              end
              with_int(iv, itc, function()
                local off = byte_off(iv, elem.size)
                lib.emit_ptr_add_int_with(emit, nested, temp, arr, off, d)
              end)
              return d
            end
            if is_const(iv) and alu.kind(iv) == "int" then
              return emit_cstruct_load_at(elem, arr, iv * elem.size, d)
            end
            with_int(iv, itc, function()
              local off = byte_off(iv, elem.size)
              emit_cstruct_load_at(elem, arr, off, d)
            end)
            return d
          end
          if ati and ati.t == TC.MAP then
            local mh = get_map_helpers(ati)
            local kv = expr(n.e2)
            local d = dst or temp()
            emit { "call", d, mh.get, { arr, kv } }
            return d
          end
          if ati and ati.t == TC.TUPLE then
            local ri = record_info(ati, aid)
            local k_node = n.e2
            while k_node.kind == "paren" do k_node = k_node.e1 end
            local idx = k_node.constnum
            if not idx or not ri.slots[idx] then error("teal: invalid tuple index at line " .. tostring(n.y), 0) end
            local d = dst or temp()
            emit { "load", d, arr, ri.slots[idx], kind = load_kind(ri.field_types[idx]),
                   inputs = add_input(nil, arr, hir.TABLE) }
            return d
          end
          if has_metamethod(ati, aid, "__index") then
            return emit_meta_call(ati, aid, "__index", { arr, expr(n.e2) }, dst)
          end
          local sp = array_spec(ati)
          local i, itc, is_c, nonneg = array_index(n.e2)
          local d = dst or temp()
          local function do_get(idx)
            local ln, c = temp(), temp()
            local bad = { { "halt", hir.ERR_BOUNDS } }
            emit { "load", ln, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
            emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
            emit { "if", c, nested(function()
              local function load_el()
                local buf = temp()
                emit { "load", buf, arr, GROW_BUF, kind = sp.ctype and hir.RAW or hir.ARRAY,
                       inputs = add_input(nil, arr, hir.GROW) }
                if sp.ctype then
                  local off = byte_off(idx, sp.sz)
                  if sp.is_bool then
                    local iv = temp()
                    emit_raw_load(iv, "u8", buf, off)
                    int_to_bool(iv, d)
                  else
                    emit_raw_load(d, sp.ctype, buf, off)
                  end
                else
                  emit { "load", d, buf, idx, kind = load_kind(sp.elem),
                         inputs = add_input(add_input(nil, buf, hir.ARRAY), idx, hir.INT) }
                end
              end
              if nonneg then load_el()
              else
                emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                emit { "if", c, nested(load_el), bad, inputs = { [c] = { tag = hir.INT } } }
              end
            end), bad, inputs = { [c] = { tag = hir.INT } } }
          end
          if is_c then
            if itc == "sure_int" then do_get(i)
            else with_int(i, itc, function() do_get(i) end) end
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
          local c = emit_truth(d, expr_type(n.e1), n.e1)
          local rhs = nested(function() expr(n.e2, d) end)
          if op == "and" then emit { "if", c, rhs, {} } else emit { "if", c, {}, rhs } end
          return d
        elseif op == ".." then
          local av, bv = expr(n.e1), expr(n.e2)
          local ati, aid = expr_type(n.e1)
          local bti, bid = expr_type(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            return dyn.emit_concat(lib_ctx, emit, nested, temp, av, bv, dst)
          end
          local as = emit_tostring_val(av, ati, aid)
          local bs = emit_tostring_val(bv, bti, bid)
          return emit_concat_pair(as, bs, dst)
        elseif op == "^" then
          local ati, bti = expr_type(n.e1), expr_type(n.e2)
          local a, b = expr(n.e1), expr(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            return dyn.emit_arith(lib_ctx, emit, nested, temp, "^", a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti)), dst)
          end
          local av = to_float_val(a, tclass(ati))
          local bv = to_float_val(b, tclass(bti))
          local d = dst or temp()
          emit { "ffi", d, "pow", "f64,f64>f64", av, bv }
          return d
        elseif op == "//" then
          local ati, bti = expr_type(n.e1), expr_type(n.e2)
          local a, b = expr(n.e1), expr(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            return dyn.emit_arith(lib_ctx, emit, nested, temp, "//", a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti)), dst)
          end
          local atc, btc = tclass(ati), tclass(bti)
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
          local ati, bti = expr_type(n.e1), expr_type(n.e2)
          local a, b = expr(n.e1), expr(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            return dyn.emit_arith(lib_ctx, emit, nested, temp, "%", a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti)), dst)
          end
          local atc, btc = tclass(ati), tclass(bti)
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
        elseif BIT_OPS[op] then
          local ati, bti = expr_type(n.e1), expr_type(n.e2)
          local a, b = expr(n.e1), expr(n.e2)
          local p = BIT_OPS[op]
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            return mark_int(dyn.emit_bit(lib_ctx, emit, nested, temp, p, a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti)), dst))
          end
          local atc, btc = tclass(ati), tclass(bti)
          if is_const(a) and is_const(b) and alu.kind(a) == "int" and alu.kind(b) == "int" then
            return put(alu.prim[p](a, b), dst)
          end
          local d = dst or temp()
          with_int(a, atc, function()
            with_int(b, btc, function()
              emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, hir.INT), b, hir.INT) }
            end)
          end)
          return mark_int(d)
        elseif ARITH_OPS[op] then
          local ati, aid = expr_type(n.e1)
          local bti, bid = expr_type(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            if op == "-" and n.e2.kind == "integer" and n.e2.constnum == 1 then
              local lhs = n.e1
              while lhs.kind == "paren" do lhs = lhs.e1 end
              if lhs.kind == "variable" then
                local b = lookup(lhs.tk)
                if b and b.shift == 1 then return put(b.var, dst) end
              end
            end
            local a, b = expr(n.e1), expr(n.e2)
            return dyn.emit_arith(lib_ctx, emit, nested, temp, op, a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti)), dst)
          end
          local mm_name = "__" .. ARITH_OPS[op]
          if has_metamethod(ati, aid, mm_name) or has_metamethod(bti, bid, mm_name) then
            local a, b = expr(n.e1), expr(n.e2)
            if has_metamethod(ati, aid, mm_name) then return emit_meta_call(ati, aid, mm_name, { a, b }, dst) end
            return emit_meta_call(bti, bid, mm_name, { a, b }, dst)
          end
          if op == "-" and n.e2.kind == "integer" and n.e2.constnum == 1 then
            local lhs = n.e1
            while lhs.kind == "paren" do lhs = lhs.e1 end
            if lhs.kind == "variable" then
              local b = lookup(lhs.tk)
              if b and b.shift == 1 then return put(b.var, dst) end
            end
          end
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass(ati), tclass(bti)
          local p = ARITH_OPS[op]
          if is_const(a) and is_const(b) then return put(alu.prim[p](a, b), dst) end
          local d = dst or temp()
          with_num(a, atc, function(tka)
            with_num(b, btc, function(tkb)
              emit { "bin", p, d, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
            end)
          end)
          return d
        elseif op == "==" or op == "~=" then
          local a, b = expr(n.e1), expr(n.e2)
          local ati, aid = expr_type(n.e1)
          local bti, bid = expr_type(n.e2)
          return int_to_bool(emit_eq(a, ati, aid, b, bti, bid, op == "~=", nil), dst)
        elseif CMP_OPS[op] or op == ">" or op == ">=" then
          local ati, aid = expr_type(n.e1)
          local bti, bid = expr_type(n.e2)
          if cur_mod.is_lua or is_dyn_ti(ati) or is_dyn_ti(bti) then
            local a, b = expr(n.e1), expr(n.e2)
            local iv = dyn.emit_cmp_int(lib_ctx, emit, nested, temp, op, a, b, known_num_tag(a, tclass(ati)), known_num_tag(b, tclass(bti)))
            return int_to_bool(iv, dst)
          end
          local mname = (op == "<" or op == ">") and "__lt" or "__le"
          if (tclass(ati) == "record" or tclass(ati) == "interface") and has_metamethod(ati, aid, mname) then
            local a, b = expr(n.e1), expr(n.e2)
            local args = (op == ">" or op == ">=") and { b, a } or { a, b }
            return emit_meta_call(ati, aid, mname, args, dst)
          end
          local a, b = expr(n.e1), expr(n.e2)
          local atc, btc = tclass(ati), tclass(bti)
          local p = CMP_OPS[op]
          if not p then p = op == ">" and "lt" or "le"; a, b, atc, btc = b, a, btc, atc end
          if is_const(a) and is_const(b) then return put(alu.bool(alu.prim[p](a, b) ~= 0), dst) end
          local iv = temp()
          with_num(a, atc, function(tka)
            with_num(b, btc, function(tkb)
              emit { "bin", p, iv, a, b, inputs = add_input(add_input(nil, a, tka), b, tkb) }
            end)
          end)
          return int_to_bool(iv, dst)
        else
          error("teal: unsupported binary op '" .. tostring(op) .. "' at line " .. tostring(n.y), 0)
        end
      end
      error("teal: unsupported expression kind '" .. tostring(k) .. "' at line " .. tostring(n.y), 0)
    end

    local function assign_target(lhs, val, vtc)
      if lhs.kind == "variable" then
        local b = lookup(lhs.tk)
        if b then emit_write_binding(b, val); return end
        if cur_mod.is_lua and root_mod.use_globals and lhs.tk == "_G" then
          local mv = mod_vars[root_mod.mid]
          emit { "store", mv, root_mod.state_slots["_G"], val, inputs = add_input(nil, mv, hir.TABLE) }
          return
        end
        if cur_mod.state_slots[lhs.tk] ~= nil then
          local mv = mod_vars[cur_mod.mid]
          emit { "store", mv, cur_mod.state_slots[lhs.tk], val, inputs = add_input(nil, mv, hir.TABLE) }
          return
        end
        if cur_mod.is_lua and (lookup("_ENV") ~= nil or root_mod.use_globals) then
          local gv = emit_env_load()
          dyn.emit_setfield(lib_ctx, emit, nested, temp, gv, dyn.intern_sym(lib_ctx, lhs.tk), val, lhs.tk)
          return
        end
        error("teal: unknown assignment target '" .. tostring(lhs.tk) .. "'", 0)
      elseif lhs.kind == "op" and lhs.op.op == "." then
        if lhs.e1.kind == "variable" then
          local vb = lookup(lhs.e1.tk)
          if vb and vb.soa_spec then
            emit_soa_store(vb.soa_spec, vb.soa_arr, vb.soa_idx, lhs.e2.tk, val)
            return
          end
        elseif lhs.e1.kind == "op" and lhs.e1.op.op == "@index" then
          local fspec = flat_array_spec(expr_type(lhs.e1.e1))
          if fspec then
            local arr = expr(lhs.e1.e1)
            local i, itc, is_c, nonneg = array_index(lhs.e1.e2)
            local function do_set_soa(idx)
              local ln, c = temp(), temp()
              local bad = { { "halt", hir.ERR_BOUNDS } }
              emit { "load", ln, arr, 0, inputs = add_input(nil, arr, hir.TABLE) }
              emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
              emit { "if", c, nested(function()
                if nonneg then emit_soa_store(fspec, arr, idx, lhs.e2.tk, val)
                else
                  emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                  emit { "if", c, nested(function() emit_soa_store(fspec, arr, idx, lhs.e2.tk, val) end), bad,
                         inputs = { [c] = { tag = hir.INT } } }
                end
              end), bad, inputs = { [c] = { tag = hir.INT } } }
            end
            if is_c then
              if itc == "sure_int" then do_set_soa(i)
              else with_int(i, itc, function() do_set_soa(i) end) end
            else
              with_int(i, itc, function()
                local idx = temp()
                emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
                with_int(idx, "int", function() do_set_soa(idx) end)
              end)
            end
            return
          end
        end
        local base_n, cs_off, cs_spec = flatten_cstruct_chain(lhs)
        if base_n then
          local base = expr(base_n)
          emit_cstruct_store_at(cs_spec, base, cs_off, val)
          return
        end
        local rec = expr(lhs.e1)
        local rti, rid = expr_type(lhs.e1)
        if is_dyn_ti(rti) then
          dyn.emit_setfield(lib_ctx, emit, nested, temp, rec, dyn.intern_sym(lib_ctx, lhs.e2.tk), val, lhs.e2.tk)
          return
        end
        if rti and rti.t == TC.INTERFACE and rid then
          local fname = lhs.e2.tk
          emit_iface_dispatch(rec, rid, function(_, ri)
            local slot = ri.slots[fname]
            if slot == nil then emit { "halt", hir.ERR_TYPE }; return end
            local inp = add_input(nil, rec, hir.TABLE)
            local kt = known_num_tag(val, vtc)
            if kt then inp = add_input(inp, val, kt) end
            emit { "store", rec, slot, val, inputs = inp }
          end)
          return
        end
        local ri = record_info(rti, rid)
        local slot = ri and ri.slots[lhs.e2.tk]
        if slot == nil then error("teal: unknown record field '" .. tostring(lhs.e2.tk) .. "' at line " .. tostring(lhs.y), 0) end
        local inp = add_input(nil, rec, hir.TABLE)
        local kt = known_num_tag(val, vtc)
        if kt then inp = add_input(inp, val, kt) end
        emit { "store", rec, slot, val, inputs = inp }
      elseif lhs.kind == "op" and lhs.op.op == "@index" then
        local ati, aid = expr_type(lhs.e1)
        local arr = expr(lhs.e1)
        if is_dyn_ti(ati) then
          local kn = lhs.e2
          while kn.kind == "paren" do kn = kn.e1 end
          if kn.kind == "string" then
            local sname = unquote(kn.tk)
            dyn.emit_setfield(lib_ctx, emit, nested, temp, arr, dyn.intern_sym(lib_ctx, sname), val, sname)
          else
            dyn.emit_setindex(lib_ctx, emit, nested, temp, arr, expr(lhs.e2), val)
          end
          return
        end
        if is_cptr_type(ati) then
          local elem = ptr_elem_spec(expr_ptr_str(lhs.e1), cur_mod)
          local iv = expr(lhs.e2)
          local itc = tclass((expr_type(lhs.e2)))
          if elem.cstruct then
            if is_const(iv) and alu.kind(iv) == "int" then
              emit_cstruct_store_at({ sub_cstruct = elem.cstruct, size = elem.size }, arr, iv * elem.size, val)
            else
              with_int(iv, itc, function()
                local off = byte_off(iv, elem.size)
                local dp = lib.emit_ptr_add_int_with(emit, nested, temp, arr, off)
                local sp = temp()
                emit { "addr", sp, val }
                emit { "ffi", temp(), "memmove", "ptr,ptr,u64>ptr", dp, sp, elem.size, noescape = true }
              end)
            end
            return
          end
          if is_const(iv) and alu.kind(iv) == "int" then
            emit_cstruct_store_at(elem, arr, iv * elem.size, val)
          else
            with_int(iv, itc, function()
              local off = byte_off(iv, elem.size)
              emit_cstruct_store_at(elem, arr, off, val)
            end)
          end
          return
        end
        if ati and ati.t == TC.MAP then
          local mh = get_map_helpers(ati)
          local kv = expr(lhs.e2)
          emit { "call", temp(), mh.set, { arr, kv, val }, kind = hir.INT }
          return
        end
        if ati and ati.t == TC.TUPLE then
          local ri = record_info(ati, aid)
          local k_node = lhs.e2
          while k_node.kind == "paren" do k_node = k_node.e1 end
          local idx = k_node.constnum
          if not idx or not ri.slots[idx] then error("teal: invalid tuple index at line " .. tostring(lhs.y), 0) end
          emit { "store", arr, ri.slots[idx], val, inputs = add_input(nil, arr, hir.TABLE) }
          return
        end
        local fspec = flat_array_spec(ati)
        if fspec then
          local i, itc, is_c, nonneg = array_index(lhs.e2)
          local function do_set_soa_el(idx)
            local ln, c = temp(), temp()
            emit { "load", ln, arr, 0, inputs = add_input(nil, arr, hir.TABLE) }
            emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
            emit { "if", c, nested(function()
              local function write_el()
                for _, fname in ipairs(fspec.fields) do
                  local fv = temp()
                  emit { "load", fv, val, fspec.slots[fname], kind = load_kind(fspec.ri.field_types[fname]),
                         inputs = add_input(nil, val, hir.TABLE) }
                  emit_soa_store(fspec, arr, idx, fname, fv)
                end
              end
              if nonneg then write_el()
              else
                emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                emit { "if", c, nested(write_el), { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
              end
            end), nested(function()
              emit { "bin", "eq", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
              emit { "if", c, nested(function()
                local p, nc = temp(), temp()
                emit { "load", p, arr, 1, inputs = add_input(nil, arr, hir.TABLE) }
                emit { "bin", "eq", c, ln, p, inputs = { [ln] = { tag = hir.INT }, [p] = { tag = hir.INT } } }
                emit { "if", c, nested(function()
                  emit { "bin", "eq", c, p, 0, inputs = { [p] = { tag = hir.INT } } }
                  emit { "if", c, { { "const", nc, 8 } }, { { "bin", "mul", nc, p, 2, inputs = { [p] = { tag = hir.INT } } } },
                         inputs = { [c] = { tag = hir.INT } } }
                  for _, fname in ipairs(fspec.fields) do
                    local sz = fspec.szs[fname]
                    local bs = byte_off(nc, sz)
                    local ob, nb = temp(), temp()
                    emit { "load", ob, arr, 2 + fspec.slots[fname], inputs = add_input(nil, arr, hir.TABLE) }
                    emit { "ralloc", nb, bs, inputs = add_input(nil, bs, hir.INT) }
                    emit { "bin", "lt", c, 0, ln, inputs = { [ln] = { tag = hir.INT } } }
                    emit { "if", c, nested(function()
                      local bl, da, sa = byte_off(ln, sz), temp(), temp()
                      emit { "addr", da, nb }; emit { "addr", sa, ob }
                      emit { "ffi", temp(), "memcpy", "ptr,ptr,u64>ptr", da, sa, bl, noescape = true }
                    end), {}, inputs = { [c] = { tag = hir.INT } } }
                    emit { "store", arr, 2 + fspec.slots[fname], nb }
                  end
                  emit { "store", arr, 1, nc }
                end), {}, inputs = { [c] = { tag = hir.INT } } }
                for _, fname in ipairs(fspec.fields) do
                  local fv = temp()
                  emit { "load", fv, val, fspec.slots[fname], kind = load_kind(fspec.ri.field_types[fname]),
                         inputs = add_input(nil, val, hir.TABLE) }
                  emit_soa_store(fspec, arr, ln, fname, fv)
                end
                emit { "bin", "add", ln, ln, 1, inputs = { [ln] = { tag = hir.INT } } }
                emit { "store", arr, 0, ln }
              end), { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
            end), inputs = { [c] = { tag = hir.INT } } }
          end
          if is_c then
            if itc == "sure_int" then do_set_soa_el(i)
            else with_int(i, itc, function() do_set_soa_el(i) end) end
          else
            with_int(i, itc, function()
              local idx = temp()
              emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
              with_int(idx, "int", function() do_set_soa_el(idx) end)
            end)
          end
          return
        end
        local sp = array_spec(ati)
        if sp.is_bool then val = bool_to_int(val); vtc = "int" end
        local i, itc, is_c, nonneg = array_index(lhs.e2)
        local function do_set(idx)
          local ln, c = temp(), temp()
          emit { "load", ln, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
          emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
          emit { "if", c,
            nested(function()
              local function store_el()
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
              end
              if nonneg then store_el()
              else
                emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                emit { "if", c, nested(store_el), { { "halt", hir.ERR_BOUNDS } }, inputs = { [c] = { tag = hir.INT } } }
              end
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
          if itc == "sure_int" then do_set(i)
          else with_int(i, itc, function() do_set(i) end) end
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

    local function nil_check_narrow(cond_node)
      if not cond_node then return nil end
      while cond_node.kind == "paren" do cond_node = cond_node.e1 end
      if cond_node.kind ~= "op" then return nil end
      local op = cond_node.op.op
      if op ~= "~=" and op ~= "==" then return nil end
      local a, b = cond_node.e1, cond_node.e2
      if not (a and b) then return nil end
      if b.kind == "variable" and a.kind == "nil" then a, b = b, a end
      if a.kind == "variable" and b.kind == "nil" then
        local ti, id = expr_type(a)
        if ti and ti.t == TC.UNION and union_has(ti, function(m) return m.t == TC.NIL end) then
          local nti, nid = union_strip_nil(ti)
          return a.tk, nti, nid, (op == "~=")
        end
      end
      return nil
    end

    stat = function(s)
      if track_debug and s.y then cur_line = map_line(cur_filename, s.y) end
      local k = s.kind
      if k == "local_declaration" then
        local vars, exps = s.vars or {}, s.exps or {}
        if #vars == #exps then
          local all_soa = true
          for j = 1, #vars do
            local e = exps[j]
            while e and e.kind == "paren" do e = e.e1 end
            if not (e and e.kind == "op" and e.op.op == "@index" and flat_array_spec(expr_type(e.e1))) then
              all_soa = false; break
            end
          end
          if all_soa then
            for j, v in ipairs(vars) do
              local e = exps[j]
              while e and e.kind == "paren" do e = e.e1 end
              local fspec = flat_array_spec(expr_type(e.e1))
              local arr = expr(e.e1)
              if e.e1.kind ~= "variable" then local at = temp(); move(at, arr); arr = at end
              local i, itc, is_c, nonneg = array_index(e.e2)
              local e2_node = e.e2
              while e2_node and e2_node.kind == "paren" do e2_node = e2_node.e1 end
              local b2 = is_c and e2_node and e2_node.kind == "variable" and lookup(e2_node.tk) or nil
              local idxt = (b2 and b2.shift == 1 and nonneg) and i or temp()
              local function check_soa(idx)
                local ln, c = temp(), temp()
                local bad = { { "halt", hir.ERR_BOUNDS } }
                emit { "load", ln, arr, 0, inputs = add_input(nil, arr, hir.TABLE) }
                emit { "bin", "lt", c, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
                emit { "if", c, nested(function()
                  if nonneg then
                    if idxt ~= idx then move(idxt, idx) end
                  else
                    emit { "bin", "le", c, 0, idx, inputs = add_input(nil, idx, hir.INT) }
                    emit { "if", c, nested(function() if idxt ~= idx then move(idxt, idx) end end), bad,
                           inputs = { [c] = { tag = hir.INT } } }
                  end
                end), bad, inputs = { [c] = { tag = hir.INT } } }
              end
              if is_c then
                if itc == "sure_int" then check_soa(i)
                else with_int(i, itc, function() check_soa(i) end) end
              else
                with_int(i, itc, function()
                  local idx = temp()
                  emit { "bin", "sub", idx, i, 1, inputs = add_input(nil, i, hir.INT) }
                  with_int(idx, "int", function() check_soa(idx) end)
                end)
              end
              local ti, id = type_of(v)
              bind_var(v.tk, nil, ti, id, nil, { soa_arr = arr, soa_idx = mark_int(idxt), soa_spec = fspec })
            end
            return
          end
        end
        if #vars == #exps then
          local all_ffi_meta = true
          for j = 1, #vars do
            local fl = parse_ffi_load(exps[j])
            local fb = not fl and parse_ffi_bind(exps[j], function(name)
              local b = lookup(name)
              if b and b.ffi_lib ~= nil then return b.ffi_lib end
              return cur_mod.ffi_libs[name]
            end)
            if not fl and not fb then all_ffi_meta = false; break end
          end
          if all_ffi_meta then
            for j, v in ipairs(vars) do
              local fl = parse_ffi_load(exps[j])
              if fl then
                local ti, id = type_of(v)
                bind_var(v.tk, nil, ti, id, nil, { ffi_lib = fl })
              else
                local fb = parse_ffi_bind(exps[j], function(name)
                  local b = lookup(name)
                  if b and b.ffi_lib ~= nil then return b.ffi_lib end
                  return cur_mod.ffi_libs[name]
                end)
                local ti, id = type_of(v)
                bind_var(v.tk, nil, ti, id, nil, { ffi_bind = fb })
              end
            end
            return
          end
        end
        local vals = {}
        local last_exp = exps[#exps]
        if #vars > #exps and last_exp and last_exp.kind == "op" and last_exp.op.op == "@funcall" then
          for j = 1, #exps - 1 do vals[j] = expr(exps[j]) end
          local mdsts = {}
          for j = #exps, #vars do mdsts[#mdsts + 1] = temp() end
          emit_call(last_exp, nil, false, mdsts)
          for j = 1, #mdsts do vals[#exps - 1 + j] = mdsts[j] end
        else
          for j = 1, #exps do vals[j] = expr(exps[j]) end
        end
        for j, v in ipairs(vars) do
          local ti, id = type_of(v)
          if not ti and s.decltuple and s.decltuple.tuple and s.decltuple.tuple[j] then
            local dt = s.decltuple.tuple[j]
            if dt.typename == "integer" then ti = { t = TC.INTEGER }
            elseif dt.typename == "number" then ti = { t = TC.NUMBER }
            elseif dt.typename == "boolean" then ti = { t = TC.BOOLEAN } end
          end
          local hvar = param_name(v.tk)
          local iv = vals[j] ~= nil and vals[j] or default_val(ti)
          local nullable = is_map_index_node(exps[j])
          local rvt = raw_type_of(v)
          local pstr = (is_cptr_type(ti) or (rvt and rvt.str and rvt.str:find("<")))
            and ((rvt and rvt.str) or expr_ptr_str(exps[j])) or nil
          local minv = (ti and ti.t == TC.INTEGER and not boxed_vars[v.tk]) and expr_min_int(exps[j]) or nil
          if boxed_vars[v.tk] then
            local cell = emit_box_cell(iv, hvar)
            bind_var(v.tk, cell, ti, id, nil, { boxed = true, nullable = nullable, ptr_str = pstr })
          else
            move(hvar, iv)
            bind_var(v.tk, hvar, ti, id, nil, { nullable = nullable, ptr_str = pstr, min_val = minv })
          end
        end
      elseif k == "local_function" or (cur_mod.is_lua and k == "global_function") then
        local fvar = param_name(s.name.tk)
        local fti = type_of(s)
        local clo = emit_closure(s, s.name.tk, true, fvar)
        bind_var(s.name.tk, clo, fti, nil)
        if cur_mod.is_lua and k == "global_function" and (lookup("_ENV") ~= nil or root_mod.use_globals) then
          local gv = emit_env_load()
          dyn.emit_setfield(lib_ctx, emit, nested, temp, gv, dyn.intern_sym(lib_ctx, s.name.tk), clo, s.name.tk)
        end
      elseif cur_mod.is_lua and k == "record_function" then
        local owner_n = { kind = "variable", tk = s.fn_owner.tk, y = s.fn_owner.y, x = s.fn_owner.x }
        local target_n = { kind = "op", op = { op = "." }, e1 = owner_n, e2 = s.name, y = s.y }
        local fn_node = { args = s.args, body = s.body, rets = s.rets, y = s.y }
        local clo = emit_closure(fn_node, (owner_n.tk or "tbl") .. "_" .. s.name.tk, false)
        assign_target(target_n, clo, "any")
      elseif k == "assignment" then
        local vars, exps = s.vars or {}, s.exps or {}
        local vals, vtcs = {}, {}
        local last_exp = exps[#exps]
        if #vars > #exps and last_exp and last_exp.kind == "op" and last_exp.op.op == "@funcall" then
          for j = 1, #exps - 1 do
            local v = expr(exps[j])
            vtcs[j] = tclass((expr_type(exps[j])))
            if not is_const(v) then local t = temp(); emit { "mov", t, v }; v = t end
            vals[j] = v
          end
          local mdsts = {}
          for j = #exps, #vars do mdsts[#mdsts + 1] = temp() end
          emit_call(last_exp, nil, false, mdsts)
          for j = 1, #mdsts do vals[#exps - 1 + j] = mdsts[j]; vtcs[#exps - 1 + j] = "other" end
        else
          for j = 1, #vars do
            local v = expr(exps[j])
            vtcs[j] = tclass((expr_type(exps[j])))
            if #vars > 1 and not is_const(v) then
              local t = temp(); emit { "mov", t, v }; v = t
            end
            vals[j] = v
          end
        end
        for j = 1, #vars do
          assign_target(vars[j], vals[j], vtcs[j])
          if vars[j].kind == "variable" then
            local b = lookup(vars[j].tk)
            if b then
              b.nullable = is_map_index_node(exps[j]) or nil
              b.min_val = nil
            end
          end
        end
      elseif k == "if" then
        local blocks = s.if_blocks
        local cur = {}
        for i = #blocks, 1, -1 do
          local blk = blocks[i]
          if blk.exp then
            local else_b = cur
            local nname, nti, nid, in_then = nil_check_narrow(blk.exp)
            cur = nested(function()
              local cond = emit_cond(blk.exp)
              local then_b = nested(function()
                if nname and in_then then push_narrow(nname, nti, nid) end
                block(blk.body)
                if nname and in_then then pop_narrow() end
              end)
              local eb = else_b
              if nname and not in_then then
                eb = nested(function()
                  push_narrow(nname, nti, nid)
                  for _, st2 in ipairs(else_b) do emit(st2) end
                  pop_narrow()
                end)
              end
              emit { "if", cond, then_b, eb }
            end)
          else
            cur = nested(function() block(blk.body) end)
          end
        end
        for _, st2 in ipairs(cur) do emit(st2) end
      elseif k == "forin" then
        local function emit_gen_forin(fv, sv, vv)
          local iter_vars = {}
          local nvars = math.max(1, #s.vars)
          for j = 1, nvars do iter_vars[j] = temp() end
          emit { "loop", nested(function()
            dyn.emit_dyn_call(lib_ctx, emit, nested, temp, fv, { sv, vv }, nil, iter_vars, false)
            local c = temp()
            emit { "bin", "ne", c, iter_vars[1], alu.NIL }
            emit { "if", c, nested(function()
              move(vv, iter_vars[1])
              push_scope()
              for j, v in ipairs(s.vars) do
                if v.tk ~= "_" then
                  local hv = param_name(v.tk)
                  move(hv, iter_vars[j])
                  bind_var(v.tk, hv, TI_ANY, nil)
                end
              end
              for _, bs in ipairs(s.body) do stat(bs) end
              pop_scope()
            end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
          end) }
        end
        local call = s.exps and s.exps[1]
        if call and call.kind == "op" and call.op.op == "@funcall"
           and call.e1.kind == "variable" and call.e1.tk == "pairs" then
          local m_node = call.e2 and call.e2[1]
          local m_ti = expr_type(m_node)
          if is_dyn_ti(m_ti) then
            local m = expr(m_node)
            if m_node.kind ~= "variable" then local mt = temp(); move(mt, m); m = mt end
            local mm_pairs = dyn.get_meta_field_helper(lib_ctx, "__pairs")
            local call1_3 = dyn.get_call1_3_helper(lib_ctx)
            local mm, has_mm = temp(), temp()
            emit { "call", mm, mm_pairs, { m } }
            emit { "bin", "ne", has_mm, mm, alu.NIL }
            emit { "if", has_mm, nested(function()
              local fv, sv, vv = temp(), temp(), temp()
              emit { "mcall", nil, { fv, sv, vv }, call1_3, { mm, m } }
              emit_gen_forin(fv, sv, vv)
            end), nested(function()
              local ks, vs, ln, idx, c = temp(), temp(), temp(), temp(), temp()
              emit { "mcall", nil, { ks, vs }, dyn.get_pairs_snapshot_helper(lib_ctx), { m } }
              emit { "load", ln, ks, LEN, inputs = { [ks] = { tag = hir.GROW } } }
              emit { "const", idx, 0 }
              sure_int[idx] = true
              emit { "loop", nested(function()
                emit { "bin", "lt", c, idx, ln, inputs = { [idx] = { tag = hir.INT }, [ln] = { tag = hir.INT } } }
                emit { "if", c, nested(function()
                  push_scope()
                  local kbuf, vbuf = temp(), temp()
                  emit { "load", kbuf, ks, GROW_BUF, kind = hir.ARRAY, inputs = { [ks] = { tag = hir.GROW } } }
                  emit { "load", vbuf, vs, GROW_BUF, kind = hir.ARRAY, inputs = { [vs] = { tag = hir.GROW } } }
                  local k_var, v_var = s.vars[1], s.vars[2]
                  if k_var and k_var.tk ~= "_" then
                    local hk = param_name(k_var.tk)
                    emit { "load", hk, kbuf, idx, inputs = { [kbuf] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
                    bind_var(k_var.tk, hk, TI_ANY, nil)
                  end
                  if v_var and v_var.tk ~= "_" then
                    local hv = param_name(v_var.tk)
                    emit { "load", hv, vbuf, idx, inputs = { [vbuf] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
                    bind_var(v_var.tk, hv, TI_ANY, nil)
                  end
                  for _, bs in ipairs(s.body) do stat(bs) end
                  pop_scope()
                  emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
                end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
              end) }
            end), inputs = { [has_mm] = { tag = hir.INT } } }
            return
          end
          if not (m_ti and m_ti.t == TC.MAP) then
            error("teal: pairs() currently supports typed maps {K:V} at line " .. tostring(s.y), 0)
          end
          local k_ti, k_id = subst_type(m_ti._key_ti or resolve(m_ti.keys))
          local v_ti, v_id = subst_type(m_ti._val_ti or resolve(m_ti.values))
          local kspec, vspec = map_key_spec(k_ti), map_val_spec(v_ti)
          local k_scalar = (kspec == "i32" or kspec == "f64")
          local m = expr(m_node)
          if m_node.kind ~= "variable" then local mt = temp(); move(mt, m); m = mt end
          local cap, states, keys, vals, idx, c, stv = temp(), temp(), temp(), temp(), temp(), temp(), temp()
          emit { "load", cap, m, lib.MAP_CAP, inputs = add_input(nil, m, hir.TABLE) }
          emit { "bin", "lt", c, 0, cap, inputs = { [cap] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "load", states, m, lib.MAP_STATES, kind = hir.RAW, inputs = add_input(nil, m, hir.TABLE) }
            emit { "load", keys, m, lib.MAP_KEYS, kind = k_scalar and hir.RAW or hir.ARRAY, inputs = add_input(nil, m, hir.TABLE) }
            emit { "load", vals, m, lib.MAP_VALS, kind = (vspec ~= "val") and hir.RAW or hir.ARRAY, inputs = add_input(nil, m, hir.TABLE) }
            emit { "const", idx, 0 }
            sure_int[idx] = true
            emit { "loop", nested(function()
              emit { "bin", "lt", c, idx, cap, inputs = { [idx] = { tag = hir.INT }, [cap] = { tag = hir.INT } } }
              emit { "if", c, nested(function()
                emit { "rload", stv, "u8", states, idx, inputs = { [states] = { tag = hir.RAW }, [idx] = { tag = hir.INT } } }
                emit { "bin", "eq", c, stv, 1, inputs = { [stv] = { tag = hir.INT } } }
                emit { "if", c, nested(function()
                  push_scope()
                  local k_var, v_var = s.vars[1], s.vars[2]
                  if k_var and k_var.tk ~= "_" then
                    local hk = param_name(k_var.tk)
                    if kspec == "i32" then
                      local off = byte_off(idx, 4)
                      emit_raw_load(hk, "i32", keys, off)
                    elseif kspec == "f64" then
                      local off = byte_off(idx, 8)
                      emit_raw_load(hk, "f64", keys, off)
                    else
                      emit { "load", hk, keys, idx, inputs = { [keys] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
                    end
                    bind_var(k_var.tk, hk, k_ti, k_id)
                  end
                  if v_var and v_var.tk ~= "_" then
                    local hv = param_name(v_var.tk)
                    if vspec == "f64" then
                      local off = byte_off(idx, 8)
                      emit_raw_load(hv, "f64", vals, off)
                    elseif vspec == "i32" then
                      local off = byte_off(idx, 4)
                      emit_raw_load(hv, "i32", vals, off)
                    elseif vspec == "u8" then
                      emit_raw_load(hv, "u8", vals, idx)
                    else
                      emit { "load", hv, vals, idx, inputs = { [vals] = { tag = hir.ARRAY }, [idx] = { tag = hir.INT } } }
                    end
                    bind_var(v_var.tk, hv, v_ti, v_id, nil, { raw_bool = (vspec == "u8") or nil })
                  end
                  for _, bs in ipairs(s.body) do stat(bs) end
                  pop_scope()
                end), {}, inputs = { [c] = { tag = hir.INT } } }
                emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
              end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
            end) }
          end), {}, inputs = { [c] = { tag = hir.INT } } }
        elseif call and call.kind == "op" and call.op.op == "@funcall"
           and call.e1.kind == "variable" and call.e1.tk == "ipairs" then
          local arr_node = call.e2 and call.e2[1]
          local arr_ti = expr_type(arr_node)
          if is_dyn_ti(arr_ti) then
            local arr = expr(arr_node)
            if arr_node.kind ~= "variable" then local at = temp(); move(at, arr); arr = at end
            local i_var, v_var = s.vars[1], s.vars[2]
            local iv, vv, c = param_name(i_var.tk ~= "_" and i_var.tk or "i"), temp(), temp()
            sure_int[iv] = true
            emit { "const", iv, 1 }
            emit { "loop", nested(function()
              dyn.emit_getindex(lib_ctx, emit, nested, temp, arr, iv, vv)
              emit { "bin", "ne", c, vv, alu.NIL }
              emit { "if", c, nested(function()
                push_scope()
                if i_var.tk ~= "_" then bind_var(i_var.tk, iv, TI_INT, nil) end
                if v_var and v_var.tk ~= "_" then bind_var(v_var.tk, vv, TI_ANY, nil) end
                for _, bs in ipairs(s.body) do stat(bs) end
                pop_scope()
                emit { "bin", "add", iv, iv, 1, inputs = { [iv] = { tag = hir.INT } } }
              end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
            end) }
            return
          end
          local fspec = flat_array_spec(arr_ti)
          if fspec then
            local arr = expr(arr_node)
            if arr_node.kind ~= "variable" then local at = temp(); move(at, arr); arr = at end
            local i_var, v_var = s.vars[1], s.vars[2]
            local idx, lim, c = param_name(i_var.tk ~= "_" and i_var.tk or "i"), temp(), temp()
            sure_int[idx] = true
            emit { "const", idx, 0 }
            emit { "load", lim, arr, 0, inputs = add_input(nil, arr, hir.TABLE) }
            emit { "loop", nested(function()
              emit { "bin", "lt", c, idx, lim, inputs = add_input({ [idx] = { tag = hir.INT } }, lim, hir.INT) }
              emit { "if", c, nested(function()
                push_scope()
                if i_var.tk ~= "_" then bind_var(i_var.tk, idx, { t = TC.INTEGER }, nil, 1) end
                if v_var and v_var.tk ~= "_" then
                  local vti, vid = type_of(v_var)
                  bind_var(v_var.tk, nil, vti or types[fspec.rid], vid or fspec.rid, nil,
                           { soa_arr = arr, soa_idx = idx, soa_spec = fspec })
                end
                for _, bs in ipairs(s.body) do stat(bs) end
                pop_scope()
                emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
              end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
            end) }
            return
          end
          local sp = array_spec(arr_ti)
          local arr = expr(arr_node)
          if arr_node.kind ~= "variable" then
            local at = temp(); move(at, arr); arr = at
          end
          local i_var = s.vars[1]
          local v_var = s.vars[2]
          local idx, lim, c = param_name(i_var.tk ~= "_" and i_var.tk or "i"), temp(), temp()
          sure_int[idx] = true
          local safe_no_bc = arr_node.kind == "variable" and not arr_mutated_in(s.body, arr_node.tk)
          emit { "const", idx, 0 }
          emit { "load", lim, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
          emit { "loop", nested(function()
            emit { "bin", "lt", c, idx, lim, inputs = add_input({ [idx] = { tag = hir.INT } }, lim, hir.INT) }
            emit { "if", c, nested(function()
              push_scope()
              if i_var.tk ~= "_" then bind_var(i_var.tk, idx, { t = TC.INTEGER }, nil, 1) end
              if v_var and v_var.tk ~= "_" then
                local hv = param_name(v_var.tk)
                local function load_elem()
                  local buf = temp()
                  emit { "load", buf, arr, GROW_BUF, kind = sp.ctype and hir.RAW or hir.ARRAY,
                         inputs = add_input(nil, arr, hir.GROW) }
                  if sp.ctype then
                    local off = byte_off(idx, sp.sz)
                    emit_raw_load(hv, sp.ctype, buf, off)
                  else
                    emit { "load", hv, buf, idx, kind = load_kind(sp.elem),
                           inputs = add_input(add_input(nil, buf, hir.ARRAY), idx, hir.INT) }
                  end
                end
                if safe_no_bc then
                  load_elem()
                else
                  local ln, cb = temp(), temp()
                  emit { "load", ln, arr, LEN, inputs = add_input(nil, arr, hir.GROW) }
                  emit { "bin", "lt", cb, idx, ln, inputs = add_input({ [ln] = { tag = hir.INT } }, idx, hir.INT) }
                  emit { "if", cb, nested(load_elem), { { "halt", hir.ERR_BOUNDS } },
                         inputs = { [cb] = { tag = hir.INT } } }
                end
                local vti, vid = type_of(v_var)
                bind_var(v_var.tk, hv, vti or sp.elem, vid)
                if sp.is_bool then scopes[#scopes][v_var.tk].raw_bool = true end
              end
              for _, bs in ipairs(s.body) do stat(bs) end
              pop_scope()
              emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
            end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
          end) }
        else
          local exps = s.exps or {}
          if #exps >= 2 and exps[1].kind == "variable" and exps[1].tk == "next" and not lookup("next") then
            local sv, vv = temp(), temp()
            expr(exps[2], sv)
            if exps[3] then expr(exps[3], vv) else emit { "const", vv, alu.NIL } end
            local iter_vars = {}
            local nvars = math.max(2, #s.vars)
            for j = 1, nvars do iter_vars[j] = temp() end
            local nh = dyn.get_next_helper(lib_ctx)
            emit { "loop", nested(function()
              local nr, c = temp(), temp()
              emit { "mcall", nr, iter_vars, nh, { sv, vv } }
              dyn.emit_norm_mrets(emit, nested, temp, nr, iter_vars)
              emit { "bin", "ne", c, iter_vars[1], alu.NIL }
              emit { "if", c, nested(function()
                move(vv, iter_vars[1])
                push_scope()
                for j, v in ipairs(s.vars) do
                  if v.tk ~= "_" then
                    local hv = param_name(v.tk)
                    move(hv, iter_vars[j])
                    bind_var(v.tk, hv, TI_ANY, nil)
                  end
                end
                for _, bs in ipairs(s.body) do stat(bs) end
                pop_scope()
              end), { { "break" } }, inputs = { [c] = { tag = hir.INT } } }
            end) }
          else
            local fv, sv, vv = temp(), temp(), temp()
            if #exps == 1 and exps[1].kind == "op" and exps[1].op.op == "@funcall" then
              emit_call(exps[1], nil, false, { fv, sv, vv })
            else
              if exps[1] then expr(exps[1], fv) else emit { "const", fv, alu.NIL } end
              if exps[2] then expr(exps[2], sv) else emit { "const", sv, alu.NIL } end
              if exps[3] then expr(exps[3], vv) else emit { "const", vv, alu.NIL } end
            end
            emit_gen_forin(fv, sv, vv)
          end
        end
      elseif k == "fornum" then
        local fti = expr_type(s.from)
        local tti = expr_type(s.to)
        local sti = s.step and expr_type(s.step) or fti
        if is_dyn_ti(fti) or is_dyn_ti(tti) or (s.step and is_dyn_ti(sti)) then
          local function has_nested_fornum(stmts)
            for _, bs in ipairs(stmts or {}) do
              if bs.kind == "fornum" then return true end
              if bs.kind == "if" then
                for _, blk in ipairs(bs.if_blocks or {}) do
                  if has_nested_fornum(blk.body) then return true end
                end
              elseif bs.kind == "while" or bs.kind == "repeat" or bs.kind == "do" or bs.kind == "forin" then
                if has_nested_fornum(bs.body) then return true end
              end
            end
            return false
          end
          local fv, tv, sv = temp(), temp(), temp()
          expr(s.from, fv)
          expr(s.to, tv)
          if s.step then expr(s.step, sv) else emit { "const", sv, 1 } end
          local ft, tt, stt, c, all_int = temp(), temp(), temp(), temp(), temp()
          emit { "const", all_int, 0 }
          emit { "tag", ft, fv }; emit { "bin", "eq", c, ft, hir.INT, inputs = { [ft] = { tag = hir.INT } } }
          emit { "if", c, nested(function()
            emit { "tag", tt, tv }; emit { "bin", "eq", c, tt, hir.INT, inputs = { [tt] = { tag = hir.INT } } }
            emit { "if", c, nested(function()
              emit { "tag", stt, sv }; emit { "bin", "eq", c, stt, hir.INT, inputs = { [stt] = { tag = hir.INT } } }
              emit { "if", c, { { "const", all_int, 1 } }, {}, inputs = { [c] = { tag = hir.INT } } }
            end), {}, inputs = { [c] = { tag = hir.INT } } }
          end), {}, inputs = { [c] = { tag = hir.INT } } }

          local is_leaf_step1 = (not has_nested_fornum(s.body))
            and s.from.kind == "integer" and s.from.constnum == 1
            and (not s.step or (s.step.kind == "integer" and s.step.constnum == 1))
          if is_leaf_step1 then
            local function run_dyn_float()
              local nf, nt, ns, ivf, cf = temp(), temp(), temp(), param_name(s.var.tk), temp()
              dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, fv, nf, "'for' initial value must be a number")
              dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, tv, nt, "'for' limit must be a number")
              dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, sv, ns, "'for' step must be a number")
              local ffl, tfl, sfl = temp(), temp(), temp()
              emit { "tag", ft, nf }; emit { "bin", "eq", c, ft, hir.INT, inputs = { [ft] = { tag = hir.INT } } }
              emit { "if", c, { { "bin", "add", ffl, nf, alu.float(0.0), inputs = { [nf] = { tag = hir.INT } } } },
                     { { "mov", ffl, nf } }, inputs = { [c] = { tag = hir.INT } } }
              emit { "tag", tt, nt }; emit { "bin", "eq", c, tt, hir.INT, inputs = { [tt] = { tag = hir.INT } } }
              emit { "if", c, { { "bin", "add", tfl, nt, alu.float(0.0), inputs = { [nt] = { tag = hir.INT } } } },
                     { { "mov", tfl, nt } }, inputs = { [c] = { tag = hir.INT } } }
              emit { "tag", stt, ns }; emit { "bin", "eq", c, stt, hir.INT, inputs = { [stt] = { tag = hir.INT } } }
              emit { "if", c, { { "bin", "add", sfl, ns, alu.float(0.0), inputs = { [ns] = { tag = hir.INT } } } },
                     { { "mov", sfl, ns } }, inputs = { [c] = { tag = hir.INT } } }
              emit { "mov", ivf, ffl }
              emit { "loop", nested(function()
                emit { "bin", "le", cf, ivf, tfl, inputs = { [ivf] = { tag = hir.FLOAT }, [tfl] = { tag = hir.FLOAT } } }
                emit { "if", cf, nested(function()
                  push_scope()
                  bind_var(s.var.tk, ivf, TI_NUM, nil)
                  for _, bs in ipairs(s.body) do stat(bs) end
                  pop_scope()
                  emit { "bin", "add", ivf, ivf, sfl, inputs = { [ivf] = { tag = hir.FLOAT }, [sfl] = { tag = hir.FLOAT } } }
                end), { { "break" } }, inputs = { [cf] = { tag = hir.INT } } }
              end) }
            end
            local function run_dyn_int_leaf()
              local idx, cf = param_name(s.var.tk), temp()
              if not var_assigned(s.body, s.var.tk) then sure_int[idx] = true end
              emit { "const", idx, 0 }
              emit { "loop", nested(function()
                emit { "bin", "lt", cf, idx, tv, inputs = { [idx] = { tag = hir.INT }, [tv] = { tag = hir.INT } } }
                emit { "if", cf, nested(function()
                  push_scope()
                  bind_var(s.var.tk, idx, TI_INT, nil, 1)
                  for _, bs in ipairs(s.body) do stat(bs) end
                  pop_scope()
                  emit { "bin", "add", idx, idx, 1, inputs = { [idx] = { tag = hir.INT } } }
                end), { { "break" } }, inputs = { [cf] = { tag = hir.INT } } }
              end) }
            end
            emit { "if", all_int, nested(run_dyn_int_leaf), nested(run_dyn_float), inputs = { [all_int] = { tag = hir.INT } } }
          else
            -- Single loop body regardless of nesting depth: LBBV specializes away `all_int` in 1 iter!
            local iv, lim, stp, pos, cf, nxt, kpos =
              param_name(s.var.tk), temp(), temp(), temp(), temp(), temp(), temp()
            emit { "if", all_int, nested(function()
              emit { "mov", iv, fv }
              emit { "mov", lim, tv }
              emit { "mov", stp, sv }
              emit { "bin", "le", pos, 0, sv, inputs = { [sv] = { tag = hir.INT } } }
            end), nested(function()
              local nf, nt, ns = temp(), temp(), temp()
              dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, fv, nf, "'for' initial value must be a number")
              dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, tv, nt, "'for' limit must be a number")
              dyn.emit_to_num_coerce(lib_ctx, emit, nested, temp, sv, ns, "'for' step must be a number")
              emit { "tag", ft, nf }; emit { "bin", "eq", c, ft, hir.INT, inputs = { [ft] = { tag = hir.INT } } }
              emit { "if", c, { { "bin", "add", iv, nf, alu.float(0.0), inputs = { [nf] = { tag = hir.INT } } } },
                     { { "mov", iv, nf } }, inputs = { [c] = { tag = hir.INT } } }
              emit { "tag", tt, nt }; emit { "bin", "eq", c, tt, hir.INT, inputs = { [tt] = { tag = hir.INT } } }
              emit { "if", c, { { "bin", "add", lim, nt, alu.float(0.0), inputs = { [nt] = { tag = hir.INT } } } },
                     { { "mov", lim, nt } }, inputs = { [c] = { tag = hir.INT } } }
              emit { "tag", stt, ns }; emit { "bin", "eq", c, stt, hir.INT, inputs = { [stt] = { tag = hir.INT } } }
              emit { "if", c, { { "bin", "add", stp, ns, alu.float(0.0), inputs = { [ns] = { tag = hir.INT } } } },
                     { { "mov", stp, ns } }, inputs = { [c] = { tag = hir.INT } } }
              emit { "bin", "le", pos, alu.float(0.0), stp, inputs = { [stp] = { tag = hir.FLOAT } } }
            end), inputs = { [all_int] = { tag = hir.INT } } }
            emit { "loop", nested(function()
              emit { "if", all_int, nested(function()
                emit { "if", pos,
                  { { "bin", "le", cf, iv, lim, inputs = { [iv] = { tag = hir.INT }, [lim] = { tag = hir.INT } } } },
                  { { "bin", "le", cf, lim, iv, inputs = { [lim] = { tag = hir.INT }, [iv] = { tag = hir.INT } } } },
                  inputs = { [pos] = { tag = hir.INT } } }
              end), nested(function()
                emit { "if", pos,
                  { { "bin", "le", cf, iv, lim, inputs = { [iv] = { tag = hir.FLOAT }, [lim] = { tag = hir.FLOAT } } } },
                  { { "bin", "le", cf, lim, iv, inputs = { [lim] = { tag = hir.FLOAT }, [iv] = { tag = hir.FLOAT } } } },
                  inputs = { [pos] = { tag = hir.INT } } }
              end), inputs = { [all_int] = { tag = hir.INT } } }
              emit { "if", cf, nested(function()
                push_scope()
                bind_var(s.var.tk, iv, TI_ANY, nil)
                for _, bs in ipairs(s.body) do stat(bs) end
                pop_scope()
                emit { "if", all_int, nested(function()
                  emit { "bin", "add", nxt, iv, stp, inputs = { [iv] = { tag = hir.INT }, [stp] = { tag = hir.INT } } }
                  emit { "tag", kpos, nxt }; emit { "bin", "eq", cf, kpos, hir.INT, inputs = { [kpos] = { tag = hir.INT } } }
                  emit { "if", cf, { { "mov", iv, nxt } }, { { "break" } }, inputs = { [cf] = { tag = hir.INT } } }
                end), nested(function()
                  emit { "bin", "add", iv, iv, stp, inputs = { [iv] = { tag = hir.FLOAT }, [stp] = { tag = hir.FLOAT } } }
                end), inputs = { [all_int] = { tag = hir.INT } } }
              end), { { "break" } }, inputs = { [cf] = { tag = hir.INT } } }
            end) }
          end
          return
        end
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
          local min_from = expr_min_int(s.from)
          expr(s.from, iv)
          expr(s.to, lim)
          with_int(iv, "int", function()
            with_int(lim, ltc, function()
              local unmodified = not var_assigned(s.body, s.var.tk)
              if unmodified then sure_int[iv] = true end
              emit { "bin", "le", c, iv, lim, inputs = add_input({ [iv] = { tag = hir.INT } }, lim, hir.INT) }
              emit { "if", c, nested(function()
                emit { "loop", nested(function()
                  push_scope()
                  bind_var(s.var.tk, iv, { t = TC.INTEGER }, nil, nil,
                           unmodified and min_from and { min_val = min_from } or nil)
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
        local saved_mins = {}
        for i = #scopes, 1, -1 do
          for vname, b in pairs(scopes[i]) do
            if b.min_val and not saved_mins[b] and var_assigned(s.body, vname) then
              if not while_is_monotone_inc(s.body, vname) then
                saved_mins[b] = b.min_val
                b.min_val = nil
              end
            end
          end
        end
        emit { "loop", nested(function()
          local c = emit_cond(s.exp)
          emit { "if", c, nested(function() block(s.body) end), { { "break" } } }
        end) }
        for b, mv in pairs(saved_mins) do b.min_val = mv end
      elseif k == "repeat" then
        emit { "loop", nested(function()
          push_scope()
          for _, bs in ipairs(s.body) do stat(bs) end
          local c = emit_cond(s.exp)
          pop_scope()
          emit { "if", c, { { "break" } }, {} }
        end) }
      elseif k == "do" then
        block(s.body)
      elseif k == "break" then
        emit { "break" }
      elseif k == "return" then
        local exps = s.exps or {}
        if #exps == 0 then
          emit { "ret", alu.NIL }
        elseif cur_mod.is_lua then
          local last_e = exps[#exps]
          if last_e.kind == "..." and info.dyn_va_var then
            local pre = {}
            for j = 1, #exps - 1 do pre[j] = expr(exps[j]) end
            local va = info.dyn_va_var
            local ln, buf = temp(), temp()
            emit { "load", ln, va, LEN, inputs = add_input(nil, va, hir.GROW) }
            emit { "load", buf, va, GROW_BUF, kind = hir.ARRAY, inputs = add_input(nil, va, hir.GROW) }
            local max_va = math.max(0, 8 - #pre)
            local function emit_va_ret(nv)
              local tot = #pre + nv
              if tot == 0 then
                emit { "ret", alu.NIL }
              elseif tot == 1 then
                if #pre == 1 then
                  emit { "ret", pre[1] }
                else
                  local r1 = temp()
                  emit { "load", r1, buf, 0, inputs = { [buf] = { tag = hir.ARRAY } } }
                  emit { "ret", r1 }
                end
              else
                local vs = {}
                for j = 1, #pre do vs[j] = pre[j] end
                for j = 1, nv do
                  local rj = temp()
                  emit { "load", rj, buf, j - 1, inputs = { [buf] = { tag = hir.ARRAY } } }
                  vs[#vs + 1] = rj
                end
                emit { "mret", vs }
              end
            end
            local function branch_va(nv)
              if nv >= max_va then emit_va_ret(nv); return end
              local c = temp()
              emit { "bin", "eq", c, ln, nv, inputs = { [ln] = { tag = hir.INT } } }
              emit { "if", c, nested(function() emit_va_ret(nv) end),
                     nested(function() branch_va(nv + 1) end),
                     inputs = { [c] = { tag = hir.INT } } }
            end
            branch_va(0)
          elseif #exps == 1 and exps[1].kind == "op" and exps[1].op.op == "@funcall" then
            if info.nrets > 1 then
              local vals = {}
              for j = 1, info.nrets do vals[j] = temp() end
              emit_call(exps[1], nil, false, vals)
              emit { "mret", vals }
            else
              emit_call(exps[1], nil, true)
            end
          elseif #exps > 1 then
            local vals = {}
            for j = 1, #exps do vals[j] = expr(exps[j]) end
            emit { "mret", vals }
          elseif exps[1].kind == "..." then
            emit { "ret", #va_vars > 0 and va_vars[1] or alu.NIL }
          else
            emit { "ret", expr(exps[1]) }
          end
        elseif info.nrets > 1 then
          local vals = {}
          if #exps == 1 and exps[1].kind == "op" and exps[1].op.op == "@funcall" then
            for j = 1, info.nrets do vals[j] = temp() end
            emit_call(exps[1], nil, false, vals)
          else
            for j = 1, #exps do
              if j == #exps and exps[j].kind == "..." then
                for q = 1, #va_vars do vals[#vals + 1] = va_vars[q] end
              else
                vals[#vals + 1] = expr(exps[j])
              end
            end
            for j = #vals + 1, info.nrets do vals[j] = alu.NIL end
          end
          emit { "mret", vals }
        elseif exps[1].kind == "op" and exps[1].op.op == "@funcall" then
          emit_call(exps[1], nil, true)
        elseif exps[1].kind == "..." then
          emit { "ret", #va_vars > 0 and va_vars[1] or alu.NIL }
        else
          emit { "ret", expr(exps[1]) }
        end
      elseif k == "op" and s.op.op == "@funcall" then
        emit_call(s, nil, false)
      elseif k == "local_macroexp" or k == "macroexp" or k == "local_type" then
        -- Compile-time only: macroexp is already expanded in-place by tl.lua.
      else
        error("teal: unsupported statement kind '" .. tostring(k) .. "' at line " .. tostring(s.y), 0)
      end
    end

    for _, bs in ipairs(st.body) do stat(bs) end
    if #body == 0 or (body[#body][1] ~= "ret" and body[#body][1] ~= "mret" and body[#body][1] ~= "tail") then
      if info.nrets > 1 then
        local vals = {}
        for j = 1, info.nrets do vals[j] = alu.NIL end
        emit { "mret", vals }
      else
        emit { "ret", alu.NIL }
      end
    end

    prog[info.hname] = { params = params, body = body, scalar_params = scalar_params,
                         returns_scalar = info.returns_scalar, returns_scalars = info.ret_scalars,
                         expanded = true,
                         debug = track_debug and {
                           file = orig_file_of(cur_filename),
                           line = map_line(cur_filename, st and st.y),
                           name = info.hname,
                           vars = fn_vars,
                         } or nil }
    order[#order + 1] = info.hname
    cur_filename, bp, mod_consts, rec_by_name, fn_map, cur_mod_ref = saved_cf, saved_bp, saved_mc, saved_rn, saved_fm, saved_cm
  end

  -- Generate __mod_init_<mid> functions for modules with mutable state or non-const init statements.
  for _, m in ipairs(mod_list) do
    if not m.is_lua_dep and #m.init_stmts > 0 then
      local init_body = {}
      local init_mods = {}
      if m.needs_state then init_mods[1] = m.mid end
      if m.init_uses_globals and root_mod.needs_state and root_mod.mid ~= m.mid then
        local seen = false
        for _, x in ipairs(init_mods) do if x == root_mod.mid then seen = true end end
        if not seen then init_mods[#init_mods + 1] = root_mod.mid end
      end
      for _, imp in pairs(m.imports) do
        if imp.needs_state and imp.mid ~= m.mid then
          local seen = false
          for _, x in ipairs(init_mods) do if x == imp.mid then seen = true end end
          if not seen then init_mods[#init_mods + 1] = imp.mid end
        end
      end
      table.sort(init_mods)
      local init_ast = {}
      if m.state_slots["__export"] ~= nil and m.export_rec_id then
        local ri = rec_cache[m.export_rec_id]
        local d = { kind = "init_export", rec_id = m.export_rec_id, ri = ri }
        init_ast[#init_ast + 1] = d
      end
      for _, ist in ipairs(m.init_stmts) do
        if ist.kind == "init_local" then
          init_ast[#init_ast + 1] = { kind = "assignment",
                                      vars = { { kind = "variable", tk = ist.var.tk, y = ist.var.y, x = ist.var.x, f = ist.var.f } },
                                      exps = { ist.exp or { kind = "nil" } }, y = ist.var.y }
        else
          init_ast[#init_ast + 1] = ist
        end
      end
      -- Compile __mod_init_<mid> using compile_fn with custom init statements.
      local hname = "__mod_init_" .. m.mid
      m.init_hname = hname
      m.init_mod_params = init_mods
      local real_body = {}
      for _, s in ipairs(init_ast) do
        if s.kind ~= "init_export" then real_body[#real_body + 1] = s end
      end
      local fake_info = {
        hname = hname, mod = m, is_method = false, is_vararg = false,
        mod_params = init_mods, nrets = 0, returns_scalar = true,
        ret_scalars = { [1] = true }, ret_kind = hir.NIL,
        node = { args = {}, body = real_body },
      }
      -- If module exports a record with non-const fields, allocate it before running init_stmts.
      if m.state_slots["__export"] ~= nil and m.export_rec_id then
        local ri = rec_cache[m.export_rec_id]
        local orig_compile = compile_fn
        local _ = orig_compile
        local ib = {
          { "alloc", "_exp", #ri.fields },
          { "store", "_exp", TAG, hir.TABLE },
          { "store", "_exp", hir.SHAPE, ri.tbaa },
          { "store", "_mod_" .. m.mid, m.state_slots["__export"], "_exp" },
        }
        -- Prepend alloc via a synthetic local assignment to export_var backed by state_slots["__export"].
        local exp_slot = m.state_slots["__export"]
        m.state_slots[m.export_var] = exp_slot
        m.state_vars[m.export_var] = { ti = types[m.export_rec_id], id = m.export_rec_id }
        compile_fn(fake_info)
        local pbody = prog[hname].body
        for j = #ib, 1, -1 do table.insert(pbody, 1, ib[j]) end
        m.state_slots[m.export_var] = nil
      else
        compile_fn(fake_info)
      end
    end
  end

  for _, finfo in ipairs(all_fns) do
    if finfo.hname ~= "main" and not finfo.is_vararg and not finfo.is_generic then compile_fn(finfo) end
  end
  local entry_info = root_mod.fn_map[entry_name]
  if entry_info.is_vararg then
    local spec = get_vararg_spec(entry_info, 0)
    prog.main = prog[spec.hname]
    order[#order + 1] = "main"
  elseif entry_info.is_dyn_vararg then
    local body_name = entry_info.hname .. "__va_body"
    local orig_h = entry_info.hname
    entry_info.hname = body_name
    compile_fn(entry_info)
    entry_info.hname = orig_h
    local mbody = {}
    local function memit(st) mbody[#mbody + 1] = st end
    lib.emit_grow_header_with(memit, "_va0", G_VAL, 0, 0, 0)
    memit { "call", "_r", body_name, { "_va0" } }
    memit { "ret", "_r" }
    prog.main = { params = {}, body = mbody, scalar_params = {},
                  returns_scalar = false, returns_scalars = { false }, expanded = true }
    order[#order + 1] = "main"
  else
    compile_fn(entry_info)
  end
  if lib_ctx.dyn.allow_strict then
    for rid, ri in pairs(rec_cache) do
      if not cstruct_info[rid] then
        local fields = {}
        if ri.is_tuple then
          for j = 1, ri.count do
            fields[j] = { slot = j - 1, tc = tclass(ri.field_types[j]) }
          end
          dyn.register_strict_rec(lib_ctx, { tbaa = ri.tbaa, is_tuple = true, count = ri.count, fields = fields })
        else
          for _, fname in ipairs(ri.fields or {}) do
            fields[#fields + 1] = {
              name = fname,
              sym = dyn.intern_sym(lib_ctx, fname),
              slot = ri.slots[fname],
              tc = tclass(ri.field_types[fname]),
            }
          end
          local methods = {}
          for mname, mfe in pairs(rec_methods[rid] or {}) do
            if #(mfe.mod_params or {}) == 0 and not mfe.is_generic and not mfe.is_vararg then
              local wn, dn = get_fn_wrapper(mfe)
              local arity = (mfe.is_dyn_vararg or mfe._needs_dyn_coerce) and -(mfe.fixed_argc + 1) or mfe.fixed_argc
              methods[#methods + 1] = {
                name = mname, sym = dyn.intern_sym(lib_ctx, mname),
                wname = wn, dname = dn, arity = arity,
              }
            end
          end
          dyn.register_strict_rec(lib_ctx, { tbaa = ri.tbaa, is_tuple = false, fields = fields, methods = methods })
        end
      end
    end
    for _, mp in pairs(lib_ctx.maps) do
      if mp ~= lib_ctx.dyn.val_map then
        dyn.register_strict_map(lib_ctx, { tbaa = mp.tbaa, kspec = mp.kspec, vspec = mp.vspec, mh = mp })
      end
    end
  end
  dyn.finalize(lib_ctx)
  if track_debug then
    local rec_names = {}
    for rname, rid in pairs(root_mod.rec_by_name or {}) do
      rec_names[rid] = rname
    end
    local rec_layouts = {}
    for rid, ri in pairs(rec_cache) do
      if not cstruct_info[rid] then
        local rinfo = {
          name = rec_names[rid],
          tbaa = ri.tbaa,
          is_tuple = ri.is_tuple,
          count = ri.count,
          fields = ri.fields,
          slots = ri.slots,
        }
        rec_layouts[ri.tbaa] = rinfo
        if rinfo.name then rec_layouts[rinfo.name] = rinfo end
      end
    end
    local symbols = {}
    local function fmt_sig(fn_node)
      local ps = {}
      for _, a in ipairs(fn_node.args or {}) do
        local ati = type_of(a)
        local nm = a.tk or "_"
        if ati and ati.str then ps[#ps + 1] = nm .. ": " .. ati.str
        else ps[#ps + 1] = nm end
      end
      local rs = {}
      for _, r in ipairs(fn_node.rets and fn_node.rets.tuple or {}) do
        local rti = type_of(r)
        rs[#rs + 1] = (rti and rti.str) or "any"
      end
      return "function(" .. table.concat(ps, ", ") .. ")" .. (#rs > 0 and (": " .. table.concat(rs, ", ")) or "")
    end
    local function collect_syms(stmts, owner)
      for _, st in ipairs(stmts or {}) do
        local k = st.kind
        if k == "local_function" or k == "global_function" then
          local fn_name = st.name and st.name.tk
          if fn_name then
            symbols[#symbols + 1] = {
              name = fn_name, kind = "function", owner = owner,
              type = fmt_sig(st),
              line = map_line(filename, st.y), col = st.x or 1, file = orig_filename,
            }
          end
        elseif k == "record_function" then
          local oname = st.fn_owner and st.fn_owner.tk
          local mname = st.name and st.name.tk
          if mname then
            symbols[#symbols + 1] = {
              name = mname, kind = st.is_method and "method" or "function", owner = oname,
              type = fmt_sig(st),
              line = map_line(filename, st.y), col = st.x or 1, file = orig_filename,
            }
          end
        elseif k == "local_type" then
          local tname = st.var and st.var.tk
          local ti, id = type_of(st)
          if tname then
            local flds = {}
            local ri = id and rec_cache[id]
            if ri and ri.fields then
              for _, fn in ipairs(ri.fields) do
                local fti = ri.field_types and ri.field_types[fn]
                flds[#flds + 1] = { name = fn, type = fti and fti.str or "any" }
              end
            end
            symbols[#symbols + 1] = {
              name = tname, kind = "record",
              type = (ti and ti.str) or ("record " .. tname),
              fields = flds,
              line = map_line(filename, st.y), col = st.x or 1, file = orig_filename,
            }
          end
        elseif k == "local_declaration" then
          for _, v in ipairs(st.vars or {}) do
            if v.tk then
              local vti = type_of(v)
              symbols[#symbols + 1] = {
                name = v.tk, kind = "variable",
                type = vti and vti.str or "any",
                line = map_line(filename, v.y or st.y), col = v.x or st.x or 1, file = orig_filename,
              }
            end
          end
        end
      end
    end
    collect_syms(res.ast, nil)
    -- Also include method signatures from rec_methods for member completions.
    for rid, methods in pairs(rec_methods or {}) do
      local rname = rec_names[rid]
      if rname then
        for mname, mfe in pairs(methods) do
          local found = false
          for _, sym in ipairs(symbols) do
            if sym.owner == rname and sym.name == mname then found = true; break end
          end
          if not found then
            symbols[#symbols + 1] = {
              name = mname, kind = mfe.is_method and "method" or "function", owner = rname,
              type = fmt_sig(mfe.node),
              line = map_line(filename, mfe.node and mfe.node.y), col = (mfe.node and mfe.node.x) or 1,
              file = orig_filename,
            }
          end
        end
      end
    end
    local fm = file_meta[filename]
    return prog, order, {
      filename = orig_filename,
      target = is_lua and "lua" or "tl",
      generated_src = fm and fm.gen_src or src,
      line_map = fm and fm.line_map or nil,
      expansions = fm and fm.expansions or {},
      diagnostics = diag_warnings,
      tr = tr,
      ast = res.ast,
      symbols = symbols,
      rec_layouts = rec_layouts,
      map_line = function(y) return map_line(filename, y) end,
    }
  end
  return prog, order
end

return teal
