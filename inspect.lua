-- Zero-drift inspection engine for TealJIT (strict `.tl`, Gradual `.lua`, TurboLua `.tul`).
--
-- Reuses the exact `sugar.lua` -> `tl.lua` -> `teal.lua` -> `escape.lua` -> `pe.lua` pipeline
-- so diagnostics, types, macro previews, escape regions, and vectorization hints never drift
-- from what the JIT actually compiles.
local hir = require "hir"
local alu = require "alu"
local pe = require "pe"
local escape = require "escape"
local expand = require "expand"
local teal = require "teal"

local inspect = {}

local REGION_LABEL = {
  [hir.R_HEAP] = "heap (Immix GC)",
  [hir.R_D]    = "S0 dest (0 GC)",
  [hir.R_T]    = "S1 stack (0 GC)",
}

local function split_lines(s)
  local lines = {}
  for line in ((s or "") .. "\n"):gmatch("([^\n]*)\n") do
    lines[#lines + 1] = line
  end
  return lines
end

local function copy_list(list)
  if type(list) ~= "table" then return list end
  local o = {}
  for k, v in pairs(list) do
    o[k] = type(v) == "table" and copy_list(v) or v
  end
  return o
end

-- Extract identifier (and optional preceding member owner `obj.` or `obj:`) at 1-based (line, col).
local function ident_at(src_lines, line, col)
  local text = src_lines[line]
  if not text then return nil, nil end
  local n = #text
  local c = math.max(1, math.min(col, n))
  local function is_id(ch) return ch and ch:match("[%w_]") ~= nil end
  if not is_id(text:sub(c, c)) then
    if c > 1 and is_id(text:sub(c - 1, c - 1)) then c = c - 1 else return nil, nil end
  end
  local s, e = c, c
  while s > 1 and is_id(text:sub(s - 1, s - 1)) do s = s - 1 end
  while e < n and is_id(text:sub(e + 1, e + 1)) do e = e + 1 end
  local name = text:sub(s, e)
  local owner
  if s > 2 and (text:sub(s - 1, s - 1) == "." or text:sub(s - 1, s - 1) == ":") then
    local oe = s - 2
    local os = oe
    while os > 1 and is_id(text:sub(os - 1, os - 1)) do os = os - 1 end
    if os <= oe then owner = text:sub(os, oe) end
  end
  return name, owner
end

local function collect_allocs(list, out)
  for _, st in ipairs(list or {}) do
    local op = st[1]
    if op == "alloc" or op == "ralloc" then
      out[#out + 1] = { line = st.loc, region = st[4] or hir.R_HEAP, op = op }
    elseif op == "if" then
      collect_allocs(st[3], out)
      collect_allocs(st[4], out)
    elseif op == "loop" or op == "block" then
      collect_allocs(st[2], out)
    end
  end
end

local function scan_pe_hints(list, out_tags, loops_out)
  for _, st in ipairs(list or {}) do
    local op = st[1]
    if op == "const" and type(st[2]) == "string" and alu.is(st[3]) then
      local k = alu.kind(st[3])
      if k == "int" then out_tags[st[2]] = "integer (" .. alu.show(st[3]) .. ")"
      elseif k == "float" then out_tags[st[2]] = "number (" .. alu.show(st[3]) .. ")"
      elseif k == "bool" then out_tags[st[2]] = "boolean (" .. alu.show(st[3]) .. ")"
      elseif k == "nil" then out_tags[st[2]] = "nil" end
    elseif op == "bin" and st.inputs then
      for vn, info in pairs(st.inputs) do
        if not out_tags[vn] and info.tag then
          if info.tag == hir.INT then out_tags[vn] = "integer"
          elseif info.tag == hir.FLOAT then out_tags[vn] = "number"
          elseif info.tag == hir.BOOL then out_tags[vn] = "boolean" end
        end
      end
    elseif op == "if" then
      scan_pe_hints(st[3], out_tags, loops_out)
      scan_pe_hints(st[4], out_tags, loops_out)
    elseif op == "loop" then
      if st.loc then
        local has_r = false
        local function find_r(sub)
          for _, x in ipairs(sub or {}) do
            if x[1] == "rload" or x[1] == "rstore" or x[1] == "load" or x[1] == "store" then
              has_r = true; return
            elseif x[1] == "if" then find_r(x[3]); find_r(x[4])
            elseif x[1] == "loop" or x[1] == "block" then find_r(x[2]) end
          end
        end
        find_r(st[2])
        if has_r then loops_out[st.loc] = "SIMD candidate" end
      end
      scan_pe_hints(st[2], out_tags, loops_out)
    elseif op == "block" then
      scan_pe_hints(st[2], out_tags, loops_out)
    end
  end
end

function inspect.analyze(src, filename, opts)
  filename = filename or "<buffer>.tul"
  local src_lines = split_lines(src)
  local prog, order, info = teal.program(src, filename, {
    inspect = true,
    collect_errors = true,
    search_dirs = opts and opts.search_dirs or nil,
    lua = opts and opts.lua or nil,
  })
  if not prog then
    local A = {
      ok = false,
      filename = filename,
      target = info and info.target or "tl",
      diagnostics = info and info.diagnostics or {},
      symbols = {},
      escapes = {},
      escapes_by_line = {},
      pe_types = {},
      loops = {},
      expansions = info and info.expansions or {},
      line_map = info and info.line_map or nil,
      generated_src = info and info.generated_src or nil,
    }
    function A:hover() return nil end
    function A:definition() return nil end
    function A:completions() return {} end
    function A:document_symbols() return {} end
    function A:inlay_hints() return {} end
    function A:format_report()
      local out = { ("INSPECT %s: %d error(s)"):format(self.filename, #self.diagnostics) }
      for _, d in ipairs(self.diagnostics) do
        out[#out + 1] = ("  %s:%d:%d: %s: %s"):format(d.file or self.filename, d.line or 1, d.col or 1, d.severity or "error", d.msg)
      end
      return table.concat(out, "\n") .. "\n"
    end
    return A
  end

  -- Run escape analysis + static PE on fresh copies so `prog` is never mutated.
  local expanded = {}
  for _, name in ipairs(order) do
    local b = copy_list(prog[name].body)
    expanded[name] = prog[name].expanded and b or expand.list(b)
  end
  pcall(escape.analyze, expanded, prog, order)

  local escapes, escapes_by_line = {}, {}
  local pe_types, loops = {}, {}
  for _, name in ipairs(order) do
    local pre_allocs = {}
    collect_allocs(expanded[name], pre_allocs)
    local S = pe.new_state(true)
    local ok_pe, residual = pcall(pe.unit, S, expanded[name])
    local post_allocs = {}
    if ok_pe and residual then
      collect_allocs(residual, post_allocs)
      local raw_tags = {}
      scan_pe_hints(residual, raw_tags, loops)
      local dbg = prog[name].debug
      if dbg and dbg.vars then
        for hvar, vmeta in pairs(dbg.vars) do
          if vmeta.name and vmeta.name:sub(1, 1) ~= "_" then
            local pt = raw_tags[hvar]
            if not pt and S.env[hvar] then
              local rv = pe.refine(S, S.env[hvar])
              if rv and rv.const ~= nil then
                local k = alu.kind(rv.const)
                if k == "int" then pt = "integer (" .. alu.show(rv.const) .. ")"
                elseif k == "float" then pt = "number (" .. alu.show(rv.const) .. ")"
                elseif k == "bool" then pt = "boolean (" .. alu.show(rv.const) .. ")"
                elseif k == "nil" then pt = "nil" end
              end
            end
            if pt then
              pe_types[vmeta.name] = pe_types[vmeta.name] or pt
            end
          end
        end
      end
    end
    local post_by_reg = {}
    for _, pa in ipairs(post_allocs) do
      post_by_reg[pa.region] = (post_by_reg[pa.region] or 0) + 1
    end
    local all_eliminated = ok_pe and (#post_allocs == 0)
    for _, a in ipairs(pre_allocs) do
      if prog[name].debug and a.line then
        local status
        if all_eliminated then
          status = "virtual (0B)"
        elseif (post_by_reg[a.region] or 0) > 0 then
          post_by_reg[a.region] = post_by_reg[a.region] - 1
          status = REGION_LABEL[a.region] or "heap (Immix GC)"
        else
          status = "virtual (0B)"
        end
        local rec = { fn = name, line = a.line, region = a.region, status = status }
        escapes[#escapes + 1] = rec
        escapes_by_line[a.line] = escapes_by_line[a.line] or {}
        escapes_by_line[a.line][#escapes_by_line[a.line] + 1] = rec
      end
    end
  end

  local symbols = info.symbols or {}
  local sym_by_name, rec_by_name = {}, {}
  for _, s in ipairs(symbols) do
    if s.owner then
      sym_by_name[s.owner .. "." .. s.name] = s
    elseif not sym_by_name[s.name] then
      sym_by_name[s.name] = s
    end
    if s.kind == "record" then
      rec_by_name[s.name] = s
    end
  end

  local exp_by_line = {}
  for _, ex in ipairs(info.expansions or {}) do
    if ex.line then
      exp_by_line[ex.line] = exp_by_line[ex.line] or {}
      exp_by_line[ex.line][#exp_by_line[ex.line] + 1] = ex
    end
  end

  local function find_local_type(var_name, line)
    local best_line, best_ty
    for _, name in ipairs(order) do
      local dbg = prog[name].debug
      if dbg and dbg.vars and (not dbg.line or dbg.line <= line) then
        for _, vmeta in pairs(dbg.vars) do
          if vmeta.name == var_name and vmeta.type_str then
            local vl = vmeta.line or dbg.line or 0
            if vl <= line and (not best_line or vl >= best_line) then
              best_line, best_ty = vl, vmeta.type_str
            end
          end
        end
      end
    end
    return best_ty
  end

  local function find_sym(name, owner, line)
    if owner then
      local o_sym = sym_by_name[owner]
      local rname = owner
      if o_sym and o_sym.kind == "variable" and o_sym.type and rec_by_name[o_sym.type] then
        rname = o_sym.type
      else
        local lty = line and find_local_type(owner, line)
        if lty and rec_by_name[lty] then rname = lty end
      end
      if sym_by_name[rname .. "." .. name] then return sym_by_name[rname .. "." .. name] end
      local rec = rec_by_name[rname]
      if rec and rec.fields then
        for _, f in ipairs(rec.fields) do
          if f.name == name then
            return { name = f.name, kind = "field", owner = rname, type = f.type,
                     line = rec.line, col = rec.col, file = rec.file }
          end
        end
      end
    end
    if sym_by_name[name] then return sym_by_name[name] end
    for _, s in ipairs(symbols) do
      if s.name == name then return s end
    end
    local lty = line and find_local_type(name, line)
    if lty then
      return { name = name, kind = "variable", type = lty, line = line, col = 1, file = filename }
    end
    return nil
  end

  local A = {
    ok = true,
    filename = info.filename or filename,
    target = info.target or "tl",
    diagnostics = info.diagnostics or {},
    symbols = symbols,
    escapes = escapes,
    escapes_by_line = escapes_by_line,
    pe_types = pe_types,
    loops = loops,
    expansions = info.expansions or {},
    line_map = info.line_map,
    generated_src = info.generated_src,
    rec_layouts = info.rec_layouts,
    prog = prog,
    order = order,
  }

  function A:hover(line, col)
    local parts = {}
    local name, owner = ident_at(src_lines, line, col)
    if name then
      local sym = find_sym(name, owner, line)
      if sym then
        local hdr = ("`%s` **%s**: `%s`"):format(sym.name, sym.kind, sym.type or "any")
        parts[#parts + 1] = hdr
        if sym.kind == "record" and sym.fields and #sym.fields > 0 then
          local fs = {}
          for _, f in ipairs(sym.fields) do fs[#fs + 1] = f.name .. ": " .. (f.type or "any") end
          parts[#parts + 1] = "Fields: `{ " .. table.concat(fs, ", ") .. " }`"
        end
      end
      if pe_types[name] then
        parts[#parts + 1] = "PE inferred: `" .. pe_types[name] .. "`"
      end
    end
    if escapes_by_line[line] then
      local sts = {}
      for _, e in ipairs(escapes_by_line[line]) do sts[#sts + 1] = e.status end
      parts[#parts + 1] = "Escape: " .. table.concat(sts, ", ")
    end
    if exp_by_line[line] then
      for _, ex in ipairs(exp_by_line[line]) do
        parts[#parts + 1] = ("Macro `%s` expands to:\n```lua\n%s\n```"):format(ex.name, ex.code)
      end
    end
    if #parts == 0 then return nil end
    return table.concat(parts, "\n\n")
  end

  function A:definition(line, col)
    local name, owner = ident_at(src_lines, line, col)
    if not name then return nil end
    local sym = find_sym(name, owner, line)
    if not sym or not sym.line then return nil end
    return { file = sym.file or self.filename, line = sym.line, col = sym.col or 1 }
  end

  function A:completions(line, col)
    local text = src_lines[line] or ""
    local before = text:sub(1, math.max(0, col - 1))
    local obj, prefix = before:match("([%a_][%w_]*)[%.%:]([%w_]*)$")
    local items, seen = {}, {}
    local function add(label, kind, detail)
      if seen[label] then return end
      if prefix and prefix ~= "" and label:sub(1, #prefix) ~= prefix then return end
      seen[label] = true
      items[#items + 1] = { label = label, kind = kind, detail = detail }
    end
    if obj then
      local rname = obj
      local osym = sym_by_name[obj]
      if osym and osym.kind == "variable" and osym.type and rec_by_name[osym.type] then
        rname = osym.type
      else
        local lty = find_local_type(obj, line)
        if lty and rec_by_name[lty] then rname = lty end
      end
      local rec = rec_by_name[rname]
      if rec then
        for _, f in ipairs(rec.fields or {}) do add(f.name, "field", f.type) end
      end
      for _, s in ipairs(symbols) do
        if s.owner == rname then add(s.name, s.kind, s.type) end
      end
      return items
    end
    prefix = before:match("([%a_][%w_]*)$") or ""
    for _, s in ipairs(symbols) do
      if not s.owner then add(s.name, s.kind, s.type) end
    end
    return items
  end

  function A:document_symbols()
    return symbols
  end

  function A:inlay_hints()
    local hints, seen_l = {}, {}
    for line, list in pairs(escapes_by_line) do
      if line and not seen_l[line] then
        seen_l[line] = true
        hints[#hints + 1] = { line = line, label = list[1].status, kind = "escape" }
      end
    end
    for line, label in pairs(loops) do
      hints[#hints + 1] = { line = line, label = label, kind = "loop" }
    end
    if self.target == "lua" then
      for _, s in ipairs(symbols) do
        if s.kind == "variable" and s.line and pe_types[s.name] then
          hints[#hints + 1] = { line = s.line, label = ": " .. pe_types[s.name], kind = "type" }
        end
      end
    end
    table.sort(hints, function(a, b) return a.line < b.line end)
    return hints
  end

  function A:format_report()
    local out = {
      ("INSPECT %s (target=%s, diagnostics=%d, symbols=%d, allocs=%d, expansions=%d)"):format(
        self.filename, self.target, #self.diagnostics, #self.symbols, #self.escapes, #self.expansions)
    }
    for _, d in ipairs(self.diagnostics) do
      out[#out + 1] = ("  diag line %d:%d [%s] %s"):format(d.line or 1, d.col or 1, d.severity or "warning", d.msg)
    end
    for _, e in ipairs(self.escapes) do
      out[#out + 1] = ("  alloc line %s (%s): %s"):format(tostring(e.line or "?"), e.fn, e.status)
    end
    for _, ex in ipairs(self.expansions) do
      out[#out + 1] = ("  macro line %s: %s"):format(tostring(ex.line or "?"), ex.name)
    end
    for line, lbl in pairs(self.loops) do
      out[#out + 1] = ("  loop line %d: %s"):format(line, lbl)
    end
    if self.target == "lua" then
      local ks = {}
      for k in pairs(self.pe_types) do ks[#ks + 1] = k end
      table.sort(ks)
      for _, k in ipairs(ks) do
        out[#out + 1] = ("  pe %s: %s"):format(k, self.pe_types[k])
      end
    end
    return table.concat(out, "\n") .. "\n"
  end

  return A
end

return inspect
