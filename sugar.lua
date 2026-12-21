-- TurboLua (`.tul`): thin, zero-punctuation preprocessor compiling to strict Teal (default)
-- or Gradual Lua (`--!lua` pragma at top of file, or `--lua` CLI flag).
--
-- Five orthogonal rules (no `|`, no `->`, no mandatory parens or `local` on define/class/macro):
--   1. Multi-arg whitespace calls: `f a b c` -> `f(a, b, c)` (newlines end calls; `f ()` is 0-arg)
--   2. `[local] define name [params] [: rets] ... end` (pure Teal `:` types and return types)
--   3. Trailing blocks: `head args do [params]\n body end` (no params -> opened `_ENV`)
--   4. Generalized `local` binding: `local <head> <name> <args> do [params]\n body end`
--   5. `[local] class` (strict Teal `record` or Lua prototype), hygienic `macro`, and `defer`/`<close>`
--
-- Standalone CLI:  lua sugar.lua <file.tul> [--lua|--strict]
local sugar = {}

local KEYWORDS = {
  ["and"] = true, ["break"] = true, ["do"] = true, ["else"] = true, ["elseif"] = true,
  ["end"] = true, ["false"] = true, ["for"] = true, ["function"] = true, ["goto"] = true,
  ["if"] = true, ["in"] = true, ["local"] = true, ["nil"] = true, ["not"] = true,
  ["or"] = true, ["repeat"] = true, ["return"] = true, ["then"] = true, ["true"] = true,
  ["until"] = true, ["while"] = true,
  -- Teal / sugar contextual keywords treated as statement starters only when appropriate
  ["define"] = true, ["macro"] = true, ["class"] = true, ["defer"] = true,
  ["endall"] = true, ["oneof"] = true, ["match"] = true,
}

local DECL_KW = {
  ["function"] = true, ["define"] = true, ["macro"] = true, ["class"] = true,
  ["record"] = true, ["interface"] = true, ["enum"] = true, ["type"] = true,
}

local LUA_BUILTINS = {
  print = true, type = true, tostring = true, tonumber = true,
  pairs = true, ipairs = true, next = true, pcall = true, xpcall = true,
  error = true, assert = true, select = true,
  setmetatable = true, getmetatable = true, rawget = true, rawset = true,
  rawequal = true, rawlen = true, unpack = true,
  math = true, string = true, table = true, io = true, os = true,
  ffi = true, require = true, coroutine = true, utf8 = true, debug = true,
  _G = true, _ENV = true, self = true,
}

--------------------------------------------------------------------------------
-- 1. Lexer (tracks `space_before` and emits `NL` only at nesting depth 0)
--------------------------------------------------------------------------------
local function tokenize(src, filename)
  local toks, n = {}, #src
  local i, line, col, depth = 1, 1, 1, 0
  local fn_depths, fn_inner = {}, {}
  local space_before = true
  local function err(msg)
    error(("%s:%d:%d: sugar syntax error: %s"):format(filename or "<sugar>", line, col, msg), 0)
  end
  local function emit(kind, val, raw, ln, cl, sb)
    if kind == "NL" then
      if #toks == 0 or toks[#toks].kind == "NL" then return end
    end
    toks[#toks + 1] = { kind = kind, val = val, raw = raw or val, line = ln, col = cl, space_before = sb }
  end
  local function match_long_bracket(pos)
    if src:sub(pos, pos) ~= "[" then return nil end
    local j = pos + 1
    while src:sub(j, j) == "=" do j = j + 1 end
    if src:sub(j, j) == "[" then return j - pos - 1, j + 1 end
    return nil
  end
  while i <= n do
    local ch = src:sub(i, i)
    if ch == " " or ch == "\t" or ch == "\r" or ch == "\f" or ch == "\v" then
      space_before = true
      i = i + 1; col = col + 1
    elseif ch == "\n" then
      if depth == 0 or (#fn_depths > 0 and depth == fn_depths[#fn_depths]) then
        emit("NL", "\n", "\n", line, col, true)
      end
      line = line + 1; col = 1; i = i + 1
      space_before = true
    elseif ch == "-" and src:sub(i + 1, i + 1) == "-" then
      local eq, after = match_long_bracket(i + 2)
      if eq then
        local close = "]" .. string.rep("=", eq) .. "]"
        local s, e = src:find(close, after, true)
        if not s then err("unterminated block comment") end
        for k = i, e do
          if src:sub(k, k) == "\n" then line = line + 1; col = 1 else col = col + 1 end
        end
        i = e + 1
      else
        while i <= n and src:sub(i, i) ~= "\n" do i = i + 1; col = col + 1 end
      end
      space_before = true
    elseif ch == "[" and match_long_bracket(i) then
      local eq, after = match_long_bracket(i)
      local close = "]" .. string.rep("=", eq) .. "]"
      local s, e = src:find(close, after, true)
      if not s then err("unterminated long string") end
      local sl, sc = line, col
      local raw = src:sub(i, e)
      for k = i, e do
        if src:sub(k, k) == "\n" then line = line + 1; col = 1 else col = col + 1 end
      end
      emit("STR", raw, raw, sl, sc, space_before)
      i = e + 1; space_before = false
    elseif ch == '"' or ch == "'" then
      local sl, sc = line, col
      local j = i + 1
      while j <= n do
        local c = src:sub(j, j)
        if c == "\\" then j = j + 2
        elseif c == ch then j = j + 1; break
        elseif c == "\n" then err("unterminated string literal")
        else j = j + 1 end
      end
      local raw = src:sub(i, j - 1)
      emit("STR", raw, raw, sl, sc, space_before)
      col = col + (j - i); i = j; space_before = false
    elseif ch:match("[%a_]") then
      local sl, sc = line, col
      local _, e = src:find("^[%w_]+", i)
      local w = src:sub(i, e)
      if depth > 0 then
        if w == "function" then
          fn_depths[#fn_depths + 1] = depth
          fn_inner[#fn_inner + 1] = 0
        elseif #fn_depths > 0 and depth == fn_depths[#fn_depths] then
          if w == "if" or w == "while" or w == "for" then
            fn_inner[#fn_inner] = fn_inner[#fn_inner] + 1
          elseif w == "end" then
            if fn_inner[#fn_inner] > 0 then
              fn_inner[#fn_inner] = fn_inner[#fn_inner] - 1
            else
              fn_depths[#fn_depths] = nil
              fn_inner[#fn_inner] = nil
            end
          end
        end
      end
      emit(KEYWORDS[w] and "KW" or "ID", w, w, sl, sc, space_before)
      col = col + (e - i + 1); i = e + 1; space_before = false
    elseif ch:match("%d") or (ch == "." and src:sub(i + 1, i + 1):match("%d")) then
      local sl, sc = line, col
      local j = i
      if ch == "0" and src:sub(i + 1, i + 1):match("[xX]") then
        j = i + 2
        while j <= n and src:sub(j, j):match("[%x%.]") do j = j + 1 end
        if src:sub(j, j):match("[pP]") then
          j = j + 1
          if src:sub(j, j):match("[+-]") then j = j + 1 end
          while j <= n and src:sub(j, j):match("%d") do j = j + 1 end
        end
      else
        while j <= n and src:sub(j, j):match("[%d%.]") do j = j + 1 end
        if src:sub(j, j):match("[eE]") then
          j = j + 1
          if src:sub(j, j):match("[+-]") then j = j + 1 end
          while j <= n and src:sub(j, j):match("%d") do j = j + 1 end
        end
      end
      local raw = src:sub(i, j - 1)
      emit("NUM", raw, raw, sl, sc, space_before)
      col = col + (j - i); i = j; space_before = false
    else
      local sl, sc = line, col
      local t3 = src:sub(i, i + 2)
      local t2 = src:sub(i, i + 1)
      local op
      if t3 == "..." then op = "..."
      elseif t2 == "==" or t2 == "~=" or t2 == "<=" or t2 == ">=" or t2 == ".."
          or t2 == "//" or t2 == "<<" or t2 == ">>" or t2 == "::" then op = t2
      else op = ch end
      if op == "(" or op == "[" or op == "{" then depth = depth + 1
      elseif op == ")" or op == "]" or op == "}" then depth = math.max(0, depth - 1) end
      emit("SYM", op, op, sl, sc, space_before)
      col = col + #op; i = i + #op; space_before = false
    end
  end
  emit("EOF", "", "", line, col, true)
  return toks
end

--------------------------------------------------------------------------------
-- 2. AST helpers & recursive-descent Parser
--------------------------------------------------------------------------------
local function copy_ast(n)
  if type(n) ~= "table" then return n end
  local o = {}
  for k, v in pairs(n) do o[k] = copy_ast(v) end
  return o
end

local function mk(kind, fields)
  fields = fields or {}
  fields.kind = kind
  return fields
end

local BIN_PREC = {
  ["or"] = { 1, 1 }, ["and"] = { 2, 2 },
  ["<"] = { 3, 3 }, [">"] = { 3, 3 }, ["<="] = { 3, 3 }, [">="] = { 3, 3 },
  ["~="] = { 3, 3 }, ["=="] = { 3, 3 },
  ["|"] = { 4, 4 }, ["~"] = { 5, 5 }, ["&"] = { 6, 6 },
  ["<<"] = { 7, 7 }, [">>"] = { 7, 7 },
  [".."] = { 9, 8 },
  ["+"] = { 10, 10 }, ["-"] = { 10, 10 },
  ["*"] = { 11, 11 }, ["/"] = { 11, 11 }, ["//"] = { 11, 11 }, ["%"] = { 11, 11 },
  ["^"] = { 14, 13 },
}

local function parse(toks, filename)
  local pos = 1
  local function peek(k) return toks[pos + (k or 0)] or toks[#toks] end
  local function next_tok() local t = peek(); if t.kind ~= "EOF" then pos = pos + 1 end; return t end
  local function err(msg, t)
    t = t or peek()
    error(("%s:%d:%d: sugar parse error: %s (got '%s')"):format(filename or "<sugar>", t.line or 0, t.col or 0, msg, t.val), 0)
  end
  local function is_val(v, k) local t = peek(k); return t.val == v and (t.kind == "KW" or t.kind == "SYM" or t.kind == "ID") end
  local function is_kw(v, k) local t = peek(k); return t.kind == "KW" and t.val == v end
  local function is_sym(v, k) local t = peek(k); return t.kind == "SYM" and t.val == v end
  local function expect(v)
    if peek().val ~= v then err("expected '" .. v .. "'") end
    return next_tok()
  end
  local function skip_nl()
    while peek().kind == "NL" or is_sym(";") do next_tok() end
  end
  local function skip_nl_only()
    while peek().kind == "NL" do next_tok() end
  end

  local parse_block, parse_scoped_block, parse_expr, parse_stmt, parse_app, parse_postfix, parse_atom
  local spine_depth = 0

  -- Parse a Teal type expression into a raw string (supports records, {T}, {K:V}, unions, generics, function(...): ...).
  local function parse_single_type()
    local t = peek()
    if is_sym("{") then
      next_tok()
      local parts = {}
      local first = parse_single_type()
      parts[#parts + 1] = first
      if is_sym(":") then
        next_tok()
        parts[#parts + 1] = ":"
        parts[#parts + 1] = parse_single_type()
      else
        while is_sym(",") do
          next_tok()
          parts[#parts + 1] = ", "
          parts[#parts + 1] = parse_single_type()
        end
      end
      expect("}")
      return "{" .. table.concat(parts) .. "}"
    elseif is_kw("function") then
      next_tok()
      local s = "function"
      if is_sym("<") then
        s = s .. "<"
        next_tok()
        local gs = {}
        while not is_sym(">") and peek().kind ~= "EOF" do
          gs[#gs + 1] = next_tok().val
          if is_sym(",") then next_tok() end
        end
        expect(">")
        s = s .. table.concat(gs, ", ") .. ">"
      end
      expect("(")
      local ps = {}
      while not is_sym(")") and peek().kind ~= "EOF" do
        if peek().kind == "ID" and is_sym(":", 1) then
          local pn = next_tok().val; next_tok()
          ps[#ps + 1] = pn .. ": " .. parse_single_type()
        elseif is_sym("...") then
          next_tok(); ps[#ps + 1] = "..."
        else
          ps[#ps + 1] = parse_single_type()
        end
        if is_sym(",") then next_tok() end
      end
      expect(")")
      s = s .. "(" .. table.concat(ps, ", ") .. ")"
      if is_sym(":") then
        next_tok()
        local rs = { parse_single_type() }
        while is_sym(",") do next_tok(); rs[#rs + 1] = parse_single_type() end
        s = s .. ": " .. table.concat(rs, ", ")
      end
      return s
    elseif t.kind == "ID" or is_kw("nil") then
      next_tok()
      local s = t.val
      while is_sym(".") do
        next_tok()
        s = s .. "." .. next_tok().val
      end
      if is_sym("<") and not peek().space_before then
        next_tok()
        local gs = {}
        while not is_sym(">") and peek().kind ~= "EOF" do
          gs[#gs + 1] = parse_single_type()
          if is_sym(",") then next_tok() end
        end
        expect(">")
        s = s .. "<" .. table.concat(gs, ", ") .. ">"
      end
      return s
    elseif is_sym("(") then
      next_tok()
      local inner = parse_single_type()
      expect(")")
      return "(" .. inner .. ")"
    end
    err("expected type")
  end

  local function parse_type()
    local s = parse_single_type()
    while is_sym("|") do
      next_tok()
      s = s .. " | " .. parse_single_type()
    end
    return s
  end

  local function parse_type_list()
    local rs = { parse_type() }
    while is_sym(",") do
      if peek(1).kind ~= "ID" and peek(1).kind ~= "KW" and not is_sym("{", 1) then break end
      next_tok()
      rs[#rs + 1] = parse_type()
    end
    return rs
  end

  -- Parse optional Teal param list for `define` / `macro` / `do` (no parens; optional commas; pure `:`).
  local function parse_sugar_params(stop_at_nl)
    local params, rets = {}, nil
    while true do
      local t = peek()
      if t.kind == "EOF" or t.kind == "NL" or is_sym(";") then break end
      if is_sym(":") then
        -- Return type list (either `name: T` with no space already handled below, or ` : T`).
        next_tok()
        rets = parse_type_list()
        break
      elseif is_sym("...") then
        next_tok()
        local p = { name = "..." }
        if is_sym(":") and not peek().space_before then
          next_tok(); p.type = parse_type()
        end
        params[#params + 1] = p
        if is_sym(",") then next_tok() end
      elseif t.kind == "ID" then
        next_tok()
        local p = { name = t.val }
        if is_sym(":") and not peek().space_before then
          next_tok()
          p.type = parse_type()
        end
        params[#params + 1] = p
        if is_sym(",") then next_tok() end
      else
        if stop_at_nl then break end
        err("expected parameter name")
      end
    end
    return params, rets
  end

  -- Parse standard Lua `(a, b: integer, ...): R1, R2` param list.
  local function parse_paren_params()
    expect("(")
    local params = {}
    while not is_sym(")") and peek().kind ~= "EOF" do
      if is_sym("...") then
        next_tok()
        local p = { name = "..." }
        if is_sym(":") then next_tok(); p.type = parse_type() end
        params[#params + 1] = p
      else
        local nt = next_tok()
        local p = { name = nt.val }
        if is_sym(":") then next_tok(); p.type = parse_type() end
        params[#params + 1] = p
      end
      if is_sym(",") then next_tok() end
    end
    expect(")")
    local rets
    if is_sym(":") then
      next_tok()
      rets = parse_type_list()
    end
    return params, rets
  end

  local function is_block_end()
    return peek().kind == "EOF" or is_kw("end") or is_kw("endall") or is_kw("else") or is_kw("elseif") or is_kw("until")
  end

  parse_block = function()
    local stmts = {}
    skip_nl()
    while not is_block_end() do
      stmts[#stmts + 1] = parse_stmt()
      skip_nl()
    end
    return stmts
  end

  parse_scoped_block = function()
    local prev = spine_depth
    spine_depth = 0
    local b = parse_block()
    spine_depth = prev
    return b
  end

  local function parse_table()
    expect("{")
    local items = {}
    while not is_sym("}") and peek().kind ~= "EOF" do
      if is_sym("..") then
        next_tok()
        local sp = parse_expr(true)
        items[#items + 1] = { spread = sp }
      elseif is_sym(".") and peek(1).kind == "ID" then
        next_tok()
        local kn = next_tok().val
        items[#items + 1] = { key_name = kn, val = mk("id", { name = kn }) }
      elseif is_sym("[") then
        next_tok()
        local k = parse_expr(true)
        expect("]")
        expect("=")
        local v = parse_expr(true)
        items[#items + 1] = { key = k, val = v }
      elseif peek().kind == "ID" and is_sym("=", 1) then
        local kn = next_tok().val
        next_tok()
        local v = parse_expr(true)
        items[#items + 1] = { key_name = kn, val = v }
      else
        local v = parse_expr(true)
        items[#items + 1] = { val = v }
      end
      if is_sym(",") or is_sym(";") then next_tok() end
    end
    expect("}")
    return mk("table", { items = items })
  end

  local function parse_do_block()
    expect("do")
    local params = {}
    if peek().kind ~= "NL" and not is_sym(";") and peek().kind ~= "EOF" then
      params = parse_sugar_params(true)
    end
    skip_nl()
    spine_depth = spine_depth + 1
    local body = parse_block()
    if is_kw("endall") then
      spine_depth = spine_depth - 1
      if spine_depth == 0 then next_tok() end
    else
      expect("end")
      spine_depth = spine_depth - 1
    end
    return mk("block_fn", { env_open = (#params == 0), params = params, body = body })
  end

  local function parse_match_expr()
    local ln = peek().line
    expect("match")
    local scrut = parse_expr(false)
    local ret_type
    if is_sym(":") then
      next_tok()
      ret_type = parse_type()
    end
    expect("do")
    skip_nl()
    local arms = {}
    while not is_kw("end") and peek().kind ~= "EOF" do
      local vname = next_tok().val
      local binder
      if peek().kind == "ID" and not is_kw("do") then
        binder = next_tok().val
      end
      if is_sym("=") then
        next_tok()
        local ex = parse_expr(false)
        arms[#arms + 1] = { variant = vname, binder = binder, expr = ex }
      elseif is_kw("do") then
        next_tok()
        skip_nl()
        local ab = parse_scoped_block()
        expect("end")
        arms[#arms + 1] = { variant = vname, binder = binder, body = ab }
      else
        err("expected '=' or 'do' in match arm")
      end
      skip_nl()
    end
    expect("end")
    return mk("match", { expr = scrut, ret_type = ret_type, arms = arms, line = ln })
  end

  parse_atom = function()
    local t = peek()
    if t.kind == "NUM" then next_tok(); return mk("num", { raw = t.raw })
    elseif t.kind == "STR" then next_tok(); return mk("str", { raw = t.raw })
    elseif is_kw("true") then next_tok(); return mk("bool", { val = true })
    elseif is_kw("false") then next_tok(); return mk("bool", { val = false })
    elseif is_kw("nil") then next_tok(); return mk("nil")
    elseif is_sym("...") then next_tok(); return mk("vararg")
    elseif is_sym("{") then return parse_table()
    elseif is_kw("match") then return parse_match_expr()
    elseif is_kw("function") then
      next_tok()
      local params, rets = parse_paren_params()
      local body = parse_scoped_block()
      expect("end")
      return mk("fn", { params = params, rets = rets, body = body })
    elseif is_sym("(") then
      next_tok()
      if is_sym(")") then
        next_tok()
        return mk("unit")
      end
      local e = parse_expr(true)
      expect(")")
      return mk("paren", { expr = e })
    elseif t.kind == "ID" then
      next_tok()
      return mk("id", { name = t.val })
    end
    err("unexpected token in expression")
  end

  parse_postfix = function()
    local e = parse_atom()
    while true do
      if is_sym(".") then
        next_tok()
        local nt = next_tok()
        e = mk("field", { obj = e, name = nt.val })
      elseif is_sym(":") and not peek().space_before then
        next_tok()
        local mn = next_tok().val
        if is_sym("(") and not peek().space_before then
          next_tok()
          local args = {}
          while not is_sym(")") and peek().kind ~= "EOF" do
            args[#args + 1] = parse_expr(true)
            if is_sym(",") then next_tok() end
          end
          expect(")")
          e = mk("mcall", { obj = e, method = mn, args = args })
        else
          e = mk("mcall", { obj = e, method = mn, args = {} })
        end
      elseif is_sym("[") and not peek().space_before then
        next_tok()
        local k = parse_expr(true)
        expect("]")
        e = mk("index", { obj = e, key = k })
      elseif is_sym("(") and not peek().space_before then
        next_tok()
        local args = {}
        while not is_sym(")") and peek().kind ~= "EOF" do
          args[#args + 1] = parse_expr(true)
          if is_sym(",") then next_tok() end
        end
        expect(")")
        e = mk("call", { fn = e, args = args })
      elseif e.kind ~= "unit" and peek().kind == "STR" and not peek().space_before then
        local st = next_tok()
        e = mk("call", { fn = e, args = { mk("str", { raw = st.raw }) } })
      else
        break
      end
    end
    return e
  end

  local function can_start_arg()
    local t = peek()
    if t.kind == "NL" or t.kind == "EOF" then return false end
    if t.kind == "SYM" then
      if t.val == "(" or t.val == "{" or t.val == "..." then return true end
      if t.val == "#" and t.space_before then return true end
      if (t.val == "-" or t.val == "~") and t.space_before and not peek(1).space_before then
        local n = peek(1)
        if n.kind == "NUM" or n.kind == "ID" or n.val == "(" then return true end
      end
      return false
    end
    if t.kind == "KW" then
      return t.val == "true" or t.val == "false" or t.val == "nil"
             or t.val == "function" or t.val == "not"
    end
    return t.kind == "ID" or t.kind == "NUM" or t.kind == "STR"
  end

  local function parse_arg_atom()
    local t = peek()
    if is_kw("not") or is_sym("#") or is_sym("-") or is_sym("~") then
      local op = next_tok().val
      local a = parse_arg_atom()
      return mk("un", { op = op, expr = a })
    end
    return parse_postfix()
  end

  local function is_call_head_kind(k)
    return k == "id" or k == "field" or k == "index" or k == "paren" or k == "call" or k == "mcall"
  end

  parse_app = function(allow_do)
    local t = peek()
    if is_kw("not") or is_sym("#") or is_sym("-") or is_sym("~") then
      local op = next_tok().val
      local operand = parse_app(false)
      return mk("un", { op = op, expr = operand })
    end
    local head = parse_postfix()
    if not is_call_head_kind(head.kind) then return head end
    -- Whitespace multi-arg call: `f a b c` -> `f(a, b, c)` (or `f ()` -> `f()`).
    local args
    while can_start_arg() do
      local nxt = peek()
      if nxt.val == "(" and peek(1).val == ")" then
        next_tok(); next_tok()
        args = args or {}
      else
        -- Stop before Teal `as` / `is` type operators!
        if nxt.kind == "ID" and (nxt.val == "as" or nxt.val == "is") and not args then break end
        if nxt.kind == "ID" and (nxt.val == "as" or nxt.val == "is") then break end
        args = args or {}
        args[#args + 1] = parse_arg_atom()
      end
    end
    local call_node
    if args then
      if head.kind == "call" then
        call_node = mk("call", { fn = head, args = args })
      elseif head.kind == "mcall" and #head.args == 0 then
        head.args = args
        call_node = head
      else
        call_node = mk("call", { fn = head, args = args })
      end
    else
      call_node = head
    end
    if allow_do and is_kw("do") then
      local blk = parse_do_block()
      if call_node.kind == "call" then
        call_node.args[#call_node.args + 1] = blk
      elseif call_node.kind == "mcall" then
        call_node.args[#call_node.args + 1] = blk
      else
        call_node = mk("call", { fn = call_node, args = { blk } })
      end
    end
    return call_node
  end

  local function parse_binop(min_prec, allow_do)
    local lhs = parse_app(allow_do)
    while true do
      -- Teal postfix `as Type` / `is Type`
      if peek().kind == "ID" and (peek().val == "as" or peek().val == "is") then
        local op = next_tok().val
        local ts = parse_type()
        lhs = mk("cast", { op = op, expr = lhs, type = ts })
      else
        local t = peek()
        local skipped_nl = false
        if t.kind == "NL" and peek(1).kind == "KW" and (peek(1).val == "and" or peek(1).val == "or") then
          t = peek(1); skipped_nl = true
        end
        local p = BIN_PREC[t.val]
        if not p or p[1] < min_prec or (t.kind ~= "SYM" and t.kind ~= "KW") then break end
        if skipped_nl then next_tok() end
        next_tok()
        local rhs = parse_binop(p[2] + 1, allow_do)
        lhs = mk("bin", { op = t.val, lhs = lhs, rhs = rhs })
      end
    end
    return lhs
  end

  parse_expr = function(allow_do)
    return parse_binop(1, allow_do ~= false)
  end

  local function parse_expr_list(allow_do)
    local list = { parse_expr(allow_do) }
    while is_sym(",") do
      next_tok()
      list[#list + 1] = parse_expr(allow_do)
    end
    return list
  end

  -- Parse `[local] define name [params] [: rets] NL body end`.
  local function parse_define(is_local)
    expect("define")
    local name = next_tok().val
    local owner, is_method
    if is_sym(".") then
      next_tok(); owner = name; name = next_tok().val; is_method = false
    elseif is_sym(":") and not peek().space_before and peek(1).kind == "ID" then
      -- Could be `define Rec:method` OR `define length2:number`!
      -- If `peek(2)` is `NL` / EOF / `;` / `,`, it's a return type `define length2: number`!
      local p2 = peek(2)
      local looks_like_ret = (p2.kind == "NL" or p2.kind == "EOF" or p2.val == ";" or p2.val == ","
                              or p2.val == "|" or p2.val == "<")
      if not looks_like_ret and not peek().space_before then
        next_tok(); owner = name; name = next_tok().val; is_method = true
      end
    end
    local params, rets = {}, nil
    if is_sym("(") then
      params, rets = parse_paren_params()
    elseif is_sym(":") then
      next_tok()
      rets = parse_type_list()
    elseif peek().kind ~= "NL" and not is_sym(";") and peek().kind ~= "EOF" then
      params, rets = parse_sugar_params(true)
    end
    skip_nl()
    local body = parse_scoped_block()
    expect("end")
    return mk("define", {
      is_local = is_local, owner = owner, is_method = is_method,
      name = name, params = params, rets = rets, body = body,
    })
  end

  local function parse_macro(is_local)
    expect("macro")
    local name = next_tok().val
    local params = {}
    while peek().kind == "ID" do
      params[#params + 1] = next_tok().val
      if is_sym(",") then next_tok() end
    end
    skip_nl()
    local body = parse_scoped_block()
    expect("end")
    return mk("macro", { is_local = is_local, name = name, params = params, body = body })
  end

  local function parse_oneof(is_local)
    expect("oneof")
    local name = next_tok().val
    skip_nl()
    local variants = {}
    while not is_kw("end") and peek().kind ~= "EOF" do
      local vn = next_tok().val
      local vtype
      if is_sym(":") then
        next_tok()
        vtype = parse_type()
      end
      variants[#variants + 1] = { name = vn, type = vtype }
      skip_nl()
    end
    expect("end")
    return mk("oneof", { is_local = is_local, name = name, variants = variants })
  end

  local function parse_class(is_local)
    expect("class")
    local name = next_tok().val
    local ifaces = {}
    if peek().kind == "ID" and peek().val == "is" then
      next_tok()
      ifaces[#ifaces + 1] = next_tok().val
      while is_sym(",") do next_tok(); ifaces[#ifaces + 1] = next_tok().val end
    end
    skip_nl()
    local fields, methods = {}, {}
    while not is_kw("end") and peek().kind ~= "EOF" do
      if is_kw("define") then
        methods[#methods + 1] = parse_define(false)
      elseif is_kw("local") and is_kw("define", 1) then
        next_tok(); methods[#methods + 1] = parse_define(true)
      elseif peek().kind == "ID" then
        local fn = next_tok().val
        local ftype, fdef
        if is_sym(":") then
          next_tok(); ftype = parse_type()
        end
        if is_sym("=") then
          next_tok(); fdef = parse_expr(true)
        end
        fields[#fields + 1] = { name = fn, type = ftype, default = fdef }
      else
        err("unexpected token inside class body")
      end
      skip_nl()
    end
    expect("end")
    return mk("class", { is_local = is_local, name = name, ifaces = ifaces, fields = fields, methods = methods })
  end

  -- Pass-through for Teal declarations (`local record/interface/enum/type ... end`).
  local function parse_raw_teal_decl(kw_tok)
    local parts = { "local", kw_tok }
    if kw_tok == "type" then
      while peek().kind ~= "NL" and not is_sym(";") and peek().kind ~= "EOF" do
        parts[#parts + 1] = next_tok().raw
      end
      return mk("raw_stmt", { text = table.concat(parts, " ") })
    end
    local d = 1
    while d > 0 and peek().kind ~= "EOF" do
      local t = next_tok()
      if t.kind == "NL" then parts[#parts + 1] = "\n"
      else
        if is_kw("record", -1) or is_kw("interface", -1) or is_kw("enum", -1) then d = d + 1
        elseif t.kind == "KW" and t.val == "end" then d = d - 1 end
        parts[#parts + 1] = t.raw
      end
    end
    return mk("raw_stmt", { text = table.concat(parts, " ") })
  end

  local function parse_stmt_inner()
    local t = peek()
    if is_kw("define") then return parse_define(false)
    elseif is_kw("macro") then return parse_macro(false)
    elseif is_kw("class") then return parse_class(false)
    elseif is_kw("oneof") then return parse_oneof(false)
    elseif is_kw("match") then return parse_match_expr()
    elseif is_kw("local") then
      if is_kw("define", 1) then next_tok(); return parse_define(true)
      elseif is_kw("macro", 1) then next_tok(); return parse_macro(true)
      elseif is_kw("class", 1) then next_tok(); return parse_class(true)
      elseif is_kw("oneof", 1) then next_tok(); return parse_oneof(true)
      elseif peek(1).kind == "ID" and is_sym("..", 2) then
        next_tok() -- consume `local`
        local oname = next_tok().val
        next_tok() -- consume `..`
        local otype, oinit
        if is_sym(":") then next_tok(); otype = parse_type() end
        if is_sym("=") then next_tok(); oinit = parse_expr(true) end
        return mk("local_open", { name = oname, type = otype, init = oinit })
      elseif is_kw("function", 1) then
        next_tok(); next_tok()
        local name = next_tok().val
        local params, rets = parse_paren_params()
        local body = parse_scoped_block()
        expect("end")
        return mk("local_fn", { name = name, params = params, rets = rets, body = body })
      elseif peek(1).kind == "ID" and DECL_KW[peek(1).val] then
        next_tok()
        return parse_raw_teal_decl(next_tok().val)
      end
      -- Check generalized `local <head> <name> <args> do [params] NL body end`
      -- Only triggers if `peek(1)` is ID, `peek(2)` is ID, and line has `do` before NL (and NOT `=`).
      if peek(1).kind == "ID" and peek(2).kind == "ID" then
        local scan = pos + 3
        local has_do, has_eq = false, false
        while toks[scan] and toks[scan].kind ~= "NL" and toks[scan].kind ~= "EOF" do
          if toks[scan].val == "=" or toks[scan].val == ":" or toks[scan].val == "," then has_eq = true; break end
          if toks[scan].kind == "KW" and toks[scan].val == "do" then has_do = true; break end
          scan = scan + 1
        end
        if has_do and not has_eq then
          next_tok() -- consume `local`
          local head = mk("id", { name = next_tok().val })
          local bind_name = next_tok().val
          local args = {}
          while not is_kw("do") and peek().kind ~= "NL" and peek().kind ~= "EOF" do
            args[#args + 1] = parse_arg_atom()
          end
          local blk = parse_do_block()
          args[#args + 1] = blk
          return mk("local_phrase", { name = bind_name, head = head, args = args })
        end
      end
      next_tok() -- consume `local`
      local vars = {}
      while true do
        local nt = next_tok()
        local v = { name = nt.val }
        if is_sym("<") then next_tok(); v.attr = next_tok().val; expect(">") end
        if is_sym(":") then next_tok(); v.type = parse_type() end
        if not v.attr and is_sym("<") then next_tok(); v.attr = next_tok().val; expect(">") end
        vars[#vars + 1] = v
        if is_sym(",") then next_tok() else break end
      end
      local exps
      if is_sym("=") then
        next_tok()
        exps = parse_expr_list(true)
      end
      return mk("local_decl", { vars = vars, exps = exps })
    elseif is_kw("function") then
      next_tok()
      local name = next_tok().val
      local owner, is_method
      if is_sym(".") then next_tok(); owner = name; name = next_tok().val; is_method = false
      elseif is_sym(":") then next_tok(); owner = name; name = next_tok().val; is_method = true end
      local params, rets = parse_paren_params()
      local body = parse_scoped_block()
      expect("end")
      return mk("global_fn", { owner = owner, is_method = is_method, name = name, params = params, rets = rets, body = body })
    elseif is_kw("if") then
      next_tok()
      local cond = parse_expr(false)
      expect("then")
      local arms = { { cond = cond, body = parse_scoped_block() } }
      while is_kw("elseif") do
        next_tok()
        local c = parse_expr(false)
        expect("then")
        arms[#arms + 1] = { cond = c, body = parse_scoped_block() }
      end
      local else_body
      if is_kw("else") then next_tok(); else_body = parse_scoped_block() end
      expect("end")
      return mk("if", { arms = arms, else_body = else_body })
    elseif is_kw("while") then
      next_tok()
      local cond = parse_expr(false)
      expect("do")
      local body = parse_scoped_block()
      expect("end")
      return mk("while", { cond = cond, body = body })
    elseif is_kw("for") then
      next_tok()
      local v1 = next_tok().val
      if is_sym("=") then
        next_tok()
        local from = parse_expr(false)
        expect(",")
        local to = parse_expr(false)
        local step
        if is_sym(",") then next_tok(); step = parse_expr(false) end
        expect("do")
        local body = parse_scoped_block()
        expect("end")
        return mk("fornum", { var = v1, from = from, to = to, step = step, body = body })
      else
        local vars = { v1 }
        while is_sym(",") do next_tok(); vars[#vars + 1] = next_tok().val end
        expect("in")
        local exps = parse_expr_list(false)
        expect("do")
        local body = parse_scoped_block()
        expect("end")
        return mk("forin", { vars = vars, exps = exps, body = body })
      end
    elseif is_kw("repeat") then
      next_tok()
      local body = parse_scoped_block()
      expect("until")
      local cond = parse_expr(true)
      return mk("repeat", { body = body, cond = cond })
    elseif is_kw("do") then
      next_tok()
      local body = parse_scoped_block()
      expect("end")
      return mk("do", { body = body })
    elseif is_kw("defer") then
      next_tok()
      local s = parse_stmt()
      return mk("defer", { body = s.kind == "do" and s.body or { s } })
    elseif is_kw("return") then
      next_tok()
      if peek().kind == "NL" or is_sym(";") or is_block_end() then
        return mk("ret", { exps = {} })
      end
      return mk("ret", { exps = parse_expr_list(true) })
    elseif is_kw("break") then
      next_tok(); return mk("break")
    end
    local lhs = parse_expr(true)
    if is_sym(",") or is_sym("=") then
      local targets = { lhs }
      while is_sym(",") do next_tok(); targets[#targets + 1] = parse_postfix() end
      expect("=")
      local vals = parse_expr_list(true)
      return mk("assign", { targets = targets, vals = vals })
    end
    if lhs.kind == "id" or lhs.kind == "field" then
      lhs = mk("call", { fn = lhs, args = {} })
    end
    return mk("expr_stmt", { expr = lhs })
  end

  parse_stmt = function()
    local ln = peek().line
    local s = parse_stmt_inner()
    if type(s) == "table" and not s.line then s.line = ln end
    return s
  end

  local body = parse_block()
  if peek().kind ~= "EOF" then err("unexpected trailing token") end
  return mk("chunk", { body = body })
end

--------------------------------------------------------------------------------
-- 3. Expander (`class` lowering, hygienic `macro` expansion, `_ENV` blocks)
--------------------------------------------------------------------------------
local function is_simple_expr(e)
  return e.kind == "id" or e.kind == "num" or e.kind == "str" or e.kind == "bool" or e.kind == "nil"
end

local function count_id_uses(node, name)
  local c = 0
  local function walk(n)
    if type(n) ~= "table" then return end
    if n.kind == "id" and n.name == name then c = c + 1; return end
    if n.kind == "field" then walk(n.obj); return end
    if n.kind == "table" then
      for _, it in ipairs(n.items) do walk(it.spread); walk(it.key); walk(it.val) end
      return
    end
    if n.kind == "match" then
      walk(n.expr)
      for _, a in ipairs(n.arms or {}) do
        if a.expr then walk(a.expr) end
        if a.body then walk(a.body) end
      end
      return
    end
    for k, v in pairs(n) do
      if k ~= "kind" and k ~= "name" and k ~= "type" and k ~= "rets" and type(v) == "table" then
        walk(v)
      end
    end
  end
  walk(node)
  return c
end

local function rewrite_expr_ids(n, fn, bound)
  if type(n) ~= "table" then return n end
  local k = n.kind
  if k == "id" then
    if not bound[n.name] then
      local r = fn(n.name, false)
      if r then return r end
    end
    return n
  elseif k == "field" then
    n.obj = rewrite_expr_ids(n.obj, fn, bound)
    return n
  elseif k == "index" then
    n.obj = rewrite_expr_ids(n.obj, fn, bound)
    n.key = rewrite_expr_ids(n.key, fn, bound)
    return n
  elseif k == "call" then
    if n.fn.kind == "id" and not bound[n.fn.name] then
      local r = fn(n.fn.name, true, n.args)
      if r then return r end
    end
    n.fn = rewrite_expr_ids(n.fn, fn, bound)
    for i, a in ipairs(n.args) do n.args[i] = rewrite_expr_ids(a, fn, bound) end
    return n
  elseif k == "mcall" then
    n.obj = rewrite_expr_ids(n.obj, fn, bound)
    for i, a in ipairs(n.args) do n.args[i] = rewrite_expr_ids(a, fn, bound) end
    return n
  elseif k == "bin" then
    n.lhs = rewrite_expr_ids(n.lhs, fn, bound)
    n.rhs = rewrite_expr_ids(n.rhs, fn, bound)
    return n
  elseif k == "un" or k == "paren" or k == "cast" then
    n.expr = rewrite_expr_ids(n.expr, fn, bound)
    return n
  elseif k == "table" then
    for _, it in ipairs(n.items) do
      if it.spread then it.spread = rewrite_expr_ids(it.spread, fn, bound) end
      if it.key then it.key = rewrite_expr_ids(it.key, fn, bound) end
      if it.val then it.val = rewrite_expr_ids(it.val, fn, bound) end
    end
    return n
  elseif k == "match" then
    n.expr = rewrite_expr_ids(n.expr, fn, bound)
    for _, a in ipairs(n.arms) do
      local ab = {}; for b in pairs(bound) do ab[b] = true end
      if a.binder then ab[a.binder] = true end
      if a.expr then a.expr = rewrite_expr_ids(a.expr, fn, ab) end
      if a.body then rewrite_stmt_list(a.body, fn, ab) end
    end
    return n
  elseif k == "fn" or k == "block_fn" then
    local nb = {}
    for b in pairs(bound) do nb[b] = true end
    for _, p in ipairs(n.params or {}) do nb[p.name] = true end
    local rewrite_stmts
    rewrite_stmts = function(ss, bnd)
      for i, s in ipairs(ss) do
        if s.kind == "local_decl" then
          if s.exps then for j, e in ipairs(s.exps) do s.exps[j] = rewrite_expr_ids(e, fn, bnd) end end
          for _, v in ipairs(s.vars) do bnd[v.name] = true end
        elseif s.kind == "local_fn" or s.kind == "define" then
          if s.is_local then bnd[s.name] = true end
          local sb = {}
          for b in pairs(bnd) do sb[b] = true end
          if s.is_method then sb.self = true end
          for _, p in ipairs(s.params or {}) do sb[p.name] = true end
          rewrite_stmts(s.body, sb)
        elseif s.kind == "local_phrase" then
          s.head = rewrite_expr_ids(s.head, fn, bnd)
          for j, a in ipairs(s.args) do s.args[j] = rewrite_expr_ids(a, fn, bnd) end
          bnd[s.name] = true
        elseif s.kind == "assign" then
          for j, v in ipairs(s.vals) do s.vals[j] = rewrite_expr_ids(v, fn, bnd) end
          for j, t in ipairs(s.targets) do s.targets[j] = rewrite_expr_ids(t, fn, bnd) end
        elseif s.kind == "expr_stmt" then
          s.expr = rewrite_expr_ids(s.expr, fn, bnd)
        elseif s.kind == "ret" then
          for j, e in ipairs(s.exps) do s.exps[j] = rewrite_expr_ids(e, fn, bnd) end
        elseif s.kind == "if" then
          for _, arm in ipairs(s.arms) do
            arm.cond = rewrite_expr_ids(arm.cond, fn, bnd)
            local ab = {}; for b in pairs(bnd) do ab[b] = true end
            rewrite_stmts(arm.body, ab)
          end
          if s.else_body then
            local eb = {}; for b in pairs(bnd) do eb[b] = true end
            rewrite_stmts(s.else_body, eb)
          end
        elseif s.kind == "while" then
          s.cond = rewrite_expr_ids(s.cond, fn, bnd)
          local wb = {}; for b in pairs(bnd) do wb[b] = true end
          rewrite_stmts(s.body, wb)
        elseif s.kind == "fornum" then
          s.from = rewrite_expr_ids(s.from, fn, bnd)
          s.to = rewrite_expr_ids(s.to, fn, bnd)
          if s.step then s.step = rewrite_expr_ids(s.step, fn, bnd) end
          local fb = {}; for b in pairs(bnd) do fb[b] = true end
          fb[s.var] = true
          rewrite_stmts(s.body, fb)
        elseif s.kind == "forin" then
          for j, e in ipairs(s.exps) do s.exps[j] = rewrite_expr_ids(e, fn, bnd) end
          local fb = {}; for b in pairs(bnd) do fb[b] = true end
          for _, v in ipairs(s.vars) do fb[v] = true end
          rewrite_stmts(s.body, fb)
        elseif s.kind == "repeat" then
          local rb = {}; for b in pairs(bnd) do rb[b] = true end
          rewrite_stmts(s.body, rb)
          s.cond = rewrite_expr_ids(s.cond, fn, rb)
        elseif s.kind == "do" then
          local db = {}; for b in pairs(bnd) do db[b] = true end
          rewrite_stmts(s.body, db)
        elseif s.kind == "defer" then
          local db = {}; for b in pairs(bnd) do db[b] = true end
          rewrite_stmts(s.body, db)
        elseif s.kind == "match" then
          rewrite_expr_ids(s, fn, bnd)
        elseif s.kind == "local_open" then
          if s.init then s.init = rewrite_expr_ids(s.init, fn, bnd) end
          bnd[s.name] = true
        end
      end
    end
    rewrite_stmts(n.body, nb)
    return n
  end
  return n
end

local function rewrite_stmt_list(stmts, fn, bound)
  local wrap = mk("block_fn", { params = {}, body = stmts })
  rewrite_expr_ids(wrap, fn, bound)
  return wrap.body
end

local function expand(chunk, target)
  local macro_id = 0
  local macros = {}
  local expansions = {}
  local is_tl = (target == "tl")
  local class_fields = {}    -- cls_name -> { name1, name2, ... }
  local class_field_set = {} -- cls_name -> { [fname] = true }
  local class_methods = {}   -- cls_name -> { [mname] = true }
  local oneofs = {}          -- oneof_name -> { name, variants, by_name }
  local tmp_id = 0
  local function fresh_tmp(tag)
    tmp_id = tmp_id + 1
    return "__t" .. tmp_id .. "_" .. tag
  end

  local function copy_macros(m)
    local o = {}
    for k, v in pairs(m) do o[k] = v end
    return o
  end

  local function copy_set(s)
    local o = {}
    for k, v in pairs(s) do o[k] = v end
    return o
  end

  local function has_direct_cleanup(ss)
    for _, s in ipairs(ss) do
      if s.kind == "defer" then return true end
      if s.kind == "local_decl" then
        for _, v in ipairs(s.vars) do
          if v.attr == "close" then return true end
        end
      end
    end
    return false
  end

  local function infer_cls(e, env_cls)
    if not e then return nil end
    if e.kind == "id" and env_cls and env_cls[e.name] then return env_cls[e.name] end
    if e.kind == "paren" then return infer_cls(e.expr, env_cls) end
    if e.kind == "call" and e.fn.kind == "field" and e.fn.obj.kind == "id" then
      local on = e.fn.obj.name
      if (e.fn.name == "new" or e.fn.name == "default") and class_fields[on] then return on end
      if oneofs[on] and oneofs[on].by_name[e.fn.name] then return on end
    end
    return nil
  end

  local function infer_keys(e, env_cls, env_keys)
    if not e then return nil end
    if e.kind == "id" then
      if env_keys and env_keys[e.name] then return env_keys[e.name] end
      local c = env_cls and env_cls[e.name]
      if c and class_fields[c] then return class_fields[c] end
      return nil
    end
    if e.kind == "paren" then return infer_keys(e.expr, env_cls, env_keys) end
    if e.kind == "table" then
      local ks, seen = {}, {}
      for _, it in ipairs(e.items) do
        if it.spread then
          local sk = infer_keys(it.spread, env_cls, env_keys)
          if not sk then return nil end
          for _, k in ipairs(sk) do
            if not seen[k] then seen[k] = true; ks[#ks + 1] = k end
          end
        elseif it.key_name then
          if not seen[it.key_name] then seen[it.key_name] = true; ks[#ks + 1] = it.key_name end
        else
          return nil
        end
      end
      return ks
    end
    return nil
  end

  local function infer_expr_type(e, env_cls)
    if not e then return nil end
    local k = e.kind
    if k == "num" then
      return (e.raw:find("[%.eEpP]") and "number" or "integer")
    elseif k == "str" then return "string"
    elseif k == "bool" then return "boolean"
    elseif k == "paren" then return infer_expr_type(e.expr, env_cls)
    elseif k == "cast" and e.op == "as" then return e.type
    elseif k == "id" and env_cls and env_cls[e.name] then return env_cls[e.name]
    elseif k == "call" and e.fn.kind == "field" and e.fn.obj.kind == "id" then
      local on = e.fn.obj.name
      if (e.fn.name == "new" or e.fn.name == "default") and class_fields[on] then return on end
      if oneofs[on] and oneofs[on].by_name[e.fn.name] then return on end
    end
    return nil
  end

  local function lower_oneof(node)
    local by_name = {}
    for i, v in ipairs(node.variants) do
      by_name[v.name] = { tag = i, type = v.type, field = "_" .. v.name }
    end
    oneofs[node.name] = { name = node.name, variants = node.variants, by_name = by_name }
    local out = {}
    if is_tl then
      local lines = { "local record " .. node.name, "  tag: integer" }
      for _, v in ipairs(node.variants) do
        if v.type then lines[#lines + 1] = "  _" .. v.name .. ": " .. v.type end
      end
      lines[#lines + 1] = "end"
      out[#out + 1] = mk("raw_stmt", { text = table.concat(lines, "\n"), line = node.line })
    else
      out[#out + 1] = mk("local_decl", {
        vars = { { name = node.name } },
        exps = { mk("table", { items = {} }) },
        line = node.line,
      })
    end
    for i, v in ipairs(node.variants) do
      local ps, items
      if v.type then
        ps = { { name = "v", type = is_tl and v.type or nil } }
        items = {
          { key_name = "tag", val = mk("num", { raw = tostring(i) }) },
          { key_name = "_" .. v.name, val = mk("id", { name = "v" }) },
        }
      else
        ps = {}
        items = { { key_name = "tag", val = mk("num", { raw = tostring(i) }) } }
      end
      out[#out + 1] = mk("global_fn", {
        owner = node.name, is_method = false, name = v.name,
        params = ps, rets = is_tl and { node.name } or nil,
        body = { mk("ret", { exps = { mk("table", { items = items }) } }) },
        line = node.line,
      })
    end
    return out
  end

  local function rewrite_with_class(stmts, ev, cls_name, bnd)
    local fset = class_field_set[cls_name] or {}
    local mset = class_methods[cls_name] or {}
    rewrite_stmt_list(stmts, function(name, is_call, args)
      if fset[name] and not is_call then
        return mk("field", { obj = mk("id", { name = ev }), name = name })
      elseif mset[name] and is_call then
        local na = {}
        for i, a in ipairs(args or {}) do
          na[i] = rewrite_expr_ids(a, function(n2, ic2)
            if fset[n2] and not ic2 then
              return mk("field", { obj = mk("id", { name = ev }), name = n2 })
            end
          end, bnd)
        end
        return mk("mcall", { obj = mk("id", { name = ev }), method = name, args = na })
      end
    end, bnd)
  end

  local function lower_class(cls, outer_macros, outer_locals)
    local field_set, field_list, method_set = {}, {}, {}
    for _, f in ipairs(cls.fields) do
      field_set[f.name] = true
      field_list[#field_list + 1] = f.name
    end
    for _, m in ipairs(cls.methods) do
      if not m.owner then method_set[m.name] = true end
    end
    class_fields[cls.name] = field_list
    class_field_set[cls.name] = field_set
    class_methods[cls.name] = method_set
    local out = {}
    if is_tl then
      local lines = { "local record " .. cls.name }
      if #cls.ifaces > 0 then lines[1] = lines[1] .. " is " .. table.concat(cls.ifaces, ", ") end
      for _, f in ipairs(cls.fields) do
        lines[#lines + 1] = "  " .. f.name .. ": " .. (f.type or "any")
      end
      lines[#lines + 1] = "end"
      out[#out + 1] = mk("raw_stmt", { text = table.concat(lines, "\n"), line = cls.line })
    else
      local tbl_decl = mk("local_decl", { vars = { { name = cls.name } }, exps = { mk("table", { items = {} }) }, line = cls.line })
      out[#out + 1] = tbl_decl
      out[#out + 1] = mk("assign", {
        targets = { mk("field", { obj = mk("id", { name = cls.name }), name = "__index" }) },
        vals = { mk("id", { name = cls.name }) },
      })
    end
    -- Constructor `Name.new(...)`
    local ctor_params, ctor_items, ctor_pre = {}, {}, {}
    for _, f in ipairs(cls.fields) do
      ctor_params[#ctor_params + 1] = { name = f.name, type = is_tl and (f.type or "any") or nil }
      if not is_tl and f.default then
        ctor_pre[#ctor_pre + 1] = mk("if", {
          arms = { {
            cond = mk("bin", { op = "==", lhs = mk("id", { name = f.name }), rhs = mk("nil") }),
            body = { mk("assign", { targets = { mk("id", { name = f.name }) }, vals = { copy_ast(f.default) } }) },
          } },
        })
      end
      ctor_items[#ctor_items + 1] = { key_name = f.name, val = mk("id", { name = f.name }) }
    end
    local ret_val = mk("table", { items = ctor_items })
    if not is_tl then
      ret_val = mk("call", { fn = mk("id", { name = "setmetatable" }), args = { ret_val, mk("id", { name = cls.name }) } })
    end
    local ctor_body = {}
    for _, s in ipairs(ctor_pre) do ctor_body[#ctor_body + 1] = s end
    ctor_body[#ctor_body + 1] = mk("ret", { exps = { ret_val } })
    out[#out + 1] = mk("global_fn", {
      owner = cls.name, is_method = false, name = "new",
      params = ctor_params, rets = is_tl and { cls.name } or nil, body = ctor_body, line = cls.line,
    })
    -- In `.tl`, also emit `Name.default()` when every field has a default value!
    if is_tl and #cls.fields > 0 then
      local all_def = true
      for _, f in ipairs(cls.fields) do if not f.default then all_def = false; break end end
      if all_def then
        local ditems = {}
        for _, f in ipairs(cls.fields) do ditems[#ditems + 1] = { key_name = f.name, val = copy_ast(f.default) } end
        out[#out + 1] = mk("global_fn", {
          owner = cls.name, is_method = false, name = "default",
          params = {}, rets = { cls.name },
          body = { mk("ret", { exps = { mk("table", { items = ditems }) } }) },
        })
      end
    end
    -- Methods
    for _, m in ipairs(cls.methods) do
      local is_static = (m.owner ~= nil)
      local mb = copy_ast(m.body)
      if not is_static then
        local bnd = {}
        for _, p in ipairs(m.params) do bnd[p.name] = true end
        bnd.self = true
        rewrite_stmt_list(mb, function(name, is_call, args)
          if field_set[name] and not is_call then
            return mk("field", { obj = mk("id", { name = "self" }), name = name })
          elseif method_set[name] and is_call then
            local na = {}
            for i, a in ipairs(args or {}) do
              na[i] = rewrite_expr_ids(a, function(n2, ic2)
                if field_set[n2] and not ic2 then return mk("field", { obj = mk("id", { name = "self" }), name = n2 }) end
              end, bnd)
            end
            return mk("mcall", { obj = mk("id", { name = "self" }), method = name, args = na })
          end
        end, bnd)
      end
      out[#out + 1] = mk("global_fn", {
        owner = m.owner or cls.name,
        is_method = not is_static,
        name = m.name,
        params = m.params,
        rets = m.rets,
        body = mb,
        line = m.line or cls.line,
      })
    end
    return out
  end

  local expand_stmts, expand_expr

  -- Expand a compile-time macro call into (stmts_out, expr_out_or_nil).
  local function expand_macro_call(mac, raw_args, env_macros, env_locals, is_expr_pos, call_line, env_cls, env_keys)
    env_cls = env_cls or {}
    env_keys = env_keys or {}
    macro_id = macro_id + 1
    local prefix = "__m" .. macro_id .. "_"
    local mbody = copy_ast(mac.body)
    -- Map macro params to passed arguments; identify block params (`block_fn`).
    local arg_map, block_map = {}, {}
    local hoist_stmts = {}
    for i, pn in ipairs(mac.params) do
      local av = raw_args[i]
      if av and av.kind == "block_fn" then
        block_map[pn] = av
      elseif av then
        local uses = count_id_uses(mk("block_fn", { params = {}, body = mbody }), pn)
        if not is_simple_expr(av) and uses > 1 then
          local tn = prefix .. "a" .. i
          hoist_stmts[#hoist_stmts + 1] = mk("local_decl", {
            vars = { { name = tn } },
            exps = { expand_expr(copy_ast(av), env_macros, env_locals, hoist_stmts, env_cls, env_keys) },
          })
          arg_map[pn] = mk("id", { name = tn })
        else
          arg_map[pn] = expand_expr(copy_ast(av), env_macros, env_locals, hoist_stmts, env_cls, env_keys)
        end
      else
        arg_map[pn] = mk("nil")
      end
    end

    -- Alpha-rename macro-local `local` and `for` variables for hygiene.
    local rename = {}
    local function collect_rename(ss)
      for _, s in ipairs(ss) do
        if s.kind == "local_decl" then
          for _, v in ipairs(s.vars) do
            if not arg_map[v.name] and not block_map[v.name] then
              rename[v.name] = prefix .. v.name
            end
          end
        elseif s.kind == "fornum" then
          rename[s.var] = prefix .. s.var
          collect_rename(s.body)
        elseif s.kind == "forin" then
          for _, v in ipairs(s.vars) do rename[v] = prefix .. v end
          collect_rename(s.body)
        elseif s.kind == "if" then
          for _, a in ipairs(s.arms) do collect_rename(a.body) end
          if s.else_body then collect_rename(s.else_body) end
        elseif s.kind == "while" or s.kind == "repeat" or s.kind == "do" or s.kind == "defer" then
          collect_rename(s.body)
        elseif s.kind == "match" then
          for _, a in ipairs(s.arms) do
            if a.body then collect_rename(a.body) end
          end
        end
      end
    end
    collect_rename(mbody)

    local function subst_expr(e)
      return rewrite_expr_ids(e, function(name)
        if arg_map[name] then return copy_ast(arg_map[name]) end
        if rename[name] then return mk("id", { name = rename[name] }) end
      end, {})
    end

    local function splice_block(blk, target_expr, out_stmts)
      local bbody = copy_ast(blk.body)
      local b_locals = copy_set(env_locals)
      local b_cls = copy_set(env_cls)
      local b_keys = copy_set(env_keys)
      if target_expr then
        target_expr = subst_expr(target_expr)
        local tcls = infer_cls(target_expr, env_cls)
        if blk.env_open then
          local ev = prefix .. "env"
          out_stmts[#out_stmts + 1] = mk("local_decl", {
            vars = { { name = ev } },
            exps = { target_expr },
          })
          local bnd = copy_set(env_locals)
          for orig, ren in pairs(rename) do bnd[ren] = true end
          bnd[ev] = true
          b_locals[ev] = true
          if tcls and class_fields[tcls] then
            b_cls[ev] = tcls
            rewrite_with_class(bbody, ev, tcls, bnd)
          else
            rewrite_stmt_list(bbody, function(name, is_call)
              if is_call then return nil end
              if not LUA_BUILTINS[name] and not bnd[name] then
                return mk("field", { obj = mk("id", { name = ev }), name = name })
              end
            end, bnd)
          end
        else
          local pvars = {}
          for _, p in ipairs(blk.params) do
            pvars[#pvars + 1] = { name = p.name, type = p.type }
            b_locals[p.name] = true
            if p.type and class_fields[p.type] then b_cls[p.name] = p.type
            elseif tcls then b_cls[p.name] = tcls end
          end
          out_stmts[#out_stmts + 1] = mk("local_decl", { vars = pvars, exps = { target_expr } })
        end
      end
      local expanded = expand_stmts(bbody, env_macros, b_locals, b_cls, b_keys)
      for _, s in ipairs(expanded) do out_stmts[#out_stmts + 1] = s end
    end

    -- Expression macro: single `return <expr>`
    if is_expr_pos and #mbody == 1 and mbody[1].kind == "ret" and #mbody[1].exps == 1 then
      local rexpr = subst_expr(mbody[1].exps[1])
      if call_line then
        expansions[#expansions + 1] = { name = mac.name, line = call_line, expr = copy_ast(rexpr) }
      end
      return hoist_stmts, rexpr
    end

    local function lower_macro_stmts(ss, out_stmts)
      for _, s in ipairs(ss) do
        local k = s.kind
        if k == "expr_stmt" and s.expr.kind == "call" and s.expr.fn.kind == "id" and block_map[s.expr.fn.name] then
          local blk = block_map[s.expr.fn.name]
          local target_expr = s.expr.args and s.expr.args[1] or nil
          splice_block(blk, target_expr, out_stmts)
        elseif k == "fornum" then
          local nv = rename[s.var] or s.var
          local body_out = {}
          lower_macro_stmts(s.body, body_out)
          out_stmts[#out_stmts + 1] = mk("fornum", {
            var = nv, from = subst_expr(s.from), to = subst_expr(s.to),
            step = s.step and subst_expr(s.step) or nil, body = body_out,
          })
        elseif k == "forin" then
          local nvs = {}
          for i, v in ipairs(s.vars) do nvs[i] = rename[v] or v end
          local nes = {}
          for i, e in ipairs(s.exps) do nes[i] = subst_expr(e) end
          local body_out = {}
          lower_macro_stmts(s.body, body_out)
          out_stmts[#out_stmts + 1] = mk("forin", { vars = nvs, exps = nes, body = body_out })
        elseif k == "if" then
          local arms = {}
          for _, a in ipairs(s.arms) do
            local ab = {}; lower_macro_stmts(a.body, ab)
            arms[#arms + 1] = { cond = subst_expr(a.cond), body = ab }
          end
          local eb
          if s.else_body then eb = {}; lower_macro_stmts(s.else_body, eb) end
          out_stmts[#out_stmts + 1] = mk("if", { arms = arms, else_body = eb })
        elseif k == "while" then
          local wb = {}; lower_macro_stmts(s.body, wb)
          out_stmts[#out_stmts + 1] = mk("while", { cond = subst_expr(s.cond), body = wb })
        elseif k == "do" then
          local db = {}; lower_macro_stmts(s.body, db)
          out_stmts[#out_stmts + 1] = mk("do", { body = db })
        elseif k == "defer" then
          local db = {}; lower_macro_stmts(s.body, db)
          out_stmts[#out_stmts + 1] = mk("defer", { body = db })
        elseif k == "local_decl" then
          local nvs, nes = {}, s.exps and {} or nil
          for i, v in ipairs(s.vars) do nvs[i] = { name = rename[v.name] or v.name, type = v.type, attr = v.attr } end
          if s.exps then for i, e in ipairs(s.exps) do nes[i] = subst_expr(e) end end
          out_stmts[#out_stmts + 1] = mk("local_decl", { vars = nvs, exps = nes })
        elseif k == "assign" then
          local nts, nvs = {}, {}
          for i, t in ipairs(s.targets) do nts[i] = subst_expr(t) end
          for i, v in ipairs(s.vals) do nvs[i] = subst_expr(v) end
          out_stmts[#out_stmts + 1] = mk("assign", { targets = nts, vals = nvs })
        elseif k == "expr_stmt" then
          out_stmts[#out_stmts + 1] = mk("expr_stmt", { expr = subst_expr(s.expr) })
        elseif k == "ret" then
          local nes = {}
          for i, e in ipairs(s.exps) do nes[i] = subst_expr(e) end
          out_stmts[#out_stmts + 1] = mk("ret", { exps = nes })
        elseif k == "match" then
          local na = {}
          for i, a in ipairs(s.arms) do
            local ab
            if a.body then ab = {}; lower_macro_stmts(a.body, ab) end
            na[i] = { variant = a.variant, binder = a.binder, expr = a.expr and subst_expr(a.expr) or nil, body = ab }
          end
          out_stmts[#out_stmts + 1] = mk("match", { expr = subst_expr(s.expr), ret_type = s.ret_type, arms = na, line = s.line })
        else
          out_stmts[#out_stmts + 1] = s
        end
      end
    end

    local out = {}
    for _, h in ipairs(hoist_stmts) do out[#out + 1] = h end
    lower_macro_stmts(mbody, out)
    if has_direct_cleanup(mbody) then
      out = { mk("do", { body = out, line = call_line }) }
    end
    if call_line then
      expansions[#expansions + 1] = { name = mac.name, line = call_line, stmts = copy_ast(out) }
    end
    return out, nil
  end

  local function lower_block_fn(blk, env_macros, env_locals)
    local b_locals = copy_set(env_locals)
    for _, p in ipairs(blk.params) do b_locals[p.name] = true end
    if blk.env_open then
      b_locals._ENV = true
      local body = expand_stmts(blk.body, env_macros, b_locals)
      table.insert(body, 1, mk("assign", {
        targets = { mk("id", { name = "_ENV" }) },
        vals = { mk("bin", { op = "or", lhs = mk("id", { name = "_ENV" }), rhs = mk("id", { name = "__outer_env" }) }) },
      }))
      return mk("fn", { params = { { name = "_ENV" } }, body = body }), true
    end
    local body = expand_stmts(blk.body, env_macros, b_locals)
    return mk("fn", { params = blk.params, body = body }), false
  end

  local function lower_spread_table(tbl, env_macros, env_locals, env_cls, env_keys, pre_stmts)
    local has_spread, nspreads = false, 0
    for _, it in ipairs(tbl.items) do
      if it.spread then has_spread = true; nspreads = nspreads + 1 end
    end
    if not has_spread then
      for _, it in ipairs(tbl.items) do
        if it.key then it.key = expand_expr(it.key, env_macros, env_locals, pre_stmts, env_cls, env_keys) end
        it.val = expand_expr(it.val, env_macros, env_locals, pre_stmts, env_cls, env_keys)
      end
      return tbl
    end
    -- Try static spread first (zero loops, zero GC, strict Teal compatible).
    local all_static = true
    local spread_info = {}
    for i, it in ipairs(tbl.items) do
      if it.spread then
        local sp = expand_expr(it.spread, env_macros, env_locals, pre_stmts, env_cls, env_keys)
        it.spread = sp
        local ks = (sp.kind == "id") and infer_keys(sp, env_cls, env_keys) or nil
        if not ks then all_static = false end
        spread_info[i] = ks
      elseif not it.key_name then
        all_static = false
      end
    end
    if all_static then
      local spread_seen = {}
      local order_keys, vals = {}, {}
      for i, it in ipairs(tbl.items) do
        if it.spread then
          for _, k in ipairs(spread_info[i]) do
            if spread_seen[k] then
              error(("sugar spread error: spread overlap: '%s'"):format(k), 0)
            end
            spread_seen[k] = true
            order_keys[#order_keys + 1] = k
            vals[k] = mk("field", { obj = copy_ast(it.spread), name = k })
          end
        end
      end
      local exp_seen = {}
      for _, it in ipairs(tbl.items) do
        if it.key_name then
          if exp_seen[it.key_name] then
            error(("sugar spread error: duplicate field '%s'"):format(it.key_name), 0)
          end
          exp_seen[it.key_name] = true
          if not vals[it.key_name] then order_keys[#order_keys + 1] = it.key_name end
          vals[it.key_name] = expand_expr(it.val, env_macros, env_locals, pre_stmts, env_cls, env_keys)
        end
      end
      local out_items = {}
      for _, k in ipairs(order_keys) do
        out_items[#out_items + 1] = { key_name = k, val = vals[k] }
      end
      return mk("table", { items = out_items })
    end
    -- Dynamic fallback (for --!lua / non-static tables): pairs copy + overlap check + explicit overrides.
    local tv = fresh_tmp("sp")
    pre_stmts[#pre_stmts + 1] = mk("local_decl", { vars = { { name = tv } }, exps = { mk("table", { items = {} }) } })
    local seen_v
    if nspreads > 1 then
      seen_v = fresh_tmp("seen")
      pre_stmts[#pre_stmts + 1] = mk("local_decl", { vars = { { name = seen_v } }, exps = { mk("table", { items = {} }) } })
    end
    for _, it in ipairs(tbl.items) do
      if it.spread then
        local sp = it.spread
        if not is_simple_expr(sp) then
          local sv = fresh_tmp("src")
          pre_stmts[#pre_stmts + 1] = mk("local_decl", { vars = { { name = sv } }, exps = { sp } })
          sp = mk("id", { name = sv })
        end
        local kv, vv = fresh_tmp("k"), fresh_tmp("v")
        local lbody = {}
        if seen_v then
          lbody[#lbody + 1] = mk("if", { arms = { {
            cond = mk("bin", { op = "~=", lhs = mk("index", { obj = mk("id", { name = seen_v }), key = mk("id", { name = kv }) }), rhs = mk("nil") }),
            body = { mk("expr_stmt", { expr = mk("call", { fn = mk("id", { name = "error" }), args = {
              mk("bin", { op = "..", lhs = mk("str", { raw = '"spread overlap: "' }), rhs = mk("call", { fn = mk("id", { name = "tostring" }), args = { mk("id", { name = kv }) } }) }),
            } }) }) },
          } } })
          lbody[#lbody + 1] = mk("assign", {
            targets = { mk("index", { obj = mk("id", { name = seen_v }), key = mk("id", { name = kv }) }) },
            vals = { mk("bool", { val = true }) },
          })
        end
        lbody[#lbody + 1] = mk("assign", {
          targets = { mk("index", { obj = mk("id", { name = tv }), key = mk("id", { name = kv }) }) },
          vals = { mk("id", { name = vv }) },
        })
        pre_stmts[#pre_stmts + 1] = mk("forin", {
          vars = { kv, vv },
          exps = { mk("call", { fn = mk("id", { name = "pairs" }), args = { sp } }) },
          body = lbody,
        })
      end
    end
    for _, it in ipairs(tbl.items) do
      if it.key_name then
        pre_stmts[#pre_stmts + 1] = mk("assign", {
          targets = { mk("field", { obj = mk("id", { name = tv }), name = it.key_name }) },
          vals = { expand_expr(it.val, env_macros, env_locals, pre_stmts, env_cls, env_keys) },
        })
      elseif it.key then
        pre_stmts[#pre_stmts + 1] = mk("assign", {
          targets = { mk("index", { obj = mk("id", { name = tv }), key = expand_expr(it.key, env_macros, env_locals, pre_stmts, env_cls, env_keys) }) },
          vals = { expand_expr(it.val, env_macros, env_locals, pre_stmts, env_cls, env_keys) },
        })
      end
    end
    return mk("id", { name = tv })
  end

  local function lower_match(m, mode, dst_expr, env_macros, env_locals, env_cls, env_keys, out_stmts)
    local matched_o, wildcard
    local seen_arms = {}
    for _, a in ipairs(m.arms) do
      if a.variant == "_" then
        if wildcard then error("sugar match error: duplicate '_' arm", 0) end
        wildcard = a
      else
        if seen_arms[a.variant] then
          error(("sugar match error: duplicate arm '%s'"):format(a.variant), 0)
        end
        seen_arms[a.variant] = true
      end
    end
    local best_score = 0
    for _, o in pairs(oneofs) do
      local hits = 0
      for vname in pairs(seen_arms) do
        if o.by_name[vname] then hits = hits + 1 end
      end
      if hits > best_score then best_score = hits; matched_o = o end
    end
    if not matched_o then
      error("sugar match error: cannot match unknown oneof variants", 0)
    end
    for _, a in ipairs(m.arms) do
      if a.variant ~= "_" and not matched_o.by_name[a.variant] then
        error(("sugar match error: unknown variant '%s' for oneof %s"):format(a.variant, matched_o.name), 0)
      end
    end
    if not wildcard then
      for _, v in ipairs(matched_o.variants) do
        if not seen_arms[v.name] then
          error(("sugar match error: non-exhaustive match on %s, missing '%s'"):format(matched_o.name, v.name), 0)
        end
      end
    end
    local scrut = expand_expr(m.expr, env_macros, env_locals, out_stmts, env_cls, env_keys)
    local sv = scrut
    if not is_simple_expr(scrut) then
      sv = mk("id", { name = fresh_tmp("s") })
      out_stmts[#out_stmts + 1] = mk("local_decl", { vars = { { name = sv.name } }, exps = { scrut }, line = m.line })
    end
    local arms, else_body = {}, nil
    local inferred_t = m.ret_type
    for i, a in ipairs(m.arms) do
      local ab_loc = copy_set(env_locals)
      local ab_cls = copy_set(env_cls)
      local ab_keys = copy_set(env_keys)
      local ab = {}
      local vi = (a.variant ~= "_") and matched_o.by_name[a.variant] or nil
      if vi and a.binder and vi.type then
        ab[#ab + 1] = mk("local_decl", {
          vars = { { name = a.binder } },
          exps = { mk("field", { obj = copy_ast(sv), name = vi.field }) },
          line = m.line,
        })
        ab_loc[a.binder] = true
        if class_fields[vi.type] or oneofs[vi.type] then ab_cls[a.binder] = vi.type end
      end
      if a.body then
        local eb = expand_stmts(a.body, env_macros, ab_loc, ab_cls, ab_keys)
        for _, es in ipairs(eb) do ab[#ab + 1] = es end
      elseif a.expr then
        if mode == "ret" and a.expr.kind == "match" then
          lower_match(a.expr, "ret", nil, env_macros, ab_loc, ab_cls, ab_keys, ab)
        elseif mode == "assign" and a.expr.kind == "match" then
          local sub_t = lower_match(a.expr, "assign", dst_expr, env_macros, ab_loc, ab_cls, ab_keys, ab)
          if not inferred_t then inferred_t = sub_t end
        else
          local ae = expand_expr(a.expr, env_macros, ab_loc, ab, ab_cls, ab_keys)
          if not inferred_t then inferred_t = infer_expr_type(ae, ab_cls) end
          if mode == "ret" then
            ab[#ab + 1] = mk("ret", { exps = { ae }, line = m.line })
          elseif mode == "assign" then
            ab[#ab + 1] = mk("assign", { targets = { copy_ast(dst_expr) }, vals = { ae }, line = m.line })
          else
            ab[#ab + 1] = mk("expr_stmt", { expr = ae, line = m.line })
          end
        end
      end
      local is_last = (i == #m.arms)
      if a.variant == "_" or is_last then
        else_body = ab
      else
        arms[#arms + 1] = {
          cond = mk("bin", { op = "==", lhs = mk("field", { obj = copy_ast(sv), name = "tag" }), rhs = mk("num", { raw = tostring(vi.tag) }) }),
          body = ab,
        }
      end
    end
    if #arms == 0 then
      for _, es in ipairs(else_body or {}) do out_stmts[#out_stmts + 1] = es end
    else
      out_stmts[#out_stmts + 1] = mk("if", { arms = arms, else_body = else_body, line = m.line })
    end
    return inferred_t
  end

  expand_expr = function(e, env_macros, env_locals, pre_stmts, env_cls, env_keys)
    env_cls = env_cls or {}
    env_keys = env_keys or {}
    local k = e.kind
    if k == "unit" then return mk("nil") end
    if k == "match" then
      local rv = fresh_tmp("mr")
      local sub = {}
      local rty = lower_match(e, "assign", mk("id", { name = rv }), env_macros, env_locals, env_cls, env_keys, sub)
      pre_stmts[#pre_stmts + 1] = mk("local_decl", { vars = { { name = rv, type = is_tl and (e.ret_type or rty or "any") or nil } }, line = e.line })
      for _, ss in ipairs(sub) do pre_stmts[#pre_stmts + 1] = ss end
      return mk("id", { name = rv })
    end
    if k == "call" then
      if e.fn.kind == "id" and env_macros[e.fn.name] then
        local hs, res = expand_macro_call(env_macros[e.fn.name], e.args, env_macros, env_locals, true, nil, env_cls, env_keys)
        if res then
          for _, s in ipairs(hs) do pre_stmts[#pre_stmts + 1] = s end
          return expand_expr(res, env_macros, env_locals, pre_stmts, env_cls, env_keys)
        end
      end
      e.fn = expand_expr(e.fn, env_macros, env_locals, pre_stmts, env_cls, env_keys)
      local uses_env = false
      for i, a in ipairs(e.args) do
        if a.kind == "block_fn" then
          local fn, ue = lower_block_fn(a, env_macros, env_locals)
          e.args[i] = fn
          if ue then uses_env = true end
        else
          e.args[i] = expand_expr(a, env_macros, env_locals, pre_stmts, env_cls, env_keys)
        end
      end
      if uses_env and not is_tl then
        return mk("call", {
          fn = mk("paren", { expr = mk("fn", {
            params = { { name = "__outer_env" } },
            body = { mk("ret", { exps = { e } }) },
          }) }),
          args = { mk("id", { name = "_ENV" }) },
        })
      end
    elseif k == "mcall" then
      e.obj = expand_expr(e.obj, env_macros, env_locals, pre_stmts, env_cls, env_keys)
      for i, a in ipairs(e.args) do
        if a.kind == "block_fn" then
          e.args[i] = (lower_block_fn(a, env_macros, env_locals))
        else
          e.args[i] = expand_expr(a, env_macros, env_locals, pre_stmts, env_cls, env_keys)
        end
      end
    elseif k == "field" then
      e.obj = expand_expr(e.obj, env_macros, env_locals, pre_stmts, env_cls, env_keys)
    elseif k == "index" then
      e.obj = expand_expr(e.obj, env_macros, env_locals, pre_stmts, env_cls, env_keys)
      e.key = expand_expr(e.key, env_macros, env_locals, pre_stmts, env_cls, env_keys)
    elseif k == "bin" then
      e.lhs = expand_expr(e.lhs, env_macros, env_locals, pre_stmts, env_cls, env_keys)
      e.rhs = expand_expr(e.rhs, env_macros, env_locals, pre_stmts, env_cls, env_keys)
    elseif k == "un" or k == "paren" or k == "cast" then
      e.expr = expand_expr(e.expr, env_macros, env_locals, pre_stmts, env_cls, env_keys)
    elseif k == "table" then
      return lower_spread_table(e, env_macros, env_locals, env_cls, env_keys, pre_stmts)
    elseif k == "fn" then
      local fl = copy_set(env_locals)
      local fc = copy_set(env_cls)
      for _, p in ipairs(e.params) do
        fl[p.name] = true
        if p.type and (class_fields[p.type] or oneofs[p.type]) then fc[p.name] = p.type end
      end
      e.body = expand_stmts(e.body, env_macros, fl, fc, env_keys)
    elseif k == "block_fn" then
      return (lower_block_fn(e, env_macros, env_locals))
    end
    return e
  end

  expand_stmts = function(stmts, env_macros, env_locals, env_cls, env_keys)
    local out = {}
    local cur_mac = copy_macros(env_macros)
    local cur_loc = copy_set(env_locals)
    local cur_cls = copy_set(env_cls or {})
    local cur_keys = copy_set(env_keys or {})
    for idx = 1, #stmts do
      local s = stmts[idx]
      local k = s.kind
      local pre = {}
      if k == "macro" then
        cur_mac[s.name] = s
      elseif k == "oneof" then
        cur_loc[s.name] = true
        local ostmts = lower_oneof(s)
        local exp = expand_stmts(ostmts, cur_mac, cur_loc, cur_cls, cur_keys)
        for _, os in ipairs(exp) do out[#out + 1] = os end
      elseif k == "class" then
        cur_loc[s.name] = true
        local cls_stmts = lower_class(s, cur_mac, cur_loc)
        local exp = expand_stmts(cls_stmts, cur_mac, cur_loc, cur_cls, cur_keys)
        for _, cs in ipairs(exp) do out[#out + 1] = cs end
      elseif k == "local_open" then
        local tcls, tkeys
        if s.init then
          local init_e = expand_expr(s.init, cur_mac, cur_loc, pre, cur_cls, cur_keys)
          for _, ps in ipairs(pre) do out[#out + 1] = ps end
          tcls = (s.type and class_fields[s.type]) and s.type or infer_cls(init_e, cur_cls)
          tkeys = infer_keys(init_e, cur_cls, cur_keys)
          out[#out + 1] = mk("local_decl", {
            vars = { { name = s.name, type = s.type } },
            exps = { init_e },
            line = s.line,
          })
          cur_loc[s.name] = true
          if tcls then cur_cls[s.name] = tcls end
          if tkeys then cur_keys[s.name] = tkeys end
        else
          tcls = cur_cls[s.name]
          tkeys = cur_keys[s.name]
        end
        local rest = {}
        for j = idx + 1, #stmts do rest[#rest + 1] = stmts[j] end
        local bnd = copy_set(cur_loc)
        bnd[s.name] = true
        if tcls and class_fields[tcls] then
          rewrite_with_class(rest, s.name, tcls, bnd)
        elseif tkeys then
          local kset = {}; for _, kn in ipairs(tkeys) do kset[kn] = true end
          rewrite_stmt_list(rest, function(name, is_call)
            if is_call then return nil end
            if kset[name] then return mk("field", { obj = mk("id", { name = s.name }), name = name }) end
          end, bnd)
        else
          rewrite_stmt_list(rest, function(name, is_call)
            if is_call then return nil end
            if not LUA_BUILTINS[name] and not bnd[name] and not cur_mac[name]
               and not class_fields[name] and not oneofs[name] then
              return mk("field", { obj = mk("id", { name = s.name }), name = name })
            end
          end, bnd)
        end
        local exp = expand_stmts(rest, cur_mac, cur_loc, cur_cls, cur_keys)
        for _, es in ipairs(exp) do out[#out + 1] = es end
        break
      elseif k == "match" then
        lower_match(s, "stmt", nil, cur_mac, cur_loc, cur_cls, cur_keys, out)
      elseif k == "define" then
        local force_local = s.is_local or (is_tl and not s.owner) or (not is_tl and not s.owner and not cur_loc._ENV)
        if force_local then cur_loc[s.name] = true end
        local fl = copy_set(cur_loc)
        local fc = copy_set(cur_cls)
        if s.is_method then fl.self = true end
        for _, p in ipairs(s.params) do
          fl[p.name] = true
          if p.type and (class_fields[p.type] or oneofs[p.type]) then fc[p.name] = p.type end
        end
        local body = expand_stmts(s.body, cur_mac, fl, fc, cur_keys)
        if s.owner then
          out[#out + 1] = mk("global_fn", { owner = s.owner, is_method = s.is_method, name = s.name, params = s.params, rets = s.rets, body = body, line = s.line })
        elseif force_local then
          out[#out + 1] = mk("local_fn", { name = s.name, params = s.params, rets = s.rets, body = body, line = s.line })
        else
          out[#out + 1] = mk("global_fn", { name = s.name, params = s.params, rets = s.rets, body = body, line = s.line })
        end
      elseif k == "local_phrase" then
        local uses_env = false
        local args = {}
        for i, a in ipairs(s.args) do
          if a.kind == "block_fn" then
            local fn, ue = lower_block_fn(a, cur_mac, cur_loc)
            args[i] = fn
            if ue then uses_env = true end
          else
            args[i] = expand_expr(a, cur_mac, cur_loc, pre, cur_cls, cur_keys)
          end
        end
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        if uses_env and not is_tl then
          out[#out + 1] = mk("local_decl", { vars = { { name = "__outer_env" } }, exps = { mk("id", { name = "_ENV" }) } })
        end
        cur_loc[s.name] = true
        out[#out + 1] = mk("local_decl", {
          vars = { { name = s.name } },
          exps = { mk("call", { fn = expand_expr(s.head, cur_mac, cur_loc, pre, cur_cls, cur_keys), args = args }) },
          line = s.line,
        })
      elseif k == "expr_stmt" and s.expr.kind == "call" and s.expr.fn.kind == "id" and cur_mac[s.expr.fn.name] then
        local exp = expand_macro_call(cur_mac[s.expr.fn.name], s.expr.args, cur_mac, cur_loc, false, s.line, cur_cls, cur_keys)
        for _, es in ipairs(exp) do
          if s.line and type(es) == "table" and not es.line then es.line = s.line end
          out[#out + 1] = es
        end
      elseif k == "expr_stmt" and s.expr.kind == "call" then
        local call = s.expr
        call.fn = expand_expr(call.fn, cur_mac, cur_loc, pre, cur_cls, cur_keys)
        local uses_env = false
        for i, a in ipairs(call.args) do
          if a.kind == "block_fn" then
            local fn, ue = lower_block_fn(a, cur_mac, cur_loc)
            call.args[i] = fn
            if ue then uses_env = true end
          else
            call.args[i] = expand_expr(a, cur_mac, cur_loc, pre, cur_cls, cur_keys)
          end
        end
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        if uses_env and not is_tl then
          out[#out + 1] = mk("do", { body = {
            mk("local_decl", { vars = { { name = "__outer_env" } }, exps = { mk("id", { name = "_ENV" }) } }),
            mk("expr_stmt", { expr = call }),
          }, line = s.line })
        else
          out[#out + 1] = mk("expr_stmt", { expr = call, line = s.line })
        end
      elseif k == "local_decl" then
        if #s.vars == 1 and s.exps and #s.exps == 1 and s.exps[1].kind == "match" then
          local v = s.vars[1]
          local sub = {}
          local rty = lower_match(s.exps[1], "assign", mk("id", { name = v.name }), cur_mac, cur_loc, cur_cls, cur_keys, sub)
          if is_tl and not v.type then v.type = s.exps[1].ret_type or rty or "any" end
          out[#out + 1] = mk("local_decl", { vars = { v }, line = s.line })
          for _, ss in ipairs(sub) do out[#out + 1] = ss end
          cur_loc[v.name] = true
          if v.type and (class_fields[v.type] or oneofs[v.type]) then cur_cls[v.name] = v.type end
        else
          if s.exps then
            for i, e in ipairs(s.exps) do s.exps[i] = expand_expr(e, cur_mac, cur_loc, pre, cur_cls, cur_keys) end
          end
          for _, ps in ipairs(pre) do out[#out + 1] = ps end
          for i, v in ipairs(s.vars) do
            cur_loc[v.name] = true
            local e = s.exps and s.exps[i]
            if v.type and (class_fields[v.type] or oneofs[v.type]) then
              cur_cls[v.name] = v.type
            elseif e then
              local c = infer_cls(e, cur_cls)
              if c then cur_cls[v.name] = c end
              local ks = infer_keys(e, cur_cls, cur_keys)
              if ks then cur_keys[v.name] = ks end
            end
          end
          out[#out + 1] = s
        end
      elseif k == "local_fn" then
        cur_loc[s.name] = true
        local fl = copy_set(cur_loc)
        local fc = copy_set(cur_cls)
        for _, p in ipairs(s.params) do
          fl[p.name] = true
          if p.type and (class_fields[p.type] or oneofs[p.type]) then fc[p.name] = p.type end
        end
        s.body = expand_stmts(s.body, cur_mac, fl, fc, cur_keys)
        out[#out + 1] = s
      elseif k == "global_fn" then
        local fl = copy_set(cur_loc)
        local fc = copy_set(cur_cls)
        if s.is_method then
          fl.self = true
          if s.owner and class_fields[s.owner] then fc.self = s.owner end
        end
        for _, p in ipairs(s.params) do
          fl[p.name] = true
          if p.type and (class_fields[p.type] or oneofs[p.type]) then fc[p.name] = p.type end
        end
        s.body = expand_stmts(s.body, cur_mac, fl, fc, cur_keys)
        out[#out + 1] = s
      elseif k == "assign" then
        if #s.targets == 1 and #s.vals == 1 and s.vals[1].kind == "match" then
          local tgt = expand_expr(s.targets[1], cur_mac, cur_loc, pre, cur_cls, cur_keys)
          for _, ps in ipairs(pre) do out[#out + 1] = ps end
          lower_match(s.vals[1], "assign", tgt, cur_mac, cur_loc, cur_cls, cur_keys, out)
        else
          for i, v in ipairs(s.vals) do s.vals[i] = expand_expr(v, cur_mac, cur_loc, pre, cur_cls, cur_keys) end
          for i, t in ipairs(s.targets) do s.targets[i] = expand_expr(t, cur_mac, cur_loc, pre, cur_cls, cur_keys) end
          for _, ps in ipairs(pre) do out[#out + 1] = ps end
          out[#out + 1] = s
        end
      elseif k == "ret" then
        if #s.exps == 1 and s.exps[1].kind == "match" then
          lower_match(s.exps[1], "ret", nil, cur_mac, cur_loc, cur_cls, cur_keys, out)
        else
          for i, e in ipairs(s.exps) do s.exps[i] = expand_expr(e, cur_mac, cur_loc, pre, cur_cls, cur_keys) end
          for _, ps in ipairs(pre) do out[#out + 1] = ps end
          out[#out + 1] = s
        end
      elseif k == "expr_stmt" then
        s.expr = expand_expr(s.expr, cur_mac, cur_loc, pre, cur_cls, cur_keys)
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        out[#out + 1] = s
      elseif k == "if" then
        for _, a in ipairs(s.arms) do
          a.cond = expand_expr(a.cond, cur_mac, cur_loc, pre, cur_cls, cur_keys)
          a.body = expand_stmts(a.body, cur_mac, cur_loc, cur_cls, cur_keys)
        end
        if s.else_body then s.else_body = expand_stmts(s.else_body, cur_mac, cur_loc, cur_cls, cur_keys) end
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        out[#out + 1] = s
      elseif k == "while" then
        s.cond = expand_expr(s.cond, cur_mac, cur_loc, pre, cur_cls, cur_keys)
        s.body = expand_stmts(s.body, cur_mac, cur_loc, cur_cls, cur_keys)
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        out[#out + 1] = s
      elseif k == "fornum" then
        s.from = expand_expr(s.from, cur_mac, cur_loc, pre, cur_cls, cur_keys)
        s.to = expand_expr(s.to, cur_mac, cur_loc, pre, cur_cls, cur_keys)
        if s.step then s.step = expand_expr(s.step, cur_mac, cur_loc, pre, cur_cls, cur_keys) end
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        local fl = copy_set(cur_loc); fl[s.var] = true
        s.body = expand_stmts(s.body, cur_mac, fl, cur_cls, cur_keys)
        out[#out + 1] = s
      elseif k == "forin" then
        for i, e in ipairs(s.exps) do s.exps[i] = expand_expr(e, cur_mac, cur_loc, pre, cur_cls, cur_keys) end
        for _, ps in ipairs(pre) do out[#out + 1] = ps end
        local fl = copy_set(cur_loc)
        for _, v in ipairs(s.vars) do fl[v] = true end
        s.body = expand_stmts(s.body, cur_mac, fl, cur_cls, cur_keys)
        out[#out + 1] = s
      elseif k == "repeat" then
        s.body = expand_stmts(s.body, cur_mac, cur_loc, cur_cls, cur_keys)
        s.cond = expand_expr(s.cond, cur_mac, cur_loc, pre, cur_cls, cur_keys)
        out[#out + 1] = s
      elseif k == "do" then
        s.body = expand_stmts(s.body, cur_mac, cur_loc, cur_cls, cur_keys)
        out[#out + 1] = s
      elseif k == "defer" then
        s.body = expand_stmts(s.body, cur_mac, cur_loc, cur_cls, cur_keys)
        out[#out + 1] = s
      else
        out[#out + 1] = s
      end
    end
    return out
  end

  local function lower_defers(ch)
    local did = 0
    local function fresh(tag)
      did = did + 1
      return "__d" .. did .. "_" .. tag
    end

    local function concat_stacks(base, extra)
      local r = {}
      for i = 1, #base do r[#r + 1] = base[i] end
      for i = 1, #extra do r[#r + 1] = extra[i] end
      return r
    end

    local function append_cleanups_lifo(out, stack1, stack2)
      for i = #stack1, 1, -1 do
        for _, cs in ipairs(stack1[i]) do out[#out + 1] = copy_ast(cs) end
      end
      for i = #stack2, 1, -1 do
        for _, cs in ipairs(stack2[i]) do out[#out + 1] = copy_ast(cs) end
      end
    end

    local function is_pure_lit(e)
      return e.kind == "num" or e.kind == "str" or e.kind == "bool" or e.kind == "nil"
    end

    local function make_close_stmts(var_name, err_expr)
      if is_tl then
        return { mk("if", {
          arms = { {
            cond = mk("bin", { op = "~=", lhs = mk("id", { name = var_name }), rhs = mk("nil") }),
            body = { mk("expr_stmt", { expr = mk("mcall", { obj = mk("id", { name = var_name }), method = "close", args = {} }) }) },
          } },
        }) }
      end
      local mt_v = fresh("mt")
      return { mk("if", {
        arms = { {
          cond = mk("id", { name = var_name }),
          body = {
            mk("local_decl", {
              vars = { { name = mt_v } },
              exps = { mk("call", { fn = mk("id", { name = "getmetatable" }), args = { mk("id", { name = var_name }) } }) },
            }),
            mk("if", {
              arms = {
                {
                  cond = mk("bin", { op = "and", lhs = mk("id", { name = mt_v }), rhs = mk("field", { obj = mk("id", { name = mt_v }), name = "__close" }) }),
                  body = { mk("expr_stmt", { expr = mk("call", {
                    fn = mk("field", { obj = mk("id", { name = mt_v }), name = "__close" }),
                    args = { mk("id", { name = var_name }), err_expr and copy_ast(err_expr) or mk("nil") },
                  }) }) },
                },
                {
                  cond = mk("field", { obj = mk("id", { name = var_name }), name = "close" }),
                  body = { mk("expr_stmt", { expr = mk("mcall", { obj = mk("id", { name = var_name }), method = "close", args = {} }) }) },
                },
              },
            }),
          },
        } },
      }) }
    end

    local function emit_ret_with_cleanups(out, exps, cleanups_top, cleanups_outer, cur_rets)
      if #exps == 0 then
        append_cleanups_lifo(out, cleanups_top, cleanups_outer)
        out[#out + 1] = mk("ret", { exps = {} })
        return
      end
      local all_lit = true
      for _, e in ipairs(exps) do if not is_pure_lit(e) then all_lit = false; break end end
      if all_lit then
        append_cleanups_lifo(out, cleanups_top, cleanups_outer)
        out[#out + 1] = mk("ret", { exps = exps })
        return
      end
      local nret = #exps
      if is_tl and cur_rets and #cur_rets > nret then nret = #cur_rets end
      local rvs, rexps = {}, {}
      for i = 1, nret do
        local rn = fresh("rv")
        rvs[i] = { name = rn }
        rexps[i] = mk("id", { name = rn })
      end
      out[#out + 1] = mk("local_decl", { vars = rvs, exps = exps })
      append_cleanups_lifo(out, cleanups_top, cleanups_outer)
      out[#out + 1] = mk("ret", { exps = rexps })
    end

    local function scan_exits(ss, loop_depth)
      local has_brk, has_ret, max_ret = false, false, 0
      for _, s in ipairs(ss) do
        local k = s.kind
        if k == "break" and loop_depth == 0 then
          has_brk = true
        elseif k == "ret" then
          has_ret = true
          if #s.exps > max_ret then max_ret = #s.exps end
        elseif k == "if" then
          for _, a in ipairs(s.arms) do
            local b, r, m = scan_exits(a.body, loop_depth)
            if b then has_brk = true end
            if r then has_ret = true end
            if m > max_ret then max_ret = m end
          end
          if s.else_body then
            local b, r, m = scan_exits(s.else_body, loop_depth)
            if b then has_brk = true end
            if r then has_ret = true end
            if m > max_ret then max_ret = m end
          end
        elseif k == "do" then
          local b, r, m = scan_exits(s.body, loop_depth)
          if b then has_brk = true end
          if r then has_ret = true end
          if m > max_ret then max_ret = m end
        elseif k == "while" or k == "fornum" or k == "forin" or k == "repeat" then
          local b, r, m = scan_exits(s.body, loop_depth + 1)
          if r then has_ret = true end
          if m > max_ret then max_ret = m end
        end
      end
      return has_brk, has_ret, max_ret
    end

    local function rewrite_exits_for_pcall(ss, exit_var, ret_vars, loop_depth)
      local out = {}
      for _, s in ipairs(ss) do
        local k = s.kind
        if k == "break" and loop_depth == 0 then
          out[#out + 1] = mk("assign", { targets = { mk("id", { name = exit_var }) }, vals = { mk("num", { raw = "1" }) } })
          out[#out + 1] = mk("ret", { exps = {} })
        elseif k == "ret" then
          if #s.exps > 0 then
            local ts = {}
            for i = 1, #s.exps do ts[i] = mk("id", { name = ret_vars[i] }) end
            out[#out + 1] = mk("assign", { targets = ts, vals = s.exps })
          end
          out[#out + 1] = mk("assign", { targets = { mk("id", { name = exit_var }) }, vals = { mk("num", { raw = "2" }) } })
          out[#out + 1] = mk("ret", { exps = {} })
        elseif k == "if" then
          for _, a in ipairs(s.arms) do
            a.body = rewrite_exits_for_pcall(a.body, exit_var, ret_vars, loop_depth)
          end
          if s.else_body then
            s.else_body = rewrite_exits_for_pcall(s.else_body, exit_var, ret_vars, loop_depth)
          end
          out[#out + 1] = s
        elseif k == "do" then
          s.body = rewrite_exits_for_pcall(s.body, exit_var, ret_vars, loop_depth)
          out[#out + 1] = s
        elseif k == "while" or k == "fornum" or k == "forin" or k == "repeat" then
          s.body = rewrite_exits_for_pcall(s.body, exit_var, ret_vars, loop_depth + 1)
          out[#out + 1] = s
        else
          out[#out + 1] = s
        end
      end
      return out
    end

    local lower_block
    local function lower_expr_fns(e)
      if type(e) ~= "table" then return end
      local k = e.kind
      if k == "fn" then
        e.body = lower_block(e.body, {}, {}, e.rets)
      elseif k == "call" then
        lower_expr_fns(e.fn)
        for _, a in ipairs(e.args) do lower_expr_fns(a) end
      elseif k == "mcall" then
        lower_expr_fns(e.obj)
        for _, a in ipairs(e.args) do lower_expr_fns(a) end
      elseif k == "field" then
        lower_expr_fns(e.obj)
      elseif k == "index" then
        lower_expr_fns(e.obj); lower_expr_fns(e.key)
      elseif k == "bin" then
        lower_expr_fns(e.lhs); lower_expr_fns(e.rhs)
      elseif k == "un" or k == "paren" or k == "cast" then
        lower_expr_fns(e.expr)
      elseif k == "table" then
        for _, it in ipairs(e.items) do
          if it.key then lower_expr_fns(it.key) end
          lower_expr_fns(it.val)
        end
      end
    end

    lower_block = function(stmts, fn_defers, loop_defers, cur_rets)
      local out, local_defers = {}, {}
      local terminated = false
      for idx = 1, #stmts do
        local s = stmts[idx]
        local k = s.kind
        terminated = false
        if k == "defer" then
          local dbody = lower_block(s.body, {}, {}, nil)
          local_defers[#local_defers + 1] = dbody
        elseif k == "local_decl" then
          if s.exps then for _, e in ipairs(s.exps) do lower_expr_fns(e) end end
          local close_vars = {}
          for _, v in ipairs(s.vars) do
            if v.attr == "close" then
              close_vars[#close_vars + 1] = v.name
              v.attr = nil
            end
          end
          out[#out + 1] = s
          if #close_vars > 0 then
            if is_tl then
              for _, cv in ipairs(close_vars) do
                local_defers[#local_defers + 1] = make_close_stmts(cv, nil)
              end
            else
              local rest = {}
              for j = idx + 1, #stmts do rest[#rest + 1] = stmts[j] end
              if #rest == 0 then
                for j = #close_vars, 1, -1 do
                  for _, cs in ipairs(make_close_stmts(close_vars[j], mk("nil"))) do
                    out[#out + 1] = cs
                  end
                end
              else
                local rest_lowered = lower_block(rest, {}, {}, cur_rets)
                local has_brk, has_ret, max_ret = scan_exits(rest_lowered, 0)
                local exit_var, ret_vars
                if has_brk or has_ret then
                  exit_var = fresh("exit")
                  out[#out + 1] = mk("local_decl", {
                    vars = { { name = exit_var } },
                    exps = { mk("num", { raw = "0" }) },
                  })
                end
                if has_ret and max_ret > 0 then
                  ret_vars = {}
                  local decl_vars = {}
                  for r = 1, max_ret do
                    local rn = fresh("rv")
                    ret_vars[r] = rn
                    decl_vars[r] = { name = rn }
                  end
                  out[#out + 1] = mk("local_decl", { vars = decl_vars })
                end
                if has_brk or has_ret then
                  rest_lowered = rewrite_exits_for_pcall(rest_lowered, exit_var, ret_vars or {}, 0)
                end
                local ok_v, err_v, ce_v = fresh("ok"), fresh("err"), fresh("ce")
                out[#out + 1] = mk("local_decl", {
                  vars = { { name = ok_v }, { name = err_v } },
                  exps = { mk("call", {
                    fn = mk("id", { name = "pcall" }),
                    args = { mk("fn", { params = {}, body = rest_lowered }) },
                  }) },
                })
                out[#out + 1] = mk("local_decl", {
                  vars = { { name = ce_v } },
                  exps = { mk("nil") },
                })
                out[#out + 1] = mk("if", {
                  arms = { {
                    cond = mk("un", { op = "not", expr = mk("id", { name = ok_v }) }),
                    body = { mk("assign", { targets = { mk("id", { name = ce_v }) }, vals = { mk("id", { name = err_v }) } }) },
                  } },
                })
                for j = #close_vars, 1, -1 do
                  for _, cs in ipairs(make_close_stmts(close_vars[j], mk("id", { name = ce_v }))) do
                    out[#out + 1] = cs
                  end
                end
                out[#out + 1] = mk("if", {
                  arms = { {
                    cond = mk("un", { op = "not", expr = mk("id", { name = ok_v }) }),
                    body = { mk("expr_stmt", { expr = mk("call", {
                      fn = mk("id", { name = "error" }),
                      args = { mk("id", { name = err_v }) },
                    }) }) },
                  } },
                })
                if has_brk then
                  local bbody = {}
                  append_cleanups_lifo(bbody, local_defers, loop_defers)
                  bbody[#bbody + 1] = mk("break")
                  out[#out + 1] = mk("if", {
                    arms = { {
                      cond = mk("bin", { op = "==", lhs = mk("id", { name = exit_var }), rhs = mk("num", { raw = "1" }) }),
                      body = bbody,
                    } },
                  })
                end
                if has_ret then
                  local rbody = {}
                  append_cleanups_lifo(rbody, local_defers, fn_defers)
                  local rexps = {}
                  for r = 1, max_ret do rexps[r] = mk("id", { name = ret_vars[r] }) end
                  rbody[#rbody + 1] = mk("ret", { exps = rexps })
                  out[#out + 1] = mk("if", {
                    arms = { {
                      cond = mk("bin", { op = "==", lhs = mk("id", { name = exit_var }), rhs = mk("num", { raw = "2" }) }),
                      body = rbody,
                    } },
                  })
                end
              end
              break
            end
          end
        elseif k == "ret" then
          for _, e in ipairs(s.exps) do lower_expr_fns(e) end
          if #local_defers > 0 or #fn_defers > 0 then
            emit_ret_with_cleanups(out, s.exps, local_defers, fn_defers, cur_rets)
          else
            out[#out + 1] = s
          end
          terminated = true
        elseif k == "break" then
          if #local_defers > 0 or #loop_defers > 0 then
            append_cleanups_lifo(out, local_defers, loop_defers)
          end
          out[#out + 1] = s
          terminated = true
        elseif k == "local_fn" or k == "global_fn" then
          s.body = lower_block(s.body, {}, {}, s.rets)
          out[#out + 1] = s
        elseif k == "if" then
          local ext_fn = concat_stacks(fn_defers, local_defers)
          local ext_lp = concat_stacks(loop_defers, local_defers)
          for _, a in ipairs(s.arms) do
            lower_expr_fns(a.cond)
            a.body = lower_block(a.body, ext_fn, ext_lp, cur_rets)
          end
          if s.else_body then s.else_body = lower_block(s.else_body, ext_fn, ext_lp, cur_rets) end
          out[#out + 1] = s
        elseif k == "do" then
          local ext_fn = concat_stacks(fn_defers, local_defers)
          local ext_lp = concat_stacks(loop_defers, local_defers)
          s.body = lower_block(s.body, ext_fn, ext_lp, cur_rets)
          out[#out + 1] = s
        elseif k == "while" then
          lower_expr_fns(s.cond)
          s.body = lower_block(s.body, concat_stacks(fn_defers, local_defers), {}, cur_rets)
          out[#out + 1] = s
        elseif k == "fornum" then
          lower_expr_fns(s.from); lower_expr_fns(s.to)
          if s.step then lower_expr_fns(s.step) end
          s.body = lower_block(s.body, concat_stacks(fn_defers, local_defers), {}, cur_rets)
          out[#out + 1] = s
        elseif k == "forin" then
          for _, e in ipairs(s.exps) do lower_expr_fns(e) end
          s.body = lower_block(s.body, concat_stacks(fn_defers, local_defers), {}, cur_rets)
          out[#out + 1] = s
        elseif k == "repeat" then
          if has_direct_cleanup(s.body) then
            local wbody = {}
            for _, bs in ipairs(s.body) do wbody[#wbody + 1] = bs end
            lower_expr_fns(s.cond)
            wbody[#wbody + 1] = mk("if", { arms = { { cond = s.cond, body = { mk("break") } } } })
            out[#out + 1] = mk("while", {
              cond = mk("bool", { val = true }),
              body = lower_block(wbody, concat_stacks(fn_defers, local_defers), {}, cur_rets),
            })
          else
            s.body = lower_block(s.body, concat_stacks(fn_defers, local_defers), {}, cur_rets)
            lower_expr_fns(s.cond)
            out[#out + 1] = s
          end
        elseif k == "assign" then
          for _, v in ipairs(s.vals) do lower_expr_fns(v) end
          for _, t in ipairs(s.targets) do lower_expr_fns(t) end
          out[#out + 1] = s
        elseif k == "expr_stmt" then
          lower_expr_fns(s.expr)
          out[#out + 1] = s
        else
          out[#out + 1] = s
        end
      end
      if #local_defers > 0 and not terminated then
        append_cleanups_lifo(out, local_defers, {})
      end
      return out
    end

    ch.body = lower_block(ch.body, {}, {}, nil)
  end

  chunk.body = expand_stmts(chunk.body, macros, {})
  lower_defers(chunk)
  return chunk, expansions
end

--------------------------------------------------------------------------------
-- 4. Codegen (clean, readable `.tl` or `.lua`)
--------------------------------------------------------------------------------
local function emit(chunk, target)
  local is_tl = (target == "tl")
  local lines = {}
  local line_map = {}
  local cur_line = 1
  local function fmt_params(ps)
    local out = {}
    for _, p in ipairs(ps or {}) do
      if is_tl and p.type then out[#out + 1] = p.name .. ": " .. p.type
      else out[#out + 1] = p.name end
    end
    return table.concat(out, ", ")
  end
  local function fmt_rets(rs)
    if is_tl and rs and #rs > 0 then return ": " .. table.concat(rs, ", ") end
    return ""
  end
  local emit_e, emit_stmts
  emit_e = function(e, ind)
    local k = e.kind
    if k == "num" or k == "str" then return e.raw
    elseif k == "bool" then return e.val and "true" or "false"
    elseif k == "nil" then return "nil"
    elseif k == "vararg" then return "..."
    elseif k == "id" then return e.name
    elseif k == "unit" then return "nil"
    elseif k == "paren" then return "(" .. emit_e(e.expr, ind) .. ")"
    elseif k == "field" then return emit_e(e.obj, ind) .. "." .. e.name
    elseif k == "index" then return emit_e(e.obj, ind) .. "[" .. emit_e(e.key, ind) .. "]"
    elseif k == "un" then
      return (e.op == "not" and "not " or e.op) .. emit_e(e.expr, ind)
    elseif k == "bin" then
      return emit_e(e.lhs, ind) .. " " .. e.op .. " " .. emit_e(e.rhs, ind)
    elseif k == "cast" then
      return emit_e(e.expr, ind) .. " " .. e.op .. " " .. e.type
    elseif k == "call" then
      local args = {}
      for _, a in ipairs(e.args) do args[#args + 1] = emit_e(a, ind) end
      return emit_e(e.fn, ind) .. "(" .. table.concat(args, ", ") .. ")"
    elseif k == "mcall" then
      local args = {}
      for _, a in ipairs(e.args) do args[#args + 1] = emit_e(a, ind) end
      return emit_e(e.obj, ind) .. ":" .. e.method .. "(" .. table.concat(args, ", ") .. ")"
    elseif k == "table" then
      local items = {}
      for _, it in ipairs(e.items) do
        if it.key then items[#items + 1] = "[" .. emit_e(it.key, ind) .. "] = " .. emit_e(it.val, ind)
        elseif it.key_name then items[#items + 1] = it.key_name .. " = " .. emit_e(it.val, ind)
        else items[#items + 1] = emit_e(it.val, ind) end
      end
      return "{ " .. table.concat(items, ", ") .. " }"
    elseif k == "fn" then
      local hdr = "function(" .. fmt_params(e.params) .. ")" .. fmt_rets(e.rets)
      if #e.body == 0 then return hdr .. " end" end
      local sub = {}
      emit_stmts(e.body, ind .. "  ", sub)
      return hdr .. "\n" .. table.concat(sub, "\n") .. "\n" .. ind .. "end"
    end
    error("sugar codegen: unknown expr kind '" .. tostring(k) .. "'", 0)
  end
  emit_stmts = function(ss, ind, out)
    for _, s in ipairs(ss) do
      local prev_line = cur_line
      if s.line then cur_line = s.line end
      local before = #out
      local k = s.kind
      if k == "raw_stmt" then
        for ln in (s.text .. "\n"):gmatch("([^\n]*)\n") do
          if ln ~= "" then out[#out + 1] = ind .. ln end
        end
      elseif k == "local_decl" then
        local vs = {}
        for _, v in ipairs(s.vars) do
          local sname = v.attr and (v.name .. " <" .. v.attr .. ">") or v.name
          if is_tl and v.type then vs[#vs + 1] = sname .. ": " .. v.type
          else vs[#vs + 1] = sname end
        end
        if s.exps then
          local es = {}
          for _, e in ipairs(s.exps) do es[#es + 1] = emit_e(e, ind) end
          out[#out + 1] = ind .. "local " .. table.concat(vs, ", ") .. " = " .. table.concat(es, ", ")
        else
          out[#out + 1] = ind .. "local " .. table.concat(vs, ", ")
        end
      elseif k == "assign" then
        local ts, vs = {}, {}
        for _, t in ipairs(s.targets) do ts[#ts + 1] = emit_e(t, ind) end
        for _, v in ipairs(s.vals) do vs[#vs + 1] = emit_e(v, ind) end
        out[#out + 1] = ind .. table.concat(ts, ", ") .. " = " .. table.concat(vs, ", ")
      elseif k == "expr_stmt" then
        out[#out + 1] = ind .. emit_e(s.expr, ind)
      elseif k == "ret" then
        if #s.exps == 0 then out[#out + 1] = ind .. "return"
        else
          local es = {}
          for _, e in ipairs(s.exps) do es[#es + 1] = emit_e(e, ind) end
          out[#out + 1] = ind .. "return " .. table.concat(es, ", ")
        end
      elseif k == "break" then
        out[#out + 1] = ind .. "break"
      elseif k == "local_fn" then
        out[#out + 1] = ind .. "local function " .. s.name .. "(" .. fmt_params(s.params) .. ")" .. fmt_rets(s.rets)
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "end"
      elseif k == "global_fn" then
        local qname = s.owner and (s.owner .. (s.is_method and ":" or ".") .. s.name) or s.name
        out[#out + 1] = ind .. "function " .. qname .. "(" .. fmt_params(s.params) .. ")" .. fmt_rets(s.rets)
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "end"
      elseif k == "if" then
        for i, a in ipairs(s.arms) do
          out[#out + 1] = ind .. (i == 1 and "if " or "elseif ") .. emit_e(a.cond, ind) .. " then"
          emit_stmts(a.body, ind .. "  ", out)
        end
        if s.else_body then
          out[#out + 1] = ind .. "else"
          emit_stmts(s.else_body, ind .. "  ", out)
        end
        out[#out + 1] = ind .. "end"
      elseif k == "while" then
        out[#out + 1] = ind .. "while " .. emit_e(s.cond, ind) .. " do"
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "end"
      elseif k == "fornum" then
        local hdr = "for " .. s.var .. " = " .. emit_e(s.from, ind) .. ", " .. emit_e(s.to, ind)
        if s.step then hdr = hdr .. ", " .. emit_e(s.step, ind) end
        out[#out + 1] = ind .. hdr .. " do"
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "end"
      elseif k == "forin" then
        local es = {}
        for _, e in ipairs(s.exps) do es[#es + 1] = emit_e(e, ind) end
        out[#out + 1] = ind .. "for " .. table.concat(s.vars, ", ") .. " in " .. table.concat(es, ", ") .. " do"
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "end"
      elseif k == "repeat" then
        out[#out + 1] = ind .. "repeat"
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "until " .. emit_e(s.cond, ind)
      elseif k == "do" then
        out[#out + 1] = ind .. "do"
        emit_stmts(s.body, ind .. "  ", out)
        out[#out + 1] = ind .. "end"
      else
        error("sugar codegen: unknown stmt kind '" .. tostring(k) .. "'", 0)
      end
      if out == lines then
        for li = before + 1, #out do
          if not line_map[li] then line_map[li] = cur_line end
        end
      end
      cur_line = prev_line
    end
  end
  emit_stmts(chunk.body, "", lines)
  local flat_map = {}
  local phys = 1
  for i = 1, #lines do
    local ln = line_map[i] or 1
    local nlines = 1
    for _ in lines[i]:gmatch("\n") do nlines = nlines + 1 end
    for _ = 1, nlines do
      flat_map[phys] = ln
      phys = phys + 1
    end
  end
  return table.concat(lines, "\n") .. "\n", flat_map
end

function sugar.detect_target(src, opts)
  if opts and opts.target then return opts.target end
  if opts and opts.lua then return "lua" end
  local first = true
  for line in ((src or "") .. "\n"):gmatch("([^\n]*)\n") do
    if first and line:match("^#!") then
      first = false
    else
      first = false
      if line:match("^%s*$") then
        -- continue past leading blank lines
      elseif line:match("^%s*%-%-!lua%f[%s%z]") or line:match("^%s*%-%-!lua%s*$") then
        return "lua"
      elseif line:match("^%s*%-%-!strict%f[%s%z]") or line:match("^%s*%-%-!strict%s*$")
          or line:match("^%s*%-%-!tl%f[%s%z]") or line:match("^%s*%-%-!tl%s*$") then
        return "tl"
      elseif line:match("^%s*%-%-") then
        -- continue past leading comments
      else
        break
      end
    end
  end
  return "tl"
end

function sugar.compile(src, opts)
  opts = opts or {}
  local filename = opts.filename or "<sugar>"
  local target = sugar.detect_target(src, opts)
  local toks = tokenize(src, filename)
  local ast = parse(toks, filename)
  local _, expansions = expand(ast, target)
  local code, line_map = emit(ast, target)
  local rendered = {}
  for _, ex in ipairs(expansions or {}) do
    local ok, preview = pcall(function()
      if ex.stmts then
        local s = emit({ kind = "chunk", body = ex.stmts }, target)
        return s:gsub("\n+$", "")
      elseif ex.expr then
        local s = emit({ kind = "chunk", body = { mk("ret", { exps = { ex.expr } }) } }, target)
        return s:gsub("^return%s+", ""):gsub("\n+$", "")
      end
    end)
    if ok and preview then
      rendered[#rendered + 1] = { name = ex.name, line = ex.line, code = preview }
    end
  end
  return code, target, { line_map = line_map, expansions = rendered }
end

-- Standalone CLI: `lua sugar.lua <file.tul> [--lua|--strict]`
if arg and arg[0] and arg[0]:match("sugar%.lua$") then
  local file = arg[1]
  if not file then io.stderr:write("usage: lua sugar.lua <file.tul> [--lua|--strict]\n"); os.exit(2) end
  local f = assert(io.open(file, "rb"))
  local src = f:read("*a"); f:close()
  local target
  if arg[2] == "--lua" then target = "lua"
  elseif arg[2] == "--strict" or arg[2] == "--tl" then target = "tl" end
  io.write((sugar.compile(src, { filename = file, target = target })))
end

return sugar
