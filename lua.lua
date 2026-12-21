-- Lua, read and compiled to HIR (hir.lua, expand.lua) for lassojit.
--
-- The source's structure is kept: a Lua loop is an HIR `loop`, a `break` an HIR `break`, an `if` an
-- `if`. Versions and fusion see the program's own loops, not an interpreter's.
--
-- Values. Numbers are lassojit's (alu.lua). nil, false and true are three objects of their own (tags
-- NIL, FALSE, TRUE), made once by `main` and kept in L = [nil, false, true], which every function gets
-- first. A Lua table is a lassojit table: a string key is a field (its slot a constant once the shape
-- is known), the other keys go to the runtime (lib/lua.lisp). A function is a closure, an object
-- tagged FUNC: [code, parameter count, captured ...]. A captured variable that is also assigned lives
-- in a box of one word, which the closures share.
--
-- Calls. A function is an HIR function (L, self, parameters ...). A call of a `local function` (or
-- `local f = function`) never assigned is a direct HIR call; any other call checks that the callee is a
-- function of that many parameters, and calls its code. `return f(x)` is a tail call.
--
-- Not yet: strings (but as keys), globals, several values (returned, `...`), generic `for` (but over
-- `ipairs`), `goto`, metatables, bitwise operators. The compiler says so.
local alu = require "alu"
local hir = require "hir"
local vm = require "vm"

local lua = {}

local NIL, FALSE, TRUE, FUNC = 6, 7, 8, 9        -- tags, after hir's INT ARRAY TABLE FLOAT RAW
lua.NIL, lua.FALSE, lua.TRUE, lua.FUNC = NIL, FALSE, TRUE, FUNC

---------------------------------------------------------------------------------------------------------
-- Reading
---------------------------------------------------------------------------------------------------------
local KEYWORDS = {}
for w in ([[and break do else elseif end false for function goto if in local nil not or repeat return
            then true until while]]):gmatch("%a+") do KEYWORDS[w] = true end
local SYMBOLS = { "...", "..", "==", "~=", "<=", ">=", "<<", ">>", "//", "::",
                  "+", "-", "*", "/", "%", "^", "#", "&", "~", "|", "<", ">", "=",
                  "(", ")", "{", "}", "[", "]", ";", ":", ",", "." }
local ESCAPES = { n = "\n", t = "\t", r = "\r", a = "\a", b = "\b", f = "\f", v = "\v",
                  ["\\"] = "\\", ['"'] = '"', ["'"] = "'", ["\n"] = "\n" }

-- The tokens of `src`: { t = kind, v = value, line }. A kind is "name", "number", "string", "eof", a
-- keyword or a symbol.
function lua.lex(src)
  local toks, pos, line = {}, 1, 1
  local function err(msg) error(("lua:%d: %s"):format(line, msg), 0) end
  local function lines(s) for _ in s:gmatch("\n") do line = line + 1 end end
  local function long(at)                        -- a long bracket at `at`: its text, and the position after it
    local eq = src:match("^%[(=*)%[", at)
    if not eq then return nil end
    local open = at + #eq + 2
    local close = src:find("]" .. eq .. "]", open, true)
    if not close then err("unfinished long bracket") end
    local s = src:sub(open, close - 1)
    lines(s)
    return s:gsub("^\r?\n", ""), close + #eq + 2
  end
  while true do
    local s, e = src:find("^%s+", pos)
    if s then lines(src:sub(s, e)); pos = e + 1
    elseif src:sub(pos, pos + 1) == "--" then
      local _, after = long(pos + 2)
      if after then pos = after else pos = (src:find("\n", pos) or #src + 1) end
    else
      local c, at = src:sub(pos, pos), line
      local function tok(t, v) toks[#toks + 1] = { t = t, v = v, line = at } end
      if c == "" then tok("eof"); return toks end
      if c:match("[%a_]") then
        local w = src:match("^[%w_]+", pos)
        pos = pos + #w
        if KEYWORDS[w] then tok(w) else tok("name", w) end
      elseif c:match("%d") or (c == "." and src:sub(pos + 1, pos + 1):match("%d")) then
        local n = src:match("^0[xX][%x%.]*[pP][+-]?%d+", pos) or src:match("^0[xX][%x%.]*", pos)
                  or src:match("^[%d%.]*[eE][+-]?%d+", pos) or src:match("^[%d%.]*", pos)
        pos = pos + #n
        local x = tonumber(n) or err("malformed number " .. n)
        local float = n:match("^0[xX]") and n:match("[.pP]") or not n:match("^0[xX]") and n:match("[.eE]")
        tok("number", float and alu.float(x) or alu.int(x))
      elseif c == '"' or c == "'" then
        local out, i = {}, pos + 1
        while true do
          local ch = src:sub(i, i)
          if ch == "" or ch == "\n" then err("unfinished string") end
          if ch == c then break end
          if ch == "\\" then
            local x = src:sub(i + 1, i + 1)
            if ESCAPES[x] then out[#out + 1] = ESCAPES[x]; i = i + 2; if x == "\n" then line = line + 1 end
            elseif x == "z" then i = (src:find("[^%s]", i + 2) or #src + 1)
            elseif x == "x" then out[#out + 1] = string.char(tonumber(src:sub(i + 2, i + 3), 16)); i = i + 4
            elseif x:match("%d") then
              local d = src:match("^%d%d?%d?", i + 1)
              out[#out + 1] = string.char(tonumber(d)); i = i + 1 + #d
            else err("invalid escape \\" .. x) end
          else out[#out + 1] = ch; i = i + 1 end
        end
        pos = i + 1
        tok("string", table.concat(out))
      elseif c == "[" and src:match("^%[=*%[", pos) then
        local s2, after = long(pos)
        pos = after
        tok("string", s2)
      else
        for _, sym in ipairs(SYMBOLS) do
          if src:sub(pos, pos + #sym - 1) == sym then pos = pos + #sym; tok(sym); goto found end
        end
        err("unexpected character " .. c)
        ::found::
      end
    end
  end
end

-- Binary operators: their left and right priorities (lparser.c).
local PRIORITY = {
  ["or"] = { 1, 1 }, ["and"] = { 2, 2 },
  ["<"] = { 3, 3 }, [">"] = { 3, 3 }, ["<="] = { 3, 3 }, [">="] = { 3, 3 }, ["~="] = { 3, 3 }, ["=="] = { 3, 3 },
  ["|"] = { 4, 4 }, ["~"] = { 5, 5 }, ["&"] = { 6, 6 }, ["<<"] = { 7, 7 }, [">>"] = { 7, 7 },
  [".."] = { 9, 8 }, ["+"] = { 10, 10 }, ["-"] = { 10, 10 },
  ["*"] = { 11, 11 }, ["/"] = { 11, 11 }, ["//"] = { 11, 11 }, ["%"] = { 11, 11 },
  ["^"] = { 14, 13 },
}
local UNARY = 12

-- The chunk as a tree, every name resolved. A variable is { name, id, fn (the function it is local
-- to), assigned, func (the function a `local function` binds) }. A function is { params, body, refs
-- (the name expressions in it), parent, name, line }. Returns the chunk and every function in order.
function lua.parse(src)
  local toks, i = lua.lex(src), 1
  local tok = toks[1]
  local function advance() i = i + 1; tok = toks[i] end
  local function err(msg) error(("lua:%d: %s"):format(tok.line, msg), 0) end
  local function near() return tok.v or tok.t end
  local function expect(t)
    if tok.t ~= t then err(("'%s' expected near '%s'"):format(t, near())) end
    local x = tok
    advance()
    return x
  end
  local function accept(t) if tok.t == t then advance(); return true end end

  local functions, nvars, fs = {}, 0, nil       -- fs: the function being read, { node, blocks, parent }
  local function open_function(node)
    node.refs, node.parent = {}, fs and fs.node
    functions[#functions + 1] = node
    fs = { node = node, blocks = {}, parent = fs }
  end
  local function close_function() fs = fs.parent end
  local function open_block() fs.blocks[#fs.blocks + 1] = {} end
  local function close_block() fs.blocks[#fs.blocks] = nil end
  local function declare(name)
    nvars = nvars + 1
    local v = { name = name, id = nvars, fn = fs.node }
    local b = fs.blocks[#fs.blocks]
    b[#b + 1] = v
    return v
  end
  local function resolve(name)
    local f = fs
    while f do
      for bi = #f.blocks, 1, -1 do
        local b = f.blocks[bi]
        for vi = #b, 1, -1 do if b[vi].name == name then return b[vi] end end
      end
      f = f.parent
    end
  end
  local function name_expr(name, line)
    local v = resolve(name)
    if not v then return { k = "global", name = name, line = line } end
    local n = { k = "name", var = v }
    local refs = fs.node.refs
    refs[#refs + 1] = n
    return n
  end

  local expr, block, body, table_cons
  local function args()
    if tok.t == "string" then local s = tok.v; advance(); return { { k = "str", v = s } } end
    if tok.t == "{" then return { table_cons() } end
    expect("(")
    local list = {}
    if tok.t ~= ")" then repeat list[#list + 1] = expr() until not accept(",") end
    expect(")")
    return list
  end
  local function suffixed()
    local e, line = nil, tok.line
    if tok.t == "name" then local t = tok; advance(); e = name_expr(t.v, t.line)
    elseif accept("(") then e = { k = "paren", e = expr() }; expect(")")
    else err(("unexpected symbol near '%s'"):format(near())) end
    while true do
      line = tok.line
      if accept(".") then e = { k = "index", obj = e, key = { k = "str", v = expect("name").v } }
      elseif accept("[") then local key = expr(); expect("]"); e = { k = "index", obj = e, key = key }
      elseif accept(":") then
        local name = expect("name").v
        e = { k = "method", obj = e, name = name, args = args(), line = line }
      elseif tok.t == "(" or tok.t == "string" or tok.t == "{" then
        if e.k == "name" then e.callee = true end
        e = { k = "call", f = e, args = args(), line = line }
      else return e end
    end
  end
  function table_cons()
    expect("{")
    local items = {}
    while tok.t ~= "}" do
      if accept("[") then
        local key = expr()
        expect("]"); expect("=")
        items[#items + 1] = { key = key, value = expr() }
      elseif tok.t == "name" and toks[i + 1].t == "=" then
        local name = tok.v
        advance(); advance()
        items[#items + 1] = { key = { k = "str", v = name }, value = expr() }
      else items[#items + 1] = { value = expr() } end
      if not accept(",") and not accept(";") then break end
    end
    expect("}")
    return { k = "table", items = items }
  end
  local function simple()
    local t = tok
    if t.t == "number" then advance(); return { k = "num", v = t.v }
    elseif t.t == "string" then advance(); return { k = "str", v = t.v }
    elseif t.t == "nil" or t.t == "true" or t.t == "false" then advance(); return { k = t.t }
    elseif t.t == "..." then err("`...` is not supported yet")
    elseif t.t == "{" then return table_cons()
    elseif t.t == "function" then advance(); return { k = "function", fn = body(false, t.line, "function@" .. t.line) }
    end
    return suffixed()
  end
  local function subexpr(limit)
    local e
    if tok.t == "not" or tok.t == "-" or tok.t == "#" or tok.t == "~" then
      local op, line = tok.t, tok.line
      advance()
      e = { k = "unop", op = op, a = subexpr(UNARY), line = line }
    else e = simple() end
    while PRIORITY[tok.t] and PRIORITY[tok.t][1] > limit do
      local op, line = tok.t, tok.line
      advance()
      e = { k = "binop", op = op, a = e, b = subexpr(PRIORITY[op][2]), line = line }
    end
    return e
  end
  expr = function() return subexpr(0) end

  -- A function's parameters and body, after `function` and its name.
  function body(method, line, name)
    local node = { k = "fn", params = {}, line = line, name = name }
    open_function(node)
    open_block()
    if method then node.params[1] = declare("self") end
    expect("(")
    if tok.t ~= ")" then
      repeat
        if tok.t == "..." then err("`...` is not supported yet") end
        node.params[#node.params + 1] = declare(expect("name").v)
      until not accept(",")
    end
    expect(")")
    node.body = block()
    expect("end")
    close_block()
    close_function()
    return node
  end

  local function follows()
    local t = tok.t
    return t == "else" or t == "elseif" or t == "end" or t == "until" or t == "eof"
  end
  local statement
  -- Statements up to the end of a block, in a scope of their own; `open` leaves the scope open (for
  -- `until`).
  function block(open)
    open_block()
    local list = {}
    while not follows() do
      if tok.t == "return" then
        local line = tok.line
        advance()
        local exprs = {}
        if not follows() and tok.t ~= ";" then repeat exprs[#exprs + 1] = expr() until not accept(",") end
        accept(";")
        list[#list + 1] = { k = "return", exprs = exprs, e = exprs[1] }
        if not follows() then err("'end' expected after return") end
        break
      end
      local s = statement()
      if s then list[#list + 1] = s end
    end
    if not open then close_block() end
    return list
  end

  statement = function()
    local line, t = tok.line, tok.t
    if t == ";" then advance(); return nil
    elseif t == "if" then
      advance()
      local s = { k = "if", conds = { expr() }, blocks = {} }
      expect("then")
      s.blocks[1] = block()
      while accept("elseif") do
        s.conds[#s.conds + 1] = expr()
        expect("then")
        s.blocks[#s.blocks + 1] = block()
      end
      if accept("else") then s.otherwise = block() end
      expect("end")
      return s
    elseif t == "while" then
      advance()
      local c = expr()
      expect("do")
      local b = block()
      expect("end")
      return { k = "while", cond = c, body = b }
    elseif t == "do" then
      advance()
      local b = block()
      expect("end")
      return { k = "do", body = b }
    elseif t == "for" then
      advance()
      local name = expect("name").v
      if tok.t == "," or tok.t == "in" then       -- for i, v in ipairs(t)
        local names = { name }
        while accept(",") do names[#names + 1] = expect("name").v end
        expect("in")
        if not (tok.t == "name" and tok.v == "ipairs" and not resolve("ipairs")) then
          err("generic `for` is only supported over ipairs(t) yet")
        end
        advance()
        local a = args()
        if #a ~= 1 or #names > 2 then err("for i, v in ipairs(t)") end
        expect("do")
        open_block()
        local vars = {}
        for k, n in ipairs(names) do vars[k] = declare(n) end
        local b = block()
        close_block()
        expect("end")
        return { k = "ipairs", vars = vars, obj = a[1], body = b }
      end
      if not accept("=") then err("'=' or 'in' expected") end
      local start = expr()
      expect(",")
      local limit = expr()
      local step = accept(",") and expr() or nil
      expect("do")
      open_block()
      local var = declare(name)
      local b = block()
      close_block()
      expect("end")
      return { k = "fornum", var = var, start = start, limit = limit, step = step, body = b }
    elseif t == "repeat" then
      advance()
      local b = block(true)
      expect("until")
      local c = expr()
      close_block()
      return { k = "repeat", body = b, cond = c }
    elseif t == "function" then
      advance()
      local first = expect("name")
      local target, name, method = name_expr(first.v, first.line), first.v, false
      while tok.t == "." or tok.t == ":" do
        local sep = tok.t
        advance()
        local key = expect("name").v
        name = name .. sep .. key
        target = { k = "index", obj = target, key = { k = "str", v = key } }
        if sep == ":" then method = true; break end
      end
      local fn = body(method, line, name)
      if target.k == "name" then target.var.assigned = true end
      return { k = "assign", targets = { target }, exprs = { { k = "function", fn = fn } } }
    elseif t == "local" then
      advance()
      if accept("function") then
        local var = declare(expect("name").v)
        local fn = body(false, line, var.name)
        var.func = fn
        return { k = "localfunc", var = var, fn = fn }
      end
      local names, exprs = {}, {}
      repeat
        names[#names + 1] = expect("name").v
        if accept("<") then expect("name"); expect(">") end
      until not accept(",")
      if accept("=") then repeat exprs[#exprs + 1] = expr() until not accept(",") end
      local vars = {}
      for k, n in ipairs(names) do vars[k] = declare(n) end
      if #vars == 1 and #exprs == 1 and exprs[1].k == "function" then
        vars[1].func = exprs[1].fn
        exprs[1].fn.name = vars[1].name
      end
      return { k = "local", vars = vars, exprs = exprs }
    elseif t == "break" then advance(); return { k = "break", line = line }
    elseif t == "goto" or t == "::" then err("`goto` is not supported yet")
    end
    local e = suffixed()
    if tok.t == "=" or tok.t == "," then
      local targets = { e }
      while accept(",") do targets[#targets + 1] = suffixed() end
      expect("=")
      local exprs = {}
      repeat exprs[#exprs + 1] = expr() until not accept(",")
      for _, x in ipairs(targets) do
        if x.k == "name" then x.var.assigned = true
        elseif x.k ~= "index" and x.k ~= "global" then err("cannot assign to this") end
      end
      return { k = "assign", targets = targets, exprs = exprs }
    end
    if e.k ~= "call" and e.k ~= "method" then err("syntax error near '" .. near() .. "'") end
    return { k = "callstat", call = e }
  end

  local chunk = { k = "fn", params = {}, line = 0, name = "chunk" }
  open_function(chunk)
  chunk.body = block()
  if tok.t ~= "eof" then err(("'<eof>' expected near '%s'"):format(near())) end
  close_function()
  return chunk, functions
end

---------------------------------------------------------------------------------------------------------
-- Captures
---------------------------------------------------------------------------------------------------------
-- A variable bound to one function for good: calls of it are direct.
local function static(v) return v.func ~= nil and not v.assigned end

-- What each function captures, `ups`: the variables of enclosing functions it or a function in it
-- uses. A direct call does not capture its callee when the callee captures nothing, or is the function
-- itself: its `self` is then 0, or its own. That depends on what the callee captures, so the sets grow
-- from empty until they hold. Then the variables in a box: captured and assigned, or a local function
-- its own closure captures (it is captured before it is bound).
local function captures(functions)
  for _, f in ipairs(functions) do f.children, f.ups = {}, {} end
  for _, f in ipairs(functions) do if f.parent then table.insert(f.parent.children, f) end end
  local changed = true
  while changed do
    changed = false
    for idx = #functions, 1, -1 do
      local f = functions[idx]
      local ups, seen = {}, {}
      local function add(v) if v.fn ~= f and not seen[v] then seen[v] = true; ups[#ups + 1] = v end end
      for _, r in ipairs(f.refs) do
        local callee = r.callee and static(r.var) and r.var.func
        if not (callee and (callee == f or #callee.ups == 0)) then add(r.var) end
      end
      for _, c in ipairs(f.children) do for _, v in ipairs(c.ups) do add(v) end end
      if #ups ~= #f.ups then changed = true end
      f.ups = ups
    end
  end
  for _, f in ipairs(functions) do
    for _, v in ipairs(f.ups) do
      v.captured = true
      if v.func == f then v.boxed = true end
    end
  end
  for _, f in ipairs(functions) do
    for _, v in ipairs(f.ups) do if v.assigned then v.boxed = true end end
  end
  -- Functions bound once to a local and only ever invoked directly need no closure or `self`.
  local bound = {}
  for _, f in ipairs(functions) do f.escaped = true end
  for _, f in ipairs(functions) do
    for _, r in ipairs(f.refs) do
      local g = r.var.func
      if g and static(r.var) then
        if not bound[g] then bound[g] = true; g.escaped = false end
        if not r.callee then g.escaped = true end
      end
    end
  end
  for _, f in ipairs(functions) do
    f.static_only = not f.escaped
    f.needs_self = f.escaped or #f.ups > 0
  end
end

---------------------------------------------------------------------------------------------------------
-- Compiling
---------------------------------------------------------------------------------------------------------
local ARITH = { ["+"] = "add", ["-"] = "sub", ["*"] = "mul", ["/"] = "div" }
local COMPARE = { ["<"] = { "lt" }, ["<="] = { "le" }, [">"] = { "lt", true }, [">="] = { "le", true },
                  ["=="] = { "eq" }, ["~="] = { "ne" } }
local LIBRARY = { ["//"] = "lua-idiv", ["^"] = "lua-pow", [".."] = "lua-concat" }

local function unsupported(line, what) error(("lua:%s: %s is not supported yet"):format(line or "?", what), 0) end

-- The HIR function of Lua function f: (L, self, parameters ...).
local function compile_function(f)
  local out, ntemps = {}, 0
  local levels = {}                              -- the HIR loops around, innermost last
  local name = {}                                -- a variable -> its HIR variable in f (its box, if boxed)
  local function temp() ntemps = ntemps + 1; return "~" .. ntemps end
  local function emit(st) out[#out + 1] = st end
  local function nested(fn)
    local saved = out
    out = {}
    fn()
    local l = out
    out = saved
    return l
  end
  local function local_name(v) return v.name .. "'" .. v.id end
  local function move(dst, x)
    if x ~= dst then emit(alu.is(x) and { "const", dst, x } or { "mov", dst, x }) end
    return dst
  end
  local function result(x, dst) if dst then return move(dst, x) end return x end
  -- nil, false or true: L's word k
  local function lit(k, dst) local d = dst or temp(); emit { "load", d, "L", k }; return d end
  local function read(v)
    local x = assert(name[v], v.name)
    if not v.boxed then return x end
    local t = temp()
    emit { "load", t, x, 0 }
    return t
  end
  local function write(v, x)
    if v.boxed then emit { "store", name[v], 0, x } else move(name[v], x) end
  end
  local function check(x, tag, rest)             -- `rest` if x has the tag, else a type error
    local c = temp()
    emit { "tag", c, x }
    emit { "bin", "eq", c, c, tag }
    emit { "if", c, nested(rest), { { "halt", hir.ERR_TYPE } } }
  end

  local expr, cond, call

  -- Lua's truth of x, as HIR's: 1 or 0. Only nil and false are false.
  local function truth(x)
    if alu.is(x) then return 1 end
    local t, d = temp(), temp()
    emit { "tag", t, x }
    emit { "bin", "lt", d, t, NIL }               -- a number, an array or a table
    emit { "if", d, {}, { { "bin", "lt", d, FALSE, t } } }   -- true or a function
    return d
  end
  -- Direct own-field lookup on table `t` (no metatable fallback); runs `on_present` (with `d` loaded)
  -- when present, `on_absent` when absent.
  local function if_own_field(d, t, key, on_present, on_absent)
    local s, x, c, e, b, i = temp(), temp(), temp(), temp(), temp(), temp()
    emit { "promote", s, t, hir.SHAPE }
    emit { "kget", x, "slots", s, hir.symbol(key) }
    emit { "bin", "le", c, 0, x }
    local present = {
      { "bin", "lt", c, x, hir.INLINE_SLOTS },
      { "if", c, { { "load", d, t, x } },
        { { "load", e, t, hir.EXT }, { "load", b, e, hir.GROW_BUF },
          { "bin", "sub", i, x, hir.INLINE_SLOTS }, { "load", d, b, i } } },
    }
    for _, st in ipairs(on_present) do present[#present + 1] = st end
    emit { "if", c, present, on_absent }
  end
  local function own_field(d, t, key, on_absent)
    if_own_field(d, t, key, {}, on_absent)
  end
  -- Field `key` of table t, into d: checks own shape, then metatable.__index table, else nil.
  local function field(d, t, key)
    check(t, hir.TABLE, function()
      own_field(d, t, key, nested(function()
        local mt, idx, c, tag = temp(), temp(), temp(), temp()
        emit { "tmeta", mt, t }
        emit { "bin", "eq", c, mt, 0 }
        emit { "if", c, { { "load", d, "L", 0 } }, nested(function()
          own_field(idx, mt, "__index", { { "load", idx, "L", 0 } })
          emit { "tag", tag, idx }
          emit { "bin", "eq", c, tag, hir.TABLE }
          emit { "if", c, nested(function()
            own_field(d, idx, key, { { "load", d, "L", 0 } })
          end), { { "load", d, "L", 0 } } }
        end) }
      end))
    end)
    return d
  end
  -- Inline fast path for integer indexing into a table's @a0 (0-based) or @a1 (1-based) grow;
  -- cold/general cases fall back to lib/lua.lisp.
  local function with_array_fast(t, key, on_elem)
    local done, tk, tt, ta, c = temp(), temp(), temp(), temp(), temp()
    emit { "const", done, 0 }
    emit { "tag", tk, key }
    emit { "bin", "eq", c, tk, hir.INT }
    emit { "if", c, nested(function()
      emit { "tag", tt, t }
      emit { "bin", "eq", c, tt, hir.TABLE }
      emit { "if", c, nested(function()
        local a, n = temp(), temp()
        if_own_field(a, t, "@a0", nested(function()
          emit { "tag", ta, a }
          emit { "bin", "eq", c, ta, hir.GROW }
          emit { "if", c, nested(function()
            emit { "bin", "le", c, 0, key }
            emit { "if", c, nested(function()
              emit { "glen", n, a }
              emit { "bin", "lt", c, key, n }
              emit { "if", c, nested(function() on_elem(a, key); emit { "const", done, 1 } end), {} }
            end), {} }
          end), {} }
        end), nested(function()
          if_own_field(a, t, "@a1", nested(function()
            emit { "tag", ta, a }
            emit { "bin", "eq", c, ta, hir.GROW }
            emit { "if", c, nested(function()
              emit { "bin", "le", c, 1, key }
              emit { "if", c, nested(function()
                local idx = temp()
                emit { "bin", "sub", idx, key, 1 }
                emit { "glen", n, a }
                emit { "bin", "lt", c, idx, n }
                emit { "if", c, nested(function() on_elem(a, idx); emit { "const", done, 1 } end), {} }
              end), {} }
            end), {} }
          end), {})
        end))
      end), {} }
    end), {} }
    return done
  end
  local function get_index(d, t, key)
    local done = with_array_fast(t, key, function(a, idx) emit { "gget", d, a, idx } end)
    emit { "if", done, {}, { { "call", d, "lua-get", { "L", t, key } } } }
    return d
  end
  -- t[key] = v; t.name = v (inline fast path for in-bounds integer store on @a0/@a1, cold fallback to lua-set)
  local function set(t, key, v)
    local done = with_array_fast(t, key, function(a, idx) emit { "gset", a, idx, v } end)
    emit { "if", done, {}, { { "call", temp(), "lua-set", { "L", t, key, v } } } }
  end
  local function set_field(t, name, v) emit { "tset", t, name, v } end
  -- A closure of g: what g captures, from f's variables (a box, or the value).
  local function closure(g, dst)
    local d, c = temp(), temp()
    emit { "alloc", d, 2 + #g.ups }
    emit { "store", d, hir.TAG, FUNC }
    emit { "fref", c, g.hname }
    emit { "store", d, 0, c }
    emit { "store", d, 1, #g.params }
    for k, v in ipairs(g.ups) do emit { "store", d, k + 1, assert(name[v], v.name) } end
    return result(d, dst)
  end
  local function compare(e)
    local a, b = expr(e.a), expr(e.b)
    local c, d = COMPARE[e.op], temp()
    if c[2] then a, b = b, a end
    emit { "bin", c[1], d, a, b }
    return d
  end
  -- A truth as a value: true or false.
  local function boolean(c, dst)
    local d = dst or temp()
    if alu.is(c) then return lit(alu.truth(c) and 2 or 1, d) end
    emit { "if", c, { { "load", d, "L", 2 } }, { { "load", d, "L", 1 } } }
    return d
  end

  -- Direct control-flow branching on `e`: avoids materializing intermediate boolean temps for
  -- `not`, `and`, `or`, `if`, `while`, and `repeat`.
  local function branch(e, on_true, on_false)
    local k = e.k
    if k == "paren" then return branch(e.e, on_true, on_false) end
    if k == "true" or k == "num" or k == "str" then return on_true() end
    if k == "nil" or k == "false" then return on_false() end
    if k == "unop" and e.op == "not" then return branch(e.a, on_false, on_true) end
    if k == "binop" and e.op == "and" then
      return branch(e.a, function() branch(e.b, on_true, on_false) end, on_false)
    end
    if k == "binop" and e.op == "or" then
      return branch(e.a, on_true, function() branch(e.b, on_true, on_false) end)
    end
    local c = (k == "binop" and COMPARE[e.op]) and compare(e) or truth(expr(e))
    if alu.is(c) then return alu.truth(c) and on_true() or on_false() end
    emit { "if", c, nested(on_true), nested(on_false) }
  end

  -- The truth of e, as HIR's: comparisons, `not`, `and` and `or` are tests, not values.
  cond = function(e)
    local k = e.k
    if k == "paren" then return cond(e.e) end
    if k == "true" or k == "num" or k == "str" then return 1 end
    if k == "nil" or k == "false" then return 0 end
    if k == "unop" and e.op == "not" then
      local c = cond(e.a)
      if alu.is(c) then return alu.truth(c) and 0 or 1 end
      local d = temp()
      emit { "bin", "eq", d, c, 0 }
      return d
    end
    if k == "binop" and COMPARE[e.op] then return compare(e) end
    if k == "binop" and (e.op == "and" or e.op == "or") then
      local d = temp()
      branch(e, function() emit { "const", d, 1 } end, function() emit { "const", d, 0 } end)
      return d
    end
    return truth(expr(e))
  end

  local function arith(e, dst)
    local op = e.op
    if not (ARITH[op] or LIBRARY[op] or op == "%") then unsupported(e.line, "`" .. op .. "`") end
    local a = expr(e.a)
    local b = expr(e.b)
    local d = dst or temp()
    if ARITH[op] then emit { "bin", ARITH[op], d, a, b }
    elseif LIBRARY[op] then emit { "call", d, LIBRARY[op], { a, b } }
    else                                         -- %: the primitive on two integers, else the library
      local ta, tb, c = temp(), temp(), temp()
      emit { "tag", ta, a }
      emit { "tag", tb, b }
      emit { "bin", "eq", c, ta, hir.INT }
      emit { "if", c, { { "bin", "eq", c, tb, hir.INT } }, {} }
      emit { "if", c, { { "bin", "mod", d, a, b } }, { { "call", d, "lua-mod", { a, b } } } }
    end
    return d
  end

  -- e's value, as an operand; into dst when there is one.
  expr = function(e, dst)
    local k = e.k
    if k == "num" then return result(e.v, dst)
    elseif k == "nil" then return lit(0, dst)
    elseif k == "false" then return lit(1, dst)
    elseif k == "true" then return lit(2, dst)
    elseif k == "str" then local d = dst or temp(); emit { "snew", d, e.v }; return d
    elseif k == "global" then
      local g = temp()
      emit { "load", g, "L", 3 }
      return field(dst or temp(), g, e.name)
    elseif k == "paren" then return expr(e.e, dst)
    elseif k == "name" then return result(read(e.var), dst)
    elseif k == "function" then return closure(e.fn, dst)
    elseif k == "call" or k == "method" then return call(e, dst, false)
    elseif k == "index" then
      local t = expr(e.obj)
      local d = dst or temp()
      if e.key.k == "str" then return field(d, t, e.key.v) end
      return get_index(d, t, expr(e.key))
    elseif k == "table" then
      local d, n = temp(), 0
      emit { "tnew", d }
      for _, it in ipairs(e.items) do
        if it.key == nil then n = n + 1; emit { "call", temp(), "lua-set", { "L", d, n, expr(it.value) } }
        elseif it.key.k == "str" then set_field(d, it.key.v, expr(it.value))
        else local key = expr(it.key); emit { "call", temp(), "lua-set", { "L", d, key, expr(it.value) } } end
      end
      return result(d, dst)
    elseif k == "binop" then
      if COMPARE[e.op] then return boolean(compare(e), dst) end
      if e.op == "and" or e.op == "or" then
        local d = temp()
        expr(e.a, d)
        local c = truth(d)
        local rest = nested(function() expr(e.b, d) end)
        if e.op == "and" then emit { "if", c, rest, {} } else emit { "if", c, {}, rest } end
        return result(d, dst)
      end
      return arith(e, dst)
    elseif k == "unop" then
      if e.op == "not" then return boolean(cond(e), dst) end
      local x = expr(e.a)
      if e.op == "-" then
        if alu.is(x) then return result(alu.prim.mul(-1, x), dst) end
        local d = dst or temp()
        emit { "bin", "mul", d, -1, x }          -- -1 * x: -0.0 for 0.0
        return d
      elseif e.op == "#" then
        local d = dst or temp()
        emit { "call", d, "lua-len", { "L", x } }
        return d
      end
      unsupported(e.line, "`" .. e.op .. "`")
    end
    error("lua: expression " .. tostring(k))
  end

  -- A call: direct to a static function, else checked and indirect. `tail`: in a return.
  call = function(e, dst, tail)
    local args, callee, fv = {}, nil, nil
    if e.k == "method" then
      local o = expr(e.obj)
      fv = field(temp(), o, e.name)
      args[1] = o
    elseif e.f.k == "name" and static(e.f.var) then callee = e.f.var
    else fv = expr(e.f) end
    for _, a in ipairs(e.args) do
      args[#args + 1] = expr(a)
    end
    local d = not tail and (dst or temp())
    if callee then
      local g = callee.func
      local list = { "L" }
      if g.needs_self then
        list[#list + 1] = #g.ups == 0 and 0 or g == f and "self" or read(callee)
      end
      for j = 1, #g.params do list[#list + 1] = args[j] or lit(0) end
      if tail then emit { "tail", g.hname, list } else emit { "call", d, g.hname, list } end
      return d
    end
    local list = { "L", fv }
    for j = 1, #args do list[j + 2] = args[j] end
    check(fv, FUNC, function()
      local n, code = temp(), temp()
      emit { "load", n, fv, 1 }
      emit { "bin", "eq", n, n, #args }
      emit { "if", n, nested(function()
        emit { "load", code, fv, 0 }
        if tail then emit { "taili", code, list } else emit { "calli", d, code, list } end
      end), { { "halt", hir.ERR_TYPE } } }   -- a call with another number of arguments: not yet
    end)
    return d
  end

  -- A call expecting `need` (>= 2) return values in registers (t0..t2, r1..r7, count in r0).
  local function call_multi(e, need)
    local args, callee, fv = {}, nil, nil
    if e.k == "method" then
      local o = expr(e.obj)
      fv = field(temp(), o, e.name)
      args[1] = o
    elseif e.f.k == "name" and static(e.f.var) then callee = e.f.var
    else fv = expr(e.f) end
    for _, a in ipairs(e.args) do args[#args + 1] = expr(a) end
    local take = math.min(need, vm.MAX_RETS)
    local nret, rets = temp(), {}
    for j = 1, take do rets[j] = temp() end
    if callee then
      local g = callee.func
      local list = { "L" }
      if g.needs_self then
        list[#list + 1] = #g.ups == 0 and 0 or g == f and "self" or read(callee)
      end
      for j = 1, #g.params do list[#list + 1] = args[j] or lit(0) end
      emit { "mcall", nret, rets, g.hname, list }
    else
      local list = { "L", fv }
      for j = 1, #args do list[j + 2] = args[j] end
      check(fv, FUNC, function()
        local n, code = temp(), temp()
        emit { "load", n, fv, 1 }
        emit { "bin", "eq", n, n, #args }
        emit { "if", n, nested(function()
          emit { "load", code, fv, 0 }
          emit { "mcalli", nret, rets, code, list }
        end), { { "halt", hir.ERR_TYPE } } }
      end)
    end
    for j = 1, take do
      local c = temp()
      emit { "bin", "lt", c, nret, j }
      emit { "if", c, { { "load", rets[j], "L", 0 } }, {} }
    end
    return rets
  end

  local stat
  local function block(list) for _, s in ipairs(list) do stat(s) end end
  local function loop(body)
    levels[#levels + 1] = true
    emit { "loop", nested(body) }
    levels[#levels] = nil
  end
  local function bind(v, x)                     -- a new variable v, holding x
    local n = local_name(v)
    if v.boxed then emit { "alloc", n, 1 }; emit { "store", n, 0, x } else move(n, x) end
    name[v] = n
  end

  stat = function(s)
    local k = s.k
    if k == "local" then
      local nvars, nexprs = #s.vars, #s.exprs
      local last = s.exprs[nexprs]
      if nvars > nexprs and last and (last.k == "call" or last.k == "method") then
        local vals = {}
        for j = 1, nexprs - 1 do vals[j] = expr(s.exprs[j]) end
        local mrets = call_multi(last, nvars - nexprs + 1)
        for j = 1, #mrets do vals[nexprs - 1 + j] = mrets[j] end
        for j, v in ipairs(s.vars) do
          bind(v, vals[j] or lit(0))
        end
        return
      end
      for j, v in ipairs(s.vars) do
        local e = s.exprs[j]
        if v.boxed then bind(v, e and expr(e) or lit(0))
        else
          local n = local_name(v)
          if e then expr(e, n) else lit(0, n) end
          name[v] = n
        end
      end
      for j = nvars + 1, nexprs do expr(s.exprs[j]) end
    elseif k == "localfunc" then
      local v = s.var
      if not s.fn.needs_self then
        name[v] = local_name(v)
      elseif v.boxed then
        bind(v, lit(0))
        emit { "store", name[v], 0, closure(s.fn) }
      else
        name[v] = local_name(v)
        closure(s.fn, name[v])
      end
    elseif k == "assign" then
      local targets, exprs, many = s.targets, s.exprs, #s.targets > 1
      local t1 = targets[1]
      if not many and t1.k == "name" and not t1.var.boxed then
        expr(exprs[1], name[t1.var])
        for j = 2, #exprs do expr(exprs[j]) end
        return
      end
      local function keep(x)                     -- a value later assignments cannot change
        if many and type(x) == "string" then local t = temp(); emit { "mov", t, x }; return t end
        return x
      end
      local places = {}
      for j, t in ipairs(targets) do
        if t.k == "index" then
          places[j] = { keep(expr(t.obj)), t.key.k == "str" and t.key.v or keep(expr(t.key)), t.key.k == "str" }
        end
      end
      local values = {}
      local ntargets, nexprs = #targets, #exprs
      local last = exprs[nexprs]
      if ntargets > nexprs and last and (last.k == "call" or last.k == "method") then
        for j = 1, nexprs - 1 do values[j] = keep(expr(exprs[j])) end
        local mrets = call_multi(last, ntargets - nexprs + 1)
        for j = 1, #mrets do values[nexprs - 1 + j] = mrets[j] end
      else
        for j, e in ipairs(exprs) do values[j] = keep(expr(e)) end
      end
      for j, t in ipairs(targets) do
        local x = values[j] or lit(0)
        if t.k == "name" then write(t.var, x)
        elseif t.k == "global" then local g = temp(); emit { "load", g, "L", 3 }; set_field(g, t.name, x)
        elseif places[j][3] then set_field(places[j][1], places[j][2], x)
        else set(places[j][1], places[j][2], x) end
      end
    elseif k == "callstat" then call(s.call, nil, false)
    elseif k == "do" then block(s.body)
    elseif k == "while" then
      loop(function()
        branch(s.cond, function() block(s.body) end, function() emit { "break", 0 } end)
      end)
    elseif k == "repeat" then
      loop(function()
        block(s.body)
        branch(s.cond, function() emit { "break", 0 } end, function() end)
      end)
    elseif k == "fornum" then
      -- the counter, the limit and the step are the loop's own; the variable is the counter when
      -- the body does not assign it
      local i, lim, step = temp(), nil, nil
      move(i, expr(s.start))
      lim = expr(s.limit)
      if not alu.is(lim) then lim = move(temp(), lim) end
      step = s.step and expr(s.step) or 1
      if not alu.is(step) then step = move(temp(), step) end
      loop(function()
        local c = temp()
        if alu.is(step) then
          if alu.truth(alu.prim.lt(0, step)) then emit { "bin", "le", c, i, lim } else emit { "bin", "le", c, lim, i } end
        else
          emit { "bin", "lt", c, 0, step }
          emit { "if", c, { { "bin", "le", c, i, lim } }, { { "bin", "le", c, lim, i } } }
        end
        emit { "if", c, nested(function()
          if s.var.assigned then bind(s.var, i) else name[s.var] = i end
          block(s.body)
          emit { "bin", "add", i, i, step }
        end), { { "break", 0 } } }
      end)
    elseif k == "ipairs" then
      -- t[1], t[2], ... up to the first nil
      local t, i = expr(s.obj), temp()
      if not alu.is(t) then t = move(temp(), t) end
      move(i, 1)
      local iv, vv = s.vars[1], s.vars[2]
      loop(function()
        local v, c = temp(), temp()
        emit { "call", v, "lua-get", { "L", t, i } }
        emit { "tag", c, v }
        emit { "bin", "eq", c, c, NIL }
        emit { "if", c, { { "break", 0 } }, nested(function()
          if iv.assigned then bind(iv, i) else name[iv] = i end
          if vv then bind(vv, v) end
          block(s.body)
          emit { "bin", "add", i, i, 1 }
        end) }
      end)
    elseif k == "if" then
      local function arm(j)
        if j > #s.conds then if s.otherwise then block(s.otherwise) end return end
        branch(s.conds[j], function() block(s.blocks[j]) end, function() arm(j + 1) end)
      end
      arm(1)
    elseif k == "return" then
      local exprs = s.exprs
      if #exprs == 0 then emit { "ret", lit(0) }
      elseif #exprs == 1 then
        local e = exprs[1]
        if e.k == "call" or e.k == "method" then call(e, nil, true)
        else emit { "ret", expr(e) } end
      else
        if #exprs > vm.MAX_RETS then unsupported(s.line, "returning more than " .. vm.MAX_RETS .. " values") end
        local vals = {}
        for j, e in ipairs(exprs) do vals[j] = expr(e) end
        emit { "mret", vals }
      end
    elseif k == "break" then
      if #levels == 0 then error(("lua:%d: break outside a loop"):format(s.line), 0) end
      emit { "break", 0 }
    else error("lua: statement " .. tostring(k)) end
  end

  local params = f.needs_self and { "L", "self" } or { "L" }
  for _, v in ipairs(f.params) do
    if v.boxed then
      local p = local_name(v) .. "p"
      params[#params + 1] = p
      bind(v, p)
    else
      name[v] = local_name(v)
      params[#params + 1] = name[v]
    end
  end
  for k, v in ipairs(f.ups) do                  -- what f captured, from its closure
    local x = "^" .. local_name(v)
    emit { "load", x, "self", k + 1 }
    name[v] = x
  end
  block(f.body)
  if #f.body == 0 or f.body[#f.body].k ~= "return" then emit { "ret", lit(0) } end
  return { params = params, body = out }
end

---------------------------------------------------------------------------------------------------------
-- The program
---------------------------------------------------------------------------------------------------------
local HOME = (debug.getinfo(1, "S").source:match("^@(.*/)") or "./")

-- The program `src` is: its chunk returns a function of one number, which `main` calls with its input.
-- Returns name -> { params, body } in HIR, and the order of the functions, `main` first; the runtime
-- (lib/lua.lisp) is part of it.
function lua.program(src)
  local chunk, functions = lua.parse(src)
  captures(functions)
  local f = assert(io.open(HOME .. "lib/lua.lisp", "rb"))
  local prog, runtime = require("lisp").program(f:read("*a"), HOME .. "lib/", true)
  f:close()
  local order, used = { "main" }, { main = true }
  for _, n in ipairs(runtime) do used[n] = true end
  for _, fn in ipairs(functions) do
    local base = fn.name:gsub("[^%w_.:@]", "_")
    local n, j = base, 1
    while used[n] do j = j + 1; n = base .. "#" .. j end
    used[n], fn.hname = true, n
    order[#order + 1] = n
  end
  for _, fn in ipairs(functions) do prog[fn.hname] = compile_function(fn) end
  -- Strip unused `L` parameter from static-only functions (e.g. pure numeric helpers like fib/random).
  local by_hname = {}
  for _, fn in ipairs(functions) do
    by_hname[fn.hname] = fn
    fn.needs_L = not fn.static_only
    fn.direct_callees = {}
  end
  local function scan_L(fn, list)
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "if" then
        if st[2] == "L" then fn.needs_L = true end
        scan_L(fn, st[3]); scan_L(fn, st[4])
      elseif op == "loop" then
        scan_L(fn, st[2])
      elseif op == "call" or op == "tail" or op == "mcall" then
        local callee = op == "call" and st[3] or (op == "mcall" and st[4] or st[2])
        local args = op == "call" and st[4] or (op == "mcall" and st[5] or st[3])
        local target = by_hname[callee]
        local start = (target and target.static_only and args[1] == "L") and 2 or 1
        if target and target.static_only then fn.direct_callees[target] = true end
        for j = start, #args do if args[j] == "L" then fn.needs_L = true end end
      elseif op == "calli" or op == "taili" or op == "mcalli" then
        fn.needs_L = true
      elseif op == "mret" then
        for _, v in ipairs(st[2]) do if v == "L" then fn.needs_L = true end end
      else
        for j = 2, #st do if st[j] == "L" then fn.needs_L = true end end
      end
    end
  end
  for _, fn in ipairs(functions) do if not fn.needs_L then scan_L(fn, prog[fn.hname].body) end end
  local changed = true
  while changed do
    changed = false
    for _, fn in ipairs(functions) do
      if not fn.needs_L then
        for g in pairs(fn.direct_callees) do
          if g.needs_L then fn.needs_L = true; changed = true; break end
        end
      end
    end
  end
  local function strip_L(list)
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "if" then strip_L(st[3]); strip_L(st[4])
      elseif op == "loop" then strip_L(st[2])
      elseif op == "call" or op == "tail" or op == "mcall" then
        local callee = op == "call" and st[3] or (op == "mcall" and st[4] or st[2])
        local args = op == "call" and st[4] or (op == "mcall" and st[5] or st[3])
        local target = by_hname[callee]
        if target and not target.needs_L and args[1] == "L" then table.remove(args, 1) end
      end
    end
  end
  for _, fn in ipairs(functions) do
    if not fn.needs_L then table.remove(prog[fn.hname].params, 1) end
    strip_L(prog[fn.hname].body)
  end
  for _, n in ipairs(runtime) do order[#order + 1] = n end

  local function builtin_closure(dst, fn_name, arity)
    return {
      { "alloc", dst, 2 }, { "store", dst, hir.TAG, FUNC },
      { "fref", "_cf", fn_name }, { "store", dst, 0, "_cf" }, { "store", dst, 1, arity },
    }
  end
  local main_body = {
    { "alloc", "nil", 1 }, { "store", "nil", hir.TAG, NIL },
    { "alloc", "false", 1 }, { "store", "false", hir.TAG, FALSE },
    { "alloc", "true", 1 }, { "store", "true", hir.TAG, TRUE },
    { "tnew", "_G" },
    { "tnew", "L" },
    { "tset", "L", "nil", "nil" }, { "tset", "L", "false", "false" }, { "tset", "L", "true", "true" },
    { "tset", "L", "_G", "_G" },
    { "tnew", "_math" },
    { "tset", "_math", "pi", alu.float(math.pi) },
    { "tset", "_math", "huge", alu.float(math.huge) },
  }
  local function add_builtin(tbl, field_name, fn_name, arity)
    for _, st in ipairs(builtin_closure("_fn", fn_name, arity)) do main_body[#main_body + 1] = st end
    main_body[#main_body + 1] = { "tset", tbl, field_name, "_fn" }
  end
  add_builtin("_G", "setmetatable", "lua-setmetatable", 2)
  add_builtin("_G", "getmetatable", "lua-getmetatable", 1)
  add_builtin("_math", "sqrt", "lua-math-sqrt", 1)
  add_builtin("_math", "abs", "lua-math-abs", 1)
  add_builtin("_math", "floor", "lua-math-floor", 1)
  add_builtin("_math", "ceil", "lua-math-ceil", 1)
  main_body[#main_body + 1] = { "tset", "_G", "math", "_math" }
  for _, st in ipairs {
    { "call", "f", chunk.hname, { "L", 0 } },
    { "tag", "c", "f" }, { "bin", "eq", "c", "c", FUNC },
    { "if", "c", {
        { "load", "c", "f", 1 }, { "bin", "eq", "c", "c", 1 },
        { "if", "c", { { "load", "code", "f", 0 }, { "calli", "r", "code", { "L", "f", "n" } }, { "ret", "r" } },
                     { { "halt", hir.ERR_TYPE } } } },
      { { "halt", hir.ERR_TYPE } } },
  } do main_body[#main_body + 1] = st end
  prog.main = { params = { "n" }, body = main_body }
  return prog, order
end

---------------------------------------------------------------------------------------------------------
-- The program as data, for lib/luai.lisp
---------------------------------------------------------------------------------------------------------
-- The chunk as the words of the program lib/luai.lisp runs (its comment says what each instruction is):
-- each function a header, then its code; a function's locals and temporaries are slots of its frame.
-- The chunk returns one of its local functions, or a function, which `main` calls with its input.
local BINOP = { ["+"] = 1, ["-"] = 2, ["*"] = 3, ["/"] = 4, ["%"] = 5, ["<"] = 6, ["<="] = 7, ["=="] = 8,
                ["~="] = 9 }

function lua.ast(src)
  local chunk, functions = lua.parse(src)
  local words = {}
  local function emit(...)                       -- an instruction: where it starts
    local at = #words
    for _, w in ipairs { ... } do words[#words + 1] = w end
    return at
  end
  local function patch(at, k, w) words[at + k + 1] = w end
  for _, f in ipairs(functions) do               -- a function's header first: calls name it
    if f ~= chunk then f.at = emit(30, #f.params, 0, 0) end
  end

  local function compile_function(f)
    local slots, top, most = {}, 0, 0
    local function fresh() top = top + 1; most = math.max(most, top); return top - 1 end
    local function slot(v)                       -- a local's slot, given when it is declared
      if not slots[v] then slots[v] = fresh() end
      return slots[v]
    end
    for _, p in ipairs(f.params) do slot(p) end
    local breaks = {}                            -- the jumps of each enclosing loop's breaks
    local expr, stat, block
    -- e's value in a slot: `into`, or a temporary (or a local's own slot, when it is one)
    expr = function(e, into)
      local k = e.k
      if k == "paren" then return expr(e.e, into) end
      if k == "name" then
        if e.var.fn ~= f then unsupported(e.line, "a variable of an enclosing function") end
        if into then emit(2, into, slot(e.var)); return into end
        return slot(e.var)
      end
      local d = into or fresh()
      if k == "num" then emit(1, d, e.v)
      elseif k == "nil" or k == "false" or k == "true" then emit(5, d, k == "nil" and 0 or k == "false" and 1 or 2)
      elseif k == "binop" and (e.op == "and" or e.op == "or") then
        expr(e.a, d)
        local j = emit(e.op == "and" and 7 or 8, d, 0)
        expr(e.b, d)
        patch(j, 2, #words)
      elseif k == "binop" then
        local op, a, b = e.op, e.a, e.b
        if op == ">" then op, a, b = "<", b, a elseif op == ">=" then op, a, b = "<=", b, a end
        if not BINOP[op] then unsupported(e.line, "`" .. op .. "`") end
        local saved = top
        local x = expr(a)
        local y = expr(b)
        top = math.max(saved, d + 1)
        emit(3, d, BINOP[op], x, y)
      elseif k == "unop" and e.op == "not" then emit(4, d, expr(e.a))
      elseif k == "unop" and e.op == "-" then emit(11, d, expr(e.a))
      elseif k == "call" then
        if not (e.f.k == "name" and static(e.f.var)) then unsupported(e.line, "a call of a function value") end
        local g = e.f.var.func
        if #g.params > 4 then unsupported(e.line, "more than 4 parameters") end
        local saved, base = top, top
        for j = 1, #g.params do
          local t = fresh()
          if e.args[j] then expr(e.args[j], t) else emit(5, t, 0) end
        end
        emit(9, g.at, base, #g.params)
        top = math.max(saved, d + 1)
        emit(12, d)
      else unsupported(e.line, "this expression (" .. k .. ")") end
      return d
    end
    stat = function(s)
      local k, saved = s.k, top
      if k == "local" then
        local values = {}
        for j, v in ipairs(s.vars) do values[j] = { v, s.exprs[j] or { k = "nil" } } end
        for _, p in ipairs(values) do
          local t = fresh()                      -- evaluated before any of them is in scope
          expr(p[2], t)
        end
        for j, p in ipairs(values) do slots[p[1]] = saved + j - 1 end
        return                                   -- the new locals keep their slots
      elseif k == "localfunc" then return
      elseif k == "assign" then
        if #s.targets ~= 1 or s.targets[1].k ~= "name" then unsupported(nil, "this assignment") end
        local v = s.targets[1].var
        if v.fn ~= f then unsupported(nil, "assigning a variable of an enclosing function") end
        expr(s.exprs[1], slot(v))
      elseif k == "callstat" then expr(s.call)
      elseif k == "do" then block(s.body)
      elseif k == "while" then
        local head = #words
        local c = expr(s.cond)
        local exit = emit(7, c, 0)
        top = saved
        breaks[#breaks + 1] = {}
        block(s.body)
        emit(6, head)
        patch(exit, 2, #words)
        for _, j in ipairs(table.remove(breaks)) do patch(j, 1, #words) end
      elseif k == "if" then
        local ends = {}
        for j, cond in ipairs(s.conds) do
          local c = expr(cond)
          local skip = emit(7, c, 0)
          top = saved
          block(s.blocks[j])
          ends[#ends + 1] = emit(6, 0)
          patch(skip, 2, #words)
        end
        if s.otherwise then block(s.otherwise) end
        for _, j in ipairs(ends) do patch(j, 1, #words) end
      elseif k == "fornum" then
        -- the counter, the limit and the step in slots of their own; the variable is the counter
        local i, limit, step = fresh(), fresh(), fresh()
        expr(s.start, i); expr(s.limit, limit)
        if s.step then expr(s.step, step) else emit(1, step, 1) end
        local down = s.step and s.step.k == "unop" and s.step.op == "-" and s.step.a.k == "num"
        if s.step and not (s.step.k == "num" or down) then unsupported(nil, "a for step that is not a constant") end
        local head = #words
        local c = fresh()
        if down then emit(3, c, 7, limit, i) else emit(3, c, 7, i, limit) end
        local exit = emit(7, c, 0)
        slots[s.var] = i
        breaks[#breaks + 1] = {}
        block(s.body)
        local increment = #words
        emit(3, i, 1, i, step)
        emit(6, head)
        patch(exit, 2, #words)
        for _, j in ipairs(table.remove(breaks)) do patch(j, 1, #words) end
        local _ = increment
      elseif k == "return" then emit(10, s.e and expr(s.e) or -1)
      elseif k == "break" then
        local loop = breaks[#breaks] or error("lua: break outside a loop", 0)
        loop[#loop + 1] = emit(6, 0)
      else unsupported(nil, "this statement (" .. k .. ")") end
      top = saved
    end
    block = function(body)
      local saved = top
      for _, st in ipairs(body) do stat(st) end
      top = saved
    end
    patch(f.at, 3, #words)                      -- its entry
    block(f.body)
    emit(10, -1)
    patch(f.at, 2, most)                        -- its frame's size
  end

  -- the chunk: local functions, then the function it returns
  local entry
  for _, s in ipairs(chunk.body) do
    if s.k == "return" and s.e and s.e.k == "function" then entry = s.e.fn
    elseif s.k == "return" and s.e and s.e.k == "name" and static(s.e.var) then entry = s.e.var.func
    elseif s.k ~= "localfunc" then unsupported(nil, "a chunk statement other than local functions and return") end
  end
  assert(entry and #entry.params == 1, "the chunk returns a function of one parameter")
  for _, f in ipairs(functions) do if f ~= chunk then compile_function(f) end end
  emit(0, 0, 0, 0, 0)                            -- what the last instruction's reads may reach
  return words, entry.at
end

-- The chunk run on lib/luai.lisp: its AST becomes the constant table `ast` (hir.SHAPES), and `main`
-- runs the function the chunk returns. Its HIR and order (lisp.program).
function lua.interpreted(src)
  local words, entry = lua.ast(src)
  local ast = hir.SHAPES.ast
  for k in pairs(ast) do ast[k] = nil end
  for i, w in ipairs(words) do ast[i - 1] = w end
  return require("lisp").program(('(include "lib/luai.lisp") (define (main n) (luai-run %d n))'):format(entry), HOME)
end

return lua
