-- lassolisp: a small Lisp, read and compiled to HIR (hir.lua, expand.lua) for lassojit.
--
-- A program is a list of definitions `(define (name param ...) body ...)`, of C functions and of C
-- structs (below); `main` runs first. The compiler is naive on purpose: every subexpression gets a
-- variable of its own, and the compile-time PE (image.lua) folds and forwards what it can before
-- anything is lowered.
--
--   numbers         42, -7, 0.5, 1e3        integers are 32-bit (beyond, a float), floats doubles (alu.lua)
--   variables       x                       a parameter, or bound by `let`
--   (if c a [b])  (when c e ...)  (unless c e ...)  (cond (c e ...) ... [(else e ...)])
--   (begin e ...)  (let ((x e) ...) body ...)  (set! x e)
--   (promote! x)                            x is green: its value is part of what the code is specialized
--                                           on (an interpreter's program counter); bounded, by the writer
--   (while c body ...)  (for (i from to) body ...)  (break)      loops; their value is 0
--   (and e ...)  (or e ...)  (not e)
--   (+ e ...)  (- e e ...)  (- e)  (* e ...)  (/ a b)  (mod a b)  (< a b)  (<= a b)  (> a b)  (>= a b)
--   (= a b)  (!= a b)                       a comparison is 1 or 0; 0 and 0.0 are false
--   (array n)  (len a)  (aref a i)  (aset! a i v)
--   (table)  (get t 'f)  (put! t 'f v)  (meta t)  (setmeta! t m)
--   (fn name)  (funcall f e ...)  (name e ...)                    a call in tail position is a tail call
--   (error code)                            halts the program with `code`
--
-- C (hir.CTYPES: i8 u8 i16 u16 i32 u32 i64 u64 f32 f64 bool ptr cstr). A pointer is an int.
--   (extern ["library"] (name type ... -> type) ...)   C functions, called as (name e ...); without a
--                                           library, from the program's own process (libc). A variadic
--                                           function is declared with the types of the calls made.
--   (defstruct name (field type [count]) ...)   a C struct: its System V layout; a field's type is a
--                                           C type or a struct, `count` makes it an array
--   "text"                                  a C string: its address
--   (cget type p [off])  (cput! type p off v)   the C value at p plus off bytes (cput! gives v)
--   (cget s.f p [i])  (cput! s.f p [i] v)   field f of struct s at p, element i of an array field;
--                                           a field that is a struct gives its address
--   (sizeof type-or-struct)  (offsetof s f)
--   (ccall name sig e ...)                  a C function by its name and signature, "f64,i32>f64"
-- `+` on a table calls the `@add` hook of its metatable: (put! mt '@add (fn vadd)).
local alu = require "alu"
local hir = require "hir"

local lisp = {}

---------------------------------------------------------------------------------------------------------
-- Reading
---------------------------------------------------------------------------------------------------------
local LIST = {}                                  -- the metatable of a list
local function list(t) return setmetatable(t, LIST) end
local function is_list(x) return getmetatable(x) == LIST end
local TEXT = {}                                  -- the metatable of a string literal: { text }
local function text_of(x) return getmetatable(x) == TEXT and x[1] or nil end

local function atom(tok)
  if tok:match("^[+-]?%d+$") then return alu.int(alu.integer(tonumber(tok)) or error("integer too large: " .. tok)) end
  if tok:match("^[+-]?%d*%.?%d+[eE][+-]?%d+$") or tok:match("^[+-]?%d*%.%d+$") or tok:match("^[+-]?%d+%.$") then
    return alu.float(tonumber(tok))
  end
  return tok
end

-- The forms of `src`, as a Lua array: an atom is a number (alu), a symbol (a string) or a string literal
-- (text_of); a list is a table with the LIST metatable. 'x is (quote x).
function lisp.read(src)
  local pos, line = 1, 1
  local function skip()
    while true do
      local s, e = src:find("^%s+", pos)
      if s then
        for _ in src:sub(s, e):gmatch("\n") do line = line + 1 end
        pos = e + 1
      elseif src:sub(pos, pos) == ";" then
        pos = (src:find("\n", pos) or #src) + 0
        if src:sub(pos, pos) ~= "\n" then pos = #src + 1 end
      else return end
    end
  end
  local function form()
    skip()
    local c = src:sub(pos, pos)
    if c == "" then error(("lisp:%d: unexpected end"):format(line)) end
    if c == ")" then error(("lisp:%d: unexpected )"):format(line)) end
    if c == "'" then pos = pos + 1; return list { "quote", form() } end
    if c == '"' then
      local out, i = {}, pos + 1
      while true do
        local ch = src:sub(i, i)
        if ch == "" then error(("lisp:%d: unfinished string"):format(line)) end
        if ch == '"' then break end
        if ch == "\\" then
          local e = src:sub(i + 1, i + 1)
          out[#out + 1] = ({ n = "\n", t = "\t", ["0"] = "\0" })[e] or e
          i = i + 2
        else
          if ch == "\n" then line = line + 1 end
          out[#out + 1] = ch; i = i + 1
        end
      end
      pos = i + 1
      return setmetatable({ table.concat(out) }, TEXT)
    end
    if c == "(" then
      pos = pos + 1
      local l = list {}
      while true do
        skip()
        if src:sub(pos, pos) == ")" then pos = pos + 1; return l end
        l[#l + 1] = form()
      end
    end
    local tok = src:match("^[^%s()';]+", pos)
    pos = pos + #tok
    return atom(tok)
  end
  local forms = {}
  while true do
    skip()
    if pos > #src then return forms end
    forms[#forms + 1] = form()
  end
end

---------------------------------------------------------------------------------------------------------
-- Compiling
---------------------------------------------------------------------------------------------------------
local BIN = { ["+"] = "add", ["-"] = "sub", ["*"] = "mul", ["/"] = "div", mod = "mod",
              ["<"] = "lt", ["<="] = "le", ["="] = "eq", ["!="] = "ne" }
local SWAPPED = { [">"] = "lt", [">="] = "le" }  -- a > b is b < a

-- Does `e` assign variable `x` (by its Lisp name)?
local function assigns(e, x)
  if not is_list(e) then return false end
  if e[1] == "set!" and e[2] == x then return true end
  for i = 1, #e do if assigns(e[i], x) then return true end end
  return false
end

local function quoted(e)
  assert(is_list(e) and e[1] == "quote" and type(e[2]) == "string", "expected a quoted field name")
  return e[2]
end

-- The C side of a program: its structs' layouts, and its C functions (lisp.program).
local function size_of(world, t)
  local st = world.structs[t]
  if st then return st.size, st.align end
  local c = hir.ctype(t)
  return c.size, c.align
end
-- A struct's field, by its name "s.f": { offset, type, count, size (of an element) }.
local function field(world, name)
  local s, f = name:match("^([^.]+)%.(.+)$")
  local st = s and world.structs[s]
  return st and st.fields[f]
end

-- The HIR body of one definition. `world` is { defs (each function name -> its parameter count),
-- externs (C function names -> { cname, sig, arity }), structs (name -> layout) }.
local function compile_function(params, body, world)
  local defs = world.defs
  local out, ntemps, nlets, loops = {}, 0, 0, 0
  local function temp() ntemps = ntemps + 1; return "'" .. ntemps end
  local function emit(st) out[#out + 1] = st end
  local function nested(f)                       -- the statements `f` emits, as a list of their own
    local saved = out
    out = {}
    f()
    local l = out
    out = saved
    return l
  end
  local compile, sequence

  -- A value as an operand: a number, a variable, or a fresh variable holding it.
  local function operand(e, env)
    if alu.is(e) then return e end
    if text_of(e) then local t = temp(); emit { "cstr", t, text_of(e) }; return t end
    if type(e) == "string" then return (assert(env[e], "unbound variable: " .. e)) end
    local t = temp()
    compile(e, env, t, false)
    return t
  end
  -- The operands of `args`, evaluated left to right. A variable a later argument assigns is read now.
  local function operands(args, env)
    local ops = {}
    for i, e in ipairs(args) do
      local later = false
      if type(e) == "string" then for j = i + 1, #args do later = later or assigns(args[j], e) end end
      if later then local t = temp(); emit { "mov", t, operand(e, env) }; ops[i] = t
      else ops[i] = operand(e, env) end
    end
    return ops
  end
  -- Where an operation puts its value: dst, or a variable of its own when the value is returned or
  -- dropped. Then `done(d)` returns it if this is a tail position.
  local function into(dst, tail) return (not tail and dst) or temp() end
  local function done(d, tail) if tail then emit { "ret", d } end end
  -- An operand's value goes to dst, or is returned.
  local function result(v, dst, tail)
    if tail then emit { "ret", v }
    elseif dst and v ~= dst then emit(alu.is(v) and { "const", dst, v } or { "mov", dst, v }) end
  end
  local function args_of(e, from) local a = {}; for i = from, #e do a[#a + 1] = e[i] end; return a end

  local forms = {}
  forms["if"] = function(e, env, dst, tail)
    local c = operand(e[2], env)
    emit { "if", c, nested(function() compile(e[3], env, dst, tail) end),
                    nested(function() compile(e[4] ~= nil and e[4] or alu.int(0), env, dst, tail) end) }
  end
  forms.when = function(e, env, dst, tail)
    local c = operand(e[2], env)
    emit { "if", c, nested(function() sequence(e, 3, env, dst, tail) end),
                    nested(function() result(alu.int(0), dst, tail) end) }
  end
  forms.unless = function(e, env, dst, tail)
    local c = operand(e[2], env)
    emit { "if", c, nested(function() result(alu.int(0), dst, tail) end),
                    nested(function() sequence(e, 3, env, dst, tail) end) }
  end
  forms.cond = function(e, env, dst, tail)
    local function clause(i)
      local c = e[i]
      if c == nil then return result(alu.int(0), dst, tail) end
      assert(is_list(c), "cond: a clause is a list")
      if c[1] == "else" then return sequence(c, 2, env, dst, tail) end
      local v = operand(c[1], env)
      emit { "if", v, nested(function() sequence(c, 2, env, dst, tail) end),
                      nested(function() clause(i + 1) end) }
    end
    clause(2)
  end
  forms.begin = function(e, env, dst, tail) sequence(e, 2, env, dst, tail) end
  forms.let = function(e, env, dst, tail)
    local inner = setmetatable({}, { __index = env })
    for _, b in ipairs(e[2]) do
      assert(is_list(b) and type(b[1]) == "string", "let: a binding is (name value)")
      nlets = nlets + 1
      local name = b[1] .. "'" .. nlets
      compile(b[2], inner, name, false)
      inner[b[1]] = name
    end
    sequence(e, 3, inner, dst, tail)
  end
  -- (promote! x): x's value is part of what code is specialized on, now and whenever it changes
  forms["promote!"] = function(e, env, dst, tail)
    local x = assert(type(e[2]) == "string" and env[e[2]], "promote!: (promote! variable)")
    emit { "promote", x, x }
    result(x, dst, tail)
  end
  forms["set!"] = function(e, env, dst, tail)
    local x = assert(env[e[2]], "set!: unbound variable")
    compile(e[3], env, x, false)
    result(x, dst, tail)
  end
  local function loop(env, test, body, step)
    loops = loops + 1
    emit { "loop", nested(function()
      local c = test()
      emit { "if", c, nested(function() body(); if step then step() end end), { { "break" } } }
    end) }
    loops = loops - 1
  end
  forms["while"] = function(e, env, dst, tail)
    loop(env, function() return operand(e[2], env) end, function() sequence(e, 3, env, nil, false) end)
    result(alu.int(0), dst, tail)
  end
  forms["for"] = function(e, env, dst, tail)
    local spec = e[2]
    assert(is_list(spec) and type(spec[1]) == "string", "for: (for (i from to) body ...)")
    local inner = setmetatable({}, { __index = env })
    nlets = nlets + 1
    local i, limit = spec[1] .. "'" .. nlets, temp()
    compile(spec[2], env, i, false)
    compile(spec[3], env, limit, false)
    inner[spec[1]] = i
    loop(inner, function()
      local c = temp()
      emit { "bin", "lt", c, i, limit }
      return c
    end, function() sequence(e, 3, inner, nil, false) end,
    function() emit { "bin", "add", i, i, alu.int(1) } end)
    result(alu.int(0), dst, tail)
  end
  forms["break"] = function()
    assert(loops > 0, "break outside a loop")
    emit { "break" }
  end
  forms["and"] = function(e, env, dst, tail)
    local d = into(dst, tail)
    local function from(i)
      if i == #e then return compile(e[i], env, d, false) end
      local c = operand(e[i], env)
      emit { "if", c, nested(function() from(i + 1) end), { { "const", d, alu.int(0) } } }
    end
    if #e == 1 then emit { "const", d, alu.int(1) } else from(2) end
    done(d, tail)
  end
  forms["or"] = function(e, env, dst, tail)
    local d = into(dst, tail)
    local function from(i)
      if i == #e then return compile(e[i], env, d, false) end
      local c = operand(e[i], env)
      emit { "if", c, { { "mov", d, c } }, nested(function() from(i + 1) end) }
    end
    if #e == 1 then emit { "const", d, alu.int(0) } else from(2) end
    done(d, tail)
  end
  forms["not"] = function(e, env, dst, tail)
    local d, x = into(dst, tail), operand(e[2], env)
    emit { "bin", "eq", d, x, alu.int(0) }
    done(d, tail)
  end
  -- An operation with a result: `make(d, operands)` is its statement.
  local function op(n, make)
    return function(e, env, dst, tail)
      assert(#e - 1 == n, e[1] .. ": expects " .. n .. " arguments")
      local a = operands(args_of(e, 2), env)
      local d = into(dst, tail)
      emit(make(d, a, e))
      done(d, tail)
    end
  end
  -- An operation that only acts: its value is 0, or the value it stores.
  local function act(n, make, value)
    return function(e, env, dst, tail)
      assert(#e - 1 == n, e[1] .. ": expects " .. n .. " arguments")
      local a = operands(args_of(e, 2), env)
      emit(make(a, e))
      result(value and a[value] or alu.int(0), dst, tail)
    end
  end
  forms.array = op(1, function(d, a) return { "anew", d, a[1] } end)
  forms.len = op(1, function(d, a) return { "alen", d, a[1] } end)
  forms.aref = op(2, function(d, a) return { "aget", d, a[1], a[2] } end)
  forms["aset!"] = act(3, function(a) return { "aset", a[1], a[2], a[3] } end, 3)
  forms.table = op(0, function(d) return { "tnew", d } end)
  forms.meta = op(1, function(d, a) return { "tmeta", d, a[1] } end)
  forms["setmeta!"] = act(2, function(a) return { "tsetmeta", a[1], a[2] } end, 2)
  forms.get = function(e, env, dst, tail)
    local t, d = operand(e[2], env), into(dst, tail)
    emit { "tget", d, t, quoted(e[3]) }
    done(d, tail)
  end
  forms["put!"] = function(e, env, dst, tail)
    local t = operand(e[2], env)
    local v = operand(e[4], env)
    emit { "tset", t, quoted(e[3]), v }
    result(v, dst, tail)
  end
  forms.fn = function(e, _, dst, tail)
    assert(defs[e[2]], "fn: no function " .. tostring(e[2]))
    local d = into(dst, tail)
    emit { "fref", d, e[2] }
    done(d, tail)
  end
  forms.funcall = function(e, env, dst, tail)
    local a = operands(args_of(e, 2), env)
    local f = table.remove(a, 1)
    local d = into(dst, tail)
    emit { "calli", d, f, a }
    done(d, tail)
  end
  forms.ccall = function(e, env, dst, tail)
    assert(type(e[2]) == "string" and type(e[3]) == "string", "ccall: (ccall name sig e ...)")
    local a = operands(args_of(e, 4), env)
    local d = into(dst, tail)
    emit { "ccall", d, e[2], e[3], unpack(a) }
    done(d, tail)
  end
  -- C memory: the offset of element i of field f, as an operand
  local function field_offset(f, i, env)
    if i == nil then return alu.int(f.offset) end
    assert(f.count, "not an array field")
    local x, t = operand(i, env), temp()
    emit { "bin", "mul", t, x, alu.int(f.size) }
    emit { "bin", "add", t, t, alu.int(f.offset) }
    return t
  end
  forms.cget = function(e, env, dst, tail)
    local f = field(world, e[2])
    local d = into(dst, tail)
    if f then
      local p = operand(e[3], env)
      local off = field_offset(f, e[4], env)
      if world.structs[f.type] then emit { "bin", "add", d, p, off }          -- a struct: its address
      else emit { "cget", d, f.type, p, off } end
    else
      hir.ctype(e[2])
      local a = operands(args_of(e, 3), env)
      emit { "cget", d, e[2], a[1], a[2] or alu.int(0) }
    end
    done(d, tail)
  end
  forms["cput!"] = function(e, env, dst, tail)
    local f = field(world, e[2])
    local t, p, off, v
    if f then
      assert(not world.structs[f.type], "cput!: a struct field is not a value")
      t, p = f.type, operand(e[3], env)
      if #e == 5 then off = field_offset(f, e[4], env); v = operand(e[5], env)
      else off = field_offset(f, nil, env); v = operand(e[4], env) end
    else
      hir.ctype(e[2])
      local a = operands(args_of(e, 3), env)
      t, p, off, v = e[2], a[1], a[2], a[3]
    end
    emit { "cput", t, p, off, v }
    result(v, dst, tail)
  end
  forms.sizeof = function(e, _, dst, tail) result(alu.int((size_of(world, e[2]))), dst, tail) end
  forms.offsetof = function(e, _, dst, tail)
    local f = assert(field(world, e[2] .. "." .. e[3]), "offsetof: no field " .. tostring(e[3]))
    result(alu.int(f.offset), dst, tail)
  end
  forms.error = function(e, env)
    emit { "halt", operand(e[2], env) }
  end

  compile = function(e, env, dst, tail)
    if not is_list(e) then return result(operand(e, env), dst, tail) end
    local head = e[1]
    if forms[head] then return forms[head](e, env, dst, tail) end
    if BIN[head] or SWAPPED[head] then
      local a = operands(args_of(e, 2), env)
      local d = into(dst, tail)
      if head == "-" and #a == 1 then emit { "bin", "sub", d, alu.int(0), a[1] }
      elseif SWAPPED[head] then
        assert(#a == 2, head .. ": expects 2 arguments")
        emit { "bin", SWAPPED[head], d, a[2], a[1] }
      elseif head == "+" or head == "*" or head == "-" then
        assert(#a >= 2, head .. ": expects at least 2 arguments")
        local acc = a[1]
        for i = 2, #a do
          local to = i == #a and d or temp()
          emit { "bin", BIN[head], to, acc, a[i] }
          acc = to
        end
      else
        assert(#a == 2, head .. ": expects 2 arguments")
        emit { "bin", BIN[head], d, a[1], a[2] }
      end
      return done(d, tail)
    end
    local c = world.externs[head]
    if c then                                    -- a C function
      assert(#e - 1 == c.arity, head .. ": expects " .. c.arity .. " arguments")
      local a = operands(args_of(e, 2), env)
      local d = into(dst, tail)
      emit { "ccall", d, c.cname, c.sig, unpack(a) }
      return done(d, tail)
    end
    assert(type(head) == "string" and defs[head], "unknown function or form: " .. tostring(head))
    assert(#e - 1 == defs[head], head .. ": expects " .. defs[head] .. " arguments")
    local a = operands(args_of(e, 2), env)
    if tail then emit { "tail", head, a }
    else emit { "call", into(dst, tail), head, a } end
  end
  -- The forms e[from], e[from+1], ...: the last one's value is the sequence's.
  sequence = function(e, from, env, dst, tail)
    if from > #e then return result(alu.int(0), dst, tail) end
    for i = from, #e - 1 do compile(e[i], env, nil, false) end
    compile(e[#e], env, dst, tail)
  end

  local env, names = {}, {}
  for i, p in ipairs(params) do
    assert(type(p) == "string", "a parameter is a name")
    env[p] = p .. "'"
    names[i] = p .. "'"
  end
  sequence(body, 1, env, nil, true)
  return { params = names, body = out }
end

-- A struct's System V layout: each field at the next offset its alignment allows, the size a multiple
-- of the largest alignment.
local function layout(world, f)
  local st = { fields = {}, size = 0, align = 1 }
  for i = 3, #f do
    local d = f[i]
    assert(is_list(d) and type(d[1]) == "string" and type(d[2]) == "string", "a field is (name type [count])")
    local size, align = size_of(world, d[2])
    local count = d[3] and alu.integer(d[3])
    local off = math.floor((st.size + align - 1) / align) * align
    st.fields[d[1]] = { offset = off, type = d[2], count = count, size = size }
    st.size, st.align = off + size * (count or 1), math.max(st.align, align)
  end
  st.size = math.floor((st.size + st.align - 1) / st.align) * st.align
  return st
end

-- The program `src` defines: name -> { params, body } in HIR, and the order of its functions, `main`
-- first.
function lisp.program(src)
  local world = { defs = {}, externs = {}, structs = {} }
  local defs, order, found = world.defs, {}, {}
  for _, f in ipairs(lisp.read(src)) do
    assert(is_list(f), "a program is a list of definitions")
    if f[1] == "extern" then
      local lib, from = text_of(f[2]), text_of(f[2]) and 3 or 2
      for i = from, #f do
        local d = f[i]
        assert(is_list(d) and type(d[1]) == "string" and d[#d - 1] == "->", "a C function is (name type ... -> type)")
        local args = {}
        for j = 2, #d - 2 do hir.ctype(d[j]); args[#args + 1] = d[j] end
        local sig = table.concat(args, ",") .. ">" .. d[#d]
        hir.signature(sig)
        world.externs[d[1]] = { cname = lib and lib .. ":" .. d[1] or d[1], sig = sig, arity = #args }
      end
    elseif f[1] == "defstruct" then
      assert(type(f[2]) == "string", "(defstruct name (field type [count]) ...)")
      world.structs[f[2]] = layout(world, f)
    else
      assert(f[1] == "define" and is_list(f[2]) and type(f[2][1]) == "string",
             "a definition is (define (name param ...) body ...), (extern ...) or (defstruct ...)")
      local name = f[2][1]
      assert(not defs[name], "defined twice: " .. name)
      defs[name] = #f[2] - 1
      found[#found + 1] = f
    end
  end
  assert(defs.main, "no main")
  local prog = {}
  for _, f in ipairs(found) do
    local params, body = {}, {}
    for i = 2, #f[2] do params[#params + 1] = f[2][i] end
    for i = 3, #f do body[#body + 1] = f[i] end
    prog[f[2][1]] = compile_function(params, body, world)
    if f[2][1] ~= "main" then order[#order + 1] = f[2][1] end
  end
  table.insert(order, 1, "main")
  return prog, order
end

return lisp
