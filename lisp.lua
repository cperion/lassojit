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
--   (lambda (x ...) body ...)  (fn name)  (funcall f e ...)  (name e ...)
--                                           closures: lambda captures the variables it uses (those
--                                           also assigned live in a shared box); fn makes a named
--                                           function a closure. A call in tail position is a tail call.
--   (code name)                             the raw function reference HIR calls (a metatable hook)
--   (error code)                            halts the program with `code`
--
-- C (hir.CTYPES: i8 u8 i16 u16 i32 u32 i64 u64 f32 f64 bool ptr cstr). A pointer is an int.
--   (include "path")                        the definitions of another file (lib/io.lisp: output)
--   (int? x)  (float? x)                    1 or 0
--   (extern ["library"] (name type ... -> type) ...)   C functions, called as (name e ...); without a
--                                           library, from the program's own process (libc). A variadic
--                                           function is declared with the types of the calls made;
--                                           ((name symbol) ...) declares C's `symbol` under `name`.
--   (defstruct name (field type [count]) ...)   a C struct: its System V layout; a field's type is a
--                                           C type or a struct, `count` makes it an array
--   "text"                                  a C string: its address
--   (cget type p [off])  (cput! type p off v)   the C value at p plus off bytes (cput! gives v)
--   (cget s.f p [i])  (cput! s.f p [i] v)   field f of struct s at p, element i of an array field;
--                                           a field that is a struct gives its address
--   (sizeof type-or-struct)  (offsetof s f)
--   (kget table i)                          word i of a constant table of the program (hir.SHAPES.ast)
--   (ccall name sig e ...)                  a C function by its name and signature, "f64,i32>f64"
-- `+` on a table calls the `@add` hook of its metatable: (put! mt '@add (code vadd)).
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
local UN = { sqrt = "sqrt", abs = "abs", floor = "floor", ceil = "ceil" }
local SWAPPED = { [">"] = "lt", [">="] = "le" }  -- a > b is b < a

-- Does `e` assign variable `x` (by its Lisp name)?
local function assigns(e, x)
  if not is_list(e) then return false end
  if e[1] == "set!" and e[2] == x then return true end
  for i = 1, #e do if assigns(e[i], x) then return true end end
  return false
end

-- The atoms of `e` outside quotes, into `set`.
local function atoms(e, set)
  if type(e) == "string" then set[e] = true
  elseif is_list(e) and e[1] ~= "quote" then for i = 1, #e do atoms(e[i], set) end end
  return set
end
-- Does a lambda in `e` capture variable `x` (by its Lisp name)?
local function captured(e, x)
  if not is_list(e) or e[1] == "quote" then return false end
  if e[1] == "lambda" then
    for _, p in ipairs(e[2]) do if p == x then return false end end
    local seen = {}
    for i = 3, #e do atoms(e[i], seen) end
    return seen[x] == true
  end
  for i = 1, #e do if captured(e[i], x) then return true end end
  return false
end
-- A variable a lambda captures and someone assigns lives in a box, which the closures share.
local function boxed_in(forms, x, from)
  local c, a = false, false
  for i = from or 1, #forms do c = c or captured(forms[i], x); a = a or assigns(forms[i], x) end
  return c and a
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
--
-- Closures are lassolisp's, not HIR's: a closure is an array, its code (a function reference) in word 0
-- and the values it captured after it. `(lambda (x) e)` is lifted to a function of its own, (self x),
-- which reads what it captured from self; `(funcall f a)` calls f's code with f and a. `captures`, for
-- a lifted lambda: what it captured, { name, boxed } by word.
local function compile_function(params, body, world, captures)
  local defs = world.defs
  local out, ntemps, nlets, loops = {}, 0, 0, 0
  local boxed = {}                               -- the variables that hold a box (boxed_in)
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
    if type(e) == "string" then
      local x = assert(env[e], "unbound variable: " .. e)
      if not boxed[x] then return x end
      local t = temp()
      emit { "load", t, x, alu.int(0) }
      return t
    end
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
      if boxed_in(e, b[1], 2) then
        local v = operand(b[2], inner)
        emit { "alloc", name, alu.int(1) }
        emit { "store", name, alu.int(0), v }
        boxed[name] = true
      else compile(b[2], inner, name, false) end
      inner[b[1]] = name
    end
    sequence(e, 3, inner, dst, tail)
  end
  -- (promote! x): x's value is part of what code is specialized on, now and whenever it changes
  forms["promote!"] = function(e, env, dst, tail)
    local x = assert(type(e[2]) == "string" and env[e[2]], "promote!: (promote! variable)")
    assert(not boxed[x], "promote!: a variable a closure assigns")
    emit { "promote", x, x }
    result(x, dst, tail)
  end
  forms["set!"] = function(e, env, dst, tail)
    local x = assert(env[e[2]], "set!: unbound variable")
    if boxed[x] then
      local v = operand(e[3], env)
      emit { "store", x, alu.int(0), v }
      return result(v, dst, tail)
    end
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
    assert(not boxed_in(e, spec[1], 3), "for: a closure assigns the loop's variable")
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
  forms.grow = function(e, _, dst, tail)
    assert(#e == 1 or #e == 2, "grow: expects 0 or 1 argument")
    local kind = #e == 2 and quoted(e[2]) or "empty"
    local d = into(dst, tail)
    emit { "gnew", d, kind }
    done(d, tail)
  end
  forms["push!"] = act(2, function(a) return { "gpush", a[1], a[2] } end, 2)
  forms.str = function(e, _, dst, tail)
    assert(#e == 2 and text_of(e[2]), "str: expects a string literal")
    local d = into(dst, tail)
    emit { "snew", d, text_of(e[2]) }
    done(d, tail)
  end
  forms["raw-alloc"] = op(1, function(d, a) return { "ralloc", d, a[1] } end)
  forms["raw-addr"] = op(1, function(d, a) return { "addr", d, a[1] } end)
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
  -- (code name): the function's reference, the raw one HIR calls (a metatable hook)
  forms.code = function(e, _, dst, tail)
    assert(defs[e[2]], "code: no function " .. tostring(e[2]))
    local d = into(dst, tail)
    emit { "fref", d, e[2] }
    done(d, tail)
  end
  -- A closure of `lifted`, a function (self ...), capturing `names` from env.
  local function closure(lifted, names, env, dst, tail)
    local d, f = into(dst, tail), temp()
    emit { "alloc", d, alu.int(1 + #names) }
    emit { "fref", f, lifted }
    emit { "store", d, alu.int(0), f }
    for k, n in ipairs(names) do emit { "store", d, alu.int(k), env[n] } end   -- a box, not its value
    done(d, tail)
  end
  forms.lambda = function(e, env, dst, tail)
    assert(is_list(e[2]), "lambda: (lambda (param ...) body ...)")
    local own, seen, names, caps = {}, {}, {}, {}
    for _, p in ipairs(e[2]) do own[p] = true end
    for i = 3, #e do atoms(e[i], seen) end
    for n in pairs(seen) do if env[n] and not own[n] then names[#names + 1] = n end end
    table.sort(names)
    for k, n in ipairs(names) do caps[k] = { n, boxed[env[n]] } end
    local body = {}
    for i = 3, #e do body[#body + 1] = e[i] end
    closure(world.lift(e[2], body, caps), names, env, dst, tail)
  end
  -- (fn name): a closure of a named function, through a lifted (self param ...) that calls it
  forms.fn = function(e, env, dst, tail)
    local name, n = e[2], defs[e[2]]
    assert(n, "fn: no function " .. tostring(name))
    world.named = world.named or {}
    if not world.named[name] then
      local params, call = {}, list { name }
      for k = 1, n do params[k] = "a" .. k; call[k + 1] = "a" .. k end
      world.named[name] = world.lift(list(params), { call }, {})
    end
    closure(world.named[name], {}, env, dst, tail)
  end
  -- (funcall f e ...): f's code, called with f and the arguments
  forms.funcall = function(e, env, dst, tail)
    local a = operands(args_of(e, 2), env)
    local f, code = a[1], temp()
    emit { "load", code, f, alu.int(0) }
    if tail then emit { "taili", code, a }
    else emit { "calli", into(dst, tail), code, a } end
  end
  forms.ccall = function(e, env, dst, tail)
    assert(type(e[2]) == "string" and type(e[3]) == "string", "ccall: (ccall name sig e ...)")
    local a = operands(args_of(e, 4), env)
    local d = into(dst, tail)
    emit { "ccall", d, e[2], e[3], table.unpack(a) }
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
  -- (int? x), (float? x): 1 or 0
  local function kind_test(tag)
    return function(e, env, dst, tail)
      local x, t, d = operand(e[2], env), temp(), into(dst, tail)
      emit { "tag", t, x }
      emit { "bin", "eq", d, t, alu.int(tag) }
      done(d, tail)
    end
  end
  forms["int?"], forms["float?"] = kind_test(hir.INT), kind_test(hir.FLOAT)
  forms["table?"], forms["grow?"] = kind_test(hir.TABLE), kind_test(hir.GROW)
  -- (kget table i): word i of a constant table of the program (hir.SHAPES), known to PE wherever i is
  forms.kget = function(e, env, dst, tail)
    assert(type(e[2]) == "string" and hir.SHAPES[e[2]], "kget: (kget table i)")
    local i, d = operand(e[3], env), into(dst, tail)
    emit { "kget", d, e[2], i }
    done(d, tail)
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
    if UN[head] and not world.externs[head] then
      local a = operands(args_of(e, 2), env)
      assert(#a == 1, head .. ": expects 1 argument")
      local d = into(dst, tail)
      emit { "un", UN[head], d, a[1] }
      return done(d, tail)
    end
    local c = world.externs[head]
    if c then                                    -- a C function
      assert(#e - 1 == c.arity, head .. ": expects " .. c.arity .. " arguments")
      local a = operands(args_of(e, 2), env)
      local d = into(dst, tail)
      emit { "ccall", d, c.cname, c.sig, table.unpack(a) }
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
  if captures then names[1] = "self'" end
  for _, p in ipairs(params) do
    assert(type(p) == "string", "a parameter is a name")
    env[p] = p .. "'"
    names[#names + 1] = p .. "'"
  end
  for k, c in ipairs(captures or {}) do              -- what a lambda captured, from self
    local x = c[1] .. "'c"
    emit { "load", x, "self'", alu.int(k) }
    env[c[1]], boxed[x] = x, c[2]
  end
  for _, p in ipairs(params) do
    if env[p] == p .. "'" and boxed_in(body, p) then
      local x = p .. "'b"
      emit { "alloc", x, alu.int(1) }
      emit { "store", x, alu.int(0), p .. "'" }
      env[p], boxed[x] = x, true
    end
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
-- Where `(include "path")` looks: next to the file including it, next to lisp.lua (its lib/), then
-- in the current directory.
local HOME = (debug.getinfo(1, "S").source:match("^@(.*/)") or "./")
local function slurp(path)
  local f = io.open(path, "rb")
  if not f then return nil end
  local s = f:read("*a")
  f:close()
  return s
end
-- The forms of `src`, its includes in their place, each file once.
local function forms_of(src, dir, seen, out)
  for _, f in ipairs(lisp.read(src)) do
    if is_list(f) and f[1] == "include" then
      local path = assert(text_of(f[2]), '(include "path")')
      local found, text
      for _, d in ipairs { dir, HOME, "" } do
        text = slurp(d .. path)
        if text then found = d .. path; break end
      end
      assert(text, "include: no file " .. path)
      if not seen[found] then
        seen[found] = true
        forms_of(text, found:match("^(.*/)") or "", seen, out)
      end
    else out[#out + 1] = f end
  end
  return out
end

-- `dir`: the directory of the file `src` comes from, where its includes are looked for first. A
-- `library` has no `main`: its order is its functions'.
function lisp.program(src, dir, library)
  local world = { defs = {}, externs = {}, structs = {} }
  local defs, order, found = world.defs, {}, {}
  for _, f in ipairs(forms_of(src, dir or "", {}, {})) do
    assert(is_list(f), "a program is a list of definitions")
    if f[1] == "extern" then
      local lib, from = text_of(f[2]), text_of(f[2]) and 3 or 2
      for i = from, #f do
        local d = f[i]
        -- (name type ... -> type), or ((name symbol) type ... -> type) for C's `symbol` under that name
        local name, symbol = d[1], d[1]
        if is_list(d[1]) then name, symbol = d[1][1], d[1][2] end
        assert(is_list(d) and type(name) == "string" and type(symbol) == "string" and d[#d - 1] == "->",
               "a C function is (name type ... -> type), or ((name symbol) type ... -> type)")
        local args = {}
        for j = 2, #d - 2 do hir.ctype(d[j]); args[#args + 1] = d[j] end
        local sig = table.concat(args, ",") .. ">" .. d[#d]
        hir.signature(sig)
        world.externs[name] = { cname = lib and lib .. ":" .. symbol or symbol, sig = sig, arity = #args }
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
  assert(defs.main or library, "no main")
  local prog, lifted = {}, {}
  -- A lambda's body, as a function (self param ...) of its own, compiled after the definitions: its name.
  function world.lift(params, body, captures)
    local name = "lambda#" .. (#lifted + 1)
    defs[name] = 1 + #params
    lifted[#lifted + 1] = { name, params, body, captures }
    return name
  end
  for _, f in ipairs(found) do
    local params, body = {}, {}
    for i = 2, #f[2] do params[#params + 1] = f[2][i] end
    for i = 3, #f do body[#body + 1] = f[i] end
    prog[f[2][1]] = compile_function(params, body, world)
    if f[2][1] ~= "main" then order[#order + 1] = f[2][1] end
  end
  local i = 1
  while lifted[i] do                             -- a lambda may lift more
    local l = lifted[i]
    prog[l[1]] = compile_function(l[2], l[3], world, l[4])
    order[#order + 1] = l[1]
    i = i + 1
  end
  if not library then table.insert(order, 1, "main") end
  return prog, order
end

return lisp
