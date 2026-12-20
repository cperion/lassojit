-- The HIR: the one IR of the technique (docs/JIT.md § HIR).
--
-- Programs are written in it, PE runs on it, versions and traces are made of it, and the VM's
-- interpreter (vm.lua) is written in it. A statement is an array { op, operands... }. An operand is a
-- variable name (a string) or a number. Control is structured:
--
--   { "if", c, then_list, else_list }   { "loop", body }   { "block", body }
--   { "break", depth }   { "cont", depth }   { "ret", x }   { "halt", x }
--   { "call", dst, function_name, { args } }   { "tail", function_name, { args } }
--   { "calli", dst, f, { args } }   { "taili", f, { args } }   a call, a tail call, of the function a
--                                                               variable holds (`fref`)
--   { "ccall", dst, name, signature, args... }  a call of a C function (hir.signature)
--   { "cget", dst, type, ptr, offset }  { "cput", type, ptr, offset, value }  a C value in C memory
--   { "cstr", dst, text }                        a pointer to a C string
--
-- Every data operation has one meaning, written once against a binding `h` (MEANING below). The
-- concrete binding (reference.lua) runs it on values; the partial binding (pe.lua) runs it on
-- known and unknown values. The two cannot disagree.
local alu = require "alu"
local hir = {}

---------------------------------------------------------------------------------------------------------
-- Run-time values
---------------------------------------------------------------------------------------------------------
-- Numbers are the scalars (alu.lua says what they are). An object is a Lua table: its payload words start at 0 and its header
-- words are negative: TAG (its kind), SHAPE (a table's field layout) / KIND (a grow's element kind),
-- META (its metatable) and LEN (a grow's/raw's length) / EXT (a table's overflow val-grow).
hir.TAG, hir.SHAPE, hir.META, hir.LEN = -1, -2, -3, -4
hir.KIND, hir.EXT = hir.SHAPE, hir.LEN
hir.INLINE_SLOTS = 8
hir.GROW_CAP, hir.GROW_BUF = 0, 1
hir.G_EMPTY, hir.G_U8, hir.G_I32, hir.G_F64, hir.G_VAL = 0, 1, 2, 3, 4
-- Allocation regions in source/LIR HIR (relative to current function's destination D)
-- and concrete destinations in PE/residual HIR (docs/MEMORY.md §3).
hir.R_HEAP, hir.R_D, hir.R_T = 0, 1, 2
hir.DEST_HEAP, hir.DEST_S0, hir.DEST_S1 = 0, 1, 2
function hir.resolve_dest(d, region)
  if not region or region == 0 then return 0 end
  if region == 1 then return d or 0 end
  return (d == 1) and 2 or 1
end

-- What a program halts with when a check fails (expand.lua, vm.lua).
hir.ERR_TYPE, hir.ERR_BOUNDS, hir.ERR_ZERO = -1, -2, -3

-- The kinds of values, as tags. abi.h numbers them the same way.
hir.INT, hir.ARRAY, hir.TABLE, hir.FLOAT, hir.RAW = 1, 2, 3, 4, 5
hir.GROW = hir.ARRAY

local scalar = { int = hir.INT, float = hir.FLOAT }
function hir.tag(v) return scalar[alu.kind(v)] or v[hir.TAG] end

-- Constants are the same when they are the same Lua value: 0, 0.0 and -0.0 are three constants. A
-- constant's exact text, read back by alu.parse:
hir.lit = alu.lit

-- Field names and hook names are symbols: small integers.
local symbols, nsymbols = {}, 0
function hir.symbol(name)
  if not symbols[name] then nsymbols = nsymbols + 1; symbols[name] = nsymbols end
  return symbols[name]
end
function hir.symbol_names()                      -- by symbol number
  local names = {}
  for name, id in pairs(symbols) do names[id] = name end
  return names
end
hir.SYM_ADD = hir.symbol("@add")                 -- the metatable hook `+` calls

-- A shape is the ordered set of a table's field names plus per-slot field kinds (INT, FLOAT, or
-- 0 = ANY for inline slots 0..INLINE-1). Adding a field or widening a slot's kind moves a table
-- monotonically to the next shape. Shapes are interned lazily into constant tables read with `kget`:
--   slots[shape][symbol]         the field's slot, -1 if absent
--   count[shape]                 the number of fields
--   fkind[shape][slot]           known tag (INT/FLOAT) of inline slot, or 0 if polymorphic
--   successor[shape][symbol]     next shape adding symbol as ANY
--   successor_i[shape][symbol]   next shape adding symbol as INT
--   successor_f[shape][symbol]   next shape adding symbol as FLOAT
--   widen[shape][slot]           next shape with inline slot widened to ANY (0)
hir.SHAPES = { slots = {}, count = {}, fkind = {}, successor = {}, successor_i = {}, successor_f = {}, successor_g = {}, widen = {} }
-- One more constant table: `ast`, the words of a program a frontend gives as data to an interpreter
-- written in HIR (lib/luai.lisp): read with `kget dst ast i` at a node PE knows, it folds, wherever and
-- however deep in calls the read is.
hir.SHAPES.ast = {}
local next_shape, shape_intern = 0, {}
local function intern(map, fkinds, n)
  local parts = {}
  for f, s in pairs(map) do parts[#parts + 1] = f .. ":" .. s .. ":" .. (fkinds[s] or 0) end
  table.sort(parts)
  local key = table.concat(parts, ",")
  if shape_intern[key] then return shape_intern[key] end
  local id = next_shape
  next_shape = id + 1
  shape_intern[key] = id
  hir.SHAPES.count[id] = n
  hir.SHAPES.slots[id] = setmetatable(map, { __index = function() return -1 end })
  hir.SHAPES.fkind[id] = setmetatable(fkinds, { __index = function() return 0 end })
  local function make_succ(kind)
    return setmetatable({}, { __index = function(row, k)
      local m, fk = {}, {}
      for f, s in pairs(map) do m[f] = s end
      for s, t in pairs(fkinds) do fk[s] = t end
      m[k] = n
      if n < hir.INLINE_SLOTS and kind ~= 0 then fk[n] = kind end
      local next_id = intern(m, fk, n + 1)
      row[k] = next_id
      return next_id
    end })
  end
  hir.SHAPES.successor[id]   = make_succ(0)
  hir.SHAPES.successor_i[id] = make_succ(hir.INT)
  hir.SHAPES.successor_f[id] = make_succ(hir.FLOAT)
  hir.SHAPES.successor_g[id] = make_succ(hir.GROW)
  hir.SHAPES.widen[id] = setmetatable({}, { __index = function(row, slot)
    local m, fk = {}, {}
    for f, s in pairs(map) do m[f] = s end
    for s, t in pairs(fkinds) do fk[s] = t end
    fk[slot] = 0
    local next_id = intern(m, fk, n)
    row[slot] = next_id
    return next_id
  end })
  return id
end
intern({}, {}, 0)                                -- shape 0: no fields

---------------------------------------------------------------------------------------------------------
-- Operations
---------------------------------------------------------------------------------------------------------
-- The primitives of `bin`. A comparison gives 1 or 0.
hir.PRIM = alu.prim
hir.UN = alu.un
hir.CMP = { lt = true, le = true, eq = true, ne = true }

-- Small HIR fragments that handlers, promotions and guards share.
function hir.has_tag(dst, v, tag)                 -- dst = (tag(v) == tag)
  return { { "tag", dst, v }, { "bin", "eq", dst, dst, tag } }
end
function hir.shape(dst, v) return { "load", dst, v, hir.SHAPE } end

-- The meaning of each data operation, written once against a binding `h`.
hir.MEANING = {
  const = function(h, n) h.write(n[2], h.lit(n[3])) end,
  mov   = function(h, n) h.write(n[2], h.read(n[3])) end,
  bin   = function(h, n) h.write(n[3], h.prim(n[2], h.read(n[4]), h.read(n[5]))) end,
  un    = function(h, n) h.write(n[3], h.un(n[2], h.read(n[4]))) end,
  tag   = function(h, n) h.write(n[2], h.tag(h.read(n[3]))) end,
  -- memory: allocate n words (optional region R_HEAP/R_D/R_T), read and write word i of an object
  alloc = function(h, n) h.write(n[2], h.alloc(h.read(n[3]), n[4])) end,
  load  = function(h, n) h.write(n[2], h.load(h.read(n[3]), h.read(n[4]))) end,
  store = function(h, n) h.store(h.read(n[2]), h.read(n[3]), h.read(n[4])) end,
  -- promote dst x off: dst = load x off, and the word is made known to what follows. Concretely it is
  -- the load; the partial evaluator, finding the word unknown, ends the version with an exit that
  -- carries it, and the next version starts here knowing it (lbbv.lua).
  -- promote dst x: dst = x, and dst is **green**: its value is part of what versions are specialized
  -- on, never generalized, however often it changes (an interpreter's program counter). PE makes x
  -- known the same way, and keeps the variable green from then on (docs/JIT.md § Generalization).
  promote = function(h, n)
    if n[4] == nil then h.write(n[2], h.promote(h.read(n[3]))); h.green(n[2])
    else h.write(n[2], h.promote(h.read(n[3]), h.read(n[4]))) end
  end,
  -- a constant table: kget dst name i [j]  is  SHAPES[name][i][j]
  kget  = function(h, n) h.write(n[2], h.kget(n[3], h.read(n[4]), n[5] and h.read(n[5]))) end,
  -- the VM's pointers move at a boundary; room on a stack is a matter of the unit that uses it
  bump  = function(h, n) h.write(n[2], h.prim("add", h.read(n[2]), h.lit(n[3]))) end,
  ensure = function() end,
  -- a function reference
  fref     = function(h, n) h.write(n[2], h.fref(n[3])) end,
  -- C, which acts on the world: never folded, each keeps its place among the others. The arguments
  -- are of the kinds the C types say (the library checks them, expand.lua).
  -- ffi dst name signature args...: the C function `name`, called
  ffi = function(h, n)
    local args = {}
    for i = 5, #n do args[#args + 1] = h.read(n[i]) end
    h.write(n[2], h.ffi(n[3], n[4], args))
  end,
  -- raw memory (docs/MEMORY.md §1.3): untraced raw objects and C addresses
  -- ralloc dst n: raw object with TAG = RAW, LEN = n, and n zeroed bytes
  -- rload dst type base off, rstore type base off v: C-typed access at raw object or C address + byte off
  -- addr dst x: raw payload address of raw object x (or C address x) as a number
  ralloc = function(h, n) h.write(n[2], h.ralloc(h.read(n[3]), n[4])) end,
  rload  = function(h, n) h.write(n[2], h.rload(n[3], h.read(n[4]), h.read(n[5]))) end,
  rstore = function(h, n) h.rstore(n[2], h.read(n[3]), h.read(n[4]), h.read(n[5])) end,
  addr   = function(h, n) h.write(n[2], h.addr(h.read(n[3]))) end,
  -- scope stacks S0/S1: mark temporary stack T(D), restore T(D) to mark
  smark  = function(h, n) h.write(n[2], h.smark(n[3])) end,
  sreset = function(h, n) h.sreset(h.read(n[2]), n[3]) end,
  -- cstr dst text: a pointer to a C string, `text` and a zero byte, that lives as long as the program
  cstr = function(h, n) h.write(n[2], h.cstr(n[3])) end,
}

-- The C types, as C knows them: `class` is "i" for an integer (a pointer is one too) and "f" for a
-- floating point number, and says how a value crosses: an int, or a float. `c` is the C type's name.
hir.CTYPES = {
  i8  = { class = "i", size = 1, c = "int8_t" },  u8  = { class = "i", size = 1, c = "uint8_t" },
  i16 = { class = "i", size = 2, c = "int16_t" }, u16 = { class = "i", size = 2, c = "uint16_t" },
  i32 = { class = "i", size = 4, c = "int32_t" }, u32 = { class = "i", size = 4, c = "uint32_t" },
  i64 = { class = "i", size = 8, c = "int64_t" }, u64 = { class = "i", size = 8, c = "uint64_t" },
  f32 = { class = "f", size = 4, c = "float" },   f64 = { class = "f", size = 8, c = "double" },
  bool = { class = "i", size = 1, c = "uint8_t" }, ptr = { class = "i", size = 8, c = "int64_t" },
  cstr = { class = "i", size = 8, c = "int64_t" },
}
for _, t in pairs(hir.CTYPES) do t.align = t.size end   -- System V: a scalar aligns on its size
function hir.ctype(name) return (assert(hir.CTYPES[name], "not a C type: " .. tostring(name))) end

-- A C function's signature, "<types>><result>": "f64,i32>f64" is double f(double, int32_t); "void"
-- as the result gives 0. Returns the argument types, as a list of names, and the result's.
function hir.signature(sig)
  local list, result = sig:match("^([%w,]*)>(%w+)$")
  assert(list, "a C signature is <type>,...><type>: " .. tostring(sig))
  local args, ni, nf = {}, 0, 0
  for t in list:gmatch("[^,]+") do
    args[#args + 1] = t
    if hir.ctype(t).class == "i" then ni = ni + 1 else nf = nf + 1 end
  end
  assert(result == "void" or hir.ctype(result), sig)
  assert(ni <= 6 and nf <= 8, "at most 6 integer and 8 floating point arguments: " .. sig)
  return args, result
end

-- The variables a statement writes.
local WRITES_FIRST = { const = true, mov = true, kget = true, call = true, calli = true, alloc = true, load = true,
  promote = true, tag = true, fref = true, ffi = true, ccall = true, ralloc = true, rload = true, addr = true,
  smark = true, cstr = true, cget = true, gnew = true, glen = true, gget = true, snew = true }
function hir.defs(st)
  local op = st[1]
  if op == "bin" or op == "un" then return { st[3] } end
  if WRITES_FIRST[op] then return { st[2] } end
  return {}
end

-- The variables a list writes, at any depth, as a set.
function hir.assigned(list, set)
  set = set or {}
  for _, st in ipairs(list) do
    for _, d in ipairs(hir.defs(st)) do if type(d) == "string" then set[d] = true end end
    if st[1] == "if" then hir.assigned(st[3], set); hir.assigned(st[4], set)
    elseif st[1] == "loop" or st[1] == "block" then hir.assigned(st[2], set) end
  end
  return set
end

-- A fresh variable name.
local ntemps = 0
function hir.temp() ntemps = ntemps + 1; return "tmp" .. ntemps end

return hir
