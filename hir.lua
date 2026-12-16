-- The HIR: the one IR of the technique (docs/JIT.md § HIR).
--
-- Programs are written in it, PE runs on it, versions and traces are made of it, and the VM's
-- interpreter (vm.lua) is written in it. A statement is an array { op, operands... }. An operand is a
-- variable name (a string) or a number. Control is structured:
--
--   { "if", c, then_list, else_list }   { "loop", body }   { "block", body }
--   { "break", depth }   { "cont", depth }   { "ret", x }   { "halt", x }
--   { "call", dst, function_name, { args } }   { "tail", function_name, { args } }
--
-- Every data operation has one meaning, written once against a binding `h` (MEANING below). The
-- concrete binding (reference.lua) runs it on values; the partial binding (pe.lua) runs it on
-- known and unknown values. The two cannot disagree.
local hir = {}

---------------------------------------------------------------------------------------------------------
-- Run-time values
---------------------------------------------------------------------------------------------------------
-- Lua numbers are the scalars. An object is a Lua table: its payload words start at 0 and its header
-- words are negative: TAG (its kind), SHAPE (a table's field layout), META (its metatable) and LEN (an
-- array's length).
hir.TAG, hir.SHAPE, hir.META, hir.LEN = -1, -2, -3, -4

-- The kinds of values, as tags. abi.h numbers them the same way.
hir.INT, hir.ARRAY, hir.TABLE, hir.FLOAT = 1, 2, 3, 4

local scalar = { integer = hir.INT, float = hir.FLOAT }
function hir.tag(v) return scalar[math.type(v)] or v[hir.TAG] end

-- Constants are the same when their type and their bits are: 0, 0.0 and -0.0 are three constants.
function hir.lit(k)                              -- exact, and read back by tonumber
  if math.type(k) ~= "float" then return tostring(k) end
  if k == math.huge then return "1e999" elseif k == -math.huge then return "-1e999" end
  return ("%a"):format(k)
end
function hir.same_const(a, b) return math.type(a) == math.type(b) and hir.lit(a) == hir.lit(b) end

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

-- A shape is the ordered set of a table's field names. Adding a field moves a table to the next
-- shape. Shapes only grow, so the slot of a field in a shape never changes. They are interned lazily
-- into three constant tables, read with `kget`:
--   slots[shape][symbol]      the field's slot, -1 if absent
--   count[shape]              the number of fields
--   successor[shape][symbol]  the shape after adding the field
hir.SHAPES = { slots = {}, count = {}, successor = {} }
local next_shape = 0
local function intern(map, n)
  local id = next_shape
  next_shape = id + 1
  hir.SHAPES.count[id] = n
  hir.SHAPES.slots[id] = setmetatable(map, { __index = function() return -1 end })
  hir.SHAPES.successor[id] = setmetatable({}, { __index = function(row, k)
    local m = {}
    for f, s in pairs(map) do m[f] = s end
    m[k] = n
    local next_id = intern(m, n + 1)
    row[k] = next_id
    return next_id
  end })
  return id
end
intern({}, 0)                                    -- shape 0: no fields

---------------------------------------------------------------------------------------------------------
-- Operations
---------------------------------------------------------------------------------------------------------
-- The primitives of `bin`. A comparison gives 1 or 0.
hir.PRIM = {
  add = function(a, b) return a + b end,
  sub = function(a, b) return a - b end,
  mul = function(a, b) return a * b end,
  lt  = function(a, b) return a <  b and 1 or 0 end,
  le  = function(a, b) return a <= b and 1 or 0 end,
  eq  = function(a, b) return a == b and 1 or 0 end,
  ne  = function(a, b) return a ~= b and 1 or 0 end,
  div = function(a, b) return a / b end,
  mod = function(a, b) return a % b end,
}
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
  tag   = function(h, n) h.write(n[2], h.tag(h.read(n[3]))) end,
  -- memory: allocate n words, read and write word i of an object
  alloc = function(h, n) h.write(n[2], h.alloc(h.read(n[3]))) end,
  load  = function(h, n) h.write(n[2], h.load(h.read(n[3]), h.read(n[4]))) end,
  store = function(h, n) h.store(h.read(n[2]), h.read(n[3]), h.read(n[4])) end,
  -- a constant table: kget dst name i [j]  is  SHAPES[name][i][j]
  kget  = function(h, n) h.write(n[2], h.kget(n[3], h.read(n[4]), n[5] and h.read(n[5]))) end,
  -- the VM's pointers move at a boundary; room on a stack is a matter of the unit that uses it
  bump  = function(h, n) h.write(n[2], h.prim("add", h.read(n[2]), h.lit(n[3]))) end,
  ensure = function() end,
  -- the language level: arrays, tables with named fields, function references
  anew  = function(h, n) h.write(n[2], h.anew(h.read(n[3]))) end,                -- new array of n zeros
  alen  = function(h, n) h.write(n[2], h.alen(h.read(n[3]))) end,
  aget  = function(h, n) h.write(n[2], h.aget(h.read(n[3]), h.read(n[4]))) end,
  aset  = function(h, n) h.aset(h.read(n[2]), h.read(n[3]), h.read(n[4])) end,
  tnew     = function(h, n) h.write(n[2], h.tnew()) end,
  tmeta    = function(h, n) h.write(n[2], h.tmeta(h.read(n[3]))) end,
  tsetmeta = function(h, n) h.tsetmeta(h.read(n[2]), h.read(n[3])) end,
  tget     = function(h, n) h.write(n[2], h.tget(h.read(n[3]), n[4])) end,
  tset     = function(h, n) h.tset(h.read(n[2]), n[3], h.read(n[4])) end,
  fref     = function(h, n) h.write(n[2], h.fref(n[3])) end,
}

-- The variables a statement writes.
local WRITES_FIRST = { const = true, mov = true, kget = true, call = true, anew = true, alen = true,
  aget = true, alloc = true, load = true, tag = true, tnew = true, tmeta = true, tget = true, fref = true }
function hir.defs(st)
  local op = st[1]
  if op == "bin" then return { st[3] } end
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
function hir.temp() ntemps = ntemps + 1; return "t" .. ntemps end

---------------------------------------------------------------------------------------------------------
-- Cells: memory PE knows the address of
---------------------------------------------------------------------------------------------------------
-- A cell is a word at a base plus an offset, named:
--   L<k>          frame cell k: F + k, F as it was at the unit's entry
--   S<j>          data stack cell j: M + j, M as it was at the unit's entry (S-1 is the top)
--   O<n>:<k>      word k of fresh object n, an allocation PE follows
--   *<id>:<off>   a place: word `off` of the object that value <id> points to; `off` is a number, or
--                 @<id> for an index PE has a value for. Two such places may be the same word.
local CELL = { F = "L", M = "S" }
hir.BASE = { L = "F", S = "M0" }                 -- the pointer a frame or stack cell counts from

function hir.cell(base, off) return (CELL[base] or base .. ":") .. off end
function hir.cell_of(name)                       -- "L" or "S", and the offset; nil for anything else
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^([LS])(%-?%d+)$")
  if b then return b, tonumber(o) end
end
function hir.is_cell(name)                       -- a frame, stack or fresh object cell
  return hir.cell_of(name) ~= nil or (type(name) == "string" and name:match("^O%d+:") ~= nil)
end
function hir.place(id, off) return "*" .. id .. ":" .. off end
function hir.place_of(name)                      -- the base value and offset of a place
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^%*(.-):(.+)$")
  if b then return tonumber(b) or b, tonumber(o) or o end
end
function hir.index_of(off)                       -- the value id in an offset "@<id>"
  return type(off) == "string" and (tonumber(off:sub(2)) or off:sub(2)) or nil
end

return hir
