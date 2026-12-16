-- Compiling the program into an image, and loading it (docs/JIT.md § Compiling the program).
--
-- The image is the only artifact: versions, contexts, traces and native code are all derived at run
-- time from it and INTERP. It is the program's LIR as compact bytecode:
--
--   a symbol pool, the functions' names and parameter counts, then their code in order, each ended by
--   `end`.
--
-- Code is the LIR as bytes, its structure as markers: `if` .. `else` .. `end`, `loop` .. `end`,
-- `block` .. `end`; `break`/`cont` carry a depth, so there are no jump offsets and no CFG to recover.
-- An instruction is its opcode byte, then its operands:
--   low 6 bits  the operation
--   0x40        a `push` that is the variable's last read, a `pop` that only a return reaches, or a
--               destination local follows the operands
--   0x80        what is known of its operands' kinds follows
-- Operands are varints, zigzag for signed immediates, 8 bytes for a float. An instruction's address
-- (`ip`) is its position in the image.
local hir = require "hir"
local vm = require "vm"
local pe = require "pe"
local lower = require "lower"
local util = require "util"
local alu = require "alu"
local ffi = require "ffi"
local bit = require "bit"

local image = {}
local U64, I64 = ffi.typeof("uint64_t"), ffi.typeof("int64_t")
local double = ffi.new("double[1]")

-- The program as compiled: each function PE'd with static knowledge only, its parameters popped into
-- its frame, then its body lowered. `main` halts where the others return. Returns
-- { code = name -> LIR list, params = name -> parameter count }.
function image.compile(prog, order)
  local functions, params = {}, {}
  local function halts(list)
    for _, i in ipairs(list) do
      if i[1] == "ret" then i[1] = "halt" end
      for _, x in ipairs(i) do if type(x) == "table" and type(x[1]) == "table" then halts(x) end end
    end
  end
  for _, name in ipairs(order) do
    local f, loc, n = prog[name], {}, 0
    local body = pe.unit(pe.new_state(), f.body)
    local function slot(s)
      if not loc[s] then assert(n < vm.NLOC, name .. ": frame too big"); loc[s] = "L" .. n; n = n + 1 end
      return loc[s]
    end
    local list = {}
    for _, p in ipairs(f.params) do slot(p) end
    for j = #f.params, 1, -1 do list[#list + 1] = { "pop", slot(f.params[j]) } end
    list = util.cat(list, lower(body, slot))
    if name == "main" then halts(list) end
    functions[name], params[name] = list, #f.params
  end
  return { code = functions, params = params }
end

local OPS = { "pushl", "pushi", "pushf", "pushfn", "pop", "perm", "tag", "load", "store", "alloc", "anew",
  "alen", "aget", "aset", "tnew", "tget", "tset", "tmeta", "tsetmeta", "call", "tail", "ret", "halt",
  "if", "else", "end", "loop", "block", "break", "cont" }
for _, p in ipairs(util.sorted_keys(hir.PRIM)) do OPS[#OPS + 1] = "bin " .. p end
local OPCODE = {}
for k, name in ipairs(OPS) do OPCODE[name] = k - 1 end
assert(#OPS <= 0x40)

-- The image of a compiled program (image.compile), its functions in `order`.
function image.encode(compiled, order)
  local out = {}
  local function byte(b) out[#out + 1] = string.char(b) end
  local function uint(n)                         -- a Lua number, or a uint64
    if type(n) == "number" then
      while n >= 128 do byte(n % 128 + 128); n = math.floor(n / 128) end
      byte(n)
    else
      while n > 127 do byte(tonumber(bit.band(n, 0x7f)) + 128); n = U64(bit.rshift(n, 7)) end
      byte(tonumber(n))
    end
  end
  local function int(v)                          -- an INT, zigzag: the negative ones are odd
    local i = alu.i64(v)
    uint(U64(bit.bxor(bit.lshift(i, 1), bit.arshift(i, 63))))
  end
  local function str(s) uint(#s); out[#out + 1] = s end
  local function loc(x) local b, o = hir.cell_of(x); assert(b == "L", "not a local: " .. tostring(x)); uint(o) end
  local fnum = {}
  for k, name in ipairs(order) do fnum[name] = k - 1 end
  local names = hir.symbol_names()
  uint(#names); for _, s in ipairs(names) do str(s) end
  uint(#order); for _, name in ipairs(order) do str(name); uint(compiled.params[name]) end
  local function list(l)
    for _, i in ipairs(l) do
      local op, name = i[1], i[1]
      assert(not (i.live or i.after), "the image has no liveness annotations")
      if op == "push" then
        if i.symbol then name = "pushfn" elseif type(i[2]) == "string" then name = "pushl"
        elseif alu.kind(i[2]) == "float" then name = "pushf" else name = "pushi" end
      elseif op == "bin" then name = "bin " .. i[2] end
      byte(assert(OPCODE[name], name) + ((i.last or i.returned or i.to) and 0x40 or 0) + (i.inputs and 0x80 or 0))
      if name == "pushl" or name == "pop" then loc(i[2])
      elseif name == "pushi" then int(i[2])
      elseif name == "pushf" then double[0] = i[2].float; out[#out + 1] = ffi.string(double, 8)
      elseif name == "pushfn" or op == "call" or op == "tail" then uint(fnum[i[2]])
      elseif op == "perm" then for j = 2, 2 + i[2] do uint(i[j]) end
      elseif op == "tget" or op == "tset" then uint(i[2] - 1)
      elseif op == "break" or op == "cont" then uint(i[2]) end
      if i.to then loc(i.to) end
      if i.inputs then                           -- "@j" (a stack position) or a local, then a kind
        local keys = util.sorted_keys(i.inputs)
        uint(#keys)
        for _, s in ipairs(keys) do
          local j = s:match("^@(%d+)$")
          if j then uint(tonumber(j) * 2 + 1) else local _, o = hir.cell_of(s); uint(o * 2) end
          local kind = i.inputs[s]
          if kind.tag then uint(kind.tag * 2)
          else uint(#kind.not_tags * 2 + 1); for _, k in ipairs(kind.not_tags) do uint(k) end end
        end
      end
      if op == "if" then list(i[2]); byte(OPCODE["else"]); list(i[3]); byte(OPCODE["end"])
      elseif op == "loop" or op == "block" then list(i[2]); byte(OPCODE["end"]) end
    end
  end
  for _, name in ipairs(order) do list(compiled.code[name]); byte(OPCODE["end"]) end
  return table.concat(out)
end

-- Load an image: decode its code, give each instruction its address (`ip`) and successors (`next`, and
-- `other` for an `if`'s else arm), and resolve function references to entry addresses. Returns
-- { code = ip -> instruction, entry = name -> ip, functions = name -> instruction list,
--   params = name -> parameter count, order }.
function image.load(bytes)
  local pos = 1
  local function byte() local b = bytes:byte(pos); pos = pos + 1; return b end
  local function uint()
    local n, scale, b = 0, 1, nil
    repeat b = byte(); n = n + (b % 128) * scale; scale = scale * 128 until b < 128
    return n
  end
  local function int()                           -- the 64 bits of a zigzag INT
    local z, s, b = U64(0), 0, nil
    repeat b = byte(); z = U64(bit.bor(z, bit.lshift(U64(b % 128), s))); s = s + 7 until b < 128
    return alu.int(I64(bit.bxor(I64(bit.rshift(z, 1)), -I64(bit.band(z, 1)))))
  end
  local function str() local n = uint(); local s = bytes:sub(pos, pos + n - 1); pos = pos + n; return s end
  local function loc() return "L" .. uint() end
  local syms, names, params = {}, {}, {}
  for k = 1, uint() do syms[k] = hir.symbol(str()) end
  for k = 1, uint() do names[k] = str(); params[names[k]] = uint() end
  local code, entry, functions, refs = {}, {}, {}, {}
  local list
  local function body(closing)
    local l, mark = list()
    assert(mark == closing, "malformed image")
    return l
  end
  list = function()
    local l = {}
    while true do
      local ip, b = pos, byte()
      local name = assert(OPS[b % 64 + 1], "bad opcode")
      if name == "else" or name == "end" then return l, name end
      local flag, i = bit.band(b, 0x40) ~= 0, nil
      if name == "pushl" then i = { "push", loc() }; i.last = flag or nil
      elseif name == "pushi" then i = { "push", int() }
      elseif name == "pushf" then ffi.copy(double, bytes:sub(pos, pos + 7), 8); pos = pos + 8; i = { "push", alu.float(double[0]) }
      elseif name == "pushfn" then i = { "push", uint() }; i.symbol = true
      elseif name == "pop" then i = { "pop", loc() }; i.returned = flag or nil
      elseif name == "perm" then
        i = { "perm", uint() }
        for j = 3, 2 + i[2] do i[j] = uint() end
      elseif name:match("^bin ") then i = { "bin", name:sub(5) }
      elseif name == "tget" or name == "tset" then i = { name, syms[uint() + 1] }
      elseif name == "call" or name == "tail" then i = { name, uint() }; i.symbol = true
      elseif name == "break" or name == "cont" then i = { name, uint() }
      else i = { name } end
      if flag and name ~= "pushl" and name ~= "pop" then i.to = loc() end
      if bit.band(b, 0x80) ~= 0 then
        i.inputs = {}
        for _ = 1, uint() do
          local k = uint()
          local s = k % 2 == 1 and "@" .. (k - 1) / 2 or "L" .. k / 2
          local f = uint()
          if f % 2 == 0 then i.inputs[s] = { tag = f / 2 }
          else local no = {}; for q = 1, (f - 1) / 2 do no[q] = uint() end; i.inputs[s] = { not_tags = no } end
        end
      end
      if name == "if" then i[2] = body("else"); i[3] = body("end")
      elseif name == "loop" or name == "block" then i[2] = body("end") end
      i.ip, code[ip] = ip, i
      if i.symbol then refs[#refs + 1] = i end
      l[#l + 1] = i
    end
  end
  for _, name in ipairs(names) do entry[name] = pos; functions[name] = body("end") end
  assert(pos == #bytes + 1, "trailing bytes in image")
  for _, i in ipairs(refs) do i[2] = entry[names[i[2] + 1]] end
  -- Successors come from nesting.
  local function link(l, after, loops)
    local next_ip = after
    for j = #l, 1, -1 do
      local i = l[j]
      local op = i[1]
      i.next = next_ip
      if op == "if" then
        i.next, i.other = link(i[2], next_ip, loops), link(i[3], next_ip, loops)
      elseif op == "loop" or op == "block" then
        loops[#loops + 1] = { head = i.ip, after = next_ip }
        i.next = link(i[2], op == "loop" and i.ip or next_ip, loops)
        loops[#loops] = nil
      elseif op == "break" or op == "cont" then
        local target = loops[#loops - i[2]]
        i.next = op == "cont" and target.head or target.after
      end
      next_ip = i.ip
    end
    return next_ip
  end
  for _, name in ipairs(names) do link(functions[name], nil, {}) end
  return { code = code, entry = entry, functions = functions, params = params, order = names }
end

-- The program's liveness: ip -> the set of frame cells (by number) live there.
function image.liveness(code)
  local live = {}
  for ip in pairs(code) do live[ip] = 0 end
  local changed = true
  while changed do
    changed = false
    for ip, i in pairs(code) do
      local op, v = i[1], live[i.next] or 0
      if i.to then v = bit.band(v, bit.bnot(bit.lshift(1, tonumber(i.to:sub(2))))) end
      if op == "push" and type(i[2]) == "string" then v = bit.bor(v, bit.lshift(1, tonumber(i[2]:sub(2))))
      elseif op == "pop" then v = bit.band(v, bit.bnot(bit.lshift(1, tonumber(i[2]:sub(2)))))
      elseif op == "if" then v = bit.bor(v, live[i.other] or 0)
      elseif op == "tail" or op == "ret" or op == "halt" then v = 0 end
      if v ~= live[ip] then live[ip] = v; changed = true end
    end
  end
  local sets = {}
  for ip, m in pairs(live) do
    local s = {}
    for k = 0, vm.NLOC - 1 do if bit.band(m, bit.lshift(1, k)) ~= 0 then s[k] = true end end
    sets[ip] = s
  end
  return sets
end

return image
