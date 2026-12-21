-- Compiling the program into an image, and loading it (docs/JIT.md § Compiling the program).
--
-- The image is the only artifact: versions, contexts, traces and native code are all derived at run
-- time from it and INTERP. It is the program's LIR as compact bytecode:
--
--   a symbol pool, the functions' names, parameter and local counts, then their code in order, each ended by
--   `end`.
--
-- Code is the LIR as bytes, its structure as markers: `if` .. `else` .. `end`, `loop` .. `end`,
-- `block` .. `end`; `break`/`cont` carry a depth, so there are no jump offsets and no CFG to recover.
-- `frame` and `loop` carry a count and (local, register) pairs. Local slots
-- not in the bank are frame-resident. An instruction is its opcode, then its operands:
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
local expand = require "expand"
local escape = require "escape"
local memory = require "memory"

local image = {}

-- The program as compiled: each function PE'd with static knowledge only, then its body lowered, after
-- a `frame` that makes room for its locals past the arguments. `main` halts where the others return.
-- Returns { code = name -> LIR list, params = name -> parameter count, locals = name -> local count }.
function image.compile(prog, order)
  local functions, params, locals = {}, {}, {}
  local function halts(list)
    for _, i in ipairs(list) do
      if i[1] == "ret" then i[1] = "halt" end
      for _, x in ipairs(i) do if type(x) == "table" and type(x[1]) == "table" then halts(x) end end
    end
  end
  -- `main` has no caller to return to: a tail call out of it is a call, then the end of the program.
  local function calls(list)
    local out = {}
    for _, st in ipairs(list) do
      if st[1] == "tail" or st[1] == "taili" then
        local t = hir.temp()
        out[#out + 1] = { st[1] == "tail" and "call" or "calli", t, st[2], st[3] }
        out[#out + 1] = { "ret", t }
      else
        local c = st
        if st[1] == "if" or st[1] == "loop" or st[1] == "block" then
          c = {}
          for k, v in pairs(st) do c[k] = v end
          if st[1] == "if" then c[3], c[4] = calls(st[3]), calls(st[4]) else c[2] = calls(st[2]) end
        end
        out[#out + 1] = c
      end
    end
    return out
  end
  local expanded = {}
  for _, name in ipairs(order) do
    local b = prog[name].expanded and prog[name].body or expand.list(prog[name].body)
    if name == "main" then b = calls(b) end
    expanded[name] = b
  end
  escape.analyze(expanded, prog, order)
  for _, name in ipairs(order) do
    local f, loc, n = prog[name], {}, 0
    local body = pe.unit(pe.new_state(true), expanded[name])
    local function slot(s)
      if not loc[s] then loc[s] = "L" .. n; n = n + 1 end
      return loc[s]
    end
    -- the arguments are the first locals; the others start as zeros
    for _, p in ipairs(f.params) do slot(p) end
    local list = lower.code(body, slot, f.params)
    table.insert(list, 1, { "frame", n - #f.params, bank = list.bank })
    if name == "main" then halts(list) end
    functions[name], params[name], locals[name] = list, #f.params, n
  end
  return { code = functions, params = params, locals = locals }
end

local BIN_OPS = util.sorted_keys(hir.PRIM)
local UN_OPS = util.sorted_keys(hir.UN)
local KGET_OPS = { "slots", "count", "fkind", "slot_sym", "successor", "successor_i", "successor_f", "successor_g", "widen", "ast" }
local BIN_ID, UN_ID, KGET_ID = {}, {}, {}
for k, p in ipairs(BIN_OPS) do BIN_ID[p] = k - 1 end
for k, p in ipairs(UN_OPS) do UN_ID[p] = k - 1 end
for k, p in ipairs(KGET_OPS) do KGET_ID[p] = k - 1 end
assert(#BIN_OPS <= 256 and #UN_OPS <= 256 and #KGET_OPS <= 256)

local OPS = { "pushl", "pushi", "pushf", "pushfn", "pushnil", "pushb", "pop", "perm", "tag", "load", "loadk", "store",
  "alloc", "promote", "kget", "bin", "un", "call", "calli", "mcall", "mcalli", "mret", "tail", "taili", "ret", "halt",
  "if", "else", "end", "loop", "block", "break", "cont", "frame", "ffi", "ralloc", "rload", "rstore", "addr",
  "smark", "sreset", "cstr", "promotev", "throw", "pcall", "pcalli" }
local OPCODE = {}
for k, name in ipairs(OPS) do OPCODE[name] = k - 1 end
assert(#OPS <= 0x40)

-- The image of a compiled program (image.compile), its functions in `order`.
function image.encode(compiled, order)
  local out = {}
  local floor = math.floor
  local function byte(b) out[#out + 1] = string.char(b) end
  local function uint(n)
    while n >= 128 do byte((n % 128) + 128); n = floor(n / 128) end
    byte(n)
  end
  local function int(n) uint(n < 0 and -2 * n - 1 or 2 * n) end
  local function str(s) uint(#s); out[#out + 1] = s end
  local function loc(x) uint(assert(memory.slot(x), "not a local: " .. tostring(x))) end
  local fnum = {}
  for k, name in ipairs(order) do fnum[name] = k - 1 end
  local names = hir.symbol_names()
  uint(#names); for _, s in ipairs(names) do str(s) end
  uint(#order)
  for _, name in ipairs(order) do str(name); uint(compiled.params[name]); uint(compiled.locals[name]) end
  local function list(l)
    for _, i in ipairs(l) do
      local op, name = i[1], i[1]
      assert(not (i.live or i.after), "the image has no liveness annotations")
      if op == "push" then
        if i.symbol then name = "pushfn"
        elseif type(i[2]) == "string" then name = "pushl"
        else
          local k = alu.kind(i[2])
          if k == "float" then name = "pushf"
          elseif k == "nil" then name = "pushnil"
          elseif k == "bool" then name = "pushb"
          else name = "pushi" end
        end
      end
      byte(assert(OPCODE[name], name) + ((i.last or i.to) and 0x40 or 0) + (i.inputs and 0x80 or 0))
      if name == "pushl" or name == "pop" then loc(i[2])
      elseif name == "pushi" then int(i[2])
      elseif name == "pushf" then out[#out + 1] = alu.pack(i[2].float)
      elseif name == "pushb" then byte(i[2].bool and 1 or 0)
      elseif name == "pushfn" then uint(fnum[i[2]])
      elseif op == "bin" then byte(assert(BIN_ID[i[2]], i[2]))
      elseif op == "un" then byte(assert(UN_ID[i[2]], i[2]))
      elseif op == "kget" then byte(assert(KGET_ID[i[2]], i[2]))
      elseif op == "call" or op == "tail" then uint(fnum[i[2]]); byte(i.dest or 0)
      elseif op == "mcall" or op == "mcalli" or op == "pcall" or op == "pcalli" then
        if op == "mcall" or op == "pcall" then uint(fnum[i[2]]); byte(i.dest or 0) else uint(i[2]) end
        uint(i.nret and (tonumber(i.nret:sub(2)) + 1) or 0)
        byte(#i.rets)
        for _, r in ipairs(i.rets) do loc(r) end
      elseif op == "mret" then byte(i[2])
      elseif op == "loadk" then byte(i[2])
      elseif op == "alloc" or op == "ralloc" then byte(i[2] or 0)
      elseif op == "perm" then for j = 2, 2 + i[2] do uint(i[j]) end
      elseif op == "promote" then int(i[2])
      elseif op == "frame" or op == "calli" or op == "taili" then uint(i[2])
      elseif op == "ffi" then str(i[2]); str(i[3])          -- C names, types and strings: as text
      elseif op == "rload" or op == "rstore" then str(i[2])
      elseif op == "cstr" then str(i[2])
      elseif op == "break" or op == "cont" then uint(i[2]) end
      if i.to then loc(i.to) end
      if op == "frame" then
        local names = util.sorted_keys(i.bank)
        uint(#names)
        for _, s in ipairs(names) do loc(s); byte(i.bank[s]) end
      end
      if i.inputs then                           -- "@j" (a stack position) or a local, then a kind
        local keys = util.sorted_keys(i.inputs)
        uint(#keys)
        for _, s in ipairs(keys) do
          local j = s:match("^@(%d+)$")
          if j then uint(2 * tonumber(j) + 1) else uint(2 * memory.slot(s)) end
          local kind = i.inputs[s]
          if kind.tag then uint(2 * kind.tag)
          else uint(2 * #kind.not_tags + 1); for _, k in ipairs(kind.not_tags) do uint(k) end end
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
--   params = name -> parameter count, locals = name -> local count, order }.
function image.load(bytes)
  local pos = 1
  local floor = math.floor
  local function byte() local b = bytes:byte(pos); pos = pos + 1; return b end
  local function uint()
    local n, scale, b = 0, 1, nil
    repeat b = byte(); n = n + (b % 128) * scale; scale = scale * 128 until b < 128
    return n
  end
  local function int() local z = uint(); return z % 2 == 0 and floor(z / 2) or -floor((z + 1) / 2) end
  local function str() local n = uint(); local s = bytes:sub(pos, pos + n - 1); pos = pos + n; return s end
  local function loc() return "L" .. uint() end
  local syms, names, params, locals = {}, {}, {}, {}
  for k = 1, uint() do syms[k] = hir.symbol(str()) end
  for k = 1, uint() do names[k] = str(); params[names[k]] = uint(); locals[names[k]] = uint() end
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
      local name = assert(OPS[(b % 64) + 1], "bad opcode")
      if name == "else" or name == "end" then return l, name end
      local flag, i = floor(b / 64) % 2 == 1, nil
      if name == "pushl" then i = { "push", loc() }; i.last = flag or nil
      elseif name == "pushi" then i = { "push", int() }
      elseif name == "pushf" then i = { "push", alu.float(alu.unpack(bytes:sub(pos, pos + 7))) }; pos = pos + 8
      elseif name == "pushnil" then i = { "push", alu.NIL }
      elseif name == "pushb" then i = { "push", byte() ~= 0 and alu.TRUE or alu.FALSE }
      elseif name == "pushfn" then i = { "push", uint() }; i.symbol = true
      elseif name == "pop" then i = { "pop", loc() }
      elseif name == "perm" then
        i = { "perm", uint() }
        for j = 3, 2 + i[2] do i[j] = uint() end
      elseif name == "bin" then i = { "bin", assert(BIN_OPS[byte() + 1], "bad bin subop") }
      elseif name == "un" then i = { "un", assert(UN_OPS[byte() + 1], "bad un subop") }
      elseif name == "kget" then i = { "kget", assert(KGET_OPS[byte() + 1], "bad kget subop") }
      elseif name == "promote" then i = { name, int() }
      elseif name == "frame" or name == "calli" or name == "taili" then i = { name, uint() }
      elseif name == "ffi" then i = { name, str(), str() }
      elseif name == "rload" or name == "rstore" then i = { name, str() }
      elseif name == "cstr" then i = { name, str() }
      elseif name == "call" or name == "tail" then i = { name, uint() }; i.symbol = true; i.dest = byte()
      elseif name == "mcall" or name == "mcalli" or name == "pcall" or name == "pcalli" then
        local is_pcall = name == "pcall" or name == "pcalli"
        local base_op = is_pcall and (name == "pcall" and "mcall" or "mcalli") or name
        i = { base_op, uint() }
        if base_op == "mcall" then i.symbol = true; i.dest = byte() end
        if is_pcall then i.pcall = true end
        local nr = uint()
        i.nret = nr > 0 and ("L" .. (nr - 1)) or nil
        local k = byte()
        i.rets = {}
        for j = 1, k do i.rets[j] = loc() end
      elseif name == "mret" then i = { name, byte() }
      elseif name == "loadk" then i = { name, byte() }
      elseif name == "alloc" or name == "ralloc" then i = { name, byte() }
      elseif name == "break" or name == "cont" then i = { name, uint() }
      else i = { name } end
      if flag and name ~= "pushl" and name ~= "pop" then i.to = loc() end
      if name == "frame" then
        i.bank = {}
        for _ = 1, uint() do local s = loc(); i.bank[s] = byte() end
      end
      if b >= 128 then
        i.inputs = {}
        for _ = 1, uint() do
          local k = uint()
          local s = (k % 2 == 1 and "@" or "L") .. floor(k / 2)
          local f = uint()
          if f % 2 == 0 then i.inputs[s] = { tag = floor(f / 2) }
          else local no = {}; for q = 1, floor(f / 2) do no[q] = uint() end; i.inputs[s] = { not_tags = no } end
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
  return { code = code, entry = entry, functions = functions, params = params, locals = locals,
           order = names, live = image.liveness(code) }
end

-- The program's liveness: ip -> the set of locals (by slot) live there.
-- A read makes its slot live backwards up to each definition. The live set
-- doubles as the visited set: each (instruction, slot) propagates only once.
function image.liveness(code)
  local live, pred, writes = {}, {}, {}
  for ip in pairs(code) do live[ip], pred[ip] = {}, {} end
  for ip, i in pairs(code) do
    local op = i[1]
    local dst = i.to or op == "pop" and i[2]
    if dst then writes[ip] = tonumber(dst:sub(2))
    elseif op == "mcall" or op == "mcalli" then
      local ws = {}
      if i.nret then ws[tonumber(i.nret:sub(2))] = true end
      for _, r in ipairs(i.rets) do ws[tonumber(r:sub(2))] = true end
      writes[ip] = ws
    end
    if i.next and op ~= "tail" and op ~= "taili" and op ~= "ret" and op ~= "mret" and op ~= "halt" and op ~= "throw" then
      local p = pred[i.next]
      p[#p + 1] = ip
    end
    if i.other then
      local p = pred[i.other]
      p[#p + 1] = ip
    end
  end
  local work = {}
  for ip, i in pairs(code) do
    if i[1] == "push" and type(i[2]) == "string" then
      local k = tonumber(i[2]:sub(2))
      if not live[ip][k] then
        live[ip][k], work[1] = true, ip
        while #work > 0 do
          local at = table.remove(work)
          for _, p in ipairs(pred[at]) do
            local wp = writes[p]
            local kills = type(wp) == "table" and wp[k] or wp == k
            if not kills and not live[p][k] then
              live[p][k], work[#work + 1] = true, p
            end
          end
        end
      end
    end
  end
  return live
end

return image
