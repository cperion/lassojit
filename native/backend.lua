-- Copy-and-patch for the structured residual HIR (docs/architecture/JIT.md § The backends).
-- Each stencil is GCC's function body for one operation and one combination of operand kinds, plus
-- the list of its operand and continuation relocations (generate.lua, extract.lua).
--
-- require("native.backend")(dump) -> new(frame, fields, args) -> compile(bodies, destinations)
--   new      starts a run: a native state with `frame` cells per frame, `fields` table slots, and the
--            arguments in the first registers
--   compile  lays out residual units in one native image; `destinations[id]` is the unit an exit jumps
--            to directly (any other exit returns to Lua). Returns one callable entry per unit.
local hir = require "hir"

return function(dump)
local runtime = require "native.runtime"         -- the C runtime and the stencils
local native, stencils = runtime.lib, runtime.stencils

return function(frame, fields, args)
  local state = native.new(frame, fields, table.unpack(args))
  -- Scratch storage is shared across units: no temporary is live across a
  -- version exit. Constants never alias it.
  local scratch, literals = {}, {}
  local function literal(n)
    local key = math.type(n) == "integer" and string.pack("bi8", 0, n) or string.pack("bd", 1, n)
    if not literals[key] then literals[key] = native.slot(state, n) end
    return literals[key]
  end

  return function(bodies, destinations)
    local labels = {}
    for i in ipairs(bodies) do labels[i] = {} end
    local slots, used = {}, 0
    -- A cell of the frame or of the data stack is addressed from F or M; literals and residual
    -- temporaries are global cells.
    local function operand(x)
      if type(x) == "number" then return "g", literal(x) end
      local reg = x:match("^r([0-2])$")
      if reg then return reg end
      local loc = x:match("^L(%-?%d+)$")
      if loc then return "m", tonumber(loc) * 8 end
      local cell = x:match("^S(%-?%d+)$")
      if cell then return "s", tonumber(cell) * 8 end
      if not slots[x] then
        used = used + 1
        if not scratch[used] then scratch[used] = native.slot(state) end
        slots[x] = scratch[used]
      end
      return "g", slots[x]
    end

    local chunks, fixups, cold, pc = {}, {}, {}, 0
    local function bind(label) label.pc = pc end
    local function emit(op, d, a, b, id, target)
      local suffix, values = "", { ID = id }
      local function arg(key, x)
        if x == nil then return end
        local mode, offset = operand(x)
        suffix = suffix .. mode; values[key] = offset
      end
      arg("D", d); arg("A", a); arg("B", b)
      local name = op .. suffix
      local template = assert(stencils[name], name)
      local bytes, start = template[1], 0
      if dump then
        print(("  %08x  %-14s %s %s %s %s"):format(pc,name,d or "",a or "",b or "",id or ""))
      end
      for i = 2, #template do
        local pos, key, add = table.unpack(template[i])
        chunks[#chunks+1] = bytes:sub(start+1, pos)
        if key == "TARGET" then
          if not target then
            target = {}
            cold[#cold+1] = { label=target, next={pc=pc+#bytes}, op="slow"..op, d=d, a=a, b=b }
          end
          fixups[#fixups+1] = { #chunks+1, target, pc+pos-add }
          chunks[#chunks+1] = ""
        else
          local value = key == "NEXT" and (#bytes-pos) or assert(values[key], key)
          chunks[#chunks+1] = string.pack("<i4", value+add)
        end
        start = pos+4
      end
      chunks[#chunks+1] = bytes:sub(start+1)
      pc = pc + #bytes
    end
    local function jump(label) emit("jump", nil, nil, nil, nil, label) end
    local loops = {}
    -- an operand PE has proven an integer
    local function int(st, x)
      if type(x) == "number" then return math.type(x) == "integer" end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and f.tag == hir.INT
    end
    local function gen(body)
      for _, st in ipairs(body) do
        local op = st[1]
        if op == "bin" then emit(st[2], st[3], st[4], st[5])
        elseif op == "mov" or op == "const" then emit("mov", st[2], st[3])
        elseif op == "tag" or op == "alloc" or op == "load" or op == "store" then
          emit(op, st[2], st[3], st[4])
        elseif op == "bump" or op == "ensure" then emit(op .. st[2], nil, nil, nil, st[3] * 8)
        elseif op == "if" then
          local other, join = {}, {}
          emit(int(st, st[2]) and "branchi" or "branch", nil, st[2], nil, nil, other)
          local yes = gen(st[3]); if not yes then jump(join) end
          bind(other); local no = gen(st[4]); bind(join)
          if yes and no then return true end
        elseif op == "loop" or op == "block" then
          local scope = { head = {}, after = {} }
          loops[#loops+1] = scope; bind(scope.head)
          local terminal = gen(st[2])
          if not terminal and op == "loop" then jump(scope.head) end
          bind(scope.after); loops[#loops] = nil
          if (terminal or op == "loop") and not scope.broken then return true end
        elseif op == "cont" or op == "break" then
          local scope = assert(loops[#loops-st[2]])
          if op == "break" then scope.broken = true; jump(scope.after) else jump(scope.head) end
          return true
        elseif op == "exit" then
          local index = destinations[st[2]]
          if index then jump(labels[index])
          else emit("exit", nil, st[3] or 0, nil, st[2]) end
          return true
        elseif op == "halt" then emit("exit", nil, st[2], nil, 0); return true
        else error("no stencil for " .. op) end
      end
      return false
    end

    for i, body in ipairs(bodies) do
      bind(labels[i])
      if dump then print(("  %08x  member %d:"):format(pc, i)) end
      assert(gen(body), "version falls through")
    end
    for _, edge in ipairs(cold) do
      bind(edge.label)
      emit(edge.op, edge.d, edge.a, edge.b)
      jump(edge.next)
    end
    for _, fix in ipairs(fixups) do
      local index, label, base = table.unpack(fix)
      assert(label.pc and label.pc < pc, "unbound continuation")
      chunks[index] = string.pack("<i4", label.pc-base)
    end
    local bytes = table.concat(chunks)
    assert(#bytes == pc)
    if dump then print(("-- %d native bytes, %d scratch slots"):format(pc,used)) end
    local image, entries = native.link(state, bytes), {}
    for i, label in ipairs(labels) do entries[i] = native.entry(image, label.pc) end
    return entries
  end
end
end
