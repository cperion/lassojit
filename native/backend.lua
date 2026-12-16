-- Copy-and-patch for the structured residual HIR (docs/JIT.md § The backends).
-- Each stencil is GCC's function body for one operation and one combination of operand kinds, plus
-- the list of its operand and continuation relocations (generate.lua, extract.lua).
--
-- require("native.backend")(dump) -> new(frame, fields, args) -> backend
--   new      starts a run: a native state with `frame` cells per frame, `fields` table slots, the
--            arguments in the first registers, and its code arena
--   backend.compile(bodies, destinations, exit_id, site) -> entries, sites, placed
--            lays out residual units in the arena. `destinations[id]` is the unit an exit jumps to
--            directly. An exit carrying a value returns to Lua with `exit_id(id)`; any other exit is a
--            jump to a stub that does, a *site*, until it is linked: sites[exit_id(id)] says where its
--            jump is. When `site` is the last code in the arena, the units are laid out over its
--            jump: they continue the code that jumped (`placed`). Returns each unit's offset.
--   backend.patch(site, offset)   links a site: its jump goes to `offset`, never to its stub again
--   backend.last(site)            whether the site's jump is the last code: its target can be placed
--   backend.flip(tail) -> sites   lays out an `if` again the other way round, when it is the last code
--                                 (nil otherwise): its arms swap, so the other arm's jump becomes the
--                                 last code. A site whose `if` ends in two arms going straight to sites
--                                 knows that `if` (site.flip). Returns the arms' new sites.
--   backend.redirect(from, to)    code reaching `from` goes to `to`: the code falling into an entry
--                                 replaced by a fused one
--   backend.enter(offset)         runs from `offset` to the next exit: its id and value
local hir = require "hir"
local alu = require "alu"

return function(dump)
local native = require "native.runtime"          -- the C runtime and the stencils
local stencils = native.stencils

-- The code arena: one mapping, so that every jump fits a rel32. Main code grows from its start, cold
-- code (slow paths and the stubs of exits not linked yet) from its middle, out of the way of main code.
local CODE = 1 << 28
local COLD = CODE // 2

-- A site is a `jmp rel32`: the jump stencil is exactly that.
local JMP = stencils.jump
assert(#JMP[1] == 5 and JMP[1]:byte(1) == 0xe9 and #JMP == 2 and JMP[2][1] == 1 and JMP[2][2] == "TARGET",
       "the jump stencil is not a jmp rel32")

return function(frame, fields, args)
  local state = native.new(frame, fields, args, CODE)
  -- Scratch storage is shared across units: no temporary is live across a
  -- version exit. Constants never alias it.
  local scratch, literals = {}, {}
  local function literal(n)
    local key = alu.lit(n)
    if not literals[key] then literals[key] = native.slot(state, n) end
    return literals[key]
  end
  local ends = { main = 0, cold = COLD }         -- where the next code goes
  local backend = {}

  -- Can code be laid out over the site's jump? Only when that jump is the last code, and is not the
  -- first code of its unit: two units never start at the same place.
  local function last(site) return site.finish == ends.main and site.insn ~= site.unit.pc end

  -- `names`: the scratch slots and unit of the code being laid out again (backend.flip), else nil.
  local function compile(bodies, destinations, exit_id, site, names)
    local placed = site ~= nil and last(site)
    if placed then ends.main = site.insn end
    local main = { chunks = {}, start = ends.main, pc = ends.main }
    local cold = { chunks = {}, start = ends.cold, pc = ends.cold }
    local out = main
    local labels, bound = {}, {}
    for i in ipairs(bodies) do labels[i] = {} end
    local slots, used = names and names.slots or {}, names and names.used or 0
    -- A cell of the frame or of the data stack is addressed from F or M; literals and residual
    -- temporaries are global cells.
    local function operand(x)
      if alu.is(x) then return "g", literal(x) end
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

    local fixups, slow, stubs, sites, last_site = {}, {}, {}, {}, nil
    local unit = names and names.unit            -- the label of the unit being laid out
    local function bind(label) label.pc = out.pc; bound[#bound+1] = label end
    -- Copy a stencil at the end of the current stream; returns its offset in the arena.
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
      local bytes, start, at, chunks = template[1], 0, out.pc, out.chunks
      if dump then
        print(("  %08x  %-14s %s %s %s %s"):format(at,name,d or "",a or "",b or "",id or ""))
      end
      for i = 2, #template do
        local pos, key, add = table.unpack(template[i])
        chunks[#chunks+1] = bytes:sub(start+1, pos)
        if key == "TARGET" then
          if not target then
            target = {}
            local next = { pc = at+#bytes }
            bound[#bound+1] = next
            slow[#slow+1] = { label=target, next=next, op="slow"..op, d=d, a=a, b=b }
          end
          fixups[#fixups+1] = { chunks, #chunks+1, target, at+pos-add }
          chunks[#chunks+1] = ""
        else
          local value = key == "NEXT" and (#bytes-pos) or assert(values[key], key)
          chunks[#chunks+1] = string.pack("<i4", value+add)
        end
        start = pos+4
      end
      chunks[#chunks+1] = bytes:sub(start+1)
      out.pc = at + #bytes
      return at
    end
    local function jump(label) return emit("jump", nil, nil, nil, nil, label) end
    local loops = {}
    -- an operand PE has proven an integer
    local function int(st, x)
      if alu.is(x) then return alu.kind(x) == "int" end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and f.tag == hir.INT
    end
    -- An arm that goes straight to a site: plain moves, then a static exit to another unit.
    local STRAIGHT = { mov = true, const = true, bump = true, ensure = true, alloc = true, store = true }
    local function straight(arm)
      local last = arm[#arm]
      if not (last and last[1] == "exit" and last[3] == nil and not destinations[last[2]]) then return false end
      for k = 1, #arm - 1 do if not STRAIGHT[arm[k][1]] then return false end end
      return true
    end
    local gen
    local asides = {}                            -- arms laid out in cold code: { label, arm, tail }
    -- `if c then A else B` falls into A and branches to B. A tail, an `if` whose arms both go straight
    -- to sites, keeps one arm inline, last, so that its target can be compiled where its jump is, and
    -- the other aside in cold code: the then arm, or the else arm once flipped (backend.flip).
    local function branch(st)
      local test = int(st, st[2]) and "branchi" or "branch"
      if out == main and straight(st[3]) and straight(st[4]) then
        local inline, aside = st[3], st[4]
        if st.flipped then inline, aside, test = st[4], st[3], test .. "t" end
        local other = {}
        local at = emit(test, nil, st[2], nil, nil, other)
        assert(gen(inline))
        local tail = { start = at, finish = out.pc, st = st, ids = { [inline[#inline][2]] = last_site },
                       slots = slots, used = used, unit = unit }
        sites[last_site].flip = tail
        asides[#asides+1] = { label = other, arm = aside, tail = tail }
        return true
      end
      local other, join = {}, {}
      emit(test, nil, st[2], nil, nil, other)
      local yes = gen(st[3]); if not yes then jump(join) end
      bind(other); local no = gen(st[4]); bind(join)
      return yes and no
    end
    gen = function(body)
      for _, st in ipairs(body) do
        local op = st[1]
        if op == "bin" then emit(st[2], st[3], st[4], st[5])
        elseif op == "mov" or op == "const" then emit("mov", st[2], st[3])
        elseif op == "tag" or op == "alloc" or op == "load" or op == "store" then
          emit(op, st[2], st[3], st[4])
        elseif op == "bump" or op == "ensure" then emit(op .. st[2], nil, nil, nil, st[3] * 8)
        elseif op == "if" then
          if branch(st) then return true end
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
          elseif st[3] ~= nil then emit("exit", nil, st[3], nil, exit_id(st[2]))
          else                                   -- a site: a jump to its stub, until it is linked
            local id, stub = exit_id(st[2]), {}
            stubs[#stubs+1] = { label = stub, id = id }
            local at = jump(stub)
            sites[id] = { insn = at, at = at+1, finish = out.pc, unit = unit }
            last_site = id
          end
          return true
        elseif op == "halt" then emit("exit", nil, st[2], nil, 0); return true
        else error("no stencil for " .. op) end
      end
      return false
    end

    for i, body in ipairs(bodies) do
      bind(labels[i])
      if not names then unit = labels[i] end
      if dump then print(("  %08x  member %d:"):format(out.pc, i)) end
      assert(gen(body), "version falls through")
    end
    out = cold
    for _, a in ipairs(asides) do
      bind(a.label)
      unit = a.tail.unit
      assert(gen(a.arm))
      a.tail.ids[a.arm[#a.arm][2]] = last_site
      sites[last_site].flip = a.tail
    end
    for _, edge in ipairs(slow) do
      bind(edge.label)
      emit(edge.op, edge.d, edge.a, edge.b)
      jump(edge.next)
    end
    for _, stub in ipairs(stubs) do
      bind(stub.label)
      emit("exit", nil, 0, nil, stub.id)
    end
    for _, fix in ipairs(fixups) do
      local chunks, index, label, base = table.unpack(fix)
      assert(label.pc, "unbound continuation")
      chunks[index] = string.pack("<i4", label.pc-base)
    end
    -- An entry may be redirected (backend.redirect): nothing jumps into its first five bytes.
    local entries = {}
    for i, label in ipairs(labels) do
      entries[i] = label.pc
      for _, l in ipairs(bound) do assert(not (l.pc > label.pc and l.pc < label.pc+5), "a label inside an entry's jump") end
    end
    assert(main.pc <= COLD and cold.pc <= CODE, "code arena full")
    native.write(state, main.start, table.concat(main.chunks))
    native.write(state, cold.start, table.concat(cold.chunks))
    ends.main, ends.cold = main.pc, cold.pc
    if dump then print(("-- %d native bytes, %d scratch slots%s"):format(main.pc-main.start, used, placed and ", placed" or "")) end
    return entries, sites, placed
  end

  function backend.compile(bodies, destinations, exit_id, site) return compile(bodies, destinations, exit_id, site) end
  function backend.patch(site, offset)
    native.write(state, site.at, string.pack("<i4", offset-(site.at+4)))
  end
  backend.last = last
  function backend.flip(tail)
    if tail.finish ~= ends.main then return nil end
    ends.main = tail.start
    local st = tail.st
    local flipped = { "if", st[2], st[3], st[4], after = st.after, inputs = st.inputs, flipped = not st.flipped }
    if dump then print("-- flipped:") end
    local _, sites = compile({ { flipped } }, {}, function(id) return tail.ids[id] end, nil, tail)
    return sites
  end
  function backend.redirect(from, to)
    native.write(state, from, "\xe9" .. string.pack("<i4", to-(from+5)))
  end
  function backend.enter(offset) return native.enter(state, offset) end
  return backend
end
end
