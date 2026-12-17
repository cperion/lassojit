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
local bit = require "bit"
local hir = require "hir"
local alu = require "alu"

-- A signed 32-bit integer as its four bytes, little-endian.
local function i4(n)
  assert(n >= -2^31 and n < 2^31 and n % 1 == 0, "not a 32-bit integer")
  return string.char(bit.band(n, 255), bit.band(bit.rshift(n, 8), 255), bit.band(bit.rshift(n, 16), 255),
                     bit.band(bit.rshift(n, 24), 255))
end
local vm = require "vm"

local NFREGS = 8                                 -- float registers: native/abi.h, native/generate.lua

return function(dump)
local native = require "native.runtime"          -- the C runtime and the stencils
local stencils = native.stencils
assert(native.nregs == vm.NREGS and stencils["mov" .. (vm.NREGS - 1) .. "0"],
       "the native register bank (abi.h, generate.lua) is not vm.NREGS")
assert(stencils["fadd" .. (NFREGS - 1) .. "00"] and not stencils["fadd" .. NFREGS .. "00"],
       "the native float registers (abi.h, generate.lua) are not NFREGS")

-- The code arena: one mapping, so that every jump fits a rel32. Main code grows from its start, cold
-- code (the arms laid aside and the stubs of exits not linked yet) from its middle, out of the way of main code.
local CODE = 2 ^ 28
local COLD = CODE / 2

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
  -- The FFI's staging area: 6 int64 and 8 double arguments, in consecutive global cells (generate.lua).
  local staging = native.slot(state)
  for k = 1, 13 do assert(native.slot(state) == staging + 8 * k, "the staging area is not contiguous") end
  -- the stencils' C scalar for a C type (generate.lua)
  local function scalar(t) return t == "ptr" and "i64" or t == "cstr" and "i64" or t == "bool" and "u8" or t end
  local functions = {}                           -- a C function's name -> the global cell of its address
  local function cfunction(name)
    if not functions[name] then
      functions[name] = literal(alu.int(assert(native.symbol(name), "no C function " .. name)))
    end
    return functions[name]
  end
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
    -- A cell of the return stack or of the data stack is addressed from F or M; literals and residual
    -- temporaries are global cells.
    local function operand(x)
      if alu.is(x) then return "g", literal(x) end
      local k = x:match("^~(%d+)$")               -- a cell of the FFI's staging area
      if k then return "g", staging + 8 * tonumber(k) end
      local reg = x:match("^r(%d)$") or x:match("^xmm(%d)$")
      if reg then return reg end
      local loc = x:match("^R(%-?%d+)$")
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

    local fixups, stubs, sites, last_site = {}, {}, {}, nil
    local unit = names and names.unit            -- the label of the unit being laid out
    local function bind(label) label.pc = out.pc; bound[#bound+1] = label end
    -- Copy a stencil at the end of the current stream; returns its offset in the arena.
    -- `holes`: hole values that are not operands (the FFI's A and B)
    local function emit(op, d, a, b, id, target, holes)
      local suffix, values = "", { ID = id }
      for k, v in pairs(holes or {}) do values[k] = v end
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
        local pos, key, add = unpack(template[i])
        chunks[#chunks+1] = bytes:sub(start+1, pos)
        if key == "TARGET" then
          assert(target, name .. ": a continuation with nowhere to go")
          fixups[#fixups+1] = { chunks, #chunks+1, target, at+pos-add }
          chunks[#chunks+1] = ""
        else
          local value = key == "NEXT" and (#bytes-pos) or assert(values[key], key)
          chunks[#chunks+1] = i4(value+add)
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

    -- Unboxed floats. Arithmetic and comparisons on proven numbers, one of them a float, run on float
    -- registers xmm0 .. xmm7. A word location may have a shadow there: its value as a double, read by
    -- the next float operation without converting it again. A dirty shadow is newer than its word: the
    -- word is written only when something reads it as a word, and at every point control joins or
    -- leaves straight-line code, where all shadows are forgotten. So no unit ever starts or ends with one.
    local shadow, dirty, owner, turn = {}, {}, {}, 0   -- location -> register; register -> location
    local function box(loc)
      if dirty[loc] then emit("box", loc, "xmm" .. shadow[loc]); dirty[loc] = nil end
    end
    local function forget(loc)
      local k = shadow[loc]
      if k then shadow[loc], dirty[loc], owner[k] = nil, nil, nil end
    end
    local function settle()                      -- every word written, every shadow forgotten
      local locs = {}
      for loc in pairs(shadow) do locs[#locs + 1] = loc end
      table.sort(locs)
      for _, loc in ipairs(locs) do box(loc); forget(loc) end
    end
    local function free_register(busy)
      for k = 0, NFREGS - 1 do if not owner[k] and not busy[k] then return k end end
      for _ = 1, NFREGS do                       -- else the next one in turn
        local k = turn
        turn = (turn + 1) % NFREGS
        if not busy[k] then
          local loc = owner[k]
          if loc ~= true then box(loc); forget(loc) end
          owner[k] = nil
          return k
        end
      end
      error("no float register left")
    end
    -- The float register holding operand x as a double.
    local function fvalue(x, busy)
      if not alu.is(x) and shadow[x] then return shadow[x] end
      local k = free_register(busy)
      emit("unbox", "xmm" .. k, x)
      if alu.is(x) then owner[k] = true          -- a constant: free again after the operation
      else shadow[x], owner[k] = k, x end
      return k
    end
    local function number(st, x)
      if alu.is(x) then return alu.kind(x) ~= nil end
      if shadow[x] then return true end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and (f.tag == hir.INT or f.tag == hir.FLOAT)
    end
    local function float(st, x)
      if alu.is(x) then return alu.kind(x) == "float" end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and f.tag == hir.FLOAT
    end
    -- Not a number: an operand PE knows is neither an int nor a float.
    local function other(st, x)
      if alu.is(x) then return false end
      local f = st.inputs and st.inputs[x]
      if not f then return false end
      if f.tag then return f.tag ~= hir.INT and f.tag ~= hir.FLOAT end
      local no = {}
      for _, t in ipairs(f.not_tags) do no[t] = true end
      return no[hir.INT] and no[hir.FLOAT] or false
    end
    -- The stencil for arithmetic on words: on two ints; or eq and ne by identity, an operand not being a
    -- number. The library has tested every primitive's operands (expand.lua), so nothing else reaches it.
    local INT_OP = { add = true, sub = true, mul = true, mod = true, lt = true, le = true, eq = true, ne = true }
    local function word_bin(st)
      local p, a, b = st[2], st[4], st[5]
      if INT_OP[p] and int(st, a) and int(st, b) then return "i" .. p end
      if (p == "eq" or p == "ne") and (other(st, a) or other(st, b)) then return "i" .. p end
      error(("no stencil for %s: the kinds of %s and %s are not known"):format(p, tostring(a), tostring(b)))
    end
    local FLOAT_OP = { add = true, sub = true, mul = true, div = true, lt = true, le = true, eq = true, ne = true }
    local CMP = { lt = true, le = true, eq = true, ne = true }
    local function floaty(st)
      local p, a, b = st[2], st[4], st[5]
      return st[1] == "bin" and FLOAT_OP[p] and number(st, a) and number(st, b)
         and (p == "div" or float(st, a) or float(st, b))
    end
    local function float_op(st)
      local p, d, a, b = st[2], st[3], st[4], st[5]
      local busy = {}
      local ka = fvalue(a, busy); busy[ka] = true
      local kb = fvalue(b, busy); busy[kb] = true
      if CMP[p] then
        emit("f" .. p, d, "xmm" .. ka, "xmm" .. kb)
        forget(d)
      else
        local kd = shadow[d]
        if not kd then kd = free_register(busy) end
        emit("f" .. p, "xmm" .. kd, "xmm" .. ka, "xmm" .. kb)
        forget(d)
        shadow[d], dirty[d], owner[kd] = kd, true, d
      end
      for k = 0, NFREGS - 1 do if owner[k] == true then owner[k] = nil end end
    end
    -- What a word statement reads and writes, by name.
    local function reads_writes(st)
      local op = st[1]
      if op == "bin" then return { st[4], st[5] }, st[3] end
      if op == "mov" or op == "const" or op == "tag" or op == "alloc" then return { st[3] }, st[2] end
      if op == "load" then return { st[3], st[4] }, st[2] end
      if op == "store" then return { st[2], st[3], st[4] }, nil end
      if op == "ffi" then return { unpack(st, 5) }, st[2] end
      if op == "cload" then return { st[4] }, st[2] end
      if op == "cstore" then return { st[3], st[5] }, nil end
      if op == "cstr" then return {}, st[2] end
      return {}, nil
    end
    local function word_op(st)
      local r, w = reads_writes(st)
      for _, x in ipairs(r) do if type(x) == "string" then box(x) end end
      return w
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
      settle()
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
      local yes = gen(st[3]); if not yes then settle(); jump(join) end
      bind(other); local no = gen(st[4]); settle(); bind(join)
      return yes and no
    end
    -- C: a call, its arguments first into the staging area (6 integers, then 8 doubles), its result in
    -- dst; a load or a store at a pointer plus a constant offset; a C string, the runtime's address.
    local function ffi(st)
      local types, result = hir.signature(st[4])
      local ni, nd = 0, 0
      for j, t in ipairs(types) do
        if hir.ctype(t).class == "i" then emit(scalar(t) .. "arg", "~" .. ni, st[4 + j]); ni = ni + 1
        else emit(scalar(t) .. "arg", "~" .. (6 + nd), st[4 + j]); nd = nd + 1 end
      end
      local call = result == "void" and "voidcc" or scalar(result) .. "cc"
      emit(call, st[2], nil, nil, nil, nil, { A = staging, B = cfunction(st[3]) })
    end
    local function c(st)
      local op = st[1]
      if op == "ffi" then ffi(st)
      elseif op == "cload" then emit(scalar(st[3]) .. "ld", st[2], st[4], nil, st[5])
      elseif op == "cstore" then emit(scalar(st[2]) .. "st", nil, st[3], st[5], st[4])
      else emit("mov", st[2], alu.int(native.cstr(st[3]))) end
    end
    gen = function(body)
      for _, st in ipairs(body) do
        local op = st[1]
        if op == "ffi" or op == "cload" or op == "cstore" or op == "cstr" then
          local w = word_op(st)
          c(st)
          if w then forget(w) end
        elseif op == "bin" and floaty(st) then float_op(st)
        elseif op == "bin" or op == "mov" or op == "const" or op == "tag" or op == "alloc" or op == "load"
               or op == "store" then
          local w = word_op(st)
          if op == "bin" then emit(word_bin(st), st[3], st[4], st[5])
          elseif op == "mov" or op == "const" then emit("mov", st[2], st[3])
          else emit(op, st[2], st[3], st[4]) end
          if w then forget(w) end
        elseif op == "bump" or op == "ensure" then settle(); emit(op .. st[2], nil, nil, nil, st[3] * 8)
        elseif op == "if" then
          if branch(st) then return true end
        elseif op == "loop" or op == "block" then
          settle()
          local scope = { head = {}, after = {} }
          loops[#loops+1] = scope; bind(scope.head)
          local terminal = gen(st[2])
          settle()
          if not terminal and op == "loop" then jump(scope.head) end
          bind(scope.after); loops[#loops] = nil
          if (terminal or op == "loop") and not scope.broken then return true end
        elseif op == "cont" or op == "break" then
          settle()
          local scope = assert(loops[#loops-st[2]])
          if op == "break" then scope.broken = true; jump(scope.after) else jump(scope.head) end
          return true
        elseif op == "exit" then
          settle()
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
        elseif op == "halt" then settle(); emit("exit", nil, st[2], nil, 0); return true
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
    for _, stub in ipairs(stubs) do
      bind(stub.label)
      emit("exit", nil, 0, nil, stub.id)
    end
    for _, fix in ipairs(fixups) do
      local chunks, index, label, base = unpack(fix)
      assert(label.pc, "unbound continuation")
      chunks[index] = i4(label.pc-base)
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
    native.write(state, site.at, i4(offset-(site.at+4)))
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
    native.write(state, from, "\233" .. i4(to-(from+5)))
  end
  function backend.enter(offset) return native.enter(state, offset) end
  return backend
end
end
