-- Lowering: HIR to the VM's LIR (docs/JIT.md § Why a stack).
--
-- Lowering is stack scheduling. A statement pushes its operands, its instruction consumes them and
-- leaves its result on top. The result goes into a variable (the instruction's destination `to`),
-- unless it is read once, by a later statement of the same list, and is dead after that read: then it
-- stays on the stack in between. That holds while the stack discipline does: what a statement consumes
-- is on top, nothing stays below what leaves the function or the unit (`ret`, `tail`, `exit`, `break`,
-- `cont`), and the depth fits the registers. Calls do not disturb it: caller and callee share the data
-- stack. Operand order is free: a `perm` is a renaming for PE.
--
-- One stack ISA serves programs and residual units; only the naming of variables varies (`slot`).
local hir = require "hir"
local vm = require "vm"
local util = require "util"
local alu = require "alu"

local copy = util.copy

-- The stack operands of a statement, its result, and what else it reads (`nested`). A `barrier`
-- leaves the list or moves the stack itself: nothing may stay on the stack across it.
local function form(st)
  local op = st[1]
  if op == "const" or op == "mov" then return { ops = { st[3] }, dst = st[2] } end
  if op == "bin" then return { ops = { st[4], st[5] }, dst = st[3] } end
  if op == "if" then return { ops = { st[2] }, nested = { st[3], st[4] } } end
  if op == "loop" or op == "block" then return { ops = {}, nested = { st[2] } } end
  if op == "break" or op == "cont" then return { ops = {}, barrier = true } end
  if op == "bump" then return { ops = {}, barrier = true } end
  if op == "exit" then return { ops = { st[3] }, barrier = true } end
  if op == "halt" or op == "ret" then return { ops = { st[2] }, barrier = true } end
  if op == "call" then return { ops = st[4], dst = st[2] } end
  if op == "tail" then return { ops = st[3], barrier = true } end
  if op == "promote" then return { ops = { st[3] }, dst = st[2] } end
  if op == "kget" then return { ops = { st[4], st[5] }, dst = st[2] } end
  if op == "fref" then return { ops = {}, dst = st[2] } end
  if hir.MEANING[op] then
    local dst, ops = hir.defs(st)[1], {}
    for j = dst and 3 or 2, #st do ops[#ops + 1] = st[j] end
    return { ops = ops, dst = dst }
  end
  error("lower: " .. op)
end

local function mentions(x, t)
  if x == t then return true end
  if type(x) ~= "table" then return false end
  for _, y in ipairs(x) do if mentions(y, t) then return true end end
  return false
end

-- Liveness over the structure: after[st] is the set of variables live after `st`. An exit reads what
-- is live at its target (`exit_live(id)`).
local function liveness(list, live, loops, exit_live, after)
  for j = #list, 1, -1 do
    local st = list[j]
    local op, f = st[1], form(st)
    after[st] = live
    local l
    if op == "if" then
      l = liveness(st[3], live, loops, exit_live, after)
      for s in pairs(liveness(st[4], live, loops, exit_live, after)) do l[s] = true end
    elseif op == "loop" then
      local L = { head = {}, after = live }
      loops[#loops + 1] = L
      while true do
        local h, grew = liveness(st[2], L.head, loops, exit_live, after), false
        for s in pairs(h) do if not L.head[s] then grew = true end end
        if not grew then break end
        L.head = h
      end
      loops[#loops] = nil
      l = copy(L.head)
    elseif op == "block" then
      loops[#loops + 1] = { after = live }
      l = liveness(st[2], live, loops, exit_live, after)
      loops[#loops] = nil
    elseif op == "break" then l = copy(loops[#loops - (st[2] or 0)].after)
    elseif op == "cont" then l = copy(loops[#loops - (st[2] or 0)].head)
    elseif op == "exit" then
      l = {}
      if exit_live then for _, s in ipairs(exit_live(st[2])) do l[s] = true end end
    elseif op == "halt" or op == "ret" or op == "tail" then l = {}
    else
      l = copy(live)
      for _, d in ipairs(hir.defs(st)) do l[d] = nil end
    end
    for _, x in ipairs(f.ops) do if type(x) == "string" then l[x] = true end end
    live = l
  end
  return copy(live)
end

-- Lower `body` to LIR. `slot(name)` names a variable where the LIR keeps it (a frame cell for a
-- program; for a residual unit, its own cells and registers). `exit_live(id)` lists what exit `id`'s
-- target reads.
local function lower(body, slot, exit_live)
  local after = {}
  liveness(body, {}, {}, exit_live, after)
  local function defines(st, t) for _, d in ipairs(hir.defs(st)) do if d == t then return true end end end

  -- `outside`: how many values stay on the stack below this list
  local function schedule(list, outside)
    local forms = {}
    for j, st in ipairs(list) do forms[j] = form(st) end
    -- keep[j] = k: the result of statement j stays on the stack until statement k reads it
    local keep = {}
    for j, f in ipairs(forms) do
      local t = f.dst
      if type(t) == "string" then
        for k = j + 1, #list do
          local u, fu, n = list[k], forms[k], 0
          for _, x in ipairs(fu.ops) do if x == t then n = n + 1 end end
          local hidden = fu.nested ~= nil and mentions(fu.nested, t)
          if n > 0 or hidden then
            if n == 1 and not hidden and (defines(u, t) or not after[u][t]) then keep[j] = k end
            break
          end
          if defines(u, t) then break end
        end
      end
    end
    -- The stack discipline. A violation lets one more value go into its variable, so this ends.
    local function disciplined()
      local pending = {}
      for i, f in ipairs(forms) do
        local used, n = {}, 0
        for j, k in pairs(keep) do if k == i then used[j] = true; n = n + 1 end end
        for q = #pending, #pending - n + 1, -1 do
          if not used[pending[q]] then keep[pending[q]] = nil; return false end
        end
        local below = #pending - n
        if below > 0 and (f.barrier or outside + below + math.max(#f.ops, f.dst and 1 or 0) > vm.NREGS) then
          keep[pending[below]] = nil; return false
        end
        for _ = 1, n do pending[#pending] = nil end
        if keep[i] then pending[#pending + 1] = i end
      end
      return true
    end
    while not disciplined() do end

    local code, stack = {}, {}      -- stack: the kept values, by name, bottom first
    local function put(...) local i = { ... }; code[#code + 1] = i; return i end
    local function operand(x) return alu.is(x) and x or slot(x) end
    for i, st in ipairs(list) do
      local op, f, start = st[1], forms[i], #code + 1
      local kept, n = {}, 0
      for j, k in pairs(keep) do if k == i then kept[forms[j].dst] = true; n = n + 1 end end
      local inputs
      if st.inputs then
        inputs = {}
        for s, fs in pairs(st.inputs) do
          if kept[s] then                         -- "@j": the j-th value from the top of the stack
            for q, x in ipairs(stack) do if x == s then inputs["@" .. (#stack - q + 1)] = fs end end
          else inputs[slot(s)] = fs end
        end
      end
      -- the operands on top of the stack, in operand order
      local layout = {}
      for q = #stack - n + 1, #stack do layout[#layout + 1] = stack[q] end
      for _ = 1, n do stack[#stack] = nil end
      -- A variable dead after its last read here leaves with its value: the stack position has it.
      local reads = {}
      for _, x in ipairs(f.ops) do if not kept[x] then reads[x] = (reads[x] or 0) + 1 end end
      for _, x in ipairs(f.ops) do
        if not kept[x] then
          local ins = put("push", operand(x)); layout[#layout + 1] = x
          reads[x] = reads[x] - 1
          if type(x) == "string" and reads[x] == 0 and (defines(st, x) or not after[st][x])
             and not (f.nested and mentions(f.nested, x)) then ins.last = true end   -- an arm may still read it
        end
      end
      local perm, taken, moved = { "perm", #layout }, {}, false
      for m, x in ipairs(f.ops) do
        for q, y in ipairs(layout) do
          if y == x and not taken[q] then taken[q] = true; perm[m + 2] = q; moved = moved or q ~= m; break end
        end
      end
      if moved then put(table.unpack(perm)) end

      local ins
      if op == "if" then put(op, schedule(st[3], outside + #stack), schedule(st[4], outside + #stack)).after = st.after
      elseif op == "loop" or op == "block" then
        local loop = put(op, schedule(st[2], outside + #stack))
        loop.live, loop.after = st.live, st.after
      elseif op == "break" or op == "cont" then put(op, st[2] or 0).live = st.live
      elseif op == "bump" then put(op, st[2], st[3])
      elseif op == "exit" then put(op, st[2], st[3] ~= nil)
      elseif op == "bin" then ins = put(op, st[2])
      elseif op == "promote" then ins = put(op, st[4])
      elseif op == "kget" then ins = put(op, st[3])
      elseif op == "fref" then put("push", st[3]).symbol = true
      elseif op == "call" then put(op, st[3]).symbol = true
      elseif op == "tail" then put(op, st[2]).symbol = true
      elseif op ~= "const" and op ~= "mov" then ins = put(op) end
      -- An operation whose result goes into a variable writes it there (`to`). An `add` may call its
      -- hook instead: its result comes back on the stack, at the next instruction, which pops it.
      if f.dst then
        if keep[i] then stack[#stack + 1] = f.dst
        elseif ins then
          ins.to = slot(f.dst)
          if op == "bin" and st[2] == "add" then put("pop", slot(f.dst)).returned = true end
        else put("pop", slot(f.dst)) end
      end
      if inputs and code[start] then code[start].inputs = inputs end
    end
    assert(#stack == 0)
    return code
  end
  return schedule(body, 0)
end

return lower
