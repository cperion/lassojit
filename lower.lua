-- Lowering: HIR to the VM's LIR (docs/JIT.md § Why a stack).
--
-- Lowering schedules expressions and allocates block banks. A statement consumes its operands and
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
local memory = require "memory"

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
  if op == "bump" or op == "ensure" then return { ops = {}, barrier = true } end
  if op == "exit" then return { ops = { st[3] }, barrier = true } end
  if op == "halt" or op == "ret" then return { ops = { st[2] }, barrier = true } end
  if op == "call" then return { ops = st[4], dst = st[2] } end
  if op == "calli" then
    local ops = copy(st[4])
    ops[#ops + 1] = st[3]                        -- the function is on top
    return { ops = ops, dst = st[2] }
  end
  if op == "tail" then return { ops = st[3], barrier = true } end
  if op == "taili" then
    local ops = copy(st[3])
    ops[#ops + 1] = st[2]                        -- the function is on top
    return { ops = ops, barrier = true }
  end
  if op == "promote" then return { ops = { st[3] }, dst = st[2] } end
  if op == "kget" then return { ops = { st[4], st[5] }, dst = st[2] } end
  if op == "fref" then return { ops = {}, dst = st[2] } end
  if op == "ffi" then                            -- its name and signature are not operands
    local ops = {}
    for j = 5, #st do ops[#ops + 1] = st[j] end
    return { ops = ops, dst = st[2] }
  end
  if op == "cload" then return { ops = { st[4] }, dst = st[2] } end              -- nor C types and offsets
  if op == "cstore" then return { ops = { st[3], st[5] } } end
  if op == "cstr" then return { ops = {}, dst = st[2] } end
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

-- Liveness over the structure: after[st] is the set of variables live after `st`, and for an `if`,
-- arms[st] the set its arms read. An exit reads what is live at its target, without
-- naming it.
local function liveness(list, live, loops, exit_live, after, arms)
  for j = #list, 1, -1 do
    local st = list[j]
    local op, f = st[1], form(st)
    after[st] = live
    local l
    if op == "if" then
      l = liveness(st[3], live, loops, exit_live, after, arms)
      for s in pairs(liveness(st[4], live, loops, exit_live, after, arms)) do l[s] = true end
      arms[st] = copy(l)
    elseif op == "loop" then
      local L = { head = {}, after = live }
      loops[#loops + 1] = L
      while true do
        local h, grew = liveness(st[2], L.head, loops, exit_live, after, arms), false
        for s in pairs(h) do if not L.head[s] then grew = true end end
        if not grew then break end
        L.head = h
      end
      loops[#loops] = nil
      arms[st] = L.head
      l = copy(L.head)
    elseif op == "block" then
      loops[#loops + 1] = { after = live }
      l = liveness(st[2], live, loops, exit_live, after, arms)
      loops[#loops] = nil
    elseif op == "break" then l = copy(loops[#loops - (st[2] or 0)].after)
    elseif op == "cont" then l = copy(loops[#loops - (st[2] or 0)].head)
    elseif op == "exit" then
      l = {}
      if exit_live then exit_live(st[2], l) end
    elseif op == "halt" or op == "ret" or op == "tail" or op == "taili" then l = {}
    else
      l = copy(live)
      for _, d in ipairs(hir.defs(st)) do l[d] = nil end
    end
    for _, x in ipairs(f.ops) do if type(x) == "string" then l[x] = true end end
    live = l
  end
  arms[list] = live -- entry reads of this arm, before the union at its parent
  return copy(live)
end

local function defines(st, t) for _, d in ipairs(hir.defs(st)) do if d == t then return true end end end

-- Does statement u, or what it nests, still read t? An `if`'s arms may read it without naming it: an
-- exit reads what its target needs (`lv.arms`).
local function reads_inside(u, fu, t, lv)
  return fu.nested ~= nil and (mentions(fu.nested, t) or (lv.arms[u] ~= nil and lv.arms[u][t] == true))
end

-- uses[j] = k: the result of statement j is read once, by statement k of the same list, and is dead
-- after that read. Such a result can stay on the stack in between. `lv` is the liveness of the list.
local function single_uses(list, forms, lv)
  local uses = {}
  for j, f in ipairs(forms) do
    local t = f.dst
    if type(t) == "string" then
      for k = j + 1, #list do
        local u, fu, n = list[k], forms[k], 0
        for _, x in ipairs(fu.ops) do if x == t then n = n + 1 end end
        local hidden = reads_inside(u, fu, t, lv)
        if n > 0 or hidden then
          if n == 1 and not hidden and (defines(u, t) or not lv.after[u][t]) then uses[j] = k end
          break
        end
        if defines(u, t) then break end
      end
    end
  end
  return uses
end

-- Operations that read only their operands and write only their result: their order is free.
local PURE = { const = true, mov = true, bin = true, tag = true, kget = true, fref = true }

-- Sethi–Ullman (docs/JIT.md § Why a stack). A pure statement whose result only a later statement of
-- the same list reads, once, is a node of an expression tree rooted at that reader. When a tree's
-- nodes come right before its root, and touch nothing of each other's but their own results, they are
-- evaluated in the order that needs the fewest stack cells: under each node, the child needing the
-- most first; then the node's other operands are pushed. Returns a copy of `list`, its nested lists
-- reordered too; the statements are not changed.
local function reorder(list, lv)
  local out = {}
  for i, st in ipairs(list) do
    out[i] = st
    if st[1] == "if" or st[1] == "loop" or st[1] == "block" then
      local c = {}
      for key, v in pairs(st) do c[key] = v end
      if st[1] == "if" then c[3], c[4] = reorder(st[3], lv), reorder(st[4], lv)
      else c[2] = reorder(st[2], lv) end
      out[i] = c
    end
  end
  local forms = {}
  for j, st in ipairs(list) do forms[j] = form(st) end
  local uses = single_uses(list, forms, lv)
  local children, child = {}, {}
  for j = 1, #list do
    local k = uses[j]
    if k and PURE[list[j][1]] then
      children[k] = children[k] or {}
      table.insert(children[k], j)
      child[j] = true
    end
  end
  local function nodes(k, set)
    for _, j in ipairs(children[k] or {}) do set[j] = true; nodes(j, set) end
    return set
  end
  local need = {}                                -- the stack cells a node's evaluation needs
  local function measure(k)
    local cs = children[k] or {}
    for _, j in ipairs(cs) do measure(j) end
    table.sort(cs, function(a, b) return need[a] > need[b] or (need[a] == need[b] and a < b) end)
    local n = 1
    for i, j in ipairs(cs) do n = math.max(n, i - 1 + need[j]) end
    need[k] = math.max(n, #forms[k].ops)         -- the operands not kept are pushed above the children
  end
  local function postorder(k, seq)
    for _, j in ipairs(children[k] or {}) do postorder(j, seq) end
    seq[#seq + 1] = k
    return seq
  end
  for k = 1, #list do
    if children[k] and not child[k] then
      local set, size = nodes(k, {}), 0
      for _ in pairs(set) do size = size + 1 end
      local first, ok = k - size, true
      for j = first, k - 1 do ok = ok and set[j] == true end
      for j in pairs(set) do                     -- a node's result is its parent's alone
        for m = first, k do
          if m ~= j and m ~= uses[j] and mentions(list[m], forms[j].dst) then ok = false end
        end
      end
      if ok then
        measure(k)
        local seq, moved = postorder(k, {}), {}
        for i, j in ipairs(seq) do moved[first + i - 1] = out[j] end
        for i, st in pairs(moved) do out[i] = st end
      end
    end
  end
  return out
end

local function analyze(body, exit_live)
  local lv = { after = {}, arms = {} }
  lv.inputs = liveness(body, {}, {}, exit_live, lv.after, lv.arms)
  return lv
end

-- Lower `body` to LIR. `slot(name)` names a variable where the LIR keeps it (a frame cell for a
-- program; for a residual, a frame cell or a fresh variable). `exit_live(id, set)` adds
-- the target's implicit reads. Return the code and the variables live at entry.
local function lower(body, slot, exit_live, params)
  body = reorder(body, analyze(body, exit_live))
  local lv = analyze(body, exit_live)
  local inputs = lv.inputs
  local after = lv.after

  -- Frames, loops and relowered units each get a bank. A name merely live
  -- through a block doesn't compete with its parameters. Interference is
  -- recorded at definitions, including definitions inside nested loops.
  local kept_result, conflicts, pressure, blocks = {}, {}, {}, {}
  local function interfere(x, y)
    conflicts[x] = conflicts[x] or {}
    conflicts[x][y] = true
  end
  local function allocate(list, entry, args)
    local order, seen, defs, home, incoming = {}, {}, {}, {}, {}
    local function add(x)
      if type(x) == "string" and not seen[x] then
        seen[x], order[#order + 1] = true, x
      end
    end
    for _, s in ipairs(args or {}) do add(s) end
    local function visit(l)
      for _, st in ipairs(l) do
        local f = form(st)
        -- An explicit frame operand of a residual already has a home.
        -- Reading one on a side exit must not reserve an entry register.
        for _, x in ipairs(f.ops) do
          if entry[x] and not (exit_live and memory.of(x)) then add(x) end
        end
        if f.dst and not kept_result[st] then defs[#defs + 1] = f.dst end
        if st[1] ~= "loop" then for _, sub in ipairs(f.nested or {}) do visit(sub) end end
      end
    end
    visit(list)
    for _, x in ipairs(defs) do add(x) end
    local bank = {}
    for j, x in ipairs(order) do
      local busy = {}
      for y in pairs(conflicts[x] or {}) do if home[y] then busy[home[y]] = true end end
      local r
      if args and j <= #args then
        if j <= vm.NREGS then r = j end
      else
        -- The operand stack grows from t0. Multi-use subexpressions can
        -- stay above its maximum depth over their entire lifetime.
        if not entry[x] then
          for k = vm.NTEMPS, (pressure[x] or 0) + 1, -1 do
            if not busy[vm.NREGS + k] then r = vm.NREGS + k; break end
          end
        end
        if not r then
          for k = 1, vm.NREGS do
            if not busy[k] and not (entry[x] and incoming[k]) then r = k; break end
          end
        end
      end
      if r then
        home[x], bank[slot(x)] = r, r
        if entry[x] then incoming[r] = true end
      end
    end
    return bank
  end
  local function schedule(list, outside)
    local forms = {}
    for j, st in ipairs(list) do forms[j] = form(st) end
    -- keep[j] = k: the result of statement j stays on the stack until statement k reads it
    local keep = single_uses(list, forms, lv)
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
        if below > 0 and (f.barrier or outside + below + math.max(#f.ops, f.dst and 1 or 0) > vm.NTEMPS) then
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
             and not reads_inside(st, f, x, lv) then ins.last = true end   -- an arm may still read it
        end
      end
      local perm, taken, moved = { "perm", #layout }, {}, false
      for m, x in ipairs(f.ops) do
        for q, y in ipairs(layout) do
          if y == x and not taken[q] then taken[q] = true; perm[m + 2] = q; moved = moved or q ~= m; break end
        end
      end
      if moved then put(unpack(perm)) end

      local ins
      if op == "if" then put(op, schedule(st[3], outside + #stack), schedule(st[4], outside + #stack)).after = st.after
      elseif op == "loop" or op == "block" then
        local loop = put(op, schedule(st[2], outside + #stack))
        if op == "loop" then blocks[loop] = st end
        loop.live, loop.after = st.live, st.after
      elseif op == "break" or op == "cont" then put(op, st[2] or 0).live = st.live
      elseif op == "bump" then put(op, st[2], st[3])
      elseif op == "exit" then put(op, st[2], st[3] ~= nil)
      elseif op == "bin" then ins = put(op, st[2])
      elseif op == "promote" then ins = st[4] ~= nil and put(op, st[4]) or put("promotev")
      elseif op == "kget" then ins = put(op, st[3])
      elseif op == "ffi" then ins = put(op, st[3], st[4])
      elseif op == "cload" then ins = put(op, st[3], st[5])
      elseif op == "cstore" then put(op, st[2], st[4])
      elseif op == "cstr" then ins = put(op, st[3])
      elseif op == "fref" then put("push", st[3]).symbol = true
      elseif op == "call" then put(op, st[3]).symbol = true
      elseif op == "calli" then put(op, #st[4])          -- its argument count
      elseif op == "tail" then put(op, st[2]).symbol = true
      elseif op == "taili" then put(op, #st[3])          -- its argument count
      elseif op ~= "const" and op ~= "mov" then ins = put(op) end
      -- An operation whose result goes into a variable writes it there (`to`).
      if f.dst then
        if keep[i] then stack[#stack + 1] = f.dst
        elseif ins then
          ins.to = slot(f.dst)
        else put("pop", slot(f.dst)) end
      end
      if keep[i] then kept_result[st] = true end
      local depth = outside + #stack
      -- A branch leaves after popping its condition. A promotion can leave
      -- before consuming its operand, including a last read of a local.
      if op == "if" then
        for x in pairs(lv.arms[st]) do pressure[x] = math.max(pressure[x] or 0, depth) end
      elseif op == "promote" then
        depth = depth + #layout - (keep[i] and 1 or 0)
        for _, x in ipairs(f.ops) do pressure[x] = math.max(pressure[x] or 0, depth) end
      end
      for x in pairs(after[st]) do
        if f.dst and f.dst ~= x then interfere(x, f.dst); interfere(f.dst, x) end
        pressure[x] = math.max(pressure[x] or 0, depth)
      end
      if inputs and code[start] then code[start].inputs = inputs end
    end
    assert(#stack == 0)
    return code
  end
  local code = schedule(body, 0)
  for loop, st in pairs(blocks) do loop.bank = allocate(st[2], lv.arms[st]) end
  code.bank = allocate(body, inputs, params)
  return code, inputs
end

return { code = lower, analyze = analyze, form = form }
