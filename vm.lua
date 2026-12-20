-- The stack VM, and its interpreter INTERP written in HIR (docs/JIT.md § The registerized VM).
--
-- M is the native fp. Frame slots give values stable names across blocks;
-- the function or loop bank assigns their register homes. Evaluation slots
-- are independent of locals. The return IP sits immediately below local 0.
--
-- Calling convention: the caller pushes the arguments, which become the first locals of the callee's
-- frame; its other locals start as zeros (`frame n`). A return replaces the saved IP with
-- the result. A tail call reuses that IP and moves its arguments to the frame base.
--
-- The VM's code is LIR: a structured stack code (see lower.lua for how HIR becomes LIR):
--   frame n  push x  pop x  perm n ...  bin p  tag  load  store  alloc  promote  promotev  kget
--   call f  calli n  tail f  taili n  ret  ffi name sig  cload type off  cstore type off  cstr text  halt  if then else  loop body  block body  break d  cont d
--   (and, in fused units only: bump, exit)
-- A local is named by its slot, L<k>: the depth of the stack at every instruction is known, so slot k
-- is a cell at a known offset below M. An instruction may carry `to` (where its result goes), `last` (a
-- push that is the variable's last read), `returned` (a pop only a return reaches) and `inputs` (what
-- is known of its operands' kinds).
local hir = require "hir"
local util = require "util"

local memory = require "memory"
local cat, cell_of = util.cat, memory.of
local SHAPE, META = hir.SHAPE, hir.META

local vm = {}

-- r0..r7 hold block values, t0..t2 evaluate expressions. A proven FLOAT
-- uses the corresponding double argument where one exists.
vm.NREGS, vm.NTEMPS, vm.NFREGS = 8, 3, 8
vm.REGS, vm.FREGS, vm.TEMPS = {}, {}, {}
local floats = {}
for i = 1, vm.NFREGS do vm.FREGS[i] = "f" .. (i - 1) end
for i = 1, vm.NREGS do
  vm.REGS[i] = "r" .. (i - 1)
  if i <= 5 then floats[vm.REGS[i]] = vm.FREGS[i] end
end
for i = 1, vm.NTEMPS do
  vm.TEMPS[i] = "t" .. (i - 1)
  floats[vm.TEMPS[i]] = vm.FREGS[5 + i]
end
function vm.register(i)
  if i then return vm.REGS[i] or vm.TEMPS[i - vm.NREGS] end
end
function vm.home(r, kind) return kind == hir.FLOAT and floats[r] or r end
function vm.arguments(n)
  local map = {}
  for i = 1, math.min(n, vm.NREGS) do map["S" .. (i - 1 - n)] = vm.REGS[i] end
  return map
end

-- The cells an instruction pops and pushes. `arity`: a function's entry -> its parameter count.
local function effect(i, arity)
  local op = i[1]
  local result = i.to and 0 or 1
  if op == "push" then return 0, 1
  elseif op == "pop" then return 1, 0
  elseif op == "frame" then return 0, i[2]
  elseif op == "bin" or op == "load" then return 2, result
  elseif op == "kget" then return (i[2] == "count" or i[2] == "ast") and 1 or 2, result
  elseif op == "tag" or op == "alloc" or op == "promote" or op == "promotev" then return 1, result
  elseif op == "store" then return 3, 0
  elseif op == "call" then return arity[i[2]], 1
  elseif op == "calli" then return i[2] + 1, 1
  elseif op == "ffi" then return #hir.signature(i[3]), result
  elseif op == "cload" then return 1, result
  elseif op == "cstore" then return 2, 0
  elseif op == "cstr" then return 0, result
  elseif op == "if" then return 1, 0 end
  return 0, 0                                    -- perm, loop, block; and what ends a list
end

-- INTERP over LIR `code`: the HIR the VM runs for it, one handler per instruction. Handlers name the
-- stack's positions: at(k) is the k-th value from the top. An operation reads its operands where they
-- are and writes its result where the instruction says it goes (`to`: a local, a variable or a cell),
-- or into its first operand's position, so a value is computed in the register of where it stays. The
-- stream is static: dispatch instantiates HIR; it never evaluates a guest branch or executes a guest
-- loop.
--
-- A decoded instruction's frame depth is static. Local k is M[k-depth]
-- before the handler moves M. Record addresses and exit depths as metadata,
-- not computations for each version to repeat. Fused units already name cells.
function vm.INTERP(code, fn)
  local depth                                    -- the frame's depth at the running instruction
  local function at(k) return { "M", -k } end
  -- a cell the stack no longer holds is emptied: nothing keeps referring to a value that is gone
  local function DROP(n)
    if n == 0 then return {} end
    local l = { { "bin", "sub", "M", "M", n } }
    for j = 0, n - 1 do l[#l + 1] = { "store", "M", j, 0 } end
    return l
  end
  -- an LIR operand or destination: a local (its cell below M), a cell, or a variable
  local function place_in(x)
    local k = memory.slot(x)
    if k then return { "M", k - depth } end
    local b, o = cell_of(x)
    return b and { memory.BASE[b], o } or x
  end
  local function put(x, src) return { { "mov", place_in(x), src } } end
  -- An operation consuming k operands: `f(dst)` computes its result into dst. Its first statement
  -- consumes them (`ends`): the values they hold do not outlive it.
  local function produce(i, k, f)
    local l
    if i.to then l = cat(f(place_in(i.to)), DROP(k))
    elseif k == 0 then l = cat(f({ "M", 0 }), { { "bin", "add", "M", "M", 1 } })
    else l = cat(f(at(k)), DROP(k - 1)) end
    l[1].ends = {}
    for j = 1, k do l[1].ends[j] = at(j) end
    return l
  end
  local function call_to(target, resume, n)
    -- Open one word below the arguments, high to low. PE forwards these
    -- bindings, so register arguments need no physical stack shuffle.
    local l = {}
    for j = 1, n do l[j] = { "store", "M", 1 - j, at(j) } end
    l[n + 1] = { "store", "M", -n, resume }
    l[n + 2] = { "bin", "add", "M", "M", 1 }
    l[n + 3] = { "dispatch", target, argc = n }
    return l
  end
  -- A tail call of `target` with the n arguments below the `above` cells on top of the stack, after `l`.
  local function tail_to(target, n, l, above)
    above = above or 0
    for j = 1, n do l[#l + 1] = { "mov", "p" .. j, at(n - j + 1 + above) } end
    for j = 1, n do l[#l + 1] = { "store", "M", j - 1 - depth, "p" .. j } end
    for j = n, depth - 1 do l[#l + 1] = { "store", "M", j - depth, 0 } end
    l[#l + 1] = { "bin", "sub", "M", "M", depth - n }
    for j = 1, n do l[#l + 1] = { "const", "p" .. j, 0 } end
    l[#l + 1] = { "dispatch", target, argc = n }
    return l
  end
  local function binary(p, i)
    return produce(i, 2, function(d) return { { "bin", p, d, at(2), at(1) } } end)
  end
  local function read_word(i)
    return produce(i, 2, function(d) return { { "load", d, at(2), at(1) } } end)
  end
  local function write_word() return cat({ { "store", at(3), at(2), at(1) } }, DROP(3)) end

  local handlers = {
    -- the locals after the arguments, as zeros
    frame = function(i)
      local l = {}
      for j = 0, i[2] - 1 do l[#l + 1] = { "store", "M", j, 0 } end
      l[#l + 1] = { "bin", "add", "M", "M", i[2] }
      return l
    end,
    push = function(i)
      local src = place_in(i[2])
      local l = { { "store", "M", 0, src } }
      if i.last then l[2] = { "mov", src, 0 } end
      l[#l + 1] = { "bin", "add", "M", "M", 1 }
      return l
    end,
    pop = function(i) return cat(put(i[2], at(1)), DROP(1)) end,
    perm = function(i)                           -- operand order: a renaming of the top cells
      local n, l = i[2], {}
      for j = 1, n do l[#l + 1] = { "mov", "p" .. j, at(n - i[2 + j] + 1) } end
      for j = 1, n do l[#l + 1] = { "store", "M", j - n - 1, "p" .. j } end
      for j = 1, n do l[#l + 1] = { "const", "p" .. j, 0 } end
      return l
    end,
    bin = function(i) return binary(i[2], i) end,
    tag = function(i) return produce(i, 1, function(d) return { { "tag", d, at(1) } } end) end,
    load = read_word,
    store = write_word,
    alloc = function(i) return produce(i, 1, function(d) return { { "alloc", d, at(1) } } end) end,
    -- the word at offset i[2] of an object, promoted into the context (docs/JIT.md § Writing handlers)
    promote = function(i) return produce(i, 1, function(d) return { { "promote", d, at(1), i[2] } } end) end,
    -- the value on top of the stack, promoted: its destination is green (hir.lua)
    promotev = function(i) return produce(i, 1, function(d) return { { "promote", d, at(1) } } end) end,
    -- a constant table, read at one or two keys on the stack
    kget = function(i)
      local k = (i[2] == "count" or i[2] == "ast") and 1 or 2
      return produce(i, k, function(d) return { { "kget", d, i[2], at(k), k == 2 and at(1) or nil } } end)
    end,
    call = function(i) return call_to(i[2], i.next, fn.arity[i[2]]) end,
    -- the function is on top of the stack, above its i[2] arguments
    calli = function(i) return cat({ { "mov", "hk", at(1) } }, DROP(1), call_to("hk", i.next, i[2])) end,
    -- the arguments, on top, move to the base of the frame; the rest of the frame is gone
    tail = function(i) return tail_to(i[2], fn.arity[i[2]], {}) end,
    -- the same, the function on top of the stack, above its i[2] arguments
    taili = function(i) return tail_to("hk", i[2], { { "mov", "hk", at(1) } }, 1) end,
    -- Read the link before the result takes its place.
    ret = function()
      local l = { { "load", "ip", "M", -depth - 1 }, { "store", "M", -depth - 1, at(1) } }
      for j = 1, depth do l[#l + 1] = { "store", "M", -j, 0 } end
      l[#l + 1] = { "bin", "sub", "M", "M", depth }
      l[#l + 1] = { "dispatch", "ip", argc = 1 }
      return l
    end,
    -- a C function, its arguments on the stack
    ffi = function(i)
      local k = #hir.signature(i[3])
      return produce(i, k, function(d)
        local st = { "ffi", d, i[2], i[3] }
        for j = k, 1, -1 do st[#st + 1] = at(j) end
        return { st }
      end)
    end,
    -- C memory at the pointer on the stack plus the offset; a C string
    cload = function(i) return produce(i, 1, function(d) return { { "cload", d, i[2], at(1), i[3] } } end) end,
    cstore = function(i) return cat({ { "cstore", i[2], at(2), i[3], at(1) } }, DROP(2)) end,
    cstr = function(i) return produce(i, 0, function(d) return { { "cstr", d, i[2] } } end) end,
    halt = function() return { { "halt", at(1) } } end,
    bump = function(i) return { { "bin", "add", i[2], i[2], i[3] } } end,
    exit = function(i)
      if not i[3] then return { { "exit", i[2] } } end
      return cat({ { "mov", "v", at(1) } }, DROP(1), { { "exit", i[2], "v" } })
    end,
  }

  -- `h`: how many operands are on the stack at the start of `list`
  local function run_list(list, h, bank)
    local body = {}
    for _, i in ipairs(list) do
      local op = i[1]
      depth = fn and fn.locals + h
      if fn then fn.depth[i.ip], fn.local_count[i.ip] = depth, fn.locals end
      local inputs                               -- a local's kind is its cell's
      if i.inputs then
        inputs = {}
        for s, kind in pairs(i.inputs) do inputs[memory.slot(s) and place_in(s) or s] = kind end
      end
      local fragment
      if op == "if" then
        local function arm(l) return cat({ { "const", "x", 0 } }, run_list(l, h - 1, bank)) end
        local branch = { "if", "x", arm(i[2]), arm(i[3]), after = i.after }
        if fn then branch.ip, branch.frame, branch.bank = i.ip, fn.locals + h - 1, bank end
        fragment = cat({ { "mov", "x", at(1) } }, DROP(1), { branch })
      elseif op == "block" or op == "loop" then
        fragment = { { op, run_list(i[2], h, i.bank or bank), live = i.live, after = i.after } }
      elseif op == "break" or op == "cont" then fragment = { i }
      else
        fragment = assert(handlers[op], op)(i)
        if fn and fragment[1][1] == "promote" then
          fragment[1].ip, fragment[1].frame, fragment[1].bank = i.ip, depth, bank
        end
      end
      local first = fragment[1]
      first.address, first.inputs = i.ip, inputs
      if first.ends then
        if i.to then first.home = vm.register(bank[i.to])
        else first.home = vm.TEMPS[h - #first.ends + 1] end
      end
      if i.returned then
        -- The return address enters the pop directly; fallthrough skips it.
        fragment = { { "block", cat({ { "break", 0 } }, fragment) } }
      end
      for _, n in ipairs(fragment) do body[#body + 1] = n end
      local pops, pushes = effect(i, fn and fn.arity or {})
      h = h - pops + pushes
    end
    return body
  end
  return run_list(code, fn and fn.params - fn.locals or 0, fn and code[1].bank or code.bank)
end

-- INTERP instantiated over a whole program (an image, image.load), as the graph LBBV walks: its
-- statements are nodes { op, st (the statement), next (the node after it), and for an `if` cond, t and e
-- (its arms) }. Node HEADER is the dispatch point: the node to run is the one at `address[ip]`. For each
-- instruction, `locals` says how many locals its function has and `depth` how deep its frame is.
vm.HEADER = 0
function vm.instantiate(image)
  local nodes, address, locals, depth, arity = {}, {}, {}, {}, {}
  for name, ip in pairs(image.entry) do arity[ip] = image.params[name] end
  local function flatten(list, cont, loops)
    for i = #list, 1, -1 do
      local st = list[i]
      local n = { op = st[1], st = st }
      nodes[#nodes + 1] = n
      local id = #nodes
      if st.address then address[st.address] = id end
      if n.op == "if" then
        n.cond = st[2]; n.t = flatten(st[3], cont, loops); n.e = flatten(st[4], cont, loops)
      elseif n.op == "loop" or n.op == "block" then
        loops[#loops + 1] = { header = id, after = cont }
        n.next = flatten(st[2], n.op == "loop" and id or cont, loops)
        loops[#loops] = nil
      elseif n.op == "break" then n.next = loops[#loops - (st[2] or 0)].after
      elseif n.op == "cont" then n.next = loops[#loops - (st[2] or 0)].header
      else n.next = cont end
      cont = id
    end
    return cont
  end
  for _, name in ipairs(image.order) do
    local fn = { locals = image.locals[name], params = image.params[name], arity = arity,
                 depth = depth, local_count = locals }
    flatten(vm.INTERP(image.functions[name], fn), nil, {})
  end
  return { nodes = nodes, address = address, locals = locals, depth = depth }
end

-- One check for the highest frame word the whole unit can touch.
function vm.make_room(list)
  local need = 0
  local function reach(l)
    if l[1] == "bump" then need = math.max(need, l[3]) end
    for _, x in ipairs(l) do
      if type(x) == "table" then reach(x)
      else
        local _, o = cell_of(x)
        if o then need = math.max(need, o + 1) end
      end
    end
  end
  reach(list)
  if need == 0 then return list end
  return cat({ { "ensure", "M", need } }, list)
end

return vm
