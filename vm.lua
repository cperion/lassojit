-- The stack VM, and its interpreter INTERP written in HIR (docs/JIT.md § The registerized VM).
--
-- The VM's state is two pointers, F (the running frame, on the return stack) and M (the top of the
-- data stack), plus memory. Its registers r0 .. r(NREGS-1) cache the top cells of the data stack.
--
-- Calling convention: the arguments are on top of the data stack, which caller and callee share; the
-- callee pops them into its frame. A call stores its return address in the caller's last frame cell
-- and moves F to the next frame; a return moves F back and leaves the result on top.
--
-- The VM's code is LIR: a structured stack code (see lower.lua for how HIR becomes LIR):
--   push x  pop x  perm n ...  bin p  tag  load  store  alloc  anew  alen  aget  aset
--   tnew  tget field  tset field  tmeta  tsetmeta  call f  tail f  ret  halt
--   if then else  loop body  block body  break d  cont d     (and, in fused units only: bump, exit)
-- An instruction may carry `to` (where its result goes), `last` (a push that is the variable's last
-- read), `returned` (a pop only a return reaches) and `inputs` (what is known of its operands' kinds).
local hir = require "hir"
local util = require "util"
local alu = require "alu"

local memory = require "memory"
local cat, cell_of = util.cat, memory.of
local TAG, SHAPE, META, LEN = hir.TAG, hir.SHAPE, hir.META, hir.LEN

local vm = {}

-- The machine has NREGS registers for values. A frame is NLOC locals and the return address of the
-- call it makes: W cells.
vm.NREGS, vm.NLOC = 3, 24
vm.W = vm.NLOC + 1
vm.REGS = {}
for j = 0, vm.NREGS - 1 do vm.REGS[#vm.REGS + 1] = "r" .. j end
local NLOC, W = vm.NLOC, vm.W

-- The cache convention: the top t stack cells are in registers, S-1 .. S-t in r(t-1) .. r0. Inside a
-- unit the ring turns with M (a push or a pop moves no value); every exit turns it back to this.
function vm.ring(t)
  local m = {}
  for j = 1, t do m["S" .. -j] = "r" .. (t - j) % vm.NREGS end
  return m
end

local ERR_TYPE, ERR_BOUNDS, ERR_ZERO = -1, -2, -3

-- A handler checks values in place, before consuming them. A test is { pre = statements computing
-- the condition, c = the condition, err = the error to halt with when it fails }.
local function checked(tests, body)
  local function from(i)
    if i > #tests then return body end
    local t = tests[i]
    return cat(t.pre or {}, { { "if", t.c, from(i + 1), { { "halt", t.err } } } })
  end
  return from(1)
end

-- The handlers' own variables. They end with the instruction.
local SCRATCH = {}
for _, s in ipairs { "v", "x", "c", "n", "hk", "hi", "ix", "sh", "ns" } do SCRATCH[s] = true end

-- INTERP over LIR `code`: the HIR the VM runs for it, one handler per instruction. Handlers name the
-- stack's positions: at(k) is the k-th value from the top. An operation reads its operands where they
-- are and writes its result where the instruction says it goes (`to`: a variable, or a cell of the
-- frame or of the stack), or into its first operand's position, so a value is computed in the
-- register of where it stays. The stream is static: dispatch instantiates HIR; it never evaluates a
-- guest branch or executes a guest loop.
function vm.INTERP(code)
  local function at(k) return { "M", -k } end
  local function PUSH(x) return { { "store", "M", 0, x }, { "bin", "add", "M", "M", 1 } } end
  -- a cell the stack no longer holds is emptied: nothing keeps referring to a value that is gone
  local function DROP(n)
    local l = { { "bin", "sub", "M", "M", n } }
    for j = 0, n - 1 do l[#l + 1] = { "store", "M", j, 0 } end
    return l
  end
  -- an LIR operand or destination: a cell of the frame or of the data stack, or a variable
  local function place_in(x)
    local b, o = cell_of(x)
    return b and { memory.BASE[b], o } or x
  end
  local function fetch(x, dst)
    if alu.is(x) then return { { "const", dst, x } } end
    return { { "mov", dst, place_in(x) } }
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
  local function is_test(tag, k)                 -- the k-th value from the top has tag `tag`
    return { pre = hir.has_tag("c", at(k), tag), c = "c", err = ERR_TYPE }
  end
  local function clear_frame()
    local l = {}
    for k = 0, NLOC - 1 do l[#l + 1] = { "store", "F", k, 0 } end
    return l
  end
  local function call_to(target, resume)
    return cat({ { "store", "F", NLOC, resume }, { "bin", "add", "F", "F", W } }, clear_frame(),
      { { "dispatch", target } })
  end
  local function binary(p, i)
    return produce(i, 2, function(d) return { { "bin", p, d, at(2), at(1) } } end)
  end
  local function arith(p, i)
    local op = binary(p, i)
    local other = op
    if p == "add" then
      -- a table's metatable goes on the stack, is checked, and its @add is called with (a, b)
      local hook = cat({ { "load", "x", at(2), META } }, PUSH "x",
        checked({ is_test(hir.TABLE, 1) }, cat({ { "promote", 1, "shape" }, { "load", "sh", at(1), SHAPE },
          { "kget", "hi", "slots", "sh", hir.SYM_ADD }, { "bin", "le", "c", 0, "hi" },
          { "if", "c", cat({ { "load", "hk", at(1), "hi" } }, DROP(1), call_to("hk", i.next)),
            { { "halt", ERR_TYPE } } } })))
      other = cat(hir.has_tag("c", at(2), hir.TABLE), { { "if", "c", hook, op } })
    end
    return cat(hir.has_tag("c", at(2), hir.INT), { { "if", "c",
      cat(hir.has_tag("c", at(1), hir.INT), { { "if", "c", op, op } }), other } })
  end
  -- an index is in bounds: below the length, and not negative; each is a test of its own
  local function in_bounds(ka, ki)
    return { pre = { { "load", "n", at(ka), LEN }, { "bin", "lt", "c", at(ki), "n" } }, c = "c", err = ERR_BOUNDS },
           { pre = { { "bin", "le", "c", 0, at(ki) } }, c = "c", err = ERR_BOUNDS }
  end
  -- a field access promotes the table's shape: with it known, the field's slot is a constant
  local function field(k, key, found, missing)
    return checked({ is_test(hir.TABLE, k) }, cat({ { "promote", k, "shape" }, { "load", "sh", at(k), SHAPE },
      { "kget", "ix", "slots", "sh", key }, { "bin", "le", "c", 0, "ix" }, { "if", "c", found, missing } }))
  end
  local function read_word(i)
    return produce(i, 2, function(d) return { { "load", d, at(2), at(1) } } end)
  end
  local function write_word() return cat({ { "store", at(3), at(2), at(1) } }, DROP(3)) end
  local function header(i, offset)
    return produce(i, 1, function(d) return { { "load", d, at(1), offset } } end)
  end

  local handlers = {
    push = function(i) return cat(fetch(i[2], "v"), PUSH "v", i.last and put(i[2], 0) or {}) end,
    pop = function(i) return cat(put(i[2], at(1)), DROP(1)) end,
    perm = function(i)                           -- operand order: a renaming of the top cells
      local n, l = i[2], {}
      for j = 1, n do l[#l + 1] = { "mov", "p" .. j, at(n - i[2 + j] + 1) } end
      for j = 1, n do l[#l + 1] = { "store", "M", j - n - 1, "p" .. j } end
      for j = 1, n do l[#l + 1] = { "const", "p" .. j, 0 } end
      return l
    end,
    bin = function(i)
      local p = i[2]
      if p == "add" or p == "sub" or p == "mul" then return arith(p, i) end
      if p == "mod" then return checked({ is_test(hir.INT, 2), is_test(hir.INT, 1),
        { pre = { { "bin", "ne", "c", at(1), 0 } }, c = "c", err = ERR_ZERO } }, binary(p, i)) end
      return binary(p, i)
    end,
    tag = function(i) return produce(i, 1, function(d) return { { "tag", d, at(1) } } end) end,
    load = read_word,
    store = write_word,
    alloc = function(i) return produce(i, 1, function(d) return { { "alloc", d, at(1) } } end) end,
    anew = function(i) return checked({ is_test(hir.INT, 1) }, cat({ { "mov", "n", at(1) } },
      produce(i, 1, function(d) return { { "alloc", d, "n" }, { "store", d, TAG, hir.ARRAY },
        { "store", d, LEN, "n" } } end))) end,
    alen = function(i) return checked({ is_test(hir.ARRAY, 1) }, header(i, LEN)) end,
    aget = function(i)
      return checked({ is_test(hir.ARRAY, 2), is_test(hir.INT, 1), in_bounds(2, 1) }, read_word(i))
    end,
    aset = function()
      return checked({ is_test(hir.ARRAY, 3), is_test(hir.INT, 2), in_bounds(3, 2) }, write_word())
    end,
    tnew = function(i) return produce(i, 0, function(d) return { { "alloc", d, 0 }, { "store", d, TAG, hir.TABLE },
      { "store", d, META, 0 }, { "store", d, SHAPE, 0 } } end) end,
    tget = function(i)
      return field(1, i[2], produce(i, 1, function(d) return { { "load", d, at(1), "ix" } } end),
        produce(i, 1, function(d) return { { "const", d, 0 } } end))
    end,
    tset = function(i)
      return field(2, i[2], cat({ { "store", at(2), "ix", at(1) } }, DROP(2)), cat({
        { "kget", "ix", "count", "sh" }, { "kget", "ns", "successor", "sh", i[2] },
        { "store", at(2), "ix", at(1) }, { "store", at(2), SHAPE, "ns" } }, DROP(2)))
    end,
    tmeta = function(i) return checked({ is_test(hir.TABLE, 1) }, header(i, META)) end,
    tsetmeta = function() return checked({ is_test(hir.TABLE, 2) },
      cat({ { "store", at(2), META, at(1) } }, DROP(2))) end,
    call = function(i) return call_to(i[2], i.next) end,
    tail = function(i) return cat(clear_frame(), { { "dispatch", i[2] } }) end,
    ret = function()                             -- the callee's frame is gone with its cells
      local l = { { "bin", "sub", "F", "F", W }, { "load", "ip", "F", NLOC }, { "store", "F", NLOC, 0 } }
      for k = 0, NLOC - 1 do l[#l + 1] = { "store", "F", W + k, 0 } end
      l[#l + 1] = { "dispatch", "ip" }
      return l
    end,
    halt = function() return { { "halt", at(1) } } end,
    bump = function(i) return { { "bin", "add", i[2], i[2], i[3] } } end,
    exit = function(i)
      if not i[3] then return { { "exit", i[2] } } end
      return cat({ { "mov", "v", at(1) } }, DROP(1), { { "exit", i[2], "v" } })
    end,
  }

  local function run_list(list)
    local body = {}
    for _, i in ipairs(list) do
      local op = i[1]
      local fragment
      if i.returned then
        -- Only a return reaches it, at its address; without one, nothing does.
        fragment = i.ip and { { "block", cat({ { "break", 0 }, { "const", "ip", i.ip } }, handlers.pop(i)) } } or {}
      else
        if i.ip then body[#body + 1] = { "const", "ip", i.ip } end
        if op == "if" then
          local function arm(l) return cat({ { "const", "x", 0 } }, run_list(l)) end
          fragment = cat({ { "mov", "x", at(1) } }, DROP(1), { { "if", "x", arm(i[2]), arm(i[3]), after = i.after } })
        elseif op == "block" or op == "loop" then
          fragment = { { op, run_list(i[2]), live = i.live, after = i.after } }
        elseif op == "break" or op == "cont" then fragment = { i }
        else
          fragment = assert(handlers[op], op)(i)
          for _, s in ipairs(util.sorted_keys(hir.assigned(fragment))) do
            if SCRATCH[s] then fragment[#fragment + 1] = { "const", s, 0 } end
          end
        end
      end
      if i.inputs and fragment[1] then fragment[1].inputs = i.inputs end
      for _, n in ipairs(fragment) do body[#body + 1] = n end
    end
    return body
  end
  return run_list(code)
end

-- INTERP instantiated over a whole program, as the graph LBBV walks: its statements are nodes
-- { op, st (the statement), next (the node after it), and for an `if` cond, t and e (its arms) }.
-- Node HEADER is the dispatch point: the node to run is the one at `address[ip]`.
vm.HEADER = 0
function vm.instantiate(functions, order)
  local nodes, address = {}, {}
  local function flatten(list, cont, loops)
    for i = #list, 1, -1 do
      local st = list[i]
      local n = { op = st[1], st = st }
      nodes[#nodes + 1] = n
      local id = #nodes
      if n.op == "const" and st[2] == "ip" then address[st[3]] = id end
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
  for _, name in ipairs(order) do flatten(vm.INTERP(functions[name]), nil, {}) end
  return { nodes = nodes, address = address }
end

-- Room on the stacks: a unit that reaches memory past its frame or above M first makes sure it
-- exists (`ensure`).
function vm.make_room(list)
  local need = {}
  local function reach(l)
    for _, x in ipairs(l) do
      if type(x) == "table" then reach(x)
      else
        local b, o = cell_of(x)
        if b == "S" and o >= 0 then need.M = math.max(need.M or 0, o + 1)
        elseif b == "L" and o > NLOC then need.F = math.max(need.F or 0, o + 1) end
      end
    end
  end
  reach(list)
  local r = {}
  if need.M then r[#r + 1] = { "ensure", "M", need.M } end
  if need.F then r[#r + 1] = { "ensure", "F", need.F } end
  return cat(r, list)
end

return vm
