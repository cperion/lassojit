-- The hybrid register-stack VM, and its interpreter INTERP written in HIR (docs/JIT.md § The registerized VM).
--
-- Machine state (matching native/abi.h and the copy-and-patch stencils):
--   fp        fixed frame pointer for the current activation. fp[0..locals-1] are frame local slots;
--             fp[-1] holds the caller's return IP; negative offsets below -1 belong to callers' frames.
--             fp never moves during expression evaluation — only across call (+frame_size) and return (-frame_size).
--   r0..r7    8 general-purpose word registers (parameters, locals, loop-carried values).
--   t0..t2    3 evaluation-stack registers (ephemeral expression stack, addressed directly by static depth).
--   f0..f7    8 XMM float registers (r0..r4 -> f0..f4, t0..t2 -> f5..f7 for proven FLOATs).
--
-- Calling convention: arguments 0..7 arrive in r0..r7 (excess in fp[8..]). A call saves the caller's
-- live banked registers into their frame slots fp[k], stores the return IP at fp[locals], advances fp
-- by locals+1, and dispatches. A return leaves its result in t0, loads the return IP from fp[-1], and
-- dispatches back to the caller's post-call stub, which restores fp and reloads the saved registers.
-- A tail call reuses fp and fp[-1] directly.
local alu = require "alu"
local hir = require "hir"
local util = require "util"
local memory = require "memory"

local cat = util.cat

local vm = {}

vm.NREGS, vm.NTEMPS, vm.NFREGS = 8, 3, 8
vm.REGS, vm.FREGS, vm.TEMPS, vm.ALL_REGS = {}, {}, {}, {}
local floats, is_reg, is_freg = {}, {}, {}
for i = 1, vm.NFREGS do
  local f = "f" .. (i - 1)
  vm.FREGS[i] = f
  is_freg[f] = true
end
for i = 1, vm.NREGS do
  local r = "r" .. (i - 1)
  vm.REGS[i] = r
  vm.ALL_REGS[#vm.ALL_REGS + 1] = r
  is_reg[r] = true
  if i <= 5 then floats[r] = vm.FREGS[i] end
end
for i = 1, vm.NTEMPS do
  local t = "t" .. (i - 1)
  vm.TEMPS[i] = t
  vm.ALL_REGS[#vm.ALL_REGS + 1] = t
  is_reg[t] = true
  floats[t] = vm.FREGS[5 + i]
end

vm.RET_REGS = { "t0", "t1", "t2", "r1", "r2", "r3", "r4", "r5", "r6", "r7" }
vm.MAX_RETS = #vm.RET_REGS

function vm.is_reg(x) return is_reg[x] == true end
function vm.is_freg(x) return is_freg[x] == true end
function vm.register(i) return i and vm.REGS[i] or nil end
function vm.home(r, kind) return kind == hir.FLOAT and floats[r] or r end

-- Entry argument register names for a function taking `n` arguments.
function vm.arguments(n)
  local regs = {}
  for i = 1, math.min(n, vm.NREGS) do regs[vm.REGS[i]] = true end
  return regs
end

-- Live registers at a point with live local set `live_locals`, register `bank`, and eval depth `h`.
function vm.live_regs(live_locals, bank, h)
  local regs = {}
  if h and h < 0 then
    regs.r0 = true
    for j = 1, -h do regs[vm.RET_REGS[j]] = true end
    return regs
  end
  if bank then
    for name, idx in pairs(bank) do
      local k = memory.slot(name)
      if not k or not live_locals or live_locals[k] then
        local r = vm.register(idx)
        if r then regs[r] = true end
      end
    end
  end
  for j = 1, math.min(h or 0, vm.NTEMPS) do regs[vm.TEMPS[j]] = true end
  return regs
end

-- The eval-stack operands an instruction pops and pushes. `arity`: a function's entry -> its parameter count.
local function effect(i, arity)
  local op = i[1]
  local result = i.to and 0 or 1
  if op == "push" then return 0, 1
  elseif op == "pop" then return 1, 0
  elseif op == "frame" then return 0, 0
  elseif op == "bin" or op == "load" or op == "loadk" then return 2, result
  elseif op == "kget" then return (i[2] == "count" or i[2] == "ast") and 1 or 2, result
  elseif op == "tag" or op == "un" or op == "alloc" or op == "promote" or op == "promotev" then return 1, result
  elseif op == "store" then return 3, 0
  elseif op == "call" then return arity[i[2]], 1
  elseif op == "calli" then return i[2] + 1, 1
  elseif op == "mcall" then return arity[i[2]], 0
  elseif op == "mcalli" then return i[2] + 1, 0
  elseif op == "mret" then return i[2], 0
  elseif op == "ffi" then return #hir.signature(i[3]), result
  elseif op == "ralloc" or op == "addr" then return 1, result
  elseif op == "rload" then return 2, result
  elseif op == "rstore" then return 3, 0
  elseif op == "smark" then return 0, result
  elseif op == "sreset" or op == "throw" then return 1, 0
  elseif op == "cstr" then return 0, result
  elseif op == "if" then return 1, 0 end
  return 0, 0                                    -- perm, loop, block; and what ends a list
end

-- INTERP over LIR `code`: the HIR the VM runs for it, one handler per instruction, written directly
-- in the stencil shape over `fp`, `r0..r7`, and `t0..t2`.
--
-- Eval-stack positions 0..2 are `t0..t2` directly (overflow >= 3 uses fp[locals+1+...]).
-- Banked locals are `r0..r7` directly; unbanked locals are `fp[k]`.
function vm.INTERP(code, fn)
  local bank = code[1].bank or {}
  local L = fn.locals
  local h = 0                                    -- current eval-stack depth

  local function eval_slot(idx)
    if idx < vm.NTEMPS then return vm.TEMPS[idx + 1] end
    return { "fp", L + 1 + (idx - vm.NTEMPS) }
  end
  local function at(k) return eval_slot(h - k) end
  local function clear(slot)
    if type(slot) == "table" then return { "store", slot[1], slot[2], 0 } end
    return { "const", slot, 0 }
  end
  local function place_in(x)
    if bank[x] then return vm.REGS[bank[x]] end
    local k = memory.slot(x)
    return k and { "fp", k } or x
  end

  -- An operation consuming k eval-stack operands: `f(dst)` computes its result into dst.
  local function produce(i, k, f)
    local dst = i.to and place_in(i.to) or (k == 0 and eval_slot(h) or at(k))
    local l = f(dst)
    l[1].ends = {}
    for j = 1, k do l[1].ends[j] = at(j) end
    local drop_from = i.to and (h - k) or (h - k + 1)
    for idx = drop_from, h - 1 do l[#l + 1] = clear(eval_slot(idx)) end
    return l
  end

  local function set_callee_dest(l, dest_spec)
    if not dest_spec or dest_spec == 0 then
      l[#l + 1] = { "const", "dest", 0 }
    elseif dest_spec == 2 then
      l[#l + 1] = { "bin", "eq", "_d", "dest", 1 }
      l[#l + 1] = { "if", "_d", { { "const", "dest", 2 } }, { { "const", "dest", 1 } } }
      l[#l + 1] = { "const", "_d", 0 }
    end
  end

  local function call_to(target, i, n, prefix)
    local l = prefix or {}
    local live_after = fn.live[i.next]
    local resume_base = -(i.ip * 8)
    local catch_base = resume_base - 4
    local multi = i.rets ~= nil
    local written, written_list = {}, {}
    if multi then
      if i.nret then
        local s = memory.slot(i.nret)
        written[s] = true; written_list[#written_list + 1] = s
      end
      for _, d in ipairs(i.rets) do
        local s = memory.slot(d)
        if not written[s] then written[s] = true; written_list[#written_list + 1] = s end
      end
    end
    -- Read arguments into temporaries and clear the eval stack.
    for j = 1, n do l[#l + 1] = { "mov", "p" .. j, eval_slot(j - 1) } end
    for j = 1, n do l[#l + 1] = clear(eval_slot(j - 1)) end
    -- Save caller's live banked registers into their own frame slots fp[k].
    local saved = {}
    for k = 0, L - 1 do
      local r = bank["L" .. k]
      if r and live_after and live_after[k] and not written[k] then
        saved[#saved + 1] = { k, vm.REGS[r] }
        l[#l + 1] = { "store", "fp", k, vm.REGS[r] }
      end
    end
    for r = 1, vm.NREGS do l[#l + 1] = { "const", vm.REGS[r], 0 } end
    -- Place arguments in r0..r7 (overflow in callee's fp[8..]).
    for j = 1, math.min(n, vm.NREGS) do l[#l + 1] = { "mov", vm.REGS[j], "p" .. j } end
    for j = vm.NREGS + 1, n do l[#l + 1] = { "store", "fp", L + j, "p" .. j } end
    for j = 1, n do l[#l + 1] = { "const", "p" .. j, 0 } end
    -- Encode (resume_ip, caller_dest) in one return IP at fp[L], advance fp by L+1, and dispatch.
    if i.pcall then l[#l + 1] = { "mov", "_pcd", "dest" } end
    l[#l + 1] = { "bin", "sub", "_rip", resume_base, "dest" }
    l[#l + 1] = { "store", "fp", L, "_rip" }
    l[#l + 1] = { "const", "_rip", 0 }
    set_callee_dest(l, i.dest)
    l[#l + 1] = { "bin", "add", "fp", "fp", L + 1 }
    if i.pcall then
      l[#l + 1] = { "dispatch", target, argc = n, pcall_catch = catch_base, pcall_dest = "_pcd" }
    else
      l[#l + 1] = { "dispatch", target, argc = n }
    end
    -- Post-call return stub (entered at `resume_base - caller_dest` with results in t0..t2, r1..r7 and nret in r0).
    if i.pcall then
      local normal = {
        { "block", {
          { "const", "dest", 0, address = resume_base },     { "break", 0 },
          { "const", "dest", 1, address = resume_base - 1 }, { "break", 0 },
          { "const", "dest", 2, address = resume_base - 2 },
        } },
        { "bin", "sub", "fp", "fp", L + 1 },
        { "store", "fp", L, 0 },
      }
      if i.nret then
        normal[#normal + 1] = { "bin", "add", "_pnr", "r0", 1 }
        normal[#normal + 1] = { "store", "fp", memory.slot(i.nret), "_pnr" }
        normal[#normal + 1] = { "const", "_pnr", 0 }
      end
      for j = 2, #i.rets do
        local s = memory.slot(i.rets[j])
        normal[#normal + 1] = { "bin", "le", "_pok", j - 1, "r0" }
        normal[#normal + 1] = { "if", "_pok",
          { { "store", "fp", s, vm.RET_REGS[j - 1] } },
          { { "store", "fp", s, alu.NIL } },
          ip = resume_base, locals = L, bank = nil, h = -#i.rets }
        normal[#normal + 1] = { "const", "_pok", 0 }
      end
      if #i.rets >= 1 then
        normal[#normal + 1] = { "store", "fp", memory.slot(i.rets[1]), alu.TRUE }
      end
      for r = 1, vm.NREGS do normal[#normal + 1] = { "const", vm.REGS[r], 0 } end
      for j = 1, vm.NTEMPS do normal[#normal + 1] = { "const", vm.TEMPS[j], 0 } end
      normal[#normal + 1] = { "pcall_pop", ip = i.next, locals = L, bank = nil, h = 0 }
      normal[#normal + 1] = { "break", 0 }
      local caught = {
        { "block", {
          { "const", "dest", 0, address = catch_base },     { "break", 0 },
          { "const", "dest", 1, address = catch_base - 1 }, { "break", 0 },
          { "const", "dest", 2, address = catch_base - 2 },
        } },
        { "bin", "sub", "fp", "fp", L + 1 },
        { "store", "fp", L, 0 },
      }
      if i.nret then caught[#caught + 1] = { "store", "fp", memory.slot(i.nret), 2 } end
      if #i.rets >= 1 then caught[#caught + 1] = { "store", "fp", memory.slot(i.rets[1]), alu.FALSE } end
      if #i.rets >= 2 then caught[#caught + 1] = { "store", "fp", memory.slot(i.rets[2]), "t0" } end
      for j = 3, #i.rets do caught[#caught + 1] = { "store", "fp", memory.slot(i.rets[j]), alu.NIL } end
      for r = 1, vm.NREGS do caught[#caught + 1] = { "const", vm.REGS[r], 0 } end
      for j = 1, vm.NTEMPS do caught[#caught + 1] = { "const", vm.TEMPS[j], 0 } end
      local both = {}
      for _, st in ipairs(normal) do both[#both + 1] = st end
      for _, st in ipairs(caught) do both[#both + 1] = st end
      l[#l + 1] = { "block", both }
    else
      l[#l + 1] = { "block", {
        { "const", "dest", 0, address = resume_base },     { "break", 0 },
        { "const", "dest", 1, address = resume_base - 1 }, { "break", 0 },
        { "const", "dest", 2, address = resume_base - 2 },
      } }
      l[#l + 1] = { "bin", "sub", "fp", "fp", L + 1 }
      l[#l + 1] = { "store", "fp", L, 0 }
      if multi then
        if i.nret then l[#l + 1] = { "store", "fp", memory.slot(i.nret), "r0" } end
        for j, d in ipairs(i.rets) do
          l[#l + 1] = { "store", "fp", memory.slot(d), vm.RET_REGS[j] }
        end
        for r = 1, vm.NREGS do l[#l + 1] = { "const", vm.REGS[r], 0 } end
        for j = 1, vm.NTEMPS do l[#l + 1] = { "const", vm.TEMPS[j], 0 } end
      end
    end
    for _, pair in ipairs(saved) do
      l[#l + 1] = { "load", pair[2], "fp", pair[1] }
      l[#l + 1] = { "store", "fp", pair[1], 0 }
    end
    if multi then
      for _, s in ipairs(written_list) do
        local r = bank["L" .. s]
        if r then
          l[#l + 1] = { "load", vm.REGS[r], "fp", s }
          l[#l + 1] = { "store", "fp", s, 0 }
        end
      end
      local live_at_rip = {}
      if live_after then
        for k in pairs(live_after) do if not written[k] then live_at_rip[k] = true end end
      end
      for d = 0, 2 do
        local rip = resume_base - d
        fn.locals_at[rip], fn.bank_at[rip], fn.h_at[rip], fn.live[rip] = L, nil, -#i.rets, live_at_rip
        if i.pcall then
          local cip = catch_base - d
          fn.locals_at[cip], fn.bank_at[cip], fn.h_at[cip], fn.live[cip] = L, nil, -#i.rets, live_at_rip
        end
      end
    else
      for d = 0, 2 do
        local rip = resume_base - d
        fn.locals_at[rip], fn.bank_at[rip], fn.h_at[rip], fn.live[rip] = L, bank, 1, live_after
      end
    end
    return l
  end

  local function tail_to(target, n, prefix, dest_spec)
    local l = prefix or {}
    for j = 1, n do l[#l + 1] = { "mov", "p" .. j, eval_slot(j - 1) } end
    for j = 1, n do l[#l + 1] = clear(eval_slot(j - 1)) end
    for r = 1, vm.NREGS do l[#l + 1] = { "const", vm.REGS[r], 0 } end
    for k = 0, L - 1 do l[#l + 1] = { "store", "fp", k, 0 } end
    for j = 1, math.min(n, vm.NREGS) do l[#l + 1] = { "mov", vm.REGS[j], "p" .. j } end
    for j = vm.NREGS + 1, n do l[#l + 1] = { "store", "fp", j - 1, "p" .. j } end
    for j = 1, n do l[#l + 1] = { "const", "p" .. j, 0 } end
    set_callee_dest(l, dest_spec)
    l[#l + 1] = { "dispatch", target, argc = n }
    return l
  end

  local handlers = {
    frame = function()
      local l, param_reg = {}, {}
      for k = 0, fn.params - 1 do
        local r = bank["L" .. k]
        if r then param_reg[r] = true end
      end
      for k = fn.params, L - 1 do
        local r = bank["L" .. k]
        if not r or not param_reg[r] then l[#l + 1] = clear(place_in("L" .. k)) end
      end
      if #l == 0 then l[1] = { "const", "t0", 0 } end
      return l
    end,
    push = function(i)
      local src, dst = place_in(i[2]), eval_slot(h)
      local l = { { "mov", dst, src } }
      if i.last then l[2] = clear(src) end
      return l
    end,
    pop = function(i)
      local src = at(1)
      return { { "mov", place_in(i[2]), src }, clear(src) }
    end,
    perm = function(i)
      local n, l = i[2], {}
      for j = 1, n do l[#l + 1] = { "mov", "p" .. j, at(n - i[2 + j] + 1) } end
      for j = 1, n do l[#l + 1] = { "mov", at(n - j + 1), "p" .. j } end
      for j = 1, n do l[#l + 1] = { "const", "p" .. j, 0 } end
      return l
    end,
    bin = function(i) return produce(i, 2, function(d) return { { "bin", i[2], d, at(2), at(1) } } end) end,
    un = function(i) return produce(i, 1, function(d) return { { "un", i[2], d, at(1) } } end) end,
    tag = function(i) return produce(i, 1, function(d) return { { "tag", d, at(1) } } end) end,
    load = function(i) return produce(i, 2, function(d) return { { "load", d, at(2), at(1) } } end) end,
    loadk = function(i) return produce(i, 2, function(d) return { { "load", d, at(2), at(1), kind = i[2] } } end) end,
    store = function()
      return { { "store", at(3), at(2), at(1) }, clear(at(3)), clear(at(2)), clear(at(1)) }
    end,
    alloc = function(i) return produce(i, 1, function(d) return { { "alloc", d, at(1), i[2] or 0 } } end) end,
    promote = function(i) return produce(i, 1, function(d) return { { "promote", d, at(1), i[2] } } end) end,
    promotev = function(i) return produce(i, 1, function(d) return { { "promote", d, at(1) } } end) end,
    kget = function(i)
      local k = (i[2] == "count" or i[2] == "ast") and 1 or 2
      return produce(i, k, function(d) return { { "kget", d, i[2], at(k), k == 2 and at(1) or nil } } end)
    end,
    call = function(i) return call_to(i[2], i, fn.arity[i[2]]) end,
    calli = function(i)
      local fn_slot = at(1)
      return call_to("hk", i, i[2], { { "mov", "hk", fn_slot }, clear(fn_slot) })
    end,
    mcall = function(i) return call_to(i[2], i, fn.arity[i[2]]) end,
    mcalli = function(i)
      local fn_slot = at(1)
      return call_to("hk", i, i[2], { { "mov", "hk", fn_slot }, clear(fn_slot) })
    end,
    tail = function(i) return tail_to(i[2], fn.arity[i[2]], nil, i.dest) end,
    taili = function(i)
      local fn_slot = at(1)
      return tail_to("hk", i[2], { { "mov", "hk", fn_slot }, clear(fn_slot) }, 0)
    end,
    ret = function()
      local src = at(1)
      local l = {}
      if src ~= "t0" then l[#l + 1] = { "mov", "t0", src } end
      l[#l + 1] = { "load", "ip", "fp", -1 }
      l[#l + 1] = { "const", "r0", 1 }
      for r = 2, vm.NREGS do l[#l + 1] = { "const", vm.REGS[r], 0 } end
      for j = 2, vm.NTEMPS do l[#l + 1] = { "const", vm.TEMPS[j], 0 } end
      for k = 0, L - 1 do l[#l + 1] = { "store", "fp", k, 0 } end
      l[#l + 1] = { "dispatch", "ip", ret = 1 }
      return l
    end,
    mret = function(i)
      local k = i[2]
      local l = {}
      for j = 1, k do l[#l + 1] = { "mov", "p" .. j, eval_slot(j - 1) } end
      for j = 1, k do l[#l + 1] = clear(eval_slot(j - 1)) end
      l[#l + 1] = { "load", "ip", "fp", -1 }
      for r = 1, vm.NREGS do l[#l + 1] = { "const", vm.REGS[r], 0 } end
      for j = 1, vm.NTEMPS do l[#l + 1] = { "const", vm.TEMPS[j], 0 } end
      for s = 0, L - 1 do l[#l + 1] = { "store", "fp", s, 0 } end
      for j = 1, k do l[#l + 1] = { "mov", vm.RET_REGS[j], "p" .. j } end
      for j = 1, k do l[#l + 1] = { "const", "p" .. j, 0 } end
      l[#l + 1] = { "const", "r0", k }
      l[#l + 1] = { "dispatch", "ip", ret = k }
      return l
    end,
    ffi = function(i)
      local k = #hir.signature(i[3])
      return produce(i, k, function(d)
        local st = { "ffi", d, i[2], i[3] }
        for j = k, 1, -1 do st[#st + 1] = at(j) end
        return { st }
      end)
    end,
    ralloc = function(i) return produce(i, 1, function(d) return { { "ralloc", d, at(1), i[2] or 0 } } end) end,
    rload = function(i) return produce(i, 2, function(d) return { { "rload", d, i[2], at(2), at(1) } } end) end,
    rstore = function(i)
      return { { "rstore", i[2], at(3), at(2), at(1) }, clear(at(3)), clear(at(2)), clear(at(1)) }
    end,
    addr = function(i) return produce(i, 1, function(d) return { { "addr", d, at(1) } } end) end,
    smark = function(i) return produce(i, 0, function(d) return { { "smark", d } } end) end,
    sreset = function() return { { "sreset", at(1) }, clear(at(1)) } end,
    cstr = function(i) return produce(i, 0, function(d) return { { "cstr", d, i[2] } } end) end,
    halt = function() return { { "halt", at(1) } } end,
    throw = function() return { { "throw", at(1) } } end,
  }

  local function run_list(list, height)
    local body = {}
    h = height
    for _, i in ipairs(list) do
      local op = i[1]
      fn.locals_at[i.ip], fn.bank_at[i.ip], fn.h_at[i.ip] = L, bank, h
      local inputs
      if i.inputs then
        inputs = {}
        for s, kind in pairs(i.inputs) do
          local j = s:match("^@(%d+)$")
          if j then inputs[at(tonumber(j))] = kind
          else inputs[place_in(s)] = kind end
        end
      end
      local fragment
      if op == "if" then
        local cond = at(1)
        local saved_h = h
        local function arm(l) return cat({ { "const", "x", 0 } }, run_list(l, saved_h - 1)) end
        local branch = { "if", "x", arm(i[2]), arm(i[3]),
                         ip = i.ip, locals = L, bank = bank, h = saved_h - 1 }
        h = saved_h
        fragment = { { "mov", "x", cond }, clear(cond), branch }
      elseif op == "block" or op == "loop" then
        local saved_h = h
        fragment = { { op, run_list(i[2], saved_h) } }
        h = saved_h
      elseif op == "break" or op == "cont" then fragment = { i }
      else
        fragment = assert(handlers[op], op)(i)
        if fragment[1][1] == "promote" then
          fragment[1].ip, fragment[1].locals, fragment[1].bank, fragment[1].h = i.ip, L, bank, h
        end
      end
      local first = fragment[1]
      first.address, first.inputs = i.ip, inputs
      for _, n in ipairs(fragment) do body[#body + 1] = n end
      local pops, pushes = effect(i, fn.arity)
      h = h - pops + pushes
    end
    return body
  end
  return run_list(code, 0)
end

vm.HEADER = 0
function vm.instantiate(image, live)
  live = live or image.live
  local nodes, address, locals_at, bank_at, h_at, arity = {}, {}, {}, {}, {}, {}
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
                 live = live, locals_at = locals_at, bank_at = bank_at, h_at = h_at }
    flatten(vm.INTERP(image.functions[name], fn), nil, {})
  end
  local ret_tags, ret_intern, next_ret = {}, {}, -1000000000
  local function intern_ret(rip, tags)
    local keys = {}
    for k in pairs(tags) do keys[#keys + 1] = k end
    if #keys == 0 then return rip end
    table.sort(keys)
    local parts = {}
    for i, k in ipairs(keys) do parts[i] = k .. ":" .. tags[k] end
    local key = rip .. "|" .. table.concat(parts, ",")
    local id = ret_intern[key]
    if id then return id end
    id = next_ret
    next_ret = next_ret - 1
    ret_intern[key] = id
    address[id], locals_at[id], bank_at[id], h_at[id], live[id] =
      address[rip], locals_at[rip], bank_at[rip], h_at[rip], live[rip]
    ret_tags[id] = tags
    return id
  end
  return { nodes = nodes, address = address, locals = locals_at, bank = bank_at, h = h_at, live = live,
           ret_tags = ret_tags, intern_ret = intern_ret }
end

return vm
