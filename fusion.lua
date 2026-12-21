-- Shared INTERP HIR walker and immediate SCC fusion (docs/JIT.md § Block versioning, § Running).
--
-- `fusion.walk` is the single PE loop over J.program.nodes used by both single-block LBBV
-- (lbbv.lua) and SCC fusion. When a walk in `lbbv.run` revisits a component on the stack,
-- `fusion.observe` contracts the cycle and fuses it immediately by re-walking the original
-- INTERP HIR of the SCC's blocks in one PE pass.
local hir = require "hir"
local alu = require "alu"
local vm = require "vm"
local pe = require "pe"
local context = require "context"
local util = require "util"

local cat, copy = util.cat, util.copy

local fusion = {}

-- CPS machine over `P.nodes` (docs/JIT.md § Block versioning).
-- Every INTERP node transitions via a proper Lua tail call `return step(next_id, P, S, nil, exits, k)`.
-- Single-block LBBV uses the default boundary continuation `LBBV_K`; SCC fusion supplies a
-- continuation `k` inheriting from `LBBV_K` to intercept internal edges and inlined transfers.
local step

local function target_of(P, st)
  return { live = P.live[st.ip], locals = st.locals, bank = st.bank, h = st.h, program = P }
end

local LBBV_K = {}
local LBBV_MT = { __index = LBBV_K }

function LBBV_K.folded_promote(id, n, P, S, _, exits, k)
  pe.step(S, n.st, nil)
  return step(n.next, P, S, nil, exits, k)
end

function LBBV_K.promote(id, n, P, S, missing, exits, k)
  local dm = S.env.fp.offset
  local pre, out_len = k.dynamic_fallback and pe.fork(S), #S.out
  local moves, carried, facts = context.leave(S, target_of(P, n.st), missing)
  local ctx = facts(S, n.st.ip)
  local x = { node = id, ctx = ctx, at = function(value)
    local next_ctx = copy(ctx)
    next_ctx.input = value
    return next_ctx
  end }
  if k.dynamic_fallback and k.dynamic_fallback(S, pre, out_len, id, ctx, missing, nil, x) then return 0 end
  exits[#exits + 1] = x
  for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
  pe.emit(S, { "exit", #exits, carried })
  return dm
end

function LBBV_K.folded_if(_, n, P, S, truth, exits, k)
  return step(truth and n.t or n.e, P, S, nil, exits, k)
end

function LBBV_K.branch(_, n, P, S, cv, exits)
  local dm = S.env.fp.offset
  local moves, cond, facts = context.leave(S, target_of(P, n.st), cv)
  local function arm(truth)
    local path = pe.fork(S)
    pe.learn(path, cv, truth)
    return facts(path, n.st.ip)
  end
  exits[#exits + 1] = { node = n.t, ctx = arm(true) }
  exits[#exits + 1] = { node = n.e, ctx = arm(false) }
  local kind = pe.kind_of(S, cv)
  pe.emit(S, { "if", cond, cat(moves, { { "exit", #exits - 1 } }), cat(moves, { { "exit", #exits } }),
               inputs = kind and { [cond] = kind } })
  return dm
end

function LBBV_K.folded_dispatch(_, _, P, S, to_ip, exits, k)
  return step(assert(P.address[to_ip], "invalid dispatch address"), P, S, nil, exits, k)
end

function LBBV_K.dispatch(_, n, P, S, to, exits, k)
  local dm = S.env.fp.offset
  local extra = { argc = n.st.argc, ret = n.st.ret }
  local pre, out_len = k.dynamic_fallback and pe.fork(S), #S.out
  local moves, dest_ip, facts = context.leave(S, { argc = n.st.argc, ret = n.st.ret, program = P }, to)
  local ctx, project = facts(S, nil)
  local x = { node = vm.HEADER, ctx = ctx, at = function(dest)
    return project(dest, { locals = P.locals[dest], live = P.live[dest], bank = P.bank[dest], h = P.h[dest] })
  end }
  if k.dynamic_fallback and k.dynamic_fallback(S, pre, out_len, vm.HEADER, ctx, to, extra, x) then return 0 end
  exits[#exits + 1] = x
  for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
  pe.emit(S, { "exit", #exits, dest_ip })
  return dm
end

local function step_data(id, n, P, S, input, exits, k)
  if n.op == "promote" and input == nil then
    local val = pe.promoted(S, n.st)
    if val ~= nil then return k.folded_promote(id, n, P, S, val, exits, k) end
  end
  local missing = pe.step(S, n.st, input)
  if missing then return k.promote(id, n, P, S, missing, exits, k) end
  return step(n.next, P, S, nil, exits, k)
end

local function step_if(id, n, P, S, _, exits, k)
  local cv = pe.read(S, n.cond)
  if cv.const ~= nil or cv.base then
    return k.folded_if(id, n, P, S, cv.base or alu.truth(cv.const), exits, k)
  end
  return k.branch(id, n, P, S, cv, exits, k)
end

local function step_dispatch(id, n, P, S, _, exits, k)
  if n.st.argc and P.intern_ret then
    local dm = S.env.fp.offset
    local rcell = "S" .. (dm - 1)
    local rv = S.env[rcell]
    local rip = rv and pe.refine(S, rv).const
    if rip and rip < 0 and P.address[rip] and not P.ret_tags[rip] then
      local L, lv = P.locals[rip], P.live[rip]
      if L and lv then
        local tags, base = {}, dm - (L + 1)
        for slot in pairs(lv) do
          if slot >= 0 and slot < L then
            local v = S.env["S" .. (base + slot)]
            local kf = v and pe.kind_of(S, v)
            if kf and kf.tag then tags[slot] = kf.tag end
          end
        end
        local spec = P.intern_ret(rip, tags)
        if spec ~= rip then S.env[rcell] = pe.const(spec) end
      end
    end
  end
  local to = pe.read(S, n.st[2])
  if n.st.pcall_catch then
    local dval = pe.refine(S, pe.read(S, n.st.pcall_dest)).const or 0
    local catch_ip = n.st.pcall_catch - dval
    S.env[n.st.pcall_dest] = nil
    local dm = S.env.fp.offset
    local moves, dest_ip, facts = context.leave(S, { argc = n.st.argc, ret = n.st.ret, program = P, pcall = true }, to)
    local ctx, project = facts(S, nil)
    local x = { node = vm.HEADER, ctx = ctx, hook = "pcall_push", catch_ip = catch_ip }
    if to.const ~= nil then
      x.ctx = project(to.const, { locals = P.locals[to.const], live = P.live[to.const], bank = P.bank[to.const], h = P.h[to.const] })
    else
      x.at = function(dest)
        return project(dest, { locals = P.locals[dest], live = P.live[dest], bank = P.bank[dest], h = P.h[dest] })
      end
    end
    exits[#exits + 1] = x
    for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
    pe.emit(S, { "exit", #exits, dest_ip })
    return dm
  end
  if to.const ~= nil then return k.folded_dispatch(id, n, P, S, to.const, exits, k) end
  return k.dispatch(id, n, P, S, to, exits, k)
end

local function step_skip(_, n, P, S, _, exits, k)
  return step(n.next, P, S, nil, exits, k)
end

local function step_halt(_, n, _, S)
  pe.emit(S, { "halt", pe.operand(S, pe.read(S, n.st[2])) })
  return 0
end

local function step_pcall_pop(_, n, P, S, _, exits)
  local dm = S.env.fp.offset
  local moves, _, facts = context.leave(S, target_of(P, n.st))
  exits[#exits + 1] = { node = n.next, ctx = facts(S, n.st.ip), hook = "pcall_pop" }
  for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
  pe.emit(S, { "exit", #exits, 0 })
  return dm
end

local function step_throw(_, n, _, S, _, exits)
  local v = pe.read(S, n.st[2])
  local dm = S.env.fp.offset
  local carried = pe.operand(S, v)
  exits[#exits + 1] = { hook = "throw" }
  pe.emit(S, { "exit", #exits, carried })
  return dm
end

local STEP = {
  ["if"] = step_if, dispatch = step_dispatch, halt = step_halt,
  pcall_pop = step_pcall_pop, throw = step_throw,
  loop = step_skip, block = step_skip, ["break"] = step_skip, cont = step_skip,
}
for op in pairs(hir.MEANING) do STEP[op] = step_data end

step = function(id, P, S, input, exits, k)
  local n = P.nodes[id]
  if n.st.inputs then pe.bind_inputs(S, n.st.inputs) end
  local fn = STEP[n.op]
  if not fn then error("walk: " .. n.op) end
  return fn(id, n, P, S, input, exits, k)
end

-- Enter the CPS machine at `(node, ip, input)` under PE state `S`.
function fusion.walk(P, S, node, ip, input, exits, k)
  local id = node
  if id == vm.HEADER then
    id = assert(P.address[ip], "invalid dispatch address")
    local tags = P.ret_tags and P.ret_tags[ip]
    if tags then
      local base = S.env.fp.offset - (P.locals[ip] + 1)
      for slot, tag in pairs(tags) do
        local v = pe.bind(S, "S" .. (base + slot))
        if v.id then S.learned[pe.operation(S, "tag", nil, v)] = tag end
      end
    end
  end
  return step(id, P, S, input, exits, k or LBBV_K)
end

-- Context-driven 4-lane AVX2 Vec4 (f64) & Vec4l (exact overflow-checked i32) vectorization
-- of a single-label fused counted loop (bottom-tested, LBBV already peeled the entry check).
local VEC_FBIN = { add = "v4fadd", sub = "v4fsub", mul = "v4fmul", div = "v4fdiv" }
local VEC_IBIN = { add = "v4iadd", sub = "v4isub", mul = "v4imul" }
local function try_vectorize(body, ctx, back_dest, destinations, hoisted_base)
  local used_f, live_f, live_w, written_w = {}, {}, {}, {}
  for _, phys in pairs(ctx.regs) do
    if vm.is_freg(phys) then used_f[phys] = true; live_f[phys] = true
    else live_w[phys] = true end
  end
  for _, o in ipairs(ctx.objects or {}) do
    for _, w in pairs(o.words) do
      if w.reg then
        if vm.is_freg(w.reg) then used_f[w.reg] = true; live_f[w.reg] = true
        else live_w[w.reg] = true end
      end
    end
  end
  local function scan_all(list)
    for _, st in ipairs(list) do
      local f = hir.form(st)
      if f.dst then
        if vm.is_freg(f.dst) then used_f[f.dst] = true
        else written_w[f.dst] = true end
      end
      if f.ops then
        for _, x in ipairs(f.ops) do
          if vm.is_freg(x) then used_f[x] = true end
        end
      end
      if st[1] == "if" then
        scan_all(st[3])
        if not (#st[4] > 0 and st[4][#st[4]][1] == "exit" and not destinations[st[4][#st[4]][2]]) then
          scan_all(st[4])
        end
      elseif f.nested then
        for _, sub in ipairs(f.nested) do scan_all(sub) end
      end
    end
  end
  scan_all(body)

  local function alloc_f()
    for _, fr in ipairs(vm.FREGS) do
      if not used_f[fr] then used_f[fr] = true; return fr end
    end
  end

  local iv, lim, lim_st, back_exit, back_mov, back_dst
  local back_mov_used = {}
  local len_checks, len_seen, inv_bounds, inv_seen, checked_int, bcast_used = {}, {}, {}, {}, {}, {}
  local len_of, buf_of, off_of, tag_of = {}, {}, {}, {}
  local lanes, reg_f, reducers, ireducers, read_bufs, wrote_bufs = {}, {}, {}, {}, {}, {}
  local function mark_buf(tbl, key, ct)
    tbl[key] = tbl[key] and (tbl[key] ~= ct and "any" or ct) or ct
  end
  local vec_stmts, saw_vec, saw_step, saw_store, saw_guard, saw_commit = {}, false, false, false, false, false
  local scratch_f

  local function emit_v(st) vec_stmts[#vec_stmts + 1] = st end
  local function f_of(x) return reg_f[x] or (vm.is_freg(x) and x or nil) end
  local function dst_freg(d)
    if vm.is_freg(d) and not live_f[d] then return d end
    if not live_f[d] or (reducers[d] and back_dst[d]) then return alloc_f() end
    return nil
  end
  local function broadcast(x)
    scratch_f = scratch_f or alloc_f()
    if not scratch_f then return nil end
    if alu.is(x) then
      emit_v { "v4bcastg", scratch_f, alu.kind(x) == "int" and alu.float(x) or x }
      return scratch_f
    end
    local fx = f_of(x)
    if fx and not lanes[fx] then
      bcast_used[fx] = true
      emit_v { "v4bcast", scratch_f, fx }
      return scratch_f
    end
    return nil
  end
  local function ibroadcast(st, x)
    scratch_f = scratch_f or alloc_f()
    if not scratch_f then return nil end
    if alu.kind(x) == "int"
       or (type(x) == "string" and not vm.is_freg(x) and not written_w[x]
           and st.inputs and st.inputs[x] and st.inputs[x].tag == hir.INT) then
      emit_v { "v4ibcast", scratch_f, x }
      return scratch_f
    end
    return nil
  end

  local function find_iv(list)
    for i = 1, #list do
      local st = list[i]
      if st[1] == "bin" and st[2] == "add" and st[3] == st[4] and st[5] == 1 and vm.is_reg(st[3]) then
        iv = st[3]
      elseif st[1] == "if" then
        local prev = list[i - 1]
        local n = #st[3]
        if n >= 1 and st[3][n][1] == "exit" and destinations[st[3][n][2]] == back_dest then
          local movs, dsts, ok_back = {}, {}, true
          for j = 1, n - 1 do
            local ms = st[3][j]
            local dst, src = ms[2], ms[3]
            local dst_ok = (vm.is_freg(dst) and live_f[dst]) or (vm.is_reg(dst) and live_w[dst])
            local src_virt = type(src) == "string" and not vm.is_reg(src) and not vm.is_freg(src)
            local same_bank = (vm.is_freg(dst) and vm.is_freg(src))
                           or (vm.is_reg(dst) and vm.is_reg(src))
            if ms[1] ~= "mov" or not dst_ok or not (src_virt or same_bank) or dst == src
               or movs[src] or dsts[dst] or movs[dst] or dsts[src]
               or live_f[src] or live_w[src] then
              ok_back = false; break
            end
            movs[src] = dst
            dsts[dst] = true
          end
          if ok_back and prev and prev[1] == "bin" and prev[2] == "lt" and prev[3] == st[2] and prev[4] == iv then
            lim = prev[5]
            lim_st = prev
            back_exit = st
            back_mov = movs
            back_dst = dsts
          end
        else
          find_iv(st[3])
        end
      end
    end
  end
  find_iv(body)
  if not (iv and lim and back_exit) then return nil end
  if not ((alu.kind(lim) == "int" and lim <= 0x7ffffffb)
       or (type(lim) == "string" and vm.is_reg(lim) and not written_w[lim]
           and lim_st and lim_st.inputs and lim_st.inputs[lim] and lim_st.inputs[lim].tag == hir.INT)) then
    return nil
  end
  lanes[iv] = "strided"

  local saved_reg, seen_write, read_cnt = {}, {}, {}
  local function count_reads(list)
    for _, st in ipairs(list) do
      if st ~= back_exit then
        local f = hir.form(st)
        if f.ops then
          for _, x in ipairs(f.ops) do
            if type(x) == "string" and not vm.is_reg(x) and not vm.is_freg(x) then
              read_cnt[x] = (read_cnt[x] or 0) + 1
            end
          end
        end
        if f.nested then for _, sub in ipairs(f.nested) do count_reads(sub) end end
      end
    end
  end
  count_reads(body)

  local function walk_stmts(list)
    for i = 1, #list do
      local st = list[i]
      local op = st[1]
      local raw_dsts = hir.defs(st)
      if st == back_exit then
        return true
      elseif op == "mov" then
        local dst, src = st[2], st[3]
        if type(dst) == "string" and not vm.is_reg(dst) and not vm.is_freg(dst) then
          if (read_cnt[dst] or 0) == 0 and not back_mov[dst] then
            -- Dead temp copy: skip.
          elseif vm.is_reg(src) and not seen_write[src] and back_mov[dst] == src then
            saved_reg[dst] = src
            back_mov_used[dst] = true
          else
            return false
          end
        else
          return false
        end
      elseif op == "if" then
        local prev = list[i - 1]
        if prev and prev[1] == "bin" and prev[3] == st[2] and #st[4] > 0 and st[4][#st[4]][1] == "exit"
           and not destinations[st[4][#st[4]][2]] then
          local p, a, b = prev[2], prev[4], prev[5]
          if p == "le" and a == 0 and b == iv then
            if not walk_stmts(st[3]) then return false end
          elseif p == "lt" and a == iv and len_of[b] then
            local entry = len_of[b]
            local lkey = entry.arr .. ":" .. entry.off
            if not len_seen[lkey] then len_seen[lkey] = true; len_checks[#len_checks + 1] = entry end
            if not walk_stmts(st[3]) then return false end
          elseif p == "lt" and a == iv and b == lim then
            if not walk_stmts(st[3]) then return false end
          elseif p == "lt" and a == iv and ((alu.kind(b) == "int")
                 or (type(b) == "string" and not written_w[b]
                     and prev.inputs and prev.inputs[b] and prev.inputs[b].tag == hir.INT)) then
            if not inv_seen[b] then inv_seen[b] = true; inv_bounds[#inv_bounds + 1] = b end
            if not walk_stmts(st[3]) then return false end
          elseif p == "eq" and tag_of[a] and b == hir.INT then
            local target = tag_of[a]
            local ft = reg_f[target]
            if ft and lanes[ft] == "ipacked" then
              if saw_commit then return false end
              emit_v { "_guard", "v4i32ok", ft }
              saw_guard = true
              if not walk_stmts(st[3]) then return false end
            elseif live_w[target] and target ~= iv then
              -- Record for preheader INT check (or ireducer v4i29ok check).
              checked_int[target] = true
              if not walk_stmts(st[3]) then return false end
            else
              return false
            end
          else
            return false
          end
        else
          return false
        end
      elseif op == "tag" then
        if back_mov_used[st[2]] then return false end
        tag_of[st[2]] = st[3]
      elseif op == "load" and st[4] == hir.LEN and type(st[3]) == "string" and not written_w[st[3]] then
        if back_mov_used[st[2]] then return false end
        len_of[st[2]] = { arr = st[3], off = hir.LEN }
      elseif op == "load" and st[4] == 0 and type(st[3]) == "string" and not written_w[st[3]]
             and st.inputs and st.inputs[st[3]] and st.inputs[st[3]].tag == hir.TABLE then
        if back_mov_used[st[2]] then return false end
        len_of[st[2]] = { arr = st[3], off = 0 }
      elseif op == "load" and st[4] == hir.GROW_BUF and type(st[3]) == "string" and not written_w[st[3]] then
        if back_mov_used[st[2]] then return false end
        buf_of[st[2]] = st[3]
        emit_v { "load", st[2], st[3], hir.GROW_BUF }
      elseif op == "load" and type(st[4]) == "number" and st[4] >= 2 and st.kind == hir.RAW
             and type(st[3]) == "string" and not written_w[st[3]] then
        if back_mov_used[st[2]] then return false end
        buf_of[st[2]] = st[3] .. ":" .. st[4]
        emit_v { "load", st[2], st[3], st[4], kind = hir.RAW }
      elseif op == "bin" and ((st[2] == "le" or st[2] == "lt") and (st[4] == iv or st[5] == iv)
                              or (st[2] == "eq" and tag_of[st[4]] and st[5] == hir.INT)) then
        if not (list[i + 1] and list[i + 1][1] == "if" and list[i + 1][2] == st[3]) then return false end
      elseif op == "bin" and st[2] == "mul" and st[4] == iv and (st[5] == 8 or st[5] == 4) then
        if back_mov_used[st[3]] then return false end
        off_of[st[3]] = st[5]
      elseif op == "bin" and st[2] == "add" and st[3] == iv and st[4] == iv and st[5] == 1 then
        if saw_step then return false end
        saw_step = true
        saw_commit = true
        emit_v { "bin", "add", iv, iv, 4, kind = hir.INT, inputs = { [iv] = { tag = hir.INT } } }
      elseif op == "rload" and ((st[3] == "f64" and off_of[st[5]] == 8) or (st[3] == "i32" and off_of[st[5]] == 4))
             and type(st[4]) == "string" and st.inputs and st.inputs[st[4]] and st.inputs[st[4]].tag == hir.RAW
             and (not written_w[saved_reg[st[4]] or st[4]] or buf_of[st[4]] or saved_reg[st[4]]) then
        if back_mov_used[st[2]] or live_w[st[2]] then return false end
        local base = saved_reg[st[4]] or st[4]
        local fd = st[3] == "f64" and dst_freg(st[2]) or (not live_f[st[2]] and alloc_f() or nil)
        if not fd then return false end
        reg_f[st[2]] = fd
        mark_buf(read_bufs, buf_of[base] or hoisted_base[base] or base, st[3])
        emit_v { st[3] == "f64" and "v4f64ld" or "v4i32ld", fd, base, iv }
        lanes[fd] = st[3] == "f64" and "packed" or "ipacked"
        saw_vec = true
      elseif op == "rstore" and ((st[2] == "f64" and off_of[st[4]] == 8) or (st[2] == "i32" and off_of[st[4]] == 4))
             and type(st[3]) == "string" and st.inputs and st.inputs[st[3]] and st.inputs[st[3]].tag == hir.RAW
             and (not written_w[saved_reg[st[3]] or st[3]] or buf_of[st[3]] or saved_reg[st[3]]) then
        local base = saved_reg[st[3]] or st[3]
        local want = st[2] == "f64" and "packed" or "ipacked"
        local v = f_of(st[5])
        if not v or lanes[v] ~= want then
          v = want == "packed" and broadcast(st[5]) or ibroadcast(st, st[5])
          if not v then return false end
        end
        mark_buf(wrote_bufs, buf_of[base] or hoisted_base[base] or base, st[2])
        emit_v { st[2] == "f64" and "v4f64st" or "v4i32st", base, iv, v }
        saw_store = true
        saw_commit = true
        saw_vec = true
      elseif op == "bin" and VEC_FBIN[st[2]] then
        local p, d = st[2], st[3]
        local fa, fb = f_of(st[4]), f_of(st[5])
        local la, lb = fa and lanes[fa], fb and lanes[fb]
        local bm = back_mov[d]
        local iw_dst = (not vm.is_freg(d)) and ((bm and vm.is_reg(bm) and bm) or (not back_dst[d] and d or nil)) or nil
        -- Packed i32 reduction into live INT word register `iw_dst`:
        if p == "add" and not back_mov_used[d] and iw_dst and live_w[iw_dst] and iw_dst ~= iv
           and ((iw_dst == st[4] and lb == "ipacked") or (iw_dst == st[5] and la == "ipacked")) then
          local vacc = ireducers[iw_dst]
          if not vacc then vacc = alloc_f(); if not vacc then return false end; ireducers[iw_dst] = vacc end
          scratch_f = scratch_f or alloc_f()
          if not scratch_f then return false end
          local src = (iw_dst == st[4]) and fb or fa
          if saw_commit then return false end
          if bm then back_mov_used[d] = true end
          emit_v { "v4iadd", scratch_f, vacc, src }
          emit_v { "_guard", "v4i29ok", scratch_f }
          emit_v { "mov", vacc, scratch_f }
          saw_guard = true
          saw_commit = true
          saw_vec = true
        -- Packed i32 arithmetic (exact 64-bit lanes):
        elseif VEC_IBIN[p] and (la == "ipacked" or lb == "ipacked") then
          if back_mov_used[d] or live_w[d] or live_f[d] or vm.is_freg(d) then return false end
          local fd = alloc_f()
          if not fd then return false end
          if la ~= "ipacked" then fa = ibroadcast(st, st[4]); if not fa then return false end end
          if lb ~= "ipacked" then fb = ibroadcast(st, st[5]); if not fb then return false end end
          reg_f[d] = fd
          emit_v { VEC_IBIN[p], fd, fa, fb }
          lanes[fd] = "ipacked"
          saw_vec = true
        -- Packed f64 reduction / arithmetic:
        else
          if back_mov_used[d] then return false end
          local target_f = (bm and vm.is_freg(bm) and bm) or (vm.is_freg(d) and not back_dst[d] and d or nil)
          if p == "add" and target_f and live_f[target_f] and not bcast_used[target_f]
             and ((target_f == fa and lb == "packed") or (target_f == fb and la == "packed")) then
            reducers[target_f] = true
            lanes[target_f] = "reduce"
            reg_f[d] = target_f
            if bm then back_mov_used[d] = true end
            emit_v { "v4fadd", target_f, fa, fb }
            saw_commit = true
            saw_vec = true
          elseif la == "packed" or lb == "packed" then
            local fd = dst_freg(d)
            if not fd then return false end
            if la ~= "packed" then fa = broadcast(st[4]); if not fa then return false end end
            if lb ~= "packed" then fb = broadcast(st[5]); if not fb then return false end end
            reg_f[d] = fd
            emit_v { VEC_FBIN[p], fd, fa, fb }
            lanes[fd] = "packed"
            saw_vec = true
          else
            return false
          end
        end
      elseif op == "un" and st[2] == "sqrt" then
        if back_mov_used[st[3]] then return false end
        local fa = f_of(st[4])
        if not (fa and lanes[fa] == "packed") then return false end
        local fd = dst_freg(st[3])
        if not fd then return false end
        reg_f[st[3]] = fd
        emit_v { "v4fsqrt", fd, fa }
        lanes[fd] = "packed"
        saw_vec = true
      else
        return false
      end
      if raw_dsts then
        for _, d in ipairs(raw_dsts) do
          if vm.is_reg(d) then seen_write[d] = true end
        end
      end
    end
    return true
  end

  if not walk_stmts(body) or not (saw_vec and saw_step) then return nil end
  for src in pairs(back_mov) do
    if not back_mov_used[src] then return nil end
  end
  if next(saved_reg) then
    local vec_written_w = {}
    for _, vs in ipairs(vec_stmts) do
      for _, d in ipairs(hir.defs(vs)) do
        if vm.is_reg(d) then vec_written_w[d] = true end
      end
    end
    for _, reg in pairs(saved_reg) do
      if vec_written_w[reg] then return nil end
    end
  end
  local alias_pairs = {}
  for _, wb in ipairs(util.sorted_keys(wrote_bufs)) do
    for _, rb in ipairs(util.sorted_keys(read_bufs)) do
      if wb == rb and saw_guard then return nil end -- in-place store + post-guard not idempotent on bail
      if wb ~= rb and (wrote_bufs[wb] == "any" or read_bufs[rb] == "any" or wrote_bufs[wb] == read_bufs[rb]) then
        if not vm.is_reg(wb) or not vm.is_reg(rb) then return nil end
        alias_pairs[#alias_pairs + 1] = { wb, rb }
      end
    end
  end

  local int_checks = {}
  for _, t in ipairs(util.sorted_keys(checked_int)) do
    if not ireducers[t] then
      if written_w[t] then return nil end
      int_checks[#int_checks + 1] = t
    end
  end

  local ireducer_list = {}
  for _, w in ipairs(util.sorted_keys(ireducers)) do
    ireducer_list[#ireducer_list + 1] = { w, ireducers[w] }
  end
  return { iv = iv, lim = lim, vec_stmts = vec_stmts, reducers = util.sorted_keys(reducers),
           ireducers = ireducer_list, int_checks = int_checks,
           len_checks = len_checks, inv_bounds = inv_bounds, alias_pairs = alias_pairs }
end

local function fuse(J, component)
  local members, P = component.members, J.program
  local member = {}
  for _, e in ipairs(members) do member[e] = true end
  component.extra_links = component.extra_links or {}
  local extra_links = component.extra_links

  -- Edges inside the region into each member: control joins become labels.
  local into = {}
  local function count_exit(x)
    if x.link and member[x.link] then into[x.link] = (into[x.link] or 0) + 1 end
    for _, t in pairs(x.links or {}) do if member[t] then into[t] = (into[t] or 0) + 1 end end
  end
  for _, e in ipairs(members) do
    for _, x in ipairs(e.version.exits) do count_exit(x) end
  end
  for _, x in pairs(extra_links) do count_exit(x) end
  local labels, index = {}, {}
  for _, e in ipairs(members) do
    if into[e] ~= 1 then labels[#labels + 1] = e; index[e] = #labels end
  end
  -- When an SCC has 0 or 1 label, prefer the shallowest-frame member (minimum relative fp)
  -- so cross-call cycles enter in the caller and inline the callee's call/ret completely,
  -- provided the shallowest member cuts every cycle in the SCC.
  if #labels <= 1 then
    local start = labels[1] or members[1]
    local rel = { [start] = 0 }
    local work = { start }
    local best = start
    while #work > 0 do
      local u = table.remove(work)
      if rel[u] < rel[best] then best = u end
      local d = rel[u] + (u.version.dm or 0)
      local function relax(w)
        if w and member[w] and rel[w] == nil then rel[w] = d; work[#work + 1] = w end
      end
      for _, x in ipairs(u.version.exits) do
        relax(x.link)
        for _, t in pairs(x.links or {}) do relax(t) end
      end
    end
    local can_replace = #labels == 0
    if not can_replace and best ~= start then
      -- Check that removing `start` and labeling `best` leaves C \ {best} acyclic.
      local state, cyclic = {}, false
      local function dfs(u)
        state[u] = 1
        local function edge(w)
          if not w or not member[w] or w == best then return end
          if state[w] == 1 then cyclic = true
          elseif not state[w] then dfs(w) end
        end
        for _, x in ipairs(u.version.exits) do
          edge(x.link)
          for _, t in pairs(x.links or {}) do edge(t) end
        end
        state[u] = 2
      end
      for _, e in ipairs(members) do
        if e ~= best and not state[e] then dfs(e) end
      end
      can_replace = not cyclic
    end
    if can_replace then
      labels = { best }; index = { [best] = 1 }
    end
  end

  local exits, destinations, bodies = {}, {}, {}

  local function target_of(c, extra)
    return {
      live = c.ip and P.live[c.ip],
      locals = c.ip and P.locals[c.ip] or c.locals,
      bank = c.ip and P.bank[c.ip],
      h = c.ip and P.h[c.ip],
      regs = c.regs,
      objects = { refs = c.refs, objects = c.objects },
      program = P,
      argc = extra and extra.argc,
      ret = extra and extra.ret,
    }
  end

  local function leave_to(S, c, value, extra)
    local moves, carried = context.leave(S, target_of(c, extra), value)
    for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
    return carried
  end

  local walk_entry
  local cur_entry_val, changed_val
  local can_unroll = #labels == 1 and #members <= 16

  local function refs_match(S, ctx)
    if not next(ctx.refs) then return true end
    local dm = S.env.fp.offset
    for tc in pairs(ctx.refs) do
      local b, o = tc:match("^(%a)(%-?%d+)$")
      local hc = b == "S" and ("S" .. (tonumber(o) + dm)) or tc
      local v = S.env[hc]
      if not (v and v.base) then return false end
    end
    return true
  end

  local function transfer_to(S, target_e, resume_input, extra, unrolled)
    if index[target_e] then
      if cur_entry_val then
        for r, id in pairs(cur_entry_val) do
          local v = S.env[r]
          if not v or pe.resolve(S, v).id ~= id then changed_val[r] = true end
        end
      end
      local c = target_e.version.ctx
      if not refs_match(S, c) then
        local moves, _, facts = context.leave(S, {
          live = c.ip and P.live[c.ip], locals = c.ip and P.locals[c.ip] or c.locals,
          bank = c.ip and P.bank[c.ip], h = c.ip and P.h[c.ip], program = P,
          argc = extra and extra.argc, ret = extra and extra.ret,
        })
        for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
        local eid = #exits + 1
        exits[eid] = { node = target_e.version.node, ctx = facts(S, c.ip) }
        pe.emit(S, { "exit", eid })
        return
      end
      local u = unrolled or 0
      if can_unroll and u < 1 and S.env.fp.offset == 0 then
        walk_entry(S, target_e, resume_input, u + 1)
        return
      end
      local eid = #exits + 1
      exits[eid] = { ctx = c }
      destinations[eid] = index[target_e]
      leave_to(S, c, nil, extra)
      pe.emit(S, { "exit", eid })
    else
      walk_entry(S, target_e, resume_input, unrolled)
    end
  end

  local function leave_exit(S, x, value, extra, unrolled)
    if x.link and member[x.link] then
      transfer_to(S, x.link, nil, nil, unrolled)
      return
    end
    local id = #exits + 1
    exits[id] = x
    local carried = leave_to(S, x.ctx, value, extra)
    pe.emit(S, value ~= nil and { "exit", id, carried } or { "exit", id })
  end

  local function dispatch_dynamic(S, x, val, extra, on_hit, unrolled)
    local keys = {}
    for key, target_e in pairs(x.links or {}) do
      if member[target_e] and refs_match(S, target_e.version.ctx) then keys[#keys + 1] = key end
    end
    if #keys == 0 then
      leave_exit(S, x, val, extra, unrolled)
      return
    end
    table.sort(keys)
    local function test_from(Si, i)
      if i > #keys then
        leave_exit(Si, x, val, extra, unrolled)
        return
      end
      local key = keys[i]
      assert(alu.kind(key) == "int", "a dispatch on a value that is not an int")
      local cond_op = pe.operand(Si, val)
      local test = hir.temp()
      pe.emit(Si, { "bin", "eq", test, cond_op, key, inputs = { [cond_op] = { tag = hir.INT } } })
      local St, Se = pe.fork(Si), pe.fork(Si)
      on_hit(St, key, x.links[key])
      test_from(Se, i + 1)
      pe.emit(Si, { "if", test, St.out, Se.out, after = {}, inputs = { [test] = { tag = hir.INT } } })
    end
    test_from(S, 1)
  end

  walk_entry = function(S, e, resume_input, unrolled)
    local v = e.version
    if v.adapter then leave_exit(S, v.exits[1], nil, nil, unrolled); return end
    local k = setmetatable({
      dynamic_fallback = function(S, pre, out_len, node_id, ctx, val, extra, fresh_x)
        local ekey = node_id .. "@" .. context.key(ctx)
        local x = extra_links[ekey]
        if not x then
          extra_links[ekey] = fresh_x
          return false
        end
        local has_internal = false
        for _, target_e in pairs(x.links or {}) do if member[target_e] then has_internal = true; break end end
        if not has_internal then
          fresh_x.links = x.links
          extra_links[ekey] = fresh_x
          return false
        end
        for idx = #S.out, out_len + 1, -1 do S.out[idx] = nil end
        S.env, S.holder, S.locations, S.heap, S.places, S.learned, S.ops, S.green =
          pre.env, pre.holder, pre.locations, pre.heap, pre.places, pre.learned, pre.ops, pre.green
        dispatch_dynamic(S, x, val, extra, function(Sk, key, target_e)
          transfer_to(Sk, target_e, extra == nil and key or nil, extra, unrolled)
        end, unrolled)
        return true
      end,
      promote = function(id, n, P, S, missing, exits, self_k)
        local x = (v.exits[1] and v.exits[1].node == id) and v.exits[1] or nil
        if not x then return LBBV_K.promote(id, n, P, S, missing, exits, self_k) end
        dispatch_dynamic(S, x, missing, nil, function(Sk, key, target_e)
          transfer_to(Sk, target_e, key, nil, unrolled)
        end, unrolled)
        return 0
      end,
      folded_promote = function(id, n, P, S, val, exits, self_k)
        local x = (v.exits[1] and v.exits[1].node == id) and v.exits[1] or nil
        local target_e = x and x.links and x.links[val]
        if not (target_e and member[target_e]) then
          return LBBV_K.folded_promote(id, n, P, S, val, exits, self_k)
        end
        transfer_to(S, target_e, val, nil, unrolled)
        return 0
      end,
      folded_if = function(id, n, P, S, truth, exits, self_k)
        if not (v.exits[1] and v.exits[2] and v.exits[1].node == n.t and v.exits[2].node == n.e) then
          return LBBV_K.folded_if(id, n, P, S, truth, exits, self_k)
        end
        leave_exit(S, truth and v.exits[1] or v.exits[2], nil, nil, unrolled)
        return 0
      end,
      branch = function(id, n, P, S, cv, exits, self_k)
        if not (v.exits[1] and v.exits[2] and v.exits[1].node == n.t and v.exits[2].node == n.e) then
          return LBBV_K.branch(id, n, P, S, cv, exits, self_k)
        end
        local cond = pe.operand(S, cv)
        local kind = pe.kind_of(S, cv)
        local St, Se = pe.fork(S), pe.fork(S)
        pe.learn(St, cv, true)
        pe.learn(Se, cv, false)
        leave_exit(St, v.exits[1], nil, nil, unrolled)
        leave_exit(Se, v.exits[2], nil, nil, unrolled)
        pe.emit(S, { "if", cond, St.out, Se.out, inputs = kind and { [cond] = kind } })
        return 0
      end,
      folded_dispatch = function(id, n, P, S, to_ip, exits, self_k)
        local x = v.exits[1]
        local target_e = x and x.node == vm.HEADER and x.links and x.links[to_ip]
        if not (target_e and member[target_e]) then
          return LBBV_K.folded_dispatch(id, n, P, S, to_ip, exits, self_k)
        end
        transfer_to(S, target_e, nil, nil, unrolled)
        return 0
      end,
      dispatch = function(id, n, P, S, to, exits, self_k)
        local x = (v.exits[1] and v.exits[1].node == vm.HEADER) and v.exits[1] or nil
        if not x then return LBBV_K.dispatch(id, n, P, S, to, exits, self_k) end
        local extra = { argc = n.st.argc, ret = n.st.ret }
        dispatch_dynamic(S, x, to, extra, function(Sk, _, target_e)
          transfer_to(Sk, target_e, nil, extra, unrolled)
        end, unrolled)
        return 0
      end,
    }, LBBV_MT)
    return fusion.walk(P, S, v.node, v.ctx.ip, resume_input ~= nil and resume_input or v.ctx.input, exits, k)
  end

  local bases = {}
  changed_val = {}
  for i, e in ipairs(labels) do
    local S = context.enter(e.version.ctx)
    cur_entry_val = {}
    for r, phys in pairs(e.version.ctx.regs) do
      if r == phys and S.env[r] and S.env[r].id then cur_entry_val[r] = S.env[r].id end
    end
    walk_entry(S, e)
    bodies[i] = S.out
    bases[i] = J.frame_base(e.version.ctx)
  end
  cur_entry_val = nil

  -- Loop-invariant header/grow-field hoisting (pure PE):
  -- If the SCC has no calls/FFI/heap-allocs, find constant-offset loads `(base, off)` from a
  -- proven Box register `base` that is never modified or aliased in the SCC, and bind them to
  -- completely unused `r0..r7` registers. Re-walk the SCC in PE with those places already held
  -- in the hoisted registers, and prepend a preheader on external entries.
  local hoisted
  do
    local ok, used_regs = true, {}
    local loads, load_order, stores, uncond_loads = {}, {}, {}, {}
    local function mark_ctx(c)
      for r, phys in pairs(c.regs) do used_regs[r] = true; used_regs[phys] = true end
      for r in pairs(c.refs) do used_regs[r] = true end
      for _, o in ipairs(c.objects) do
        for _, w in pairs(o.words) do if w.reg then used_regs[w.reg] = true end end
      end
    end
    for _, e in ipairs(labels) do mark_ctx(e.version.ctx) end
    for id, x in ipairs(exits) do if not destinations[id] and x.ctx then mark_ctx(x.ctx) end end
    local function scan(list, uncond)
      local in_prefix = uncond
      for _, st in ipairs(list) do
        local op = st[1]
        if op == "call" or op == "calli" or op == "tail" or op == "taili" or op == "ffi"
           or ((op == "alloc" or op == "ralloc") and (st[4] or 0) == 0) then
          ok = false; return
        end
        for _, d in ipairs(hir.defs(st)) do
          if type(d) == "string" then used_regs[d] = true end
        end
        local f = hir.form(st)
        for _, x in ipairs(f.ops) do if type(x) == "string" then used_regs[x] = true end end
        if op == "load" and type(st[3]) == "string" and st[3]:match("^r%d$") and type(st[4]) == "number" then
          local key = st[3] .. ":" .. st[4]
          if in_prefix then uncond_loads[key] = true end
          if not loads[key] then
            loads[key] = { base = st[3], off = st[4], count = 0, declared_kind = st.kind or false }
            load_order[#load_order + 1] = key
          elseif loads[key].declared_kind ~= (st.kind or false) then
            loads[key].declared_kind = false
          end
          loads[key].count = loads[key].count + 1
        elseif op == "store" then
          stores[#stores + 1] = st
        elseif op == "if" or op == "loop" or op == "block" then
          in_prefix = false
        end
        if f.nested then for _, sub in ipairs(f.nested) do scan(sub, false); if not ok then return end end end
      end
    end
    for i = 1, #bodies do scan(bodies[i], i == 1); if not ok then break end end
    if ok and #load_order > 0 then
      local free = {}
      for _, r in ipairs(vm.ALL_REGS) do if not used_regs[r] then free[#free + 1] = r end end
      if #free > 0 then
        -- Check each candidate: invariant base, safe in-bounds offset on a proven Box at every
        -- label, and disjoint from every store in the SCC.
        local cands = {}
        for _, key in ipairs(load_order) do
          local ld = loads[key]
          local base, off = ld.base, ld.off
          if not changed_val[base] then
            local safe, base_tag, place_kind = true, nil, nil
            for _, e in ipairs(labels) do
              local c = e.version.ctx
              if c.regs[base] ~= base or c.refs[base] or c.consts[base] ~= nil then safe = false; break end
              local S0 = context.enter(c)
              local n0 = P.nodes[e.version.node == vm.HEADER and P.address[c.ip] or e.version.node]
              if n0 and n0.st and n0.st.inputs then pe.bind_inputs(S0, n0.st.inputs) end
              local bv = S0.env[base]
              local tk = bv and pe.kind_of(S0, bv)
              local tag = tk and tk.tag
              if tag ~= hir.GROW and tag ~= hir.TABLE then safe = false; break end
              if base_tag and base_tag ~= tag then safe = false; break end
              base_tag = tag
              if not ((off >= -4 and off <= -1)
                      or (tag == hir.GROW and (off == hir.GROW_CAP or off == hir.GROW_BUF))
                      or (tag == hir.TABLE and uncond_loads[key] and off >= 0
                          and (ld.declared_kind == hir.RAW or off == 0))) then
                safe = false; break
              end
              -- Derive known result kind of the hoisted place (if uniform across labels).
              local k
              if off == hir.TAG or off == hir.KIND or (tag == hir.GROW and (off == hir.LEN or off == hir.GROW_CAP)) then
                k = hir.INT
              elseif tag == hir.GROW and off == hir.GROW_BUF then
                local kw = bv.id and S0.places[bv.id] and S0.places[bv.id][hir.KIND]
                local kc = kw and pe.refine(S0, kw).const
                if kc == hir.G_U8 or kc == hir.G_I32 or kc == hir.G_F64 or kc == hir.G_STR then k = hir.RAW end
              end
              if not k and ld.declared_kind then k = ld.declared_kind end
              if place_kind == nil then place_kind = k or false
              elseif place_kind ~= (k or false) then place_kind = false end
            end
            if safe then
              for _, st in ipairs(stores) do
                local soff = st[3]
                local obj_tag = st.inputs and st.inputs[st[2]] and st.inputs[st[2]].tag
                if obj_tag and obj_tag ~= base_tag then
                  -- Distinct Box tags (e.g. TABLE store vs GROW load) cannot alias.
                elseif type(soff) ~= "number" or soff == off then
                  safe = false; break
                end
              end
            end
            if safe then
              ld.kind = place_kind or nil
              cands[#cands + 1] = ld
            end
          end
        end
        if #cands > 0 then
          -- Prioritize GROW_BUF (offset 1) and RAW buffer loads, then higher-count loads.
          table.sort(cands, function(a, b)
            local pa = (a.off == hir.GROW_BUF or a.kind == hir.RAW) and 1 or 0
            local pb = (b.off == hir.GROW_BUF or b.kind == hir.RAW) and 1 or 0
            if pa ~= pb then return pa > pb end
            return a.count > b.count
          end)
          hoisted = {}
          for i = 1, math.min(#cands, #free) do
            cands[i].reg = free[i]
            hoisted[i] = cands[i]
          end
          -- Re-walk the SCC in PE with hoisted places already held in their registers.
          exits, destinations, bodies = {}, {}, {}
          for i, e in ipairs(labels) do
            local S = context.enter(e.version.ctx)
            for _, h in ipairs(hoisted) do
              local bv = S.env[h.base]
              local words = S.places[bv.id]
              local pv = words and words[h.off]
              if not pv or not pv.id then
                pv = pe.sym(pe.new_value(S))
                S.places[bv.id] = S.places[bv.id] or {}
                S.places[bv.id][h.off] = pv
              end
              pe.hold(S, h.reg, pv.id)
              if h.kind then S.learned[pe.operation(S, "tag", nil, pv)] = h.kind end
            end
            walk_entry(S, e)
            bodies[i] = S.out
          end
        end
      end
    end
  end

  -- Try Context-driven 4-lane Vec4 vectorization on single-label loops (runs a clean 1x walk to
  -- inspect a single iteration, keeping the existing scalar loop as the free cleanup epilogue!).
  local compile_bodies, compile_bases = bodies, bases
  local vec
  if #labels == 1 and #members <= 16 then
    local saved_unroll = can_unroll
    can_unroll = false
    local v_exits, v_dests = {}, {}
    local saved_exits, saved_dests = exits, destinations
    exits, destinations = v_exits, v_dests
    local S1 = context.enter(labels[1].version.ctx)
    if hoisted then
      for _, h in ipairs(hoisted) do
        local bv = S1.env[h.base]
        local pv = pe.sym(pe.new_value(S1))
        S1.places[bv.id] = S1.places[bv.id] or {}
        S1.places[bv.id][h.off] = pv
        pe.hold(S1, h.reg, pv.id)
        if h.kind then S1.learned[pe.operation(S1, "tag", nil, pv)] = h.kind end
      end
    end
    walk_entry(S1, labels[1])
    local vctx, hoisted_base = labels[1].version.ctx, {}
    if hoisted then
      vctx = copy(vctx); vctx.regs = copy(vctx.regs)
      for _, h in ipairs(hoisted) do
        vctx.regs[h.reg] = h.reg
        if h.off == hir.GROW_BUF then hoisted_base[h.reg] = h.base end
      end
    end
    vec = try_vectorize(S1.out, vctx, 1, v_dests, hoisted_base)
    exits, destinations = saved_exits, saved_dests
    can_unroll = saved_unroll
    if vec then
      -- Replace with 3-block vectorized region: [1] scalar epilogue, [2] Vec4 loop, [3] preheader.
      local sctx = vctx
      local vloop_ctx = sctx
      if #vec.ireducers > 0 then
        vloop_ctx = copy(sctx); vloop_ctx.regs = copy(sctx.regs)
        for _, ir in ipairs(vec.ireducers) do vloop_ctx.regs[ir[2]] = ir[2] end
      end
      for eid, dest in pairs(destinations) do exits[eid].ctx = sctx end
      local to_vec = #exits + 1
      exits[to_vec] = { node = labels[1].version.node, ctx = vloop_ctx }
      destinations[to_vec] = 2
      local to_scalar = #exits + 1
      exits[to_scalar] = { node = labels[1].version.node, ctx = sctx }
      destinations[to_scalar] = 1

      local function make_epi()
        local epi = {}
        for _, acc in ipairs(vec.reducers) do epi[#epi + 1] = { "v4hadd", acc, acc } end
        for _, ir in ipairs(vec.ireducers) do epi[#epi + 1] = { "v4ihadd", ir[1], ir[2] } end
        epi[#epi + 1] = { "exit", to_scalar }
        return epi
      end
      local vec_arm = { { "exit", to_vec } }
      for idx = #vec.vec_stmts, 1, -1 do
        local st = vec.vec_stmts[idx]
        if st[1] == "_guard" then
          local tc = hir.temp()
          vec_arm = {
            { st[2], tc, st[3] },
            { "if", tc, vec_arm, make_epi(), inputs = { [tc] = { tag = hir.INT } } },
          }
        else
          table.insert(vec_arm, 1, st)
        end
      end
      local t_end, t_cmp = hir.temp(), hir.temp()
      local vec_body = {
        { "bin", "add", t_end, vec.iv, 4, kind = hir.INT, inputs = { [vec.iv] = { tag = hir.INT } } },
        { "bin", "lt", t_cmp, t_end, vec.lim, kind = hir.INT,
          inputs = { [t_end] = { tag = hir.INT }, [vec.lim] = type(vec.lim) == "string" and { tag = hir.INT } or nil } },
        { "if", t_cmp, vec_arm, make_epi(), inputs = { [t_cmp] = { tag = hir.INT } } },
      }
      -- Preheader: hoisted loads, then ONCE-only guards (`0 <= iv`, `lim <= len(arr)`, `wb ~= rb`,
      -- `tag(ireducer) == INT` & `v4i29ok`); if any guard fails, bail straight to scalar loop!
      local enter_vec = {}
      for _, acc in ipairs(vec.reducers) do enter_vec[#enter_vec + 1] = { "v4z", acc } end
      enter_vec[#enter_vec + 1] = { "exit", to_vec }
      local bail_scalar = { { "exit", to_scalar } }
      local pre_check = enter_vec
      for _, t in ipairs(vec.int_checks) do
        local tt, tc = hir.temp(), hir.temp()
        pre_check = {
          { "tag", tt, t },
          { "bin", "eq", tc, tt, hir.INT, kind = hir.INT, inputs = { [tt] = { tag = hir.INT } } },
          { "if", tc, pre_check, bail_scalar, inputs = { [tc] = { tag = hir.INT } } },
        }
      end
      for _, ir in ipairs(vec.ireducers) do
        local tt, tc1, tc2 = hir.temp(), hir.temp(), hir.temp()
        pre_check = {
          { "tag", tt, ir[1] },
          { "bin", "eq", tc1, tt, hir.INT, kind = hir.INT, inputs = { [tt] = { tag = hir.INT } } },
          { "if", tc1, {
            { "v4iseed", ir[2], ir[1] },
            { "v4i29ok", tc2, ir[2] },
            { "if", tc2, pre_check, bail_scalar, inputs = { [tc2] = { tag = hir.INT } } },
          }, bail_scalar, inputs = { [tc1] = { tag = hir.INT } } },
        }
      end
      for _, pair in ipairs(vec.alias_pairs) do
        local tc = hir.temp()
        pre_check = {
          { "bin", "ne", tc, pair[1], pair[2], kind = hir.INT,
            inputs = { [pair[1]] = { tag = hir.RAW }, [pair[2]] = { tag = hir.RAW } } },
          { "if", tc, pre_check, bail_scalar, inputs = { [tc] = { tag = hir.INT } } },
        }
      end
      for _, b in ipairs(vec.inv_bounds) do
        local tc = hir.temp()
        pre_check = {
          { "bin", "le", tc, vec.lim, b, kind = hir.INT,
            inputs = { [vec.lim] = type(vec.lim) == "string" and { tag = hir.INT } or nil,
                       [b] = type(b) == "string" and { tag = hir.INT } or nil } },
          { "if", tc, pre_check, bail_scalar, inputs = { [tc] = { tag = hir.INT } } },
        }
      end
      for _, entry in ipairs(vec.len_checks) do
        local tl, tc = hir.temp(), hir.temp()
        pre_check = {
          { "load", tl, entry.arr, entry.off },
          { "bin", "le", tc, vec.lim, tl, kind = hir.INT,
            inputs = { [vec.lim] = type(vec.lim) == "string" and { tag = hir.INT } or nil, [tl] = { tag = hir.INT } } },
          { "if", tc, pre_check, bail_scalar, inputs = { [tc] = { tag = hir.INT } } },
        }
      end
      if not alu.is(vec.lim) then
        local tc = hir.temp()
        pre_check = {
          { "bin", "le", tc, vec.lim, 0x7ffffffb, kind = hir.INT,
            inputs = { [vec.lim] = { tag = hir.INT } } },
          { "if", tc, pre_check, bail_scalar, inputs = { [tc] = { tag = hir.INT } } },
        }
      end
      local t_lt = hir.temp()
      pre_check = {
        { "bin", "lt", t_lt, vec.iv, vec.lim, kind = hir.INT,
          inputs = { [vec.iv] = { tag = hir.INT },
                     [vec.lim] = type(vec.lim) == "string" and { tag = hir.INT } or nil } },
        { "if", t_lt, pre_check, bail_scalar, inputs = { [t_lt] = { tag = hir.INT } } },
      }
      local t_nn = hir.temp()
      pre_check = {
        { "bin", "le", t_nn, 0, vec.iv, kind = hir.INT, inputs = { [vec.iv] = { tag = hir.INT } } },
        { "if", t_nn, pre_check, bail_scalar, inputs = { [t_nn] = { tag = hir.INT } } },
      }
      local pre = {}
      if hoisted then
        for _, h in ipairs(hoisted) do pre[#pre + 1] = { "load", h.reg, h.base, h.off } end
      end
      for _, st in ipairs(pre_check) do pre[#pre + 1] = st end
      compile_bodies = { bodies[1], vec_body, pre }
      compile_bases = { bases[1], bases[1], bases[1] }
      hoisted = nil -- preheader already emitted at index 3
    end
  end

  local compile_bodies_final, compile_bases_final = compile_bodies, compile_bases
  if not vec and hoisted then
    local hctx = {}
    for i, e in ipairs(labels) do
      local c = copy(e.version.ctx)
      c.regs = copy(c.regs)
      for _, h in ipairs(hoisted) do c.regs[h.reg] = h.reg end
      hctx[i] = c
    end
    for eid, dest in pairs(destinations) do exits[eid].ctx = hctx[dest] end
    compile_bodies_final, compile_bases_final = {}, {}
    for i = 1, #labels do
      compile_bodies_final[i] = bodies[i]
      compile_bases_final[i] = bases[i]
    end
    for i, e in ipairs(labels) do
      local pre = {}
      for _, h in ipairs(hoisted) do pre[#pre + 1] = { "load", h.reg, h.base, h.off } end
      exits[#exits + 1] = { node = e.version.node, ctx = hctx[i] }
      destinations[#exits] = i
      pre[#pre + 1] = { "exit", #exits }
      compile_bodies_final[#labels + i] = pre
      compile_bases_final[#labels + i] = bases[i]
    end
  end

  J.stats.fusions = J.stats.fusions + 1
  if J.dump then
    local ids = {}
    for i, e in ipairs(labels) do ids[i] = e.version.uid end
    print(("-- fusion #%d%s: SCC of %d versions, labels [%s]"):format(
      J.stats.fusions, vec and " [VEC4 AVX2!]" or "", #members, table.concat(ids, ", ")))
  end
  local entries = J.compile(compile_bodies_final, destinations, exits, nil, compile_bases_final)
  if vec then
    component.vectorized = true
    J.move(labels[1], entries[3])
  else
    local off = hoisted and #labels or 0
    for i, e in ipairs(labels) do J.move(e, entries[off + i]) end
  end
end

-- Contract any newly closed cycle on the component stack and fuse it immediately.
-- If an already-fused component receives a patchable static exit to an existing member without
-- growing the component, `J.link` patches the jump directly without re-fusing.
function fusion.observe(J, stack, entry, skip_refuse)
  local c = entry.component
  if not c.position then
    c.position = #stack + 1
    stack[c.position] = c
    return
  end
  if c.position == #stack and c.fused and skip_refuse then return end
  for i = c.position + 1, #stack do
    if stack[i].vectorized then return end
  end
  for i = c.position + 1, #stack do
    local sub = stack[i]
    for _, member in ipairs(sub.members) do
      member.component = c
      c.members[#c.members + 1] = member
    end
    if sub.extra_links then
      c.extra_links = c.extra_links or {}
      for k, x in pairs(sub.extra_links) do c.extra_links[k] = c.extra_links[k] or x end
    end
    stack[i] = nil
  end
  c.fused = true
  fuse(J, c)
end

return fusion
