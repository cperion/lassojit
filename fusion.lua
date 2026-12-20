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
local lower = require "lower"
local context = require "context"
local util = require "util"

local cat, copy = util.cat, util.copy

local fusion = {}

-- Walk `P.nodes` starting at `(node, ip, input)` in PE state `S`, appending any new exit records
-- to `exits`. Optional `on` hooks let SCC fusion intercept known/unknown exits to inline single-entry
-- members or jump to labels; returning false/nil falls back to emitting a standard LBBV exit.
-- Returns the `fp` offset delta `dm` at the exit (0 for multi-arm branches).
function fusion.walk(P, S, node, ip, input, exits, on)
  local nodes, address, live = P.nodes, P.address, P.live
  local function target(st)
    return { live = live[st.ip], locals = st.locals, bank = st.bank, h = st.h, program = P }
  end
  local id = node
  if id == vm.HEADER then
    id = assert(address[ip], "invalid dispatch address")
    local tags = P.ret_tags and P.ret_tags[ip]
    if tags then
      local base = S.env.fp.offset - (P.locals[ip] + 1)
      for slot, tag in pairs(tags) do
        local v = pe.bind(S, "S" .. (base + slot))
        if v.id then S.learned[pe.operation(S, "tag", nil, v)] = tag end
      end
    end
  end
  while true do
    local n = nodes[id]
    if n.st.inputs then pe.bind_inputs(S, n.st.inputs) end
    if hir.MEANING[n.op] then
      if n.op == "promote" and input == nil and on and on.folded_promote then
        local val = pe.promoted(S, n.st)
        if val ~= nil and on.folded_promote(S, id, val) then return 0 end
      end
      local missing = pe.step(S, n.st, input)
      input = nil
      if missing then
        if on and on.promote and on.promote(S, id, n, missing) then return 0 end
        local dm = S.env.fp.offset
        local pre = on and on.dynamic_fallback and pe.fork(S)
        local moves, carried, facts = context.leave(S, target(n.st), missing)
        local ctx = facts(S, n.st.ip)
        local x = { node = id, ctx = ctx, at = function(value)
          local next_ctx = copy(ctx)
          next_ctx.input = value
          return next_ctx
        end }
        if on and on.dynamic_fallback and on.dynamic_fallback(S, pre, id, ctx, missing, nil, x) then return 0 end
        exits[#exits + 1] = x
        for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
        pe.emit(S, { "exit", #exits, carried })
        return dm
      end
      id = n.next
    elseif n.op == "if" then
      local cv = pe.read(S, n.cond)
      if cv.const ~= nil or cv.base then
        local truth = cv.base or alu.truth(cv.const)
        if on and on.folded_if and on.folded_if(S, n, truth) then return 0 end
        id = truth and n.t or n.e
      else
        if on and on.branch and on.branch(S, n, cv) then return 0 end
        local dm = S.env.fp.offset
        local moves, cond, facts = context.leave(S, target(n.st), cv)
        local function arm(truth)
          local path = pe.fork(S)
          pe.learn(path, cv, truth)
          return facts(path, n.st.ip)
        end
        exits[#exits + 1] = { node = n.t, ctx = arm(true) }
        exits[#exits + 1] = { node = n.e, ctx = arm(false) }
        local kind = pe.kind_of(S, cv)
        pe.emit(S, { "if", cond, cat(moves, { { "exit", #exits - 1 } }), cat(moves, { { "exit", #exits } }),
                     after = {}, inputs = kind and { [cond] = kind } })
        return dm
      end
    elseif n.op == "dispatch" then
      if n.st.argc and P.intern_ret then
        local dm = S.env.fp.offset
        local rcell = "S" .. (dm - 1)
        local rv = S.env[rcell]
        local rip = rv and pe.refine(S, rv).const
        if rip and rip < 0 and P.address[rip] and not P.ret_tags[rip] then
          local L, lv = P.locals[rip], P.live[rip]
          if L and lv then
            local tags, base = {}, dm - (L + 1)
            for k in pairs(lv) do
              if k >= 0 and k < L then
                local v = S.env["S" .. (base + k)]
                local kf = v and pe.kind_of(S, v)
                if kf and kf.tag then tags[k] = kf.tag end
              end
            end
            local spec = P.intern_ret(rip, tags)
            if spec ~= rip then S.env[rcell] = { const = spec } end
          end
        end
      end
      local to = pe.read(S, n.st[2])
      if to.const ~= nil then
        if on and on.folded_dispatch and on.folded_dispatch(S, n, to.const) then return 0 end
        id = assert(address[to.const], "invalid dispatch address")
      else
        if on and on.dispatch and on.dispatch(S, n, to) then return 0 end
        local dm = S.env.fp.offset
        local extra = { argc = n.st.argc, ret = n.st.ret }
        local pre = on and on.dynamic_fallback and pe.fork(S)
        local moves, dest_ip, facts = context.leave(S, { argc = n.st.argc, ret = n.st.ret, program = P }, to)
        local ctx, project = facts(S, nil)
        local x = { node = vm.HEADER, ctx = ctx, at = function(dest)
          return project(dest, { locals = P.locals[dest], live = P.live[dest], bank = P.bank[dest], h = P.h[dest] })
        end }
        if on and on.dynamic_fallback and on.dynamic_fallback(S, pre, vm.HEADER, ctx, to, extra, x) then return 0 end
        exits[#exits + 1] = x
        for _, m in ipairs(moves) do S.out[#S.out + 1] = m end
        pe.emit(S, { "exit", #exits, dest_ip })
        return dm
      end
    elseif n.op == "loop" or n.op == "block" or n.op == "break" or n.op == "cont" then
      id = n.next
    elseif n.op == "halt" then
      pe.emit(S, { "halt", pe.operand(S, pe.read(S, n.st[2])) })
      return 0
    else
      error("walk: " .. n.op)
    end
  end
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

  local function transfer_to(S, target_e, resume_input, extra, unrolled)
    if index[target_e] then
      local u = unrolled or 0
      if can_unroll and u < 1 and S.env.fp.offset == 0 then
        walk_entry(S, target_e, resume_input, u + 1)
        return
      end
      if cur_entry_val then
        for r, id in pairs(cur_entry_val) do
          local v = S.env[r]
          if not v or pe.resolve(S, v).id ~= id then changed_val[r] = true end
        end
      end
      local eid = #exits + 1
      exits[eid] = { ctx = target_e.version.ctx }
      destinations[eid] = index[target_e]
      leave_to(S, target_e.version.ctx, nil, extra)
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
      if member[target_e] then keys[#keys + 1] = key end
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
    local on = {
      dynamic_fallback = function(S, pre, node_id, ctx, val, extra, fresh_x)
        local ekey = node_id .. "@" .. context.key(ctx)
        local x = extra_links[ekey]
        if not x then
          extra_links[ekey] = fresh_x
          return false
        end
        -- Replay from `pre` (before `context.leave` mutated `S.out`) using the persisted exit `x`.
        local has_internal = false
        for _, target_e in pairs(x.links or {}) do if member[target_e] then has_internal = true; break end end
        if not has_internal then
          -- Reuse persisted `x` on the fallback exit so newly observed keys accumulate on it.
          fresh_x.links = x.links
          extra_links[ekey] = fresh_x
          return false
        end
        S.out = pre.out
        S.env, S.holder, S.locations, S.heap, S.places, S.learned, S.ops, S.green =
          pre.env, pre.holder, pre.locations, pre.heap, pre.places, pre.learned, pre.ops, pre.green
        dispatch_dynamic(S, x, val, extra, function(Sk, key, target_e)
          transfer_to(Sk, target_e, extra == nil and key or nil, extra, unrolled)
        end, unrolled)
        return true
      end,
      promote = function(S, id, _, missing)
        local x = (v.exits[1] and v.exits[1].node == id) and v.exits[1] or nil
        if not x then return false end
        dispatch_dynamic(S, x, missing, nil, function(Sk, key, target_e)
          transfer_to(Sk, target_e, key, nil, unrolled)
        end, unrolled)
        return true
      end,
      folded_promote = function(S, id, val)
        local x = (v.exits[1] and v.exits[1].node == id) and v.exits[1] or nil
        if not x then return false end
        local target_e = x.links and x.links[val]
        if not (target_e and member[target_e]) then return false end
        transfer_to(S, target_e, val, nil, unrolled)
        return true
      end,
      folded_if = function(S, n, truth)
        if not (v.exits[1] and v.exits[2] and v.exits[1].node == n.t and v.exits[2].node == n.e) then
          return false
        end
        leave_exit(S, truth and v.exits[1] or v.exits[2], nil, nil, unrolled)
        return true
      end,
      branch = function(S, n, cv)
        if not (v.exits[1] and v.exits[2] and v.exits[1].node == n.t and v.exits[2].node == n.e) then
          return false
        end
        local cond = pe.operand(S, cv)
        local kind = pe.kind_of(S, cv)
        local St, Se = pe.fork(S), pe.fork(S)
        pe.learn(St, cv, true)
        pe.learn(Se, cv, false)
        leave_exit(St, v.exits[1], nil, nil, unrolled)
        leave_exit(Se, v.exits[2], nil, nil, unrolled)
        pe.emit(S, { "if", cond, St.out, Se.out, after = {}, inputs = kind and { [cond] = kind } })
        return true
      end,
      folded_dispatch = function(S, _, to_ip)
        local x = v.exits[1]
        if not (x and x.node == vm.HEADER) then return false end
        local target_e = x.links and x.links[to_ip]
        if not (target_e and member[target_e]) then return false end
        transfer_to(S, target_e, nil, nil, unrolled)
        return true
      end,
      dispatch = function(S, n, to)
        local x = (v.exits[1] and v.exits[1].node == vm.HEADER) and v.exits[1] or nil
        if not x then return false end
        local extra = { argc = n.st.argc, ret = n.st.ret }
        dispatch_dynamic(S, x, to, extra, function(Sk, _, target_e)
          transfer_to(Sk, target_e, nil, extra, unrolled)
        end, unrolled)
        return true
      end,
    }
    fusion.walk(P, S, v.node, v.ctx.ip, resume_input ~= nil and resume_input or v.ctx.input, exits, on)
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
    local ok, written, used_regs = true, {}, {}
    local loads, load_order, stores = {}, {}, {}
    local function mark_ctx(c)
      for r, phys in pairs(c.regs) do used_regs[r] = true; used_regs[phys] = true end
      for r in pairs(c.refs) do used_regs[r] = true end
      for _, o in ipairs(c.objects) do
        for _, w in pairs(o.words) do if w.reg then used_regs[w.reg] = true end end
      end
    end
    for _, e in ipairs(labels) do mark_ctx(e.version.ctx) end
    for id, x in ipairs(exits) do if not destinations[id] then mark_ctx(x.ctx) end end
    local function scan(list)
      for _, st in ipairs(list) do
        local op = st[1]
        if op == "call" or op == "calli" or op == "tail" or op == "taili" or op == "ffi"
           or ((op == "alloc" or op == "ralloc") and (st[4] or 0) == 0) then
          ok = false; return
        end
        for _, d in ipairs(hir.defs(st)) do
          if type(d) == "string" then written[d] = true; used_regs[d] = true end
        end
        local f = lower.form(st)
        for _, x in ipairs(f.ops) do if type(x) == "string" then used_regs[x] = true end end
        if op == "load" and type(st[3]) == "string" and st[3]:match("^r%d$") and type(st[4]) == "number" then
          local key = st[3] .. ":" .. st[4]
          if not loads[key] then
            loads[key] = { base = st[3], off = st[4], count = 0 }
            load_order[#load_order + 1] = key
          end
          loads[key].count = loads[key].count + 1
        elseif op == "store" then
          stores[#stores + 1] = st
        end
        if f.nested then for _, sub in ipairs(f.nested) do scan(sub); if not ok then return end end end
      end
    end
    for i = 1, #bodies do scan(bodies[i]); if not ok then break end end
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
              if not ((off >= -4 and off <= -1) or (tag == hir.GROW and (off == hir.GROW_CAP or off == hir.GROW_BUF))) then
                safe = false; break
              end
              -- Derive known result kind of the hoisted place (if uniform across labels).
              local k
              if off == hir.TAG or off == hir.KIND or (tag == hir.GROW and (off == hir.LEN or off == hir.GROW_CAP)) then
                k = hir.INT
              elseif tag == hir.GROW and off == hir.GROW_BUF then
                local kw = bv.id and S0.places[bv.id] and S0.places[bv.id][hir.KIND]
                local kc = kw and pe.refine(S0, kw).const
                if kc == hir.G_U8 or kc == hir.G_I32 or kc == hir.G_F64 then k = hir.RAW end
              end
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
          -- Prioritize GROW_BUF (offset 1) and higher-count loads first.
          table.sort(cands, function(a, b)
            local pa = a.off == hir.GROW_BUF and 1 or 0
            local pb = b.off == hir.GROW_BUF and 1 or 0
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
                pv = { id = pe.new_value(S) }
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

  local compile_bodies, compile_bases = bodies, bases
  if hoisted then
    local hctx = {}
    for i, e in ipairs(labels) do
      local c = copy(e.version.ctx)
      c.regs = copy(c.regs)
      for _, h in ipairs(hoisted) do c.regs[h.reg] = h.reg end
      hctx[i] = c
    end
    for eid, dest in pairs(destinations) do exits[eid].ctx = hctx[dest] end
    compile_bodies, compile_bases = {}, {}
    for i = 1, #labels do
      compile_bodies[i] = bodies[i]
      compile_bases[i] = bases[i]
    end
    for i, e in ipairs(labels) do
      local pre = {}
      for _, h in ipairs(hoisted) do pre[#pre + 1] = { "load", h.reg, h.base, h.off } end
      exits[#exits + 1] = { node = e.version.node, ctx = hctx[i] }
      destinations[#exits] = i
      pre[#pre + 1] = { "exit", #exits }
      compile_bodies[#labels + i] = pre
      compile_bases[#labels + i] = bases[i]
    end
  end

  J.stats.fusions = J.stats.fusions + 1
  if J.dump then
    local ids = {}
    for i, e in ipairs(labels) do ids[i] = e.version.uid end
    print(("-- fusion #%d: SCC of %d versions, labels [%s]"):format(J.stats.fusions, #members, table.concat(ids, ", ")))
  end
  local entries = J.compile(compile_bodies, destinations, exits, nil, compile_bases)
  local off = hoisted and #labels or 0
  for i, e in ipairs(labels) do J.move(e, entries[off + i]) end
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
