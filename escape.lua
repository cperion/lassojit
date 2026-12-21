-- HIR escape proof for Goose-style destination-passing scope stacks S0/S1 (docs/MEMORY.md §3).
--
-- Runs over expanded HIR before compile-time PE, so every frontend gets it.
-- Computes flow-sensitive points-to & containment graphs over call-graph SCCs to a fixed point:
--   LOCAL (0) -> allocate on temporary stack T(D) (`hir.R_T`), freed on scope exit
--   RET   (1) -> allocate on destination D (`hir.R_D`), survives to caller
--   HEAP  (2) -> allocate on the Immix heap (`hir.R_HEAP`)
-- Without the proof, everything defaults to HEAP; the proof only ever moves provably-scoped
-- allocations onto T(D) or D and inserts `smark`/`sreset` around function and loop scopes.
local hir = require "hir"

local escape = {}

local LOCAL, RET, HEAP = 0, 1, 2
local R_HEAP, R_D, R_T = hir.R_HEAP, hir.R_D, hir.R_T
local LIFE_TO_REGION = { [LOCAL] = R_T, [RET] = R_D, [HEAP] = R_HEAP }
local NOESCAPE_FFI = {
  memcpy = true, memset = true, memmove = true, memcmp = true,
  strlen = true, snprintf = true, strtod = true, strtol = true,
  fwrite = true, write = true, fflush = true, fopen = true,
  fgets = true, fread = true, getenv = true,
}

-- Collect slot-0 `fref`s across all functions so `calli`/`mcalli`/`taili` on local closures
-- can be resolved soundly in `escape.lua`.
local function collect_frefs(bodies, prog, order)
  local has_indirect = false
  local function scan(list)
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "calli" or op == "mcalli" or op == "taili" then
        has_indirect = true; return
      elseif op == "if" then
        scan(st[3]); if has_indirect then return end
        scan(st[4]); if has_indirect then return end
      elseif op == "loop" or op == "block" then
        scan(st[2]); if has_indirect then return end
      end
    end
  end
  for _, name in ipairs(order) do
    scan(bodies[name])
    if has_indirect then break end
  end
  if not has_indirect then return {} end

  local UNK = {}
  local param_frefs, param_unk = {}, {}
  local calli_targets
  for _, name in ipairs(order) do
    param_frefs[name], param_unk[name] = {}, {}
  end

  local function copy_set(s)
    if not s then return nil end
    local o = {}
    for k in pairs(s) do o[k] = true end
    return o
  end
  local function copy_set_map(m)
    local o = {}
    for k, s in pairs(m) do o[k] = copy_set(s) end
    return o
  end
  local function copy_fstate(env)
    return { pts = copy_set_map(env.pts), fref = copy_set_map(env.fref) }
  end
  local function merge_sparse(dst, src)
    local ch = false
    for k, s in pairs(src) do
      local d = dst[k]
      if d then
        for v in pairs(s) do
          if not d[v] then d[v] = true; ch = true end
        end
      else
        local ns = copy_set(s)
        ns[UNK] = true
        dst[k] = ns
        ch = true
      end
    end
    for k, d in pairs(dst) do
      if not src[k] and not d[UNK] then d[UNK] = true; ch = true end
    end
    return ch
  end
  local function merge_fref(dst, src)
    local ch = false
    for k, d in pairs(dst) do
      local s = src[k]
      if not s then
        dst[k] = nil; ch = true
      else
        for v in pairs(s) do
          if not d[v] then d[v] = true; ch = true end
        end
      end
    end
    return ch
  end
  local function merge_fstate(dst, src)
    local c1 = merge_sparse(dst.pts, src.pts)
    local c2 = merge_fref(dst.fref, src.fref)
    return c1 or c2
  end
  local function clear_var(env, dst)
    env.pts[dst], env.fref[dst] = nil, nil
  end

  local changed = true
  while changed do
    changed = false
    calli_targets = {}
    for _, name in ipairs(order) do
      local body = bodies[name]
      local params = prog[name].params
      local slot0_of = {}     -- node -> { [fname] = true }
      local slot0_unk = {}    -- node -> true if slot 0 may hold unknown/non-fref fn

      local function add_f(tbl, k, fname)
        if not tbl[k] then tbl[k] = {} end
        if not tbl[k][fname] then tbl[k][fname] = true; return true end
        return false
      end
      local function mark_param(callee, k, p_frefs, p_unk)
        if not bodies[callee] then return end
        if p_unk or not p_frefs or not next(p_frefs) then
          if not param_unk[callee][k] then param_unk[callee][k] = true; changed = true end
        else
          for fn in pairs(p_frefs) do
            if add_f(param_frefs[callee], k, fn) then changed = true end
          end
        end
      end
      local function node_slot0(nodes)
        if not nodes or not next(nodes) or nodes[UNK] then return nil, true end
        local res, unk = {}, false
        for nd in pairs(nodes) do
          if slot0_unk[nd] or not slot0_of[nd] or not next(slot0_of[nd]) then unk = true
          else for fn in pairs(slot0_of[nd]) do res[fn] = true end end
        end
        return res, unk
      end
      local function var_slot0(env, v)
        if type(v) ~= "string" then return nil, true end
        return node_slot0(env.pts[v])
      end
      local function resolve_callee(env, v)
        if type(v) ~= "string" then return nil end
        local s = env.fref[v]
        if not s or s[UNK] or not next(s) then return nil end
        local list = {}
        for fn in pairs(s) do
          if not bodies[fn] then return nil end
          list[#list + 1] = fn
        end
        table.sort(list)
        return list
      end
      local function record_targets(env, st, targets, args)
        if targets then
          if calli_targets[st] ~= false then
            local set = calli_targets[st]
            if not set then set = {}; calli_targets[st] = set end
            for _, fn in ipairs(targets) do set[fn] = true end
          end
          for _, callee in ipairs(targets) do
            for k, a in ipairs(args) do
              local fs, unk = var_slot0(env, a)
              mark_param(callee, k, fs, unk)
            end
          end
        else
          calli_targets[st] = false
        end
      end

      local init_env = { pts = {}, fref = {} }
      for k, p in ipairs(params) do
        local pn = "P" .. k
        init_env.pts[p] = { [pn] = true }
        if param_unk[name][k] or name == "main" or not param_frefs[name][k] or not next(param_frefs[name][k]) then
          slot0_unk[pn] = true
        else
          slot0_of[pn] = copy_set(param_frefs[name][k])
        end
      end

      local function walk(list, env)
        for _, st in ipairs(list) do
          local op = st[1]
          if op == "fref" then
            env.fref[st[2]] = { [st[3]] = true }
            env.pts[st[2]] = nil
          elseif op == "alloc" or op == "ralloc" then
            env.pts[st[2]] = { [st] = true }
            env.fref[st[2]] = nil
          elseif op == "const" or op == "cstr" or op == "smark" or op == "tag" or op == "bin" or op == "un"
                 or op == "rload" or op == "kget" or op == "ffi" or op == "addr" then
            clear_var(env, st[2])
          elseif op == "mov" or (op == "promote" and st[4] == nil) then
            if type(st[3]) == "string" then
              env.pts[st[2]] = copy_set(env.pts[st[3]])
              env.fref[st[2]] = copy_set(env.fref[st[3]])
            else
              clear_var(env, st[2])
            end
          elseif op == "promote" then
            clear_var(env, st[2])
          elseif op == "store" then
            if st[3] == 0 and type(st[2]) == "string" and env.pts[st[2]] then
              local v = st[4]
              local fs = type(v) == "string" and env.fref[v]
              local is_known = fs and not fs[UNK] and next(fs)
              for nd in pairs(env.pts[st[2]]) do
                if nd ~= UNK then
                  if is_known then
                    for fn in pairs(fs) do add_f(slot0_of, nd, fn) end
                  else
                    slot0_unk[nd] = true
                  end
                end
              end
            end
          elseif op == "load" then
            if st[4] == 0 and type(st[3]) == "string" then
              local fs, unk = var_slot0(env, st[3])
              env.fref[st[2]] = (not unk and fs and next(fs)) and fs or nil
            else
              env.fref[st[2]] = nil
            end
            env.pts[st[2]] = nil
          elseif op == "call" then
            for k, a in ipairs(st[4]) do
              local fs, unk = var_slot0(env, a)
              mark_param(st[3], k, fs, unk)
            end
            clear_var(env, st[2])
          elseif op == "mcall" then
            for k, a in ipairs(st[5]) do
              local fs, unk = var_slot0(env, a)
              mark_param(st[4], k, fs, unk)
            end
            if st[2] then clear_var(env, st[2]) end
            for _, d in ipairs(st[3]) do clear_var(env, d) end
          elseif op == "tail" then
            for k, a in ipairs(st[3]) do
              local fs, unk = var_slot0(env, a)
              mark_param(st[2], k, fs, unk)
            end
            return env, true
          elseif op == "calli" then
            record_targets(env, st, resolve_callee(env, st[3]), st[4])
            clear_var(env, st[2])
          elseif op == "mcalli" then
            record_targets(env, st, resolve_callee(env, st[4]), st[5])
            if st[2] then clear_var(env, st[2]) end
            for _, d in ipairs(st[3]) do clear_var(env, d) end
          elseif op == "taili" then
            record_targets(env, st, resolve_callee(env, st[2]), st[3])
            return env, true
          elseif op == "ret" or op == "mret" or op == "halt" or op == "throw" or op == "break" or op == "cont" then
            return env, true
          elseif op == "if" then
            local t_env, t_dead = walk(st[3], copy_fstate(env))
            local e_env, e_dead = walk(st[4], copy_fstate(env))
            if t_dead and e_dead then return env, true end
            if t_dead then env = e_env
            elseif e_dead then env = t_env
            else merge_fstate(t_env, e_env); env = t_env end
          elseif op == "loop" then
            local loop_env = copy_fstate(env)
            while true do
              local out_env, dead = walk(st[2], copy_fstate(loop_env))
              if dead or not merge_fstate(loop_env, out_env) then break end
            end
            env = loop_env
          elseif op == "block" then
            local b_env, dead = walk(st[2], copy_fstate(env))
            if not dead then merge_fstate(env, b_env) end
          end
        end
        return env, false
      end
      walk(body, init_env)
    end
  end
  for st, t in pairs(calli_targets) do
    if t == false or not next(t) then
      calli_targets[st] = nil
    else
      local list = {}
      for fn in pairs(t) do list[#list + 1] = fn end
      table.sort(list)
      calli_targets[st] = list
    end
  end
  return calli_targets
end

-- Tarjan's SCCs over the call graph, returned in reverse topological order (callees first).
local function call_graph_sccs(bodies, order, calli_targets)
  local adj = {}
  for _, name in ipairs(order) do
    local edges = {}
    local function walk(list)
      for _, st in ipairs(list) do
        local op = st[1]
        if op == "call" and bodies[st[3]] then edges[st[3]] = true
        elseif op == "mcall" and bodies[st[4]] then edges[st[4]] = true
        elseif op == "tail" and bodies[st[2]] then edges[st[2]] = true
        elseif (op == "calli" or op == "mcalli" or op == "taili") and calli_targets and calli_targets[st] then
          for _, callee in ipairs(calli_targets[st]) do
            if bodies[callee] then edges[callee] = true end
          end
        elseif op == "if" then walk(st[3]); walk(st[4])
        elseif op == "loop" or op == "block" then walk(st[2]) end
      end
    end
    walk(bodies[name])
    adj[name] = edges
  end

  local idx, low, on, stack, sccs, n = {}, {}, {}, {}, {}, 0
  local function visit(u)
    n = n + 1; idx[u], low[u] = n, n
    stack[#stack + 1] = u; on[u] = true
    for v in pairs(adj[u]) do
      if not idx[v] then
        visit(v)
        if low[v] < low[u] then low[u] = low[v] end
      elseif on[v] and idx[v] < low[u] then
        low[u] = idx[v]
      end
    end
    if low[u] == idx[u] then
      local comp = {}
      while true do
        local w = table.remove(stack); on[w] = false
        comp[#comp + 1] = w
        if w == u then break end
      end
      sccs[#sccs + 1] = comp
    end
  end
  for _, name in ipairs(order) do if not idx[name] then visit(name) end end
  return sccs, adj
end

local function copy_env(env)
  local out = {}
  for v, set in pairs(env) do
    local s = {}
    for n in pairs(set) do s[n] = true end
    out[v] = s
  end
  return out
end

local function merge_env(dst, src)
  local ch = false
  for v, set in pairs(src) do
    local d = dst[v]
    if not d then d = {}; dst[v] = d end
    for n in pairs(set) do
      if not d[n] then d[n] = true; ch = true end
    end
  end
  return ch
end

local function copy_rs(returns_scalar, returns_scalars)
  local rs = {}
  if returns_scalars then
    for k, v in pairs(returns_scalars) do if v then rs[k] = true end end
  elseif returns_scalar == true then
    rs[1] = true
  end
  return rs
end

-- Analyze one function `name` given current summaries `sums`.
local function analyze_fn(name, body, params, sums, scalar_params, returns_scalar, returns_scalars, calli_targets)
  local contains = {}         -- node -> { [child_node] = true }
  local ext_of = {}           -- node -> { [ext_child] = true } (EXT = -4)
  local buf_of = {}           -- node -> { [buf_child] = true } (GROW_BUF = 1)
  local life = {}             -- node -> LOCAL | RET | HEAP
  local is_param = {}         -- param_node -> param index (1..#params)
  local param_stores = {}     -- param index -> true if callee stores fresh alloc into param k
  local param_param_stores = {} -- dst_k -> { [src_k] = true } if callee stores param src_k into param dst_k
  local is_call = {}          -- call_node -> true
  local sites = {}            -- list of alloc/ralloc statements
  local calls = {}            -- list of call statements
  local tails = {}            -- list of tail statements
  local all_pts = {}          -- merged points-to per var (for loop-escape checking)
  local HEAP_NODE = "HEAP"
  life[HEAP_NODE] = HEAP

  local function add_edge(a, b, tbl)
    tbl = tbl or contains
    local row = tbl[a]
    if not row then row = {}; tbl[a] = row end
    if row[b] then return false end
    row[b] = true
    return true
  end
  local function raise(node, lv)
    if (life[node] or LOCAL) < lv then life[node] = lv; return true end
    return false
  end
  local function raise_set(set, lv)
    if not set then return false end
    local ch = false
    for node in pairs(set) do if raise(node, lv) then ch = true end end
    return ch
  end
  local function set_var(env, dst, set)
    if type(dst) ~= "string" then return end
    if set and next(set) then
      local s = {}
      for n in pairs(set) do s[n] = true end
      env[dst] = s
      local ap = all_pts[dst]
      if not ap then ap = {}; all_pts[dst] = ap end
      for n in pairs(set) do ap[n] = true end
    else
      env[dst] = nil
    end
  end

  local param_nodes = {}
  local init_env = {}
  for k, p in ipairs(params) do
    if not (scalar_params and scalar_params[k]) then
      local pn = "P" .. k
      param_nodes[k] = pn
      is_param[pn] = k
      life[pn] = LOCAL
      set_var(init_env, p, { [pn] = true })
    end
  end

  local function collect(list)
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "alloc" or op == "ralloc" then
        sites[#sites + 1] = st; life[st] = LOCAL
      elseif op == "call" or op == "mcall" then
        calls[#calls + 1] = st; is_call[st] = true; life[st] = LOCAL
      elseif op == "tail" then
        tails[#tails + 1] = st
      elseif op == "if" then
        collect(st[3]); collect(st[4])
      elseif op == "loop" or op == "block" then
        collect(st[2])
      end
    end
  end
  collect(body)

  local changed = true
  while changed do
    changed = false
    local function step_list(list, env, tag_of_var)
      tag_of_var = tag_of_var or {}
      local cur = env
      for idx = 1, #list do
        local st = list[idx]
        local op = st[1]
        if op == "alloc" or op == "ralloc" then
          set_var(cur, st[2], { [st] = true })
          tag_of_var[st[2]] = nil
        elseif op == "const" or op == "fref" or op == "cstr" or op == "smark" then
          set_var(cur, st[2], nil)
          tag_of_var[st[2]] = nil
        elseif op == "tag" then
          set_var(cur, st[2], nil)
          tag_of_var[st[2]] = st[3]
        elseif op == "bin" then
          local pset = (st[2] == "add" or st[2] == "sub") and type(st[4]) == "string" and cur[st[4]] or nil
          set_var(cur, st[3], pset)
          if st[2] == "eq" and type(st[4]) == "string" and tag_of_var[st[4]] then
            if st[5] == hir.TABLE then tag_of_var[st[3]] = { is_table = tag_of_var[st[4]] }
            elseif st[5] == hir.INT or st[5] == hir.FLOAT then tag_of_var[st[3]] = { is_num = tag_of_var[st[4]] }
            else tag_of_var[st[3]] = nil end
          else
            tag_of_var[st[3]] = nil
          end
        elseif op == "un" then
          set_var(cur, st[3], nil)
          tag_of_var[st[3]] = nil
        elseif op == "mov" then
          set_var(cur, st[2], type(st[3]) == "string" and cur[st[3]] or nil)
          tag_of_var[st[2]] = nil
        elseif op == "promote" then
          if st[4] == nil then
            set_var(cur, st[2], type(st[3]) == "string" and cur[st[3]] or nil)
          else
            local out = {}
            local src = type(st[3]) == "string" and cur[st[3]]
            if src then
              for a in pairs(src) do
                if is_param[a] or is_call[a] or life[a] == HEAP then out[a] = true end
                if contains[a] then for b in pairs(contains[a]) do out[b] = true end end
              end
            end
            set_var(cur, st[2], out)
          end
          tag_of_var[st[2]] = nil
        elseif op == "load" then
          local out = {}
          local is_grow = st.inputs and st.inputs[st[3]] and st.inputs[st[3]].tag == hir.GROW
          local scalar = st.kind == hir.INT or st.kind == hir.FLOAT
            or st[4] == hir.TAG or st[4] == hir.SHAPE
            or (is_grow and (st[4] == hir.LEN or st[4] == hir.GROW_CAP))
          if not scalar then
            local src = type(st[3]) == "string" and cur[st[3]]
            local tbl = st[4] == hir.EXT and ext_of or (st[4] == hir.GROW_BUF and buf_of or contains)
            if src then
              for a in pairs(src) do
                if is_param[a] or is_call[a] or life[a] == HEAP then out[a] = true end
                if tbl[a] then for b in pairs(tbl[a]) do out[b] = true end end
              end
            end
          end
          set_var(cur, st[2], out)
          tag_of_var[st[2]] = nil
        elseif op == "store" then
          local oset = type(st[2]) == "string" and cur[st[2]]
          local vset = type(st[4]) == "string" and cur[st[4]]
          if oset and vset then
            for a in pairs(oset) do
              for b in pairs(vset) do
                if life[a] == HEAP then
                  if raise(b, HEAP) then changed = true end
                elseif is_param[a] then
                  if name == "main" then
                    if raise(b, HEAP) then changed = true end
                  elseif is_param[b] then
                    local dk, sk = is_param[a], is_param[b]
                    local row = param_param_stores[dk]
                    if not row then row = {}; param_param_stores[dk] = row end
                    if not row[sk] then row[sk] = true; changed = true end
                  else
                    if not param_stores[is_param[a]] then param_stores[is_param[a]] = true; changed = true end
                    if raise(b, RET) then changed = true end
                  end
                else
                  if add_edge(a, b) then changed = true end
                  if st[3] == hir.EXT and add_edge(a, b, ext_of) then changed = true end
                  if st[3] == hir.GROW_BUF and add_edge(a, b, buf_of) then changed = true end
                end
              end
            end
          end
        elseif op == "addr" then
          set_var(cur, st[2], type(st[3]) == "string" and cur[st[3]] or nil)
          tag_of_var[st[2]] = nil
        elseif op == "rload" or op == "kget" then
          set_var(cur, st[2], nil)
          tag_of_var[st[2]] = nil
        elseif op == "ffi" then
          if not st.noescape and not NOESCAPE_FFI[st[3]] then
            for j = 5, #st do
              if type(st[j]) == "string" and raise_set(cur[st[j]], HEAP) then changed = true end
            end
          end
          set_var(cur, st[2], nil)
          tag_of_var[st[2]] = nil
        elseif op == "calli" then
          local targets = calli_targets and calli_targets[st]
          if targets then
            local all_scalar, any_fresh = true, false
            local ret_from_params = {}
            for _, callee in ipairs(targets) do
              local sum = sums[callee]
              if not sum then all_scalar = false; any_fresh = true
              else
                if not sum.returns_scalar then all_scalar = false end
                if sum.returns_fresh then any_fresh = true end
                for k, a in ipairs(st[4]) do
                  local aset = type(a) == "string" and cur[a]
                  if aset then
                    if sum.param_heap[k] then
                      if raise_set(aset, HEAP) then changed = true end
                    elseif sum.param_ret[k] then
                      for b in pairs(aset) do ret_from_params[b] = true end
                    end
                  end
                end
                for k in pairs(sum.param_stores) do
                  local aset = type(st[4][k]) == "string" and cur[st[4][k]]
                  if aset then
                    -- Indirect calls run with dest = HEAP, so callee-fresh stores go to HEAP.
                    if raise_set(aset, HEAP) then changed = true end
                  end
                end
                if sum.param_param_stores then
                  for dk, srcs in pairs(sum.param_param_stores) do
                    local oset = type(st[4][dk]) == "string" and cur[st[4][dk]]
                    if oset then
                      for sk in pairs(srcs) do
                        local vset = type(st[4][sk]) == "string" and cur[st[4][sk]]
                        if vset then
                          for a in pairs(oset) do
                            for b in pairs(vset) do
                              if life[a] == HEAP then
                                if raise(b, HEAP) then changed = true end
                              elseif is_param[a] then
                                if name == "main" then
                                  if raise(b, HEAP) then changed = true end
                                elseif is_param[b] then
                                  local row = param_param_stores[is_param[a]]
                                  if not row then row = {}; param_param_stores[is_param[a]] = row end
                                  if not row[is_param[b]] then row[is_param[b]] = true; changed = true end
                                else
                                  if not param_stores[is_param[a]] then param_stores[is_param[a]] = true; changed = true end
                                  if raise(b, RET) then changed = true end
                                end
                              else
                                if add_edge(a, b) then changed = true end
                              end
                            end
                          end
                        end
                      end
                    end
                  end
                end
              end
            end
            if all_scalar then
              set_var(cur, st[2], nil)
            else
              local res = { [HEAP_NODE] = true }
              if not any_fresh then
                for b in pairs(ret_from_params) do res[b] = true end
              end
              set_var(cur, st[2], res)
            end
          else
            for _, a in ipairs(st[4]) do
              if type(a) == "string" and raise_set(cur[a], HEAP) then changed = true end
            end
            set_var(cur, st[2], { [HEAP_NODE] = true })
          end
          tag_of_var[st[2]] = nil
        elseif op == "taili" then
          local targets = calli_targets and calli_targets[st]
          local min_lv = name == "main" and HEAP or RET
          if targets then
            for _, callee in ipairs(targets) do
              local sum = sums[callee]
              for k, a in ipairs(st[3]) do
                local aset = type(a) == "string" and cur[a]
                if aset then
                  if not sum or sum.param_heap[k] then
                    if raise_set(aset, HEAP) then changed = true end
                  else
                    if raise_set(aset, min_lv) then changed = true end
                  end
                end
              end
            end
          else
            for _, a in ipairs(st[3]) do
              if type(a) == "string" and raise_set(cur[a], HEAP) then changed = true end
            end
          end
          return cur, true
        elseif op == "call" then
          local sum = sums[st[3]]
          if sum then
            local res = sum.returns_scalar and nil or (sum.returns_fresh and { [st] = true } or { [HEAP_NODE] = true })
            for k, a in ipairs(st[4]) do
              local aset = type(a) == "string" and cur[a]
              if aset then
                if sum.param_heap[k] then
                  if raise_set(aset, HEAP) then changed = true end
                elseif sum.param_ret[k] then
                  if res then
                    if sum.returns_fresh then
                      for b in pairs(aset) do if add_edge(st, b) then changed = true end end
                    else
                      for b in pairs(aset) do res[b] = true end
                    end
                  end
                end
              end
            end
            for k in pairs(sum.param_stores) do
              local aset = type(st[4][k]) == "string" and cur[st[4][k]]
              if aset then
                for a in pairs(aset) do
                  if life[a] == HEAP then
                    if raise(st, HEAP) then changed = true end
                  elseif is_param[a] then
                    if name == "main" then
                      if raise(st, HEAP) then changed = true end
                    else
                      if not param_stores[is_param[a]] then param_stores[is_param[a]] = true; changed = true end
                      if raise(st, RET) then changed = true end
                    end
                  else
                    if add_edge(a, st) then changed = true end
                  end
                end
              end
            end
            if sum.param_param_stores then
              for dk, srcs in pairs(sum.param_param_stores) do
                local oset = type(st[4][dk]) == "string" and cur[st[4][dk]]
                if oset then
                  for sk in pairs(srcs) do
                    local vset = type(st[4][sk]) == "string" and cur[st[4][sk]]
                    if vset then
                      for a in pairs(oset) do
                        for b in pairs(vset) do
                          if life[a] == HEAP then
                            if raise(b, HEAP) then changed = true end
                          elseif is_param[a] then
                            if name == "main" then
                              if raise(b, HEAP) then changed = true end
                            elseif is_param[b] then
                              local row = param_param_stores[is_param[a]]
                              if not row then row = {}; param_param_stores[is_param[a]] = row end
                              if not row[is_param[b]] then row[is_param[b]] = true; changed = true end
                            else
                              if not param_stores[is_param[a]] then param_stores[is_param[a]] = true; changed = true end
                              if raise(b, RET) then changed = true end
                            end
                          else
                            if add_edge(a, b) then changed = true end
                          end
                        end
                      end
                    end
                  end
                end
              end
            end
            set_var(cur, st[2], res)
          else
            for _, a in ipairs(st[4]) do
              if type(a) == "string" and raise_set(cur[a], HEAP) then changed = true end
            end
            set_var(cur, st[2], { [HEAP_NODE] = true })
          end
          tag_of_var[st[2]] = nil
        elseif op == "tail" then
          local sum = sums[st[2]]
          local min_lv = name == "main" and HEAP or RET
          for k, a in ipairs(st[3]) do
            local aset = type(a) == "string" and cur[a]
            if aset then
              if not sum or sum.param_heap[k] then
                if raise_set(aset, HEAP) then changed = true end
              else
                if raise_set(aset, min_lv) then changed = true end
              end
            end
          end
          return cur, true
        elseif op == "mcall" then
          local sum = sums[st[4]]
          if sum then
            local ret_from_params = {}
            for k, a in ipairs(st[5]) do
              local aset = type(a) == "string" and cur[a]
              if aset then
                if sum.param_heap[k] then
                  if raise_set(aset, HEAP) then changed = true end
                elseif sum.param_ret[k] then
                  if sum.returns_fresh then
                    for b in pairs(aset) do if add_edge(st, b) then changed = true end end
                  else
                    for b in pairs(aset) do ret_from_params[b] = true end
                  end
                end
              end
            end
            for k in pairs(sum.param_stores) do
              local aset = type(st[5][k]) == "string" and cur[st[5][k]]
              if aset then
                for a in pairs(aset) do
                  if life[a] == HEAP then
                    if raise(st, HEAP) then changed = true end
                  elseif is_param[a] then
                    if name == "main" then
                      if raise(st, HEAP) then changed = true end
                    else
                      if not param_stores[is_param[a]] then param_stores[is_param[a]] = true; changed = true end
                      if raise(st, RET) then changed = true end
                    end
                  else
                    if add_edge(a, st) then changed = true end
                  end
                end
              end
            end
            if sum.param_param_stores then
              for dk, srcs in pairs(sum.param_param_stores) do
                local oset = type(st[5][dk]) == "string" and cur[st[5][dk]]
                if oset then
                  for sk in pairs(srcs) do
                    local vset = type(st[5][sk]) == "string" and cur[st[5][sk]]
                    if vset then
                      for a in pairs(oset) do
                        for b in pairs(vset) do
                          if life[a] == HEAP then
                            if raise(b, HEAP) then changed = true end
                          elseif is_param[a] then
                            if name == "main" then
                              if raise(b, HEAP) then changed = true end
                            elseif is_param[b] then
                              local row = param_param_stores[is_param[a]]
                              if not row then row = {}; param_param_stores[is_param[a]] = row end
                              if not row[is_param[b]] then row[is_param[b]] = true; changed = true end
                            else
                              if not param_stores[is_param[a]] then param_stores[is_param[a]] = true; changed = true end
                              if raise(b, RET) then changed = true end
                            end
                          else
                            if add_edge(a, b) then changed = true end
                          end
                        end
                      end
                    end
                  end
                end
              end
            end
            if st[2] then set_var(cur, st[2], nil); tag_of_var[st[2]] = nil end
            for j, d in ipairs(st[3]) do
              if sum.returns_scalars and sum.returns_scalars[j] then
                set_var(cur, d, nil)
              else
                local res = sum.returns_fresh and { [st] = true } or { [HEAP_NODE] = true }
                for b in pairs(ret_from_params) do res[b] = true end
                set_var(cur, d, res)
              end
              tag_of_var[d] = nil
            end
          else
            for _, a in ipairs(st[5]) do
              if type(a) == "string" and raise_set(cur[a], HEAP) then changed = true end
            end
            if st[2] then set_var(cur, st[2], nil); tag_of_var[st[2]] = nil end
            for _, d in ipairs(st[3]) do
              set_var(cur, d, { [HEAP_NODE] = true })
              tag_of_var[d] = nil
            end
            st.dest = hir.R_HEAP
          end
        elseif op == "mcalli" then
          for _, a in ipairs(st[5]) do
            if type(a) == "string" and raise_set(cur[a], HEAP) then changed = true end
          end
          if st[2] then set_var(cur, st[2], nil); tag_of_var[st[2]] = nil end
          for _, d in ipairs(st[3]) do
            set_var(cur, d, { [HEAP_NODE] = true })
            tag_of_var[d] = nil
          end
          st.dest = hir.R_HEAP
        elseif op == "mret" then
          local ret_lv = name == "main" and HEAP or RET
          for _, v in ipairs(st[2]) do
            if type(v) == "string" and raise_set(cur[v], ret_lv) then changed = true end
          end
          return cur, true
        elseif op == "ret" then
          local ret_lv = name == "main" and HEAP or RET
          if type(st[2]) == "string" and raise_set(cur[st[2]], ret_lv) then changed = true end
          return cur, true
        elseif op == "throw" then
          if type(st[2]) == "string" and raise_set(cur[st[2]], HEAP) then changed = true end
          return cur, true
        elseif op == "halt" or op == "break" or op == "cont" then
          return cur, true
        elseif op == "if" then
          -- If the branch tests `tag(x) == TABLE` and `x` can never point to any object, the then-arm is unreachable.
          local tinfo = type(st[2]) == "string" and tag_of_var[st[2]]
          local skip_then = type(tinfo) == "table" and tinfo.is_table
                            and not (type(tinfo.is_table) == "string" and cur[tinfo.is_table])
          local t_env, t_dead = nil, true
          if not skip_then then
            local te = copy_env(cur)
            if type(tinfo) == "table" and tinfo.is_num and type(tinfo.is_num) == "string" then
              te[tinfo.is_num] = nil
            end
            t_env, t_dead = step_list(st[3], te, {})
          end
          local e_env, e_dead = step_list(st[4], copy_env(cur), {})
          if t_dead and e_dead then return cur, true end
          if t_dead then cur = e_env
          elseif e_dead then cur = t_env
          else cur = t_env; merge_env(cur, e_env) end
          tag_of_var = {}
        elseif op == "loop" then
          local loop_env = copy_env(cur)
          while true do
            local out_env = step_list(st[2], copy_env(loop_env), {})
            if not merge_env(loop_env, out_env) then break end
          end
          cur = loop_env
          tag_of_var = {}
        elseif op == "block" then
          local b_env = step_list(st[2], copy_env(cur), {})
          merge_env(cur, b_env)
          tag_of_var = {}
        end
      end
      return cur, false
    end

    step_list(body, copy_env(init_env), {})

    -- Propagate containment: if `a` contains `b`, `life[b] >= life[a]`.
    for a, row in pairs(contains) do
      local la = life[a] or LOCAL
      if la > LOCAL then
        for b in pairs(row) do if raise(b, la) then changed = true end end
      end
    end
  end

  local summary = { param_heap = {}, param_ret = {}, param_stores = param_stores,
                    param_param_stores = param_param_stores, returns_fresh = false,
                    returns_scalar = returns_scalar == true,
                    returns_scalars = copy_rs(returns_scalar, returns_scalars) }
  for k, pn in pairs(param_nodes) do
    if life[pn] == HEAP then summary.param_heap[k] = true
    elseif life[pn] == RET then summary.param_ret[k] = true end
  end
  if name ~= "main" then
    for _, st in ipairs(sites) do if life[st] == RET then summary.returns_fresh = true; break end end
    if not summary.returns_fresh then
      for _, st in ipairs(calls) do
        local cname = st[1] == "mcall" and st[4] or st[3]
        if life[st] == RET and sums[cname] and sums[cname].returns_fresh then
          summary.returns_fresh = true; break
        end
      end
    end
  end
  return { pts = all_pts, contains = contains, life = life, sites = sites, calls = calls, tails = tails,
           summary = summary }
end

local function same_summary(a, b)
  if a.returns_fresh ~= b.returns_fresh then return false end
  if a.returns_scalar ~= b.returns_scalar then return false end
  for k, v in pairs(a.returns_scalars) do if b.returns_scalars[k] ~= v then return false end end
  for k, v in pairs(b.returns_scalars) do if a.returns_scalars[k] ~= v then return false end end
  for k, v in pairs(a.param_heap) do if b.param_heap[k] ~= v then return false end end
  for k, v in pairs(b.param_heap) do if a.param_heap[k] ~= v then return false end end
  for k, v in pairs(a.param_ret) do if b.param_ret[k] ~= v then return false end end
  for k, v in pairs(b.param_ret) do if a.param_ret[k] ~= v then return false end end
  for k, v in pairs(a.param_stores) do if b.param_stores[k] ~= v then return false end end
  for k, v in pairs(b.param_stores) do if a.param_stores[k] ~= v then return false end end
  for dk, srcs in pairs(a.param_param_stores or {}) do
    local bs = b.param_param_stores and b.param_param_stores[dk]
    if not bs then return false end
    for sk, v in pairs(srcs) do if bs[sk] ~= v then return false end end
  end
  for dk, srcs in pairs(b.param_param_stores or {}) do
    local as = a.param_param_stores and a.param_param_stores[dk]
    if not as then return false end
    for sk, v in pairs(srcs) do if as[sk] ~= v then return false end end
  end
  return true
end

-- Check whether any `LOCAL` (R_T) node allocated inside `loop_st` escapes that loop
-- (held by a variable live at loop entry/exit, or contained by an object allocated outside `loop_st`).
local function loop_is_scoped(loop_st, info, lv)
  local inside = {}
  local has_t = false
  local function mark_inside(list)
    for _, st in ipairs(list) do
      local op = st[1]
      if (op == "alloc" or op == "ralloc") and st[4] == R_T then inside[st] = true; has_t = true
      elseif (op == "call" or op == "mcall") and st.dest == R_T then inside[st] = true; has_t = true
      elseif op == "if" then mark_inside(st[3]); mark_inside(st[4])
      elseif op == "loop" or op == "block" then mark_inside(st[2]) end
    end
  end
  mark_inside(loop_st[2])
  if not has_t then return false end

  local function escapes_via(var_set)
    for v in pairs(var_set or {}) do
      local set = info.pts[v]
      if set then
        for n in pairs(set) do if inside[n] then return true end end
      end
    end
    return false
  end
  if escapes_via(lv.arms[loop_st]) or escapes_via(lv.after[loop_st]) then return false end

  for a, row in pairs(info.contains) do
    if not inside[a] then
      for b in pairs(row) do if inside[b] then return false end end
    end
  end
  return true
end

-- Insert `smark`/`sreset` for the function body and any provably scoped inner loops.
local function insert_scopes(body, info)
  local uses_t = false
  for _, st in ipairs(info.sites) do if st[4] == R_T then uses_t = true; break end end
  if not uses_t then
    for _, st in ipairs(info.calls) do if st.dest == R_T then uses_t = true; break end end
  end
  if not uses_t then return body end

  local lv = hir.analyze(body)
  local scoped_loops = {}
  local function find_loops(list)
    for _, st in ipairs(list) do
      if st[1] == "loop" then
        if loop_is_scoped(st, info, lv) then scoped_loops[st] = true end
        find_loops(st[2])
      elseif st[1] == "if" then find_loops(st[3]); find_loops(st[4])
      elseif st[1] == "block" then find_loops(st[2]) end
    end
  end
  find_loops(body)

  local fn_mark = hir.temp()
  local loop_depth = {}

  local function rewrite(list)
    local out = {}
    for _, st in ipairs(list) do
      local op = st[1]
      if op == "ret" or op == "mret" or op == "tail" or op == "taili" then
        out[#out + 1] = { "sreset", fn_mark }
        out[#out + 1] = st
      elseif op == "break" or op == "cont" then
        local d = st[2] or 0
        local target_idx = #loop_depth - d
        local reset_mark
        for k = target_idx, #loop_depth do
          if loop_depth[k] then reset_mark = loop_depth[k]; break end
        end
        if reset_mark then out[#out + 1] = { "sreset", reset_mark } end
        out[#out + 1] = st
      elseif op == "if" then
        local c = {}
        for k, v in pairs(st) do c[k] = v end
        c[3], c[4] = rewrite(st[3]), rewrite(st[4])
        out[#out + 1] = c
      elseif op == "block" then
        loop_depth[#loop_depth + 1] = false
        local c = {}
        for k, v in pairs(st) do c[k] = v end
        c[2] = rewrite(st[2])
        loop_depth[#loop_depth] = nil
        out[#out + 1] = c
      elseif op == "loop" then
        local m = scoped_loops[st] and hir.temp() or false
        loop_depth[#loop_depth + 1] = m
        local inner = rewrite(st[2])
        loop_depth[#loop_depth] = nil
        if m then
          table.insert(inner, 1, { "smark", m })
          inner[#inner + 1] = { "sreset", m }
        end
        local c = {}
        for k, v in pairs(st) do c[k] = v end
        c[2] = inner
        out[#out + 1] = c
      else
        out[#out + 1] = st
      end
    end
    return out
  end

  local wrapped = rewrite(body)
  table.insert(wrapped, 1, { "smark", fn_mark })
  return wrapped
end

-- Run the escape proof over all expanded HIR functions `bodies[name]`.
function escape.analyze(bodies, prog, order)
  local sums, infos = {}, {}
  for _, name in ipairs(order) do
    sums[name] = { param_heap = {}, param_ret = {}, param_stores = {}, param_param_stores = {},
                   returns_fresh = false,
                   returns_scalar = prog[name].returns_scalar == true,
                   returns_scalars = copy_rs(prog[name].returns_scalar, prog[name].returns_scalars) }
  end
  local calli_targets = collect_frefs(bodies, prog, order)
  local sccs, adj = call_graph_sccs(bodies, order, calli_targets)
  for _, comp in ipairs(sccs) do
    local is_rec = #comp > 1 or adj[comp[1]][comp[1]]
    local changed = true
    while changed do
      changed = false
      for _, name in ipairs(comp) do
        local info = analyze_fn(name, bodies[name], prog[name].params, sums, prog[name].scalar_params,
                                prog[name].returns_scalar, prog[name].returns_scalars, calli_targets)
        infos[name] = info
        if not same_summary(sums[name], info.summary) then
          sums[name] = info.summary
          changed = true
        end
      end
      if not is_rec then break end
    end
  end

  for _, name in ipairs(order) do
    local info = infos[name]
    for _, st in ipairs(info.sites) do
      st[4] = LIFE_TO_REGION[info.life[st] or HEAP]
    end
    for _, st in ipairs(info.calls) do
      local cname = st[1] == "mcall" and st[4] or st[3]
      local sum = sums[cname]
      if st.pcall then
        st.dest = R_HEAP
      elseif sum and (sum.returns_fresh or (sum.param_stores and next(sum.param_stores))) then
        st.dest = LIFE_TO_REGION[info.life[st] or HEAP]
      else
        st.dest = R_HEAP
      end
    end
    for _, st in ipairs(info.tails) do
      local sum = sums[st[2]]
      local dest = (name ~= "main") and R_D or R_HEAP
      if dest == R_D and sum and sum.param_stores then
        for k in pairs(sum.param_stores) do
          local aset = type(st[3][k]) == "string" and info.pts[st[3][k]]
          if aset then
            for n in pairs(aset) do
              if info.life[n] == HEAP then dest = R_HEAP; break end
            end
          end
          if dest == R_HEAP then break end
        end
      end
      st.dest = dest
    end
    bodies[name] = insert_scopes(bodies[name], info)
  end
end

return escape
