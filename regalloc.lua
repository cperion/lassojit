-- Post-PE local/region register allocation over structured residual HIR (docs/JIT.md).
--
-- After Futamura projection (pe.lua / fusion.lua), dead branches, guards, and virtualized callee
-- frames leave unused hardware registers (r0..r7, f0..f7, t0..t2) alongside frame-spilled locals
-- (`S<k>`) and PE temporaries (`tmp<k>`). Because wordcode guarantees an empty eval stack at
-- every block boundary, `regalloc.run(body, exit_live)` promotes any dead-at-exit virtual spill
-- into a non-interfering hardware register using live-range interference, updating GC safepoint
-- masks where needed, and drops trivial dead pure copies/constants.
local hir = require "hir"
local alu = require "alu"
local vm = require "vm"

local regalloc = {}

local FLOAT_ARITH = { add = true, sub = true, mul = true, div = true }
local PURE_DEAD = {
  const = true, mov = true, tag = true, bin = true, un = true,
  load = true, rload = true, addr = true, cstr = true, fref = true,
  v4fadd = true, v4fsub = true, v4fmul = true, v4fdiv = true, v4fsqrt = true,
  v4bcast = true, v4bcastg = true, v4hadd = true, v4z = true, v4f64ld = true,
  v4iadd = true, v4isub = true, v4imul = true, v4ibcast = true, v4iseed = true,
  v4ihadd = true, v4i32ld = true,
}
local REG_BIT = {}
for i = 0, vm.NREGS - 1 do REG_BIT["r" .. i] = i end
for i = 0, vm.NTEMPS - 1 do REG_BIT["t" .. i] = vm.NREGS + i end

local function is_phys(x)
  return type(x) == "string" and (vm.is_reg(x) or vm.is_freg(x))
end

local function is_temp(x)
  return type(x) == "string" and not (is_phys(x) or x:match("^xmm%d$")
         or x:match("^~%d+$") or x:match("^S%-?%d+$"))
end

local function is_virtual(x)
  return type(x) == "string" and (x:match("^S%d+$") ~= nil or is_temp(x))
end

local function num_tag(st, x)
  if alu.is(x) then return alu.kind(x) == "float" and hir.FLOAT or hir.INT end
  if type(x) == "string" and x:match("^f%d$") then return hir.FLOAT end
  local f = st.inputs and st.inputs[x]
  return f and (f.tag == hir.INT or f.tag == hir.FLOAT) and f.tag or nil
end

local function is_float_def(st)
  local op = st[1]
  if op == "const" then return alu.kind(st[3]) == "float" end
  if op == "un" then return true end
  if op == "rload" then return st[3] == "f64" or st[3] == "f32" end
  if op == "load" and alu.kind(st[4]) == "int" and st[4] >= -4 and st[4] < 2^27 then
    return st.kind == hir.FLOAT and true or "maybe"
  end
  if op == "bin" and FLOAT_ARITH[st[2]] then
    local ta, tb = num_tag(st, st[4]), num_tag(st, st[5])
    return ta ~= nil and tb ~= nil and (st[2] == "div" or ta == hir.FLOAT or tb == hir.FLOAT)
  end
  return false
end

-- Iterated backward dead-code elimination over residual HIR before coloring:
-- drops any pure statement whose destination is dead (both virtual and physical regs),
-- cascading transitively while preserving table identity when nothing is dead.
local function dce(body, exit_live)
  local lv = hir.analyze(body, exit_live)
  local dropped
  local function sweep(list)
    local out
    for i = 1, #list do
      local st = list[i]
      local op = st[1]
      local f = hir.form(st)
      local d = f.dst
      local after = lv.after[st] or {}
      if (PURE_DEAD[op] and d and not after[d] and not d:match("^S%-") and not (d:sub(1, 1) == "S" and after["*S"]))
         or (op == "mov" and st[2] == st[3]) then
        if not out then
          out = {}
          for j = 1, i - 1 do out[j] = list[j] end
        end
        dropped = true
      elseif f.nested then
        local c
        for _, idx in ipairs(op == "if" and { 3, 4 } or { 2 }) do
          local sub = sweep(st[idx])
          if sub ~= st[idx] then
            if not c then c = {}; for k, v in pairs(st) do c[k] = v end end
            c[idx] = sub
          end
        end
        if c then
          if not out then out = {}; for j = 1, i - 1 do out[j] = list[j] end end
          out[#out + 1] = c
        elseif out then out[#out + 1] = st end
      elseif out then
        out[#out + 1] = st
      end
    end
    return out or list
  end
  while true do
    dropped = false
    body = sweep(body)
    if not dropped then return body, lv end
    lv = hir.analyze(body, exit_live)
  end
end

-- Allocate non-interfering hardware registers for dead-at-exit virtual spills in `body`.
function regalloc.run(body, exit_live)
  local lv
  body, lv = dce(body, exit_live)
  local blocked, cands, cand_order, all_float, maybe_float, proved_float, uses = {}, {}, {}, {}, {}, {}, {}
  local conflict = {}
  local function interfere(a, b)
    if a == b then return end
    conflict[a] = conflict[a] or {}
    conflict[b] = conflict[b] or {}
    conflict[a][b], conflict[b][a] = true, true
  end

  -- Mark entry-live values as mutually interfering and pin entry-live virtuals.
  local entry_list = {}
  for k in pairs(lv.inputs) do
    entry_list[#entry_list + 1] = k
    if is_virtual(k) then blocked[k] = true end
  end
  for i = 1, #entry_list do
    for j = i + 1, #entry_list do interfere(entry_list[i], entry_list[j]) end
  end

  local function scan(list, delta)
    for _, st in ipairs(list) do
      local op = st[1]
      local after = lv.after[st] or {}
      if op == "exit" then
        if type(st[3]) == "string" then blocked[st[3]] = true end
        if exit_live then
          local el = {}
          exit_live(st[2], el)
          for k in pairs(el) do
            local sk = k:match("^S(%-?%d+)$")
            if sk then blocked["S" .. (tonumber(sk) + delta)] = true else blocked[k] = true end
          end
        end
      elseif op == "halt" then
        if type(st[2]) == "string" then blocked[st[2]] = true end
      elseif op == "bump" then
        if st[3] > 0 then
          for k = delta, delta + st[3] - 1 do blocked["S" .. k] = true end
        end
        delta = delta + st[3]
        for k in pairs(after) do blocked[k] = true end
      end

      local f = hir.form(st)
      local d = f.dst
      if d and type(d) == "string" then
        if is_virtual(d) then
          if not cands[d] then
            cands[d] = true
            cand_order[#cand_order + 1] = d
            all_float[d] = true
            uses[d] = 0
          end
          uses[d] = uses[d] + 1
          local fd = is_float_def(st)
          if fd == "maybe" then maybe_float[d] = true
          elseif not fd then all_float[d] = false end
        end
        -- A definition interferes with every variable live after the statement
        -- (except the source of a pure `mov d, a`, which may coalesce).
        local mov_src = op == "mov" and st[3] or nil
        for v in pairs(after) do
          if v ~= mov_src then interfere(d, v) end
        end
      end
      for _, x in ipairs(f.ops) do
        if type(x) == "string" and cands[x] then
          uses[x] = uses[x] + 1
          local inp = st.inputs and st.inputs[x]
          if inp and inp.tag == hir.FLOAT then proved_float[x] = true
          elseif maybe_float[x] then all_float[x] = false end
        end
      end
      if f.nested then
        for _, sub in ipairs(f.nested) do scan(sub, delta) end
      end
    end
  end
  scan(body, 0)

  -- Order eligible virtuals by descending use count (tie-break by appearance).
  local rank = {}
  for i, s in ipairs(cand_order) do rank[s] = i end
  local eligible = {}
  for _, s in ipairs(cand_order) do
    local is_s = s:sub(1, 1) == "S"
    if not blocked[s] and not (is_s and blocked["*S"]) then
      eligible[#eligible + 1] = s
    end
  end
  table.sort(eligible, function(a, b)
    if uses[a] ~= uses[b] then return uses[a] > uses[b] end
    return rank[a] < rank[b]
  end)

  -- Greedy graph coloring over f0..f7 (for proven FLOATs) or r0..r7, t0..t2 (for words).
  local remap = {}
  for _, s in ipairs(eligible) do
    local conf = conflict[s] or {}
    local is_f = all_float[s] and (not maybe_float[s] or proved_float[s])
    local pool = is_f and vm.FREGS or vm.ALL_REGS
    for _, reg in ipairs(pool) do
      if not conf[reg] then
        remap[s] = reg
        for other in pairs(conf) do
          conflict[other] = conflict[other] or {}
          conflict[other][reg] = true
        end
        break
      end
    end
  end

  -- Rewrite statements with remapped registers, update GC masks, and drop coalesced self-moves.
  local changed = next(remap) ~= nil
  if not changed then return body, lv end
  local function rewrite(list)
    local out = {}
    for _, st in ipairs(list) do
      local op = st[1]
      local after = lv.after[st] or {}
      local f = hir.form(st)
      local d = f.dst
      local c = {}
      for k, v in pairs(st) do c[k] = v end
      if op == "if" then
        c[2] = remap[st[2]] or st[2]
        c[3], c[4] = rewrite(st[3]), rewrite(st[4])
      elseif op == "loop" or op == "block" then
        c[2] = rewrite(st[2])
      else
        hir.rewrite_operands(st, c, remap)
      end
      if st.inputs then
        local inp = {}
        for k, v in pairs(st.inputs) do inp[remap[k] or k] = v end
        c.inputs = inp
      end
      if (op == "alloc" or op == "ralloc") and (st[4] or 0) == 0 and c.mask ~= nil then
        local m = c.mask
        for v in pairs(after) do
          if v ~= d then
            local reg = remap[v]
            local bit = reg and REG_BIT[reg]
            if bit then m = m | (1 << bit) end
          end
        end
        c.mask = m
      end
      if op == "mov" and c[2] == c[3] then
        changed = true
      else
        out[#out + 1] = c
      end
    end
    return out
  end

  return rewrite(body), nil
end

return regalloc
