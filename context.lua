-- Contexts and boundaries (docs/JIT.md § Data, § Memory, § Generalization).
--
-- A context is what is known at the entry of a block:
--   ip       the LIR instruction the block starts at (nil when only known at run time)
--   locals   how many locals the running function has (nil when only known at run time)
--   regs     live VM registers -> their physical home (r0..r7, t0..t2, or f0..f7 for proven FLOATs)
--   input    exact dispatch value supplied to the resuming operation, when present
--   known    proofs over live locations (registers, frame cells, virtual words, places):
--            { key = "(lt cr0 k2)", tree = ..., value = 1 }
--   places   the words known through the pointers live locations hold: "r0>-2", "r0>@r1" -> const or "=loc"
--   consts   live locations holding a constant: loc -> the constant
--   green    the green locations: loc -> true (never generalized)
--   equal    live locations holding the same value: loc -> the first location holding it
--   refs     loc -> the fresh object it holds (a number into `objects`)
--   objects  the fresh objects the block follows: { size, words = offset -> word }
-- Frame cells are named S<p> relative to the entry fp (p >= 0 for the current frame, p < 0 for callers).
-- Facts are kept for the current frame's live registers and frame cells only — never for callers' cells.
local hir = require "hir"
local vm = require "vm"
local pe = require "pe"
local alu = require "alu"
local memory = require "memory"
local asdl = require "asdl"

local cell_of = memory.of
local offsets = require("util").sorted_keys

local context = {}

---------------------------------------------------------------------------------------------------------
-- Hash-consed Fact Trees (ASDL unique + method inversion)
---------------------------------------------------------------------------------------------------------
local F = asdl.NewContext()
F:Define [[
  Fact = Const(string lit) unique
       | Cell(string name) unique
       | Op(string op, string? prim, Fact a, Fact? b) unique

  Word = WConst(string lit) unique
       | WCell(string cell) unique
       | WReg(string reg) unique
       | WObj(number object) unique
]]

function F.WConst:init() self.key = "k" .. self.lit end
function F.WCell:init() self.key = "c" .. self.cell end
function F.WReg:init() self.key = self.reg end
function F.WObj:init() self.key = "#" .. self.object end

function F.WConst:rebuild() return pe.const(self.val) end
function F.WCell:rebuild(S, ids, val) return val(self.cell) end
function F.WReg:rebuild(S, ids, val, words, n, off)
  local v = pe.sym(pe.new_value(S, self.reg))
  words["#" .. n .. ":" .. off] = v
  return v
end
function F.WObj:rebuild(S, ids) return pe.addr(ids[self.object], 0) end

local wconst_cache = {}
local function WConst(v)
  local k = hir.lit(v)
  local c = wconst_cache[k]
  if not c then c = F.WConst(k); c.val = v; wconst_cache[k] = c end
  return c
end

function F.Const:init()
  self.key = "k" .. self.lit
  self.shape_key = "k"
end
function F.Cell:init()
  self.key = "c" .. self.name
  self.shape_key = "c" .. self.name:gsub(">(r:[^:]+:)%d+$", ">%1k"):gsub(">%d+$", ">k")
end
function F.Op:init()
  local head = self.prim and (self.op .. " " .. self.prim) or self.op
  if self.b then
    self.key = "(" .. head .. " " .. self.a.key .. " " .. self.b.key .. ")"
    self.shape_key = "(" .. head .. " " .. self.a.shape_key .. " " .. self.b.shape_key .. ")"
  else
    self.key = "(" .. head .. " " .. self.a.key .. ")"
    self.shape_key = "(" .. head .. " " .. self.a.shape_key .. ")"
  end
end

function F.Const:eval() return pe.const(self.val) end
function F.Cell:eval(S, val, place, words)
  local name = self.name
  if words[name] then return words[name] end
  if not name:find(">", 1, true) then return val(name) end
  local v = pe.sym(pe.new_value(S))
  place(name, v)
  words[name] = v
  return v
end
function F.Op:eval(S, val, place, words)
  local a = self.a:eval(S, val, place, words)
  local b = self.b and self.b:eval(S, val, place, words)
  return pe.sym(pe.operation(S, self.op, self.prim, a, b))
end

function F.Const:remap() return self end
function F.Cell:remap(n)
  local i, off = self.name:match("^#(%d+):(.+)$")
  if not i then return self end
  return n[tonumber(i)] and F.Cell("#" .. n[tonumber(i)] .. ":" .. off) or nil
end
function F.Op:remap(n)
  local a = self.a:remap(n)
  if not a then return nil end
  local b = self.b and self.b:remap(n)
  if self.b and not b then return nil end
  return F.Op(self.op, self.prim, a, b)
end

local const_cache = {}
local function FConst(v)
  local k = hir.lit(v)
  local c = const_cache[k]
  if not c then c = F.Const(k); c.val = v; const_cache[k] = c end
  return c
end

---------------------------------------------------------------------------------------------------------
-- Keys
---------------------------------------------------------------------------------------------------------
local function objects_key(refs, objects)
  local f = {}
  for c, n in pairs(refs) do f[#f + 1] = c .. "=#" .. n end
  for n, o in ipairs(objects) do
    local w = {}
    for off, x in pairs(o.words) do w[#w + 1] = off .. ":" .. x.key end
    table.sort(w)
    f[#f + 1] = "#" .. n .. "[" .. o.size .. "@" .. (o.region or 0) .. "]" .. table.concat(w, ";")
  end
  table.sort(f)
  return table.concat(f, ",")
end
local function entry_key(c)
  local bank = {}
  for _, r in ipairs(offsets(c.regs)) do bank[#bank + 1] = r .. "=" .. c.regs[r] end
  return (c.ip or "") .. ":d" .. (c.dest or 0) .. ":" .. (c.locals or "") .. ":" .. table.concat(bank, ",") .. ":"
      .. (c.input ~= nil and hir.lit(c.input) or "") .. ":"
end

function context.key(c)
  local f = {}
  for _, e in ipairs(c.known) do f[#f + 1] = e.key .. "=" .. hir.lit(e.value) end
  for s, x in pairs(c.places) do f[#f + 1] = s .. "=" .. (alu.is(x) and hir.lit(x) or x) end
  for s, x in pairs(c.consts) do f[#f + 1] = s .. ":=" .. hir.lit(x) end
  for s in pairs(c.green or {}) do f[#f + 1] = "green " .. s end
  for s, x in pairs(c.equal) do f[#f + 1] = s .. "==" .. x end
  table.sort(f)
  return entry_key(c) .. table.concat(f, ",") .. "|"
      .. objects_key(c.refs, c.objects)
end

function context.skeleton(node, c)
  local f, seen = {}, {}
  for _, e in ipairs(c.known) do
    local k = e.tree.shape_key .. "=" .. hir.lit(e.value)
    if not seen[k] then seen[k] = true; f[#f + 1] = k end
  end
  for x, rep in pairs(c.equal) do f[#f + 1] = x .. "==" .. rep end
  for s in pairs(c.green or {}) do
    f[#f + 1] = "green " .. s .. (c.consts[s] ~= nil and ":=" .. hir.lit(c.consts[s]) or "")
  end
  for loc, id in pairs(c.refs) do f[#f + 1] = loc .. "#[" .. c.objects[id].size .. "@" .. (c.objects[id].region or 0) .. "]" end
  table.sort(f)
  return node .. "@" .. entry_key(c) .. table.concat(f, ",")
end

---------------------------------------------------------------------------------------------------------
-- Entering a block
---------------------------------------------------------------------------------------------------------
local function rebuild(S, refs, objects, val, words)
  local ids = {}
  for n, o in ipairs(objects) do ids[n] = pe.new_object(S, o.size, o.region) end
  for c, n in pairs(refs) do S.env[c] = pe.addr(ids[n], 0) end
  for n, o in ipairs(objects) do
    local h = S.heap[ids[n]]
    for _, off in ipairs(offsets(o.words)) do
      h.words[off] = o.words[off]:rebuild(S, ids, val, words, n, off)
    end
  end
end

function context.enter(c)
  local regs = c.regs
  local S = pe.new_state()
  S.env = { fp = pe.addr("fp", 0), fp0 = pe.addr("fp", 0), dest = pe.const(c.dest or 0) }
  S.homes = regs
  local members = {}
  for x, rep in pairs(c.equal) do members[rep] = members[rep] or { rep }; table.insert(members[rep], x) end
  local function val(name)
    local v = S.env[name]
    if v then return v end
    local rep = c.equal[name] or name
    local id = pe.new_value(S)
    for _, x in ipairs(members[rep] or { rep }) do
      pe.hold(S, regs[x] or x, id)
      S.env[x] = pe.sym(id)
    end
    return S.env[name]
  end
  for r in pairs(regs) do val(r) end
  local words = {}
  rebuild(S, c.refs, c.objects, val, words)
  local function place(at, v)
    local parts = {}
    for seg in at:gmatch("[^>]+" ) do parts[#parts + 1] = seg end
    local cur = words[parts[1]] or val(parts[1])
    for i = 2, #parts - 1 do
      local o = parts[i]
      local off = tonumber(o) or "@" .. val(o:sub(2)).id
      S.places[cur.id] = S.places[cur.id] or {}
      if not S.places[cur.id][off] then
        S.places[cur.id][off] = pe.sym(pe.new_value(S))
      end
      cur = S.places[cur.id][off]
    end
    local o = parts[#parts]
    local prefix, rest = o:match("^(r:[^:]+:)(.+)$")
    local off
    if prefix then
      off = tonumber(rest) and o or (prefix .. "@" .. val(rest:sub(2)).id)
      S.learned[pe.operation(S, "tag", nil, cur)] = hir.RAW
    else
      off = tonumber(o) or "@" .. val(o:sub(2)).id
    end
    S.places[cur.id] = S.places[cur.id] or {}
    S.places[cur.id][off] = v
  end
  for at, x in pairs(c.places) do place(at, alu.is(x) and pe.const(x) or val(x:sub(2))) end
  for _, e in ipairs(c.known) do S.learned[e.tree:eval(S, val, place, words).id] = e.value end
  for name, k in pairs(c.consts) do S.learned[val(name).id] = k end
  for name in pairs(c.green or {}) do S.green[name] = true end
  return S
end

-- Virtual words use the word registers in r0..r7 not occupied by live registers
-- (or by registers holding objects that escape).
-- A graph touching an escaped object must be materialized together.
local function place_objects(order, graph, regs, escapes, holders_of)
  while true do
    local out_regs, adjacent = {}, {}
    local used, bank = {}, {}
    for r, phys in pairs(regs) do used[r], used[phys] = true, true end
    if holders_of then
      for id, rs in pairs(holders_of) do
        if escapes[id] then for _, r in ipairs(rs) do used[r] = true end end
      end
    end
    for _, r in ipairs(vm.REGS) do if not used[r] then bank[#bank + 1] = r end end
    local taken = {}
    for _, id in ipairs(order) do adjacent[id], out_regs[id] = {}, {} end
    local new_escape = false
    for _, id in ipairs(order) do
      local assigned = {}
      local function alloc_reg()
        if holders_of and holders_of[id] then
          for _, r in ipairs(holders_of[id]) do
            if not used[r] and not taken[r] then taken[r] = true; assigned[#assigned + 1] = r; return r end
          end
        end
        for _, r in ipairs(bank) do
          if not taken[r] then taken[r] = true; assigned[#assigned + 1] = r; return r end
        end
      end
      local failed = false
      for _, off in ipairs(offsets(graph[id])) do
        local w = graph[id][off]
        if w.object then
          adjacent[id][w.object], adjacent[w.object][id] = true, true
        elseif w.reg then
          local r = alloc_reg()
          if r then out_regs[id][off] = r else failed = true end
        end
      end
      if failed or escapes[id] then
        for _, r in ipairs(assigned) do taken[r] = nil end
        if not escapes[id] then new_escape = true end
        escapes[id] = true
      end
    end
    local function escape(id)
      if not out_regs[id] then return end
      out_regs[id] = nil
      if not escapes[id] then new_escape = true end
      escapes[id] = true
      for other in pairs(adjacent[id]) do escape(other) end
    end
    for _, id in ipairs(order) do if escapes[id] then escape(id) end end
    if not new_escape then return out_regs end
  end
end

local VALUE = " value"

-- At an exit only the target's live state remains: live registers at their physical homes (`regs`),
-- live frame cells in memory (`fp[k]`), fresh objects with their words in unused word registers, and
-- `fp` shifted to the target's frame base when needed.
function context.leave(S, target, value)
  local live_at, regs, objects = target.live, target.regs, target.objects
  local locals, bank, h = target.locals, target.bank, target.h
  local dm = S.env.fp.offset
  local out_dest = S.env.dest and pe.refine(S, S.env.dest).const or 0
  local function here(tc)
    local b, o = cell_of(tc)
    return b and ("S" .. (o + dm)) or tc
  end
  local function there(c)
    local b, o = cell_of(c)
    return b and ("S" .. (o - dm)) or c
  end

  -- Caller dead-local elimination: walk known return IPs at fp[-1], caller fp[-1], ...
  local dead
  if target.program then
    local P, base = target.program, 0
    dead = {}
    while true do
      local r = S.env[here("S" .. (base - 1))]
      local ip = r and pe.refine(S, r).const
      local L = ip and P.locals[ip]
      if not L then break end
      base = base - (L + 1)
      for k = 0, L - 1 do
        if not (P.live[ip] and P.live[ip][k]) then dead[base + k] = true end
      end
    end
  end

  local live_reg_set
  if regs then
    live_reg_set = {}
    for r in pairs(regs) do if vm.is_reg(r) then live_reg_set[r] = true end end
  elseif target.ret then
    live_reg_set = { r0 = true }
    for j = 1, target.ret do live_reg_set[vm.RET_REGS[j]] = true end
  elseif target.argc then
    live_reg_set = vm.arguments(target.argc)
  else
    live_reg_set = vm.live_regs(live_at, bank, h)
  end

  local function frame_live(p, at)
    if p < 0 then return not (at.dead and at.dead[p]) end
    if at.ret then return false end
    if at.argc then return p >= vm.NREGS and p < at.argc end
    if not at.locals then return false end
    if p < at.locals then
      if at.bank and at.bank["L" .. p] then return false end
      return not at.live or at.live[p] == true
    end
    local overflow = (at.h or 0) - vm.NTEMPS
    return overflow > 0 and p >= at.locals + 1 and p < at.locals + 1 + overflow
  end
  local target_at = { locals = locals, live = live_at, bank = bank, h = h,
                      argc = target.argc, ret = target.ret, dead = dead }
  local function live(c)
    if vm.is_reg(c) then return live_reg_set[c] == true end
    local b, o = cell_of(c)
    return b == "S" and frame_live(o - dm, target_at)
  end

  -- Fresh objects held by live locations (registers or frame cells).
  local holders = {}
  for c, v in pairs(S.env) do
    if (vm.is_reg(c) or cell_of(c)) and v.base and S.heap[v.base] and S.heap[v.base].words
       and (live(c) or objects and objects.refs[there(c)]) then
      holders[#holders + 1] = c
    end
  end
  local function before(a, b) return there(a) < there(b) end
  table.sort(holders, before)
  local function words(id)
    local src, w = S.heap[id].words, {}
    for _, off in ipairs(offsets(src)) do w[#w + 1] = { off, pe.refine(S, src[off]) } end
    return w
  end
  local order, num = {}, {}
  local function visit(id)
    if num[id] then return end
    order[#order + 1] = id; num[id] = #order
    for _, w in ipairs(words(id)) do if w[2].base and S.heap[w[2].base] then visit(w[2].base) end end
  end
  for _, c in ipairs(holders) do visit(S.env[c].base) end

  if not regs then
    regs = {}
    local used_f = {}
    local function alloc_f()
      for _, f in ipairs(vm.FREGS) do
        if not used_f[f] then used_f[f] = true; return f end
      end
    end
    for _, r in ipairs(vm.ALL_REGS) do
      if live_reg_set[r] then
        local v = pe.read(S, r)
        if not v.base then
          local kind = pe.kind_of(S, v)
          local phys = vm.home(r, kind and kind.tag)
          regs[r] = phys
          if vm.is_freg(phys) then used_f[phys] = true end
        end
      end
    end
    for _, r in ipairs(vm.ALL_REGS) do
      if regs[r] and not vm.is_freg(regs[r]) then
        local v = pe.read(S, r)
        local kind = not v.base and pe.kind_of(S, v)
        if kind and kind.tag == hir.FLOAT then
          local f = alloc_f()
          if f then regs[r] = f end
        end
      end
    end
    if not target.ret and not target.argc and locals then
      for p = 0, locals - 1 do
        if frame_live(p, target_at) then
          local c = here("S" .. p)
          local v = S.env[c] and pe.refine(S, S.env[c])
          local kind = v and not v.base and pe.kind_of(S, v)
          if kind and kind.tag == hir.FLOAT then
            local f = alloc_f()
            if f then regs["S" .. p] = f else break end
          end
        end
      end
    end
  end

  -- A word needs a register unless it is a constant, an object, or the value of a live register or frame cell.
  local function in_cell(S, v)
    local first
    for c, x in pairs(S.env) do
      if (regs[there(c)] or (cell_of(c) and live(c))) and pe.resolve(S, x).id == v.id
         and (not first or before(c, first)) then first = c end
    end
    return first
  end
  local escapes, regs_of = {}, {}
  if objects then
    local function match(n, v)
      local id = v.base
      if regs_of[id] then return end
      regs_of[id] = {}
      for off, w in pairs(objects.objects[n].words) do
        if w.object then match(w.object, S.heap[id].words[off])
        elseif w.reg then regs_of[id][off] = w.reg end
      end
    end
    for tc, n in pairs(objects.refs) do match(n, S.env[here(tc)]) end
    for _, id in ipairs(order) do if not regs_of[id] then escapes[id] = true end end
  else
    -- An object only callers' cells hold escapes.
    local reached = {}
    local function reach(id)
      if reached[id] then return end
      reached[id] = true
      for _, w in ipairs(words(id)) do if num[w[2].base] then reach(w[2].base) end end
    end
    for _, c in ipairs(holders) do
      local b, o = cell_of(c)
      if b == "S" and o - dm < 0 then
        if target.pcall then escapes[S.env[c].base] = true end
      else
        reach(S.env[c].base)
      end
    end
    for _, id in ipairs(order) do if not reached[id] then escapes[id] = true end end
    local graph = {}
    for _, id in ipairs(order) do
      graph[id] = {}
      for _, pair in ipairs(words(id)) do
        local off, v = pair[1], pair[2]
        graph[id][off] = { object = v.base, reg = v.id and not in_cell(S, v) }
      end
    end
    local holders_of = {}
    for _, c in ipairs(holders) do
      if vm.is_reg(c) then
        local id = S.env[c].base
        holders_of[id] = holders_of[id] or {}
        holders_of[id][#holders_of[id] + 1] = c
      end
    end
    regs_of = place_objects(order, graph, regs, escapes, holders_of)
    for _, c in ipairs(holders) do
      if vm.is_reg(c) and escapes[S.env[c].base] then regs[c] = c end
    end
  end

  local slots, keep = {}, {}
  for _, r in ipairs(vm.ALL_REGS) do
    if regs[r] then slots[#slots + 1] = r end
  end
  local reg_cells = {}
  for tc in pairs(regs) do if cell_of(tc) then reg_cells[#reg_cells + 1] = here(tc) end end
  table.sort(reg_cells)
  for _, c in ipairs(reg_cells) do slots[#slots + 1] = c end
  local mem_slots = {}
  for c, v in pairs(S.env) do
    if cell_of(c) and not regs[there(c)] and not pe.holds(S, c, v) and live(c)
       and not (num[v.base] and not escapes[v.base]) then
      mem_slots[#mem_slots + 1] = c
    end
  end
  table.sort(mem_slots)
  for _, c in ipairs(mem_slots) do slots[#slots + 1] = c end
  for _, s in ipairs(slots) do keep[s] = true end
  for _, c in ipairs(holders) do keep[c] = true end
  for s in pairs(S.env) do
    if not keep[s] and not live(s) then S.env[s] = nil end
  end
  S.env[VALUE] = value
  local pending = {}
  for _, id in ipairs(order) do
    for _, off in ipairs(offsets(regs_of[id] or {})) do
      pending[#pending + 1] = { regs_of[id][off], pe.refine(S, S.heap[id].words[off] or pe.const(0)) }
    end
  end
  for _, s in ipairs(slots) do pending[#pending + 1] = { regs[there(s)] or s, pe.read(S, s) } end
  pe.materialize(S, pending)
  local operand
  if value then
    local v = pe.refine(S, S.env[VALUE])
    operand = pe.operand(S, v)
    if dm ~= 0 and v.id and cell_of(operand) then
      local t = hir.temp(); S.out[#S.out + 1] = { "mov", t, operand }; pe.hold(S, t, v.id); operand = t
    end
  end
  S.env[VALUE] = nil
  local moves = {}
  if dm ~= 0 then moves[#moves + 1] = { "bump", "fp", dm } end

  local function facts(S, ip, at)
    local locs, objs, refs, places, proofs, defs = {}, {}, {}, {}, {}, {}
    for c, v in pairs(S.env) do
      if vm.is_reg(c) or cell_of(c) == "S" then locs[c] = pe.refine(S, v) end
    end
    for id, observations in pairs(S.places) do
      for off, v in pairs(observations) do
        local prefix, rest
        if type(off) == "string" then prefix, rest = off:match("^(r:[^:]+:)(.+)$") end
        local idx_str = rest or off
        local index = type(idx_str) == "string" and idx_str:sub(1, 1) == "@" and tonumber(idx_str:sub(2)) or nil
        places[#places + 1] = { id, off, pe.refine(S, v), index, prefix }
      end
    end
    local n = {}
    for _, id in ipairs(order) do
      if S.heap[id].words then
        objs[#objs + 1] = { size = S.scope.sizes[id], region = S.scope.regions[id] or 0, words = {} }
        n[id] = #objs
      end
    end
    for _, c in ipairs(holders) do refs[there(c)] = n[S.env[c].base] end
    for _, id in ipairs(order) do
      if n[id] then
        local ws = objs[n[id]].words
        for off, word in pairs(S.heap[id].words) do
          local v = pe.refine(S, word)
          if v.base then ws[off] = F.WObj(n[v.base])
          elseif v.const ~= nil then ws[off] = WConst(v.const)
          else
            local r = regs_of[id][off]
            ws[off] = { id = v.id, reg = r, cell = not r and there(in_cell(S, v)) or nil }
          end
        end
      end
    end
    local function capture(id)
      if defs[id] then return defs[id] end
      local d = S.scope.defs[id]
      if not d then return end
      local a, b = pe.refine(S, d.a), d.b and pe.refine(S, d.b)
      defs[id] = { op = d.op, prim = d.prim, a = a, b = b }
      if a.id then capture(a.id) end
      if b and b.id then capture(b.id) end
      return defs[id]
    end
    for _, id in pairs(S.ops) do
      if S.learned[id] ~= nil and capture(id) then proofs[id] = S.learned[id] end
    end
    local function project(ip, at)
      at = at or target_at
      local sorted, named, equal, objects, observed = {}, {}, {}, {}, {}
      for _, r in ipairs(vm.ALL_REGS) do
        if locs[r] and (regs[r] or refs[r]) then sorted[#sorted + 1] = r end
      end
      local max_slot = at.locals or 0
      if at.argc and at.argc > max_slot then max_slot = at.argc end
      if at.h and at.h > vm.NTEMPS then max_slot = math.max(max_slot, (at.locals or 0) + 1 + (at.h - vm.NTEMPS)) end
      for p = 0, max_slot - 1 do
        local c = here("S" .. p)
        if locs[c] and frame_live(p, at) then sorted[#sorted + 1] = c end
      end
      for _, c in ipairs(sorted) do
        local tc, id = there(c), locs[c].id
        if id then
          if named[id] then equal[tc] = named[id] else named[id] = tc end
        end
      end
      for i, o in ipairs(objs) do
        local ws = {}
        for _, off in ipairs(offsets(o.words)) do
          local w = o.words[off]
          if w.id then
            if w.reg then
              ws[off] = F.WReg(w.reg)
              named[w.id] = named[w.id] or "#" .. i .. ":" .. off
            else
              ws[off] = F.WCell(named[w.id] or w.cell)
            end
          else ws[off] = w end
        end
        objects[i] = { size = o.size, region = o.region or 0, words = ws }
      end
      local contents = {}
      -- Pass 1: word places (establishes `contents[buf.id] = "r0>1"` for GROW_BUF);
      -- Pass 2: raw places (`r:t:off`), allowing base through `contents` (e.g. `r0>1>r:i32:0`).
      for pass = 1, 2 do
        local is_raw = pass == 2
        for _, place in ipairs(places) do
          if (place[5] ~= nil) == is_raw then
            local base = named[place[1]] or (is_raw and contents[place[1]] or nil)
            local off, v, index, prefix = place[2], place[3], place[4], place[5] or ""
            if index then off = named[index] and prefix .. "@" .. named[index] end
            if base and off then
              local at_key = base .. ">" .. off
              if v.const ~= nil then observed[at_key] = v.const
              elseif named[v.id] then observed[at_key] = "=" .. named[v.id]
              elseif v.id and (not contents[v.id] or at_key < contents[v.id]) then contents[v.id] = at_key end
            end
          end
        end
      end
      local function tree(v, root, seen)
        if v.const ~= nil then return FConst(v.const), false end
        local name = named[v.id] or contents[v.id]
        if not root and name then return F.Cell(name), true end
        if seen[v.id] then return nil end
        seen[v.id] = true
        local d = defs[v.id]
        if not d then return nil end
        local a, left = tree(d.a, false, seen)
        if not a then return nil end
        local b, right
        if d.b then b, right = tree(d.b, false, seen); if not b then return nil end end
        return F.Op(d.op, d.prim, a, b), left or right
      end
      local known = {}
      for id, k in pairs(proofs) do
        local t, useful = tree(pe.sym(id), true, {})
        if useful and (t.op ~= "tag" or F.Cell:isclassof(t.a)) then
          known[#known + 1] = { key = t.key, tree = t, value = k }
        end
      end
      local consts, green = {}, {}
      for _, c in ipairs(sorted) do if S.green[c] then green[there(c)] = true end end
      for _, c in ipairs(sorted) do
        local v = locs[c]
        if v.const ~= nil then
          consts[there(c)] = v.const
          local t = F.Op("tag", nil, F.Cell(there(c)), nil)
          known[#known + 1] = { key = t.key, tree = t, value = hir.tag(v.const) }
        end
      end
      table.sort(known, function(a, b) return a.key < b.key end)
      return { ip = ip, dest = out_dest, locals = at.locals, regs = regs, known = known, places = observed, consts = consts,
               green = green, equal = equal, refs = refs, objects = objects }
    end
    return project(ip, at), project
  end
  return moves, operand, facts
end

---------------------------------------------------------------------------------------------------------
-- Generalization
---------------------------------------------------------------------------------------------------------
function context.generalize(c, old)
  local changed = false
  local g_regs = {}
  for r, phys in pairs(c.regs) do g_regs[r] = phys end
  local g = { ip = c.ip, dest = c.dest or 0, input = c.input, locals = c.locals, regs = g_regs, known = {}, places = {},
              consts = {}, green = c.green, equal = c.equal, refs = {}, objects = {} }
  for at, x in pairs(c.places) do if old.places[at] == x then g.places[at] = x else changed = true end end
  for cl, x in pairs(c.consts) do if old.consts[cl] == x then g.consts[cl] = x else changed = true end end
  local order, graph, gone = {}, {}, {}
  for loc, id in pairs(c.refs) do
    if old.refs[loc] ~= id then gone[id] = true end
  end
  for i, o in ipairs(c.objects) do
    local prev = old.objects[i]
    order[i], graph[i] = i, {}
    if not prev or prev.size ~= o.size or (prev.region or 0) ~= (o.region or 0) then gone[i] = true end
    for off, w in pairs(o.words) do
      local p = prev and prev.words[off]
      if not p or p.object ~= w.object then gone[i] = true end
      if p and ((w.val ~= nil and w ~= p) or (w.cell and w ~= p)) then
        graph[i][off], changed = { reg = true }, true
      else graph[i][off] = w end
    end
    if prev then
      for off in pairs(prev.words) do if not o.words[off] then gone[i] = true end end
    end
  end
  if next(gone) then changed = true end
  if not changed then return nil end
  local holders_of = {}
  for loc, id in pairs(c.refs) do
    if vm.is_reg(loc) then
      holders_of[id] = holders_of[id] or {}
      holders_of[id][#holders_of[id] + 1] = loc
    end
  end
  local out_regs = place_objects(order, graph, g_regs, gone, holders_of)
  for loc, i in pairs(c.refs) do
    if gone[i] and vm.is_reg(loc) then g_regs[loc] = loc end
  end
  local keep, n = {}, {}
  for i, o in ipairs(c.objects) do
    if not gone[i] then
      local words = {}
      for off, w in pairs(graph[i]) do
        words[off] = w.reg and F.WReg(out_regs[i][off]) or w
      end
      keep[#keep + 1] = { size = o.size, region = o.region or 0, words = words }
      n[i] = #keep
    end
  end
  for i, o in ipairs(keep) do
    for off, w in pairs(o.words) do if w.object then o.words[off] = F.WObj(n[w.object]) end end
    g.objects[i] = o
  end
  for cl, i in pairs(c.refs) do if n[i] then g.refs[cl] = n[i] end end
  for _, e in ipairs(c.known) do
    local t = e.tree:remap(n)
    if t then g.known[#g.known + 1] = { key = t.key, tree = t, value = e.value } end
  end
  for i, o in ipairs(c.objects) do
    for off, w in pairs(o.words) do
      if n[i] and g.objects[n[i]].words[off] and g.objects[n[i]].words[off].reg and w.val ~= nil then
        local t = F.Op("tag", nil, F.Cell("#" .. n[i] .. ":" .. off), nil)
        g.known[#g.known + 1] = { key = t.key, tree = t, value = hir.tag(w.val) }
      end
    end
  end
  table.sort(g.known, function(a, b) return a.key < b.key end)
  return g
end

return context
