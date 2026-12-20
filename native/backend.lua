-- Copy-and-patch for the structured residual HIR (docs/JIT.md § The backends).
-- Each stencil is Clang's function body for one operation and one combination of operand kinds, plus
-- the list of its operand and continuation relocations (generate.lua, extract.lua).
--
-- require("native.backend")(dump) -> new(fields, args) -> backend
--   new      starts a run with `fields` table slots and arguments in the entry bank and frame
--   backend.compile(bodies, destinations, exit_id, site, exit_live) -> entries, sites, placed
--            lays out residual units in the arena. `destinations[id]` is the unit an exit jumps to
--            directly. An exit carrying a value returns to Lua with `exit_id(id)`; any other exit is a
--            jump to a stub that does, a *site*, until it is linked: sites[exit_id(id)] says where its
--            jump is. When `site` is the last code in the arena, the units are laid out over its
--            jump: they continue the code that jumped (`placed`). Returns each unit's offset.
--   backend.patch(site, offset)   links a site: its jump goes to `offset`, never to its stub again
--   backend.last(site)            whether the site's jump is the last code: its target can be placed
--   backend.flip(tail) -> sites   lays out an `if` again the other way round, when it is the last code
--                                 (nil otherwise): its arms swap, so the other arm's jump becomes the
--                                 last code. A site whose `if` ends in two arms going straight to sites
--                                 knows that `if` (site.flip). Returns the arms' new sites.
--   backend.redirect(from, to)    code reaching `from` goes to `to`: the code falling into an entry
--                                 replaced by a fused one
--   backend.enter(offset)         runs from `offset` to the next exit: its id and value
local hir = require "hir"
local alu = require "alu"
local vm = require "vm"
local lower = require "lower"
local cat = require("util").cat

local NFREGS = vm.NFREGS
local temps = { t0 = "a", t1 = "b", t2 = "c" }

return function(dump)
local native = require "native.runtime"          -- the C runtime and the stencils
assert(native.nregs == vm.NREGS and native.has_stencil("mov" .. (vm.NREGS - 1) .. "0"),
       "the native register bank (abi.h, generate.lua) is not vm.NREGS")
assert(native.has_stencil("fadd" .. (NFREGS - 1) .. "x0x0") and not native.has_stencil("fadd" .. NFREGS .. "x0x0"),
       "the native float registers (abi.h, generate.lua) are not NFREGS")
assert(native.has_stencil("jump"), "missing jump stencil")

-- The code arena: one mapping, so that every jump fits a rel32. Main code grows from its start, cold
-- code (the arms laid aside and the stubs of exits not linked yet) from its middle, out of the way of main code.
local CODE = 1 << 28
local COLD = CODE // 2

return function(fields, args)
  local state = native.new(fields, args, CODE)
  -- The global pool holds only immutable literals and the FFI staging area.
  -- Residual temporaries spill into frame slots fp[max_frame + k], scanned by GC.
  local literals = {}
  local function literal(n)
    local key = alu.lit(n)
    if not literals[key] then literals[key] = native.slot(state, n) end
    return literals[key]
  end
  local ends = { main = 16, cold = COLD } -- State pointer, stack limit, then code
  -- The FFI's staging area: 6 int64 and 8 double arguments, in consecutive global cells (generate.lua).
  local staging = native.slot(state)
  for k = 1, 13 do assert(native.slot(state) == staging + 8 * k, "the staging area is not contiguous") end
  -- the stencils' C scalar for a C type (generate.lua)
  local function scalar(t) return t == "ptr" and "i64" or t == "cstr" and "i64" or t == "bool" and "u8" or t end
  local functions = {}                           -- a C function's name -> the global cell of its address
  local function cfunction(name)
    if not functions[name] then
      functions[name] = literal(alu.int(assert(native.symbol(name), "no C function " .. name)))
    end
    return functions[name]
  end
  local backend = {}

  -- Can code be laid out over the site's jump? Only when that jump is the last code, and is not the
  -- first code of its unit: two units never start at the same place.
  local function last(site) return site.finish == ends.main and site.insn ~= site.unit.pc end

  local function is_temp_name(x)
    if type(x) ~= "string" then return false end
    return not (x:match("^r%d$") or x:match("^f%d$") or x:match("^xmm%d$") or temps[x]
                or x:match("^~%d+$") or x:match("^S%-?%d+$"))
  end
  -- Scan a residual body to find its frame extent (starting above live frame locals `base`) and
  -- assign frame-spill slots fp[max_frame + k] for all residual and float-boxing temporaries.
  local function scan_frame(body, base)
    local max_frame, seen, list, has_freg, has_raw = base or 0, {}, {}, {}, false
    local function visit(x)
      if type(x) ~= "string" then return end
      local cell = x:match("^S(%-?%d+)$")
      if cell then
        local o = tonumber(cell)
        if o >= 0 and o + 1 > max_frame then max_frame = o + 1 end
        return
      end
      local fk = x:match("^f(%d)$")
      if fk then has_freg[fk] = true; return end
      if is_temp_name(x) and not seen[x] then seen[x] = true; list[#list + 1] = x end
    end
    local function walk(stmts)
      for _, st in ipairs(stmts) do
        local op = st[1]
        if op == "bump" and st[3] > 0 then max_frame = math.max(max_frame, st[3])
        elseif op == "ensure" then max_frame = math.max(max_frame, st[3])
        elseif op == "rload" or op == "rstore" then has_raw = true end
        local f = lower.form(st)
        if f.dst then visit(f.dst) end
        for _, x in ipairs(f.ops) do visit(x) end
        if f.nested then for _, sub in ipairs(f.nested) do walk(sub) end end
      end
    end
    walk(body)
    local slots, used = {}, 0
    for _, x in ipairs(list) do slots[x] = max_frame + used; used = used + 1 end
    if has_raw then slots[" p"] = max_frame + used; used = used + 1 end
    if next(has_freg) then
      slots[" w"] = max_frame + used; used = used + 1
      for k = 0, NFREGS - 1 do
        if has_freg[tostring(k)] then slots[" f" .. k] = max_frame + used; used = used + 1 end
      end
    end
    return slots, used, max_frame + used
  end

  -- Promote dead-at-exit frame spills (`S<k>` and residual temps) into unused registers:
  -- proven-FLOAT spills go to unused XMM lanes (`f0..f7`); word spills go to unused word
  -- registers (`r0..r7`, `t0..t2`) when the body has no heap GC safepoint.
  local FLOAT_ARITH = { add = true, sub = true, mul = true, div = true }
  local function promote_spills(body, exit_live)
    local lv = lower.analyze(body, exit_live)
    local used_reg, blocked, cands, cand_order, all_float = {}, {}, {}, {}, {}
    local has_heap_alloc = false
    local function num_tag(st, x)
      if alu.is(x) then return alu.kind(x) == "float" and hir.FLOAT or hir.INT end
      if type(x) == "string" and x:match("^f%d$") then return hir.FLOAT end
      local f = st.inputs and st.inputs[x]
      return f and (f.tag == hir.INT or f.tag == hir.FLOAT) and f.tag or nil
    end
    local function is_float_def(st)
      local op = st[1]
      if op == "const" then return alu.kind(st[3]) == "float" end
      if op == "rload" then return st[3] == "f64" end
      if op == "bin" and FLOAT_ARITH[st[2]] then
        local ta, tb = num_tag(st, st[4]), num_tag(st, st[5])
        return ta ~= nil and tb ~= nil and (st[2] == "div" or ta == hir.FLOAT or tb == hir.FLOAT)
      end
      return false
    end
    local function touch(x)
      if type(x) ~= "string" then return end
      if x:match("^r%d$") or x:match("^f%d$") or temps[x] then used_reg[x] = true end
    end
    local function scan(list, delta)
      for _, st in ipairs(list) do
        local op = st[1]
        if (op == "alloc" or op == "ralloc") and (st[4] or 0) == 0 then has_heap_alloc = true end
        if op == "exit" then
          if type(st[3]) == "string" then blocked[st[3]] = true end
          if exit_live then
            local el = {}
            exit_live(st[2], el)
            for k in pairs(el) do
              used_reg[k] = true
              local sk = k:match("^S(%-?%d+)$")
              if sk then blocked["S" .. (tonumber(sk) + delta)] = true else blocked[k] = true end
            end
          end
        elseif op == "halt" then
          if type(st[2]) == "string" then blocked[st[2]] = true end
        elseif op == "bump" then
          if st[3] > 0 then
            for k = delta, delta + st[3] - 1 do blocked["S" .. k] = true end
          else
            blocked["*S"] = true
          end
          delta = delta + st[3]
          for k in pairs(lv.after[st] or {}) do blocked[k] = true end
        end
        local f = lower.form(st)
        if f.dst then
          touch(f.dst)
          local d = f.dst
          if type(d) == "string" and (d:match("^S%d+$") or is_temp_name(d)) then
            if not cands[d] then cands[d] = true; cand_order[#cand_order + 1] = d; all_float[d] = true end
            if not is_float_def(st) then all_float[d] = false end
          end
        end
        for _, x in ipairs(f.ops) do touch(x) end
        if f.nested then for _, sub in ipairs(f.nested) do scan(sub, delta) end end
      end
    end
    scan(body, 0)
    if #cand_order == 0 then return body end
    local free_f, free_w = {}, {}
    for k = 0, NFREGS - 1 do
      local f = "f" .. k
      if not used_reg[f] then free_f[#free_f + 1] = f end
    end
    if not has_heap_alloc then
      for _, r in ipairs(vm.ALL_REGS) do
        if not used_reg[r] then free_w[#free_w + 1] = r end
      end
    end
    local remap, nf, nw = {}, 1, 1
    for _, s in ipairs(cand_order) do
      local is_s = s:sub(1, 1) == "S"
      if not lv.inputs[s] and not blocked[s] and not (is_s and blocked["*S"]) then
        if all_float[s] and free_f[nf] then
          remap[s] = free_f[nf]; nf = nf + 1
        elseif not all_float[s] and free_w[nw] then
          remap[s] = free_w[nw]; nw = nw + 1
        end
      end
    end
    if not next(remap) then return body end
    local function rewrite(list)
      local out = {}
      for i, st in ipairs(list) do
        local c = {}
        for k, v in pairs(st) do c[k] = v end
        local op = st[1]
        if op == "if" then
          c[2] = remap[st[2]] or st[2]
          c[3], c[4] = rewrite(st[3]), rewrite(st[4])
        elseif op == "loop" or op == "block" then
          c[2] = rewrite(st[2])
        else
          for k = 2, #st do
            local v = st[k]
            if type(v) == "string" and remap[v]
               and not ((op == "bin" and k == 2) or (op == "ffi" and (k == 3 or k == 4))
                     or (op == "rload" and k == 3) or (op == "rstore" and k == 2)
                     or ((op == "cstr" or op == "kget" or op == "fref") and k == 3)) then
              c[k] = remap[v]
            end
          end
        end
        if st.inputs then
          local inp = {}
          for k, v in pairs(st.inputs) do inp[remap[k] or k] = v end
          c.inputs = inp
        end
        out[i] = c
      end
      return out
    end
    return rewrite(body)
  end

  -- `names`: the frame-spill slots and unit of the code being laid out again (backend.flip), else nil.
  local function compile(bodies, destinations, exit_id, site, names, exit_live, bases)
    local placed = site ~= nil and last(site)
    if placed then ends.main = site.insn end
    local main = { start = ends.main, pc = ends.main }
    local cold = { start = ends.cold, pc = ends.cold }
    local out = main
    local labels, body_labels, body_meta, bound = {}, {}, {}, {}
    local work_bodies = bodies
    if not names then
      work_bodies = {}
      for i, body in ipairs(bodies) do
        work_bodies[i] = promote_spills(body, exit_live)
      end
    end
    for i, body in ipairs(work_bodies) do
      labels[i], body_labels[i] = {}, {}
      if not names then
        local sl, us, ex = scan_frame(body, bases and bases[i] or 0)
        body_meta[i] = { slots = sl, used = us, extent = ex }
      end
    end
    local slots, used, extent = names and names.slots or {}, names and names.used or 0, names and names.extent or 0
    local fp_delta = 0
    -- Frame cells and residual temporaries are fp-relative; literals and FFI staging are PC-relative.
    local function operand(x)
      if alu.is(x) then return "g", literal(x) end
      local k = x:match("^~(%d+)$")               -- a cell of the FFI's staging area
      if k then return "g", staging + 8 * tonumber(k) end
      local reg = x:match("^r(%d)$") or x:match("^xmm(%d)$") or x:match("^(x%d)$") or temps[x]
      if reg then return reg end
      local ix = x:match("^i:(.*)$")
      if ix then local m, o = operand(ix); return "i" .. m, o end
      assert(not x:match("^f%d$"), "a float register as a word operand: " .. x)
      local cell = x:match("^S(%-?%d+)$")
      if cell then return "s", (tonumber(cell) - fp_delta) * 8 end
      local slot = assert(slots[x], "unscanned temp: " .. x)
      return "s", (slot - fp_delta) * 8
    end

    local fixups, stubs, sites, last_site = {}, {}, {}, nil
    local unit = names and names.unit            -- the label of the unit being laid out
    local function bind(label) label.pc = out.pc; bound[#bound+1] = label end
    -- Stamp a stencil directly into the code arena at the end of the current stream; returns its offset.
    -- `holes`: hole values that are not operands (the FFI's A and B)
    local function emit(op, d, a, b, id, target, holes)
      local suffix, vd, va, vb = "", holes and holes.D, holes and holes.A, holes and holes.B
      if d ~= nil then local m, o = operand(d); suffix = suffix .. m; if o ~= nil then vd = o end end
      if a ~= nil then local m, o = operand(a); suffix = suffix .. m; if o ~= nil then va = o end end
      if b ~= nil then local m, o = operand(b); suffix = suffix .. m; if o ~= nil then vb = o end end
      local name, at = op .. suffix, out.pc
      if dump then
        print(("  %08x  %-14s %s %s %s %s"):format(at, name, d or "", a or "", b or "", id or ""))
      end
      local new_pc, t1_at, t1_base, t2_at, t2_base = native.emit(state, at, name, vd, va, vb, id)
      if t1_at then
        assert(target, name .. ": a continuation with nowhere to go")
        fixups[#fixups + 1] = { t1_at, target, t1_base }
        if t2_at then fixups[#fixups + 1] = { t2_at, target, t2_base } end
      end
      out.pc = new_pc
      return at
    end
    local function jump(label) return emit("jump", nil, nil, nil, nil, label) end
    local loops = {}
    -- an operand PE has proven an integer / raw object
    local function int(st, x)
      if alu.is(x) then return alu.kind(x) == "int" end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and f.tag == hir.INT
    end
    local function raw_obj(st, x)
      local f = st.inputs and st.inputs[x]
      return f ~= nil and f.tag == hir.RAW
    end

    -- All eight XMM lanes survive each stencil.
    local function freg(x) if type(x) == "string" then return tonumber(x:match("^f(%d)$")) end end
    local function known_float(st, x)
      if alu.is(x) then return alu.kind(x) == "float" end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and f.tag == hir.FLOAT
    end
    local function fvalue(x)
      local k = freg(x)
      if k then return "x" .. k end
      return alu.kind(x) == "int" and alu.float(x) or x
    end
    -- A word operand that is in a float register: its word, in a scratch cell.
    local function word(x)
      local k = freg(x)
      if not k then return x end
      local t = " f" .. k
      emit("box", t, "xmm" .. k)
      return t
    end
    local function number(st, x)
      if alu.is(x) then return alu.kind(x) ~= nil end
      if freg(x) then return true end
      local f = st.inputs and st.inputs[x]
      return f ~= nil and (f.tag == hir.INT or f.tag == hir.FLOAT)
    end
    local function float(st, x) return freg(x) ~= nil or known_float(st, x) end
    -- Not a number: an operand PE knows is neither an int nor a float.
    local function other(st, x)
      if alu.is(x) or freg(x) then return false end
      local f = st.inputs and st.inputs[x]
      if not f then return false end
      if f.tag then return f.tag ~= hir.INT and f.tag ~= hir.FLOAT end
      local no = {}
      for _, t in ipairs(f.not_tags) do no[t] = true end
      return no[hir.INT] and no[hir.FLOAT] or false
    end
    -- The stencil for arithmetic on words: on two ints; or eq and ne by identity, an operand not being a
    -- number. The library has tested every primitive's operands (expand.lua), so nothing else reaches it.
    local INT_OP = { add = true, sub = true, mul = true, mod = true, lt = true, le = true, eq = true, ne = true }
    local function word_bin(st)
      local p, a, b = st[2], st[4], st[5]
      if INT_OP[p] and int(st, a) and int(st, b) then return "i" .. p end
      if (p == "eq" or p == "ne") and (other(st, a) or other(st, b)) then return "i" .. p end
      error(("no stencil for %s: the kinds of %s and %s are not known"):format(p, tostring(a), tostring(b)))
    end
    local FLOAT_OP = { add = true, sub = true, mul = true, div = true, lt = true, le = true, eq = true, ne = true }
    local CMP = { lt = true, le = true, eq = true, ne = true }
    local function floaty(st)
      local p, a, b = st[2], st[4], st[5]
      return st[1] == "bin" and FLOAT_OP[p] and number(st, a) and number(st, b)
         and (p == "div" or float(st, a) or float(st, b))
    end
    -- Float arithmetic and comparisons accept XMM, literal, word register, or frame operands directly.
    local function float_arg(st, x)
      local k = freg(x)
      if k then return "x" .. k end
      if alu.kind(x) == "int" then return alu.float(x) end
      if int(st, x) then return "i:" .. x end
      return x
    end
    local function float_op(st)
      local p, d, a, b = st[2], st[3], st[4], st[5]
      local fa, fb = float_arg(st, a), float_arg(st, b)
      if CMP[p] then
        emit("f" .. p, d, fa, fb)
      else
        local kd = freg(d)
        if kd then emit("f" .. p, "xmm" .. kd, fa, fb)
        else emit("boxed" .. p, d, fa, fb) end
      end
    end
    -- A word statement with its float register operands as words; its destination, when a float
    -- register, written through a scratch cell.
    local function word_op(st)
      local f = lower.form(st)
      local r, w = f.ops, f.dst
      local c = {}
      for k, x in pairs(st) do c[k] = x end
      for k = 2, #st do
        local x = st[k]
        if freg(x) then
          for _, y in ipairs(r) do if y == x then c[k] = word(x); break end end
        end
      end
      if w and freg(w) then
        local j = st[1] == "bin" and 3 or 2
        c[j] = " w"
        return c, function() emit("unboxd", "xmm" .. freg(w), " w") end
      end
      return c, function() end
    end
    -- An arm that goes straight to a site: plain moves, then a static exit to another unit.
    local STRAIGHT = { mov = true, const = true, bump = true, ensure = true, alloc = true, ralloc = true,
                       smark = true, sreset = true, store = true }
    local function straight(arm)
      local last = arm[#arm]
      if not (last and last[1] == "exit" and last[3] == nil and not destinations[last[2]]) then return false end
      for k = 1, #arm - 1 do if not STRAIGHT[arm[k][1]] then return false end end
      return true
    end
    local gen
    local asides = {}                            -- arms laid out in cold code: { label, arm, tail }
    -- `if c then A else B` falls into A and branches to B. A tail, an `if` whose arms both go straight
    -- to sites, keeps one arm inline, last, so that its target can be compiled where its jump is, and
    -- the other aside in cold code: the then arm, or the else arm once flipped (backend.flip).
    local function branch(st, cmp)
      local test, cond, rhs
      if cmp then test, cond, rhs = table.unpack(cmp)
      else test, cond = int(st, st[2]) and "branchi" or "branch", word(st[2]) end
      local s3, s4 = straight(st[3]), straight(st[4])
      if out == main and s3 and s4 then
        local inline, aside = st[3], st[4]
        if st.flipped then inline, aside, test = st[4], st[3], test .. "t" end
        local other = {}
        local at = emit(test, nil, cond, rhs, nil, other)
        local saved_delta = fp_delta
        assert(gen(inline))
        fp_delta = saved_delta
        local tail = { start = at, finish = out.pc, st = st, cmp = cmp, ids = { [inline[#inline][2]] = last_site },
                       slots = slots, used = used, extent = extent, unit = unit }
        sites[last_site].flip = tail
        asides[#asides+1] = { label = other, arm = aside, tail = tail, slots = slots, extent = extent }
        return true
      end
      -- When one arm is a cold side-exit and the other is the hot fused continuation,
      -- push the side-exit to `cold` so the hot path falls straight through.
      if out == main and (s3 or s4) then
        local aside, inline = s3 and st[3] or st[4], s3 and st[4] or st[3]
        local other = {}
        emit(s3 and (test .. "t") or test, nil, cond, rhs, nil, other)
        asides[#asides+1] = { label = other, arm = aside, unit = unit, slots = slots, extent = extent }
        return gen(inline)
      end
      local other, join = {}, {}
      emit(test, nil, cond, rhs, nil, other)
      local saved_delta = fp_delta
      local yes = gen(st[3]); if not yes then jump(join) end
      fp_delta = saved_delta
      bind(other); local no = gen(st[4]); bind(join)
      fp_delta = saved_delta
      return yes and no
    end
    -- C: a call, its arguments first into the staging area (6 integers, then 8 doubles), its result in
    -- dst; a load or a store at a pointer plus a constant offset; a C string, the runtime's address.
    local function ffi(st)
      local types, result = hir.signature(st[4])
      local ni, nd = 0, 0
      for j, t in ipairs(types) do
        if hir.ctype(t).class == "i" then emit(scalar(t) .. "arg", "~" .. ni, st[4 + j]); ni = ni + 1
        else emit(scalar(t) .. "arg", "~" .. (6 + nd), st[4 + j]); nd = nd + 1 end
      end
      local call = result == "void" and "voidcc" or scalar(result) .. "cc"
      emit(call, st[2], nil, nil, nil, nil, { A = staging, B = cfunction(st[3]) })
    end
    local function foreign(st)
      local op = st[1]
      if op == "ffi" then ffi(st)
      elseif op == "addr" then emit("addr", st[2], st[3])
      else emit("mov", st[2], alu.int(native.cstr(st[3]))) end
    end
    local arms, after_lv
    local function displacement(x)
      if alu.kind(x) == "int" and x >= -4 and x < 2^27 then return x * 8 end
    end
    -- Fuse `bin mul tmp, idx, 4/8` followed by one or more `rload`/`rstore` of `i32`/`f64` on a
    -- proven `RAW` buffer into scaled `i32ld4`/`i32st4`/`f64ld8`/`f64st8` stencils when every use
    -- of `tmp` (across nested `if` arms) is such an access and `tmp` never escapes live.
    local rewritten = {}
    local function fuse_scaled(body, i)
      local m = body[i]
      if not (m and m[1] == "bin" and m[2] == "mul" and alu.kind(m[5]) == "int") then return false end
      local tmp, idx, scale = m[3], m[4], m[5]
      if (scale ~= 4 and scale ~= 8) or not int(m, idx) or tmp == idx then return false end
      local uses = {}
      local function scan(list, start)
        for j = start, #list do
          local r = list[j]
          local rop = r[1]
          if rop == "if" then
            if r[2] == tmp then return false end
            if not scan(r[3], 1) or not scan(r[4], 1) then return false end
          elseif rop == "loop" or rop == "block" then
            return not (after_lv and after_lv[r] and after_lv[r][tmp])
          elseif rop == "exit" or rop == "halt" or rop == "break" or rop == "cont" then
            if r[3] == tmp or r[2] == tmp then return false end
            if after_lv and after_lv[r] and after_lv[r][tmp] then return false end
            return true
          else
            local f = lower.form(r)
            local reads_tmp = false
            for _, x in ipairs(f.ops) do if x == tmp then reads_tmp = true; break end end
            if reads_tmp then
              if rop == "rload" and r[5] == tmp and r[4] ~= tmp and raw_obj(r, r[4])
                 and ((r[3] == "i32" and scale == 4) or (r[3] == "f64" and scale == 8)) then
                uses[r] = { "rload_s", r[2], r[3] == "i32" and "i32ld4" or "f64ld8", r[4], idx }
              elseif rop == "rstore" and r[4] == tmp and r[3] ~= tmp and r[5] ~= tmp and raw_obj(r, r[3])
                 and ((r[2] == "i32" and scale == 4 and int(r, r[5])) or (r[2] == "f64" and scale == 8 and float(r, r[5]))) then
                uses[r] = { "rstore_s", r[2] == "i32" and "i32st4" or "f64st8", r[3], idx, r[5] }
              else
                return false
              end
            end
            if f.dst == tmp then return true end
            if f.dst == idx then return not (after_lv and after_lv[r] and after_lv[r][tmp]) end
          end
        end
        return true
      end
      if not scan(body, i + 1) or not next(uses) then return false end
      for r, rep in pairs(uses) do rewritten[r] = rep end
      return true
    end
    -- Select [tag;] compare; if as one transfer. Reconstruct the computed
    -- values only where an arm reads them, including its implicit exit bank.
    local function predicate(body, i)
      local tag = body[i][1] == "tag" and body[i]
      local j = tag and i + 1 or i
      local c, arm = body[j], body[j + 1]
      if not c or c[1] ~= "bin" or not CMP[c[2]] or not arm or arm[1] ~= "if" or arm[2] ~= c[3] then return end
      local p, d, x, y = c[2], c[3], c[4], c[5]
      if x == y or not int(c, x) or not int(c, y) then return end
      local test
      if tag then
        if p ~= "eq" or x ~= tag[2] or freg(tag[3]) then return end
        if y == hir.INT then test = { "branchint", tag[3] }
        elseif y == hir.FLOAT then test = { "branchfloat", tag[3] }
        elseif y == hir.TABLE then test = { "branchtable", tag[3] }
        else return end
      elseif p == "le" and x == 0 then test = { "branchnonneg", y }
      else test = { "branch" .. word_bin(c), x, y } end
      local function is_live(live, v)
        return live[v] or (live["*S"] and type(v) == "string" and v:sub(1, 1) == "S")
      end
      local function edge(list, bit)
        local live = arms[list]
        if is_live(live, d) then list = cat({ { "const", d, bit } }, list) end
        if tag and d ~= x and is_live(live, x) then
          list = cat({ bit == 1 and { "const", x, y } or tag }, list)
        end
        return list
      end
      return { "if", d, edge(arm[3], 1), edge(arm[4], 0) }, test, j + 2
    end
    gen = function(body)
      local i = 1
      while i <= #body do
        local st, cmp, following = predicate(body, i)
        if not st and fuse_scaled(body, i) then
          i = i + 1
        else
          st, i = st or rewritten[body[i]] or body[i], following or i + 1
          local op = st[1]
        if op == "if" then
          if branch(st, cmp or names and names.cmp) then return true end
        elseif op == "rload_s" then
          local kd = freg(st[2])
          if st[3] == "f64ld8" and kd then emit("f64ld8x", "xmm" .. kd, word(st[4]), word(st[5]))
          else emit(st[3], st[2], word(st[4]), word(st[5])) end
        elseif op == "rstore_s" then
          local kv = freg(st[5])
          if st[2] == "f64st8" and kv then emit("f64st8x", word(st[3]), word(st[4]), "xmm" .. kv)
          else emit(st[2], word(st[3]), word(st[4]), word(st[5])) end
        elseif op == "load" and displacement(st[4]) and not freg(st[2]) then
          emit("field", st[2], st[3], nil, displacement(st[4]))
        elseif op == "store" and displacement(st[3]) then
          local k = freg(st[4])
          emit(k and "putf" or "put", nil, st[2], k and "xmm" .. k or st[4], displacement(st[3]))
        elseif op == "rload" or op == "rstore" then
          local function dyn_addr(b, o)
            emit("addr", " p", b)
            emit("addp", " p", o)
            return " p"
          end
          if op == "rload" then
            local t, base, off = scalar(st[3]), st[4], st[5]
            local kd = freg(st[2])
            if t == "f64" and kd then
              if alu.kind(off) == "int" then emit("f64ldx", "xmm" .. kd, word(base), nil, off)
              else emit("f64ldx", "xmm" .. kd, dyn_addr(word(base), word(off)), nil, 0) end
            else
              local w, written = word_op(st)
              if alu.kind(off) == "int" then emit(t .. "ld", w[2], w[4], nil, off)
              elseif t == "u8" and raw_obj(st, base) then emit("u8ld1", w[2], w[4], w[5])
              else emit(t .. "ld", w[2], dyn_addr(w[4], w[5]), nil, 0) end
              written()
            end
          else
            local t, base, off, val = scalar(st[2]), st[3], st[4], st[5]
            local kv = freg(val)
            if t == "f64" and kv then
              if alu.kind(off) == "int" then emit("f64stx", nil, word(base), "xmm" .. kv, off)
              else emit("f64stx", nil, dyn_addr(word(base), word(off)), "xmm" .. kv, 0) end
            else
              local w = word_op(st)
              if alu.kind(off) == "int" then emit(t .. "st", nil, w[3], w[5], off)
              elseif t == "u8" and raw_obj(st, base) and int(st, val) then emit("u8st1", w[3], w[4], w[5])
              else emit(t .. "st", nil, dyn_addr(w[3], w[4]), w[5], 0) end
            end
          end
        elseif op == "ffi" or op == "addr" or op == "cstr" then
          local w, written = word_op(st)
          foreign(w)
          written()
        elseif op == "bin" and floaty(st) then float_op(st)
        elseif op == "mov" or op == "const" then  -- a move: between float registers, into one, out of one
          local d, a = st[2], st[3]
          local kd, ka = freg(d), freg(a)
          if kd and ka then if kd ~= ka then emit("fmov", "xmm" .. kd, "xmm" .. ka) end
          elseif kd then emit("unboxd", "xmm" .. kd, a)
          elseif ka then emit("box", d, "xmm" .. ka)
          else emit("mov", d, a) end
        elseif op == "alloc" or op == "ralloc" then
          local w, written = word_op(st)
          local region = st[4] or 0
          if region == 0 then
            local mask = st.mask or 0
            assert(extent < (1 << 21) and mask >= 0 and mask < (1 << 11), op .. " safepoint metadata out of range")
            emit(op, w[2], w[3], nil, (extent << 11) | mask)
          else
            emit("s" .. op .. (region - 1), w[2], w[3])
          end
          written()
        elseif op == "smark" then
          local w, written = word_op(st)
          emit("smark" .. st[3], w[2])
          written()
        elseif op == "sreset" then
          local w = word_op(st)
          emit("sreset" .. st[3], nil, w[2])
        elseif op == "bin" or op == "tag" or op == "load" or op == "store" then
          local w, written = word_op(st)
          if op == "bin" and st.kind == hir.INT and (st[2] == "add" or st[2] == "sub")
             and alu.kind(st[5]) == "int" and st[5] ~= -0x80000000 then
            emit("offset", w[3], w[4], nil, st[2] == "add" and st[5] or -st[5])
          elseif op == "bin" then emit(word_bin(st), w[3], w[4], w[5])
          else emit(op, w[2], w[3], w[4]) end
          written()
        elseif op == "bump" then
          emit("bump" .. st[2], nil, nil, nil, st[3] * 8)
          fp_delta = fp_delta + st[3]
        elseif op == "ensure" then -- handled at unit entry for full extent (frame + spill temps)
        elseif op == "loop" or op == "block" then
          local scope = { head = {}, after = {} }
          loops[#loops+1] = scope; bind(scope.head)
          local terminal = gen(st[2])
          if not terminal and op == "loop" then jump(scope.head) end
          bind(scope.after); loops[#loops] = nil
          if (terminal or op == "loop") and not scope.broken then return true end
        elseif op == "cont" or op == "break" then
          local scope = assert(loops[#loops-st[2]])
          if op == "break" then scope.broken = true; jump(scope.after) else jump(scope.head) end
          return true
        elseif op == "exit" then
          local index = destinations[st[2]]
          if index then
            local target_ext = body_meta[index] and body_meta[index].extent
            if fp_delta <= 0 and target_ext and target_ext <= extent then jump(body_labels[index])
            else jump(labels[index]) end
          elseif st[3] ~= nil then emit("exit", nil, word(st[3]), nil, exit_id(st[2]))
          else                                   -- a site: a jump to its stub, until it is linked
            local id, stub = exit_id(st[2]), {}
            stubs[#stubs+1] = { label = stub, id = id }
            local at = jump(stub)
            sites[id] = { insn = at, at = at+1, finish = out.pc, unit = unit }
            last_site = id
          end
          return true
          elseif op == "halt" then emit("exit", nil, word(st[2]), nil, 0); return true
          else error("no stencil for " .. op) end
        end
      end
      return false
    end

    for i, body in ipairs(work_bodies) do
      bind(labels[i])
      fp_delta = 0
      if not names then
        unit = labels[i]
        local m = body_meta[i]
        slots, used, extent = m.slots, m.used, m.extent
        if extent > 0 then emit("ensurefp", nil, nil, nil, extent * 8) end
      end
      bind(body_labels[i])
      if dump then print(("  %08x  member %d:"):format(out.pc, i)) end
      if not names then
        local lv = lower.analyze(body, exit_live)
        arms, after_lv = lv.arms, lv.after
      end
      assert(gen(body), "version falls through")
    end
    out = cold
    for _, a in ipairs(asides) do
      bind(a.label)
      slots, extent, fp_delta = a.slots, a.extent, 0
      unit = a.tail and a.tail.unit or a.unit
      assert(gen(a.arm))
      if a.tail then
        a.tail.ids[a.arm[#a.arm][2]] = last_site
        sites[last_site].flip = a.tail
      end
    end
    for _, stub in ipairs(stubs) do
      bind(stub.label)
      emit("exit", nil, 0, nil, stub.id)
    end
    for _, fix in ipairs(fixups) do
      local patch_at, label, base = table.unpack(fix)
      assert(label.pc, "unbound continuation")
      native.patch_rel32(state, patch_at, label.pc - base)
    end
    -- An entry may be redirected (backend.redirect): nothing jumps into its first five bytes.
    local entries = {}
    for i, label in ipairs(labels) do
      entries[i] = label.pc
      for _, l in ipairs(bound) do assert(not (l.pc > label.pc and l.pc < label.pc+5), "a label inside an entry's jump") end
    end
    assert(main.pc <= COLD and cold.pc <= CODE, "code arena full")
    ends.main, ends.cold = main.pc, cold.pc
    if dump then print(("-- %d native bytes, %d scratch slots%s"):format(main.pc-main.start, used, placed and ", placed" or "")) end
    return entries, sites, placed
  end

  function backend.compile(bodies, destinations, exit_id, site, exit_live, bases)
    return compile(bodies, destinations, exit_id, site, nil, exit_live, bases)
  end
  function backend.patch(site, offset)
    native.patch_rel32(state, site.at, offset - (site.at + 4))
  end
  backend.last = last
  function backend.flip(tail)
    if tail.finish ~= ends.main then return nil end
    ends.main = tail.start
    local st = tail.st
    local flipped = { "if", st[2], st[3], st[4], after = st.after, inputs = st.inputs, flipped = not st.flipped }
    if dump then print("-- flipped:") end
    local _, sites = compile({ { flipped } }, {}, function(id) return tail.ids[id] end, nil, tail)
    return sites
  end
  function backend.redirect(from, to)
    native.patch_jmp(state, from, to)
  end
  function backend.enter(offset) return native.enter(state, offset) end
  function backend.gc_config(audit, stress_every) native.gc_config(state, audit, stress_every) end
  function backend.gc_stats() return native.gc_stats(state) end
  return backend
end
end
