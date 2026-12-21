-- First-class Terra / LLVM backend for LassoJIT.
-- Compiles structured residual HIR (single LBBV versions and fused SCC regions) directly into
-- LLVM-optimized native x86-64 via Terra quotes, reusing LassoJIT's exact NaN-boxing ABI
-- (`native/abi.h`) and Immix + S0/S1 C runtime (`native/rt.c`).

local ffi = require "ffi"
local hir = require "hir"
local alu = require "alu"
local vm = require "vm"
local regalloc = require "regalloc"

local root = debug.getinfo(1, "S").source:match("^@?(.*[/])") or "./"
local rt_lib = root .. "../build/rt_terra.so"
terralib.linklibrary(rt_lib)

local C = terralib.includecstring([[
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <math.h>
#include "native/abi.h"

State *rt_new(size_t fields);
void rt_free(State *s);
int rt_code(State *s, size_t size);
int rt_args(State *s, int n, const Val *v);
void *rt_symbol(const char *name);
const char *rt_cstr(State *s, const char *text, size_t n);
void rt_gc_audit(State *s, int on);
void rt_gc_stress(State *s, int every);
size_t rt_gc_collections(State *s);
]])

local Val = C.Val
local State = C.State
local Box = C.Box
local EntryFn = {&State, int32} -> uint64

-- NaN-boxing helpers as Terra AST macros (100% inlined into LLVM IR, zero call overhead!)
local CANON_NAN = 0x7ff8000000000000ULL
local INT_TAG   = 0xfff9000000000000ULL
local PTR_TAG   = 0xfffa000000000000ULL
local PAYLOAD   = 0x0000ffffffffffffULL
local HEADER_WORDS = 4

local struct DblBits { union { d : double; w : Val } }

local t_is_int    = macro(function(x) return `(([x] >> 48) == (INT_TAG >> 48)) end)
local t_is_ptr    = macro(function(x) return `(([x] >> 48) == (PTR_TAG >> 48)) end)
local t_is_double = macro(function(x) return `([x] < INT_TAG) end)
local t_mkint     = macro(function(n) return `(INT_TAG or [Val]([uint32]([n]))) end)
local t_int_val   = macro(function(x) return `([int32]([uint32]([x]))) end)
local t_dbl_val   = macro(function(x) return quote var _u : DblBits; _u.w = [x] in _u.d end end)
local t_mkdouble  = macro(function(d)
  return quote
    var _d : double = [d]
    var _u : DblBits
    var _r : Val
    if _d ~= _d then _r = CANON_NAN else _u.d = _d; _r = _u.w end
  in _r end
end)
local t_mknumber  = macro(function(n)
  return quote
    var _n : int64 = [n]
    var _r : Val
    if _n == [int64]([int32](_n)) then _r = t_mkint([int32](_n)) else _r = t_mkdouble([double](_n)) end
  in _r end
end)
local t_num_of    = macro(function(x)
  return quote
    var _x : Val = [x]
    var _r : double
    if t_is_double(_x) then _r = t_dbl_val(_x) else _r = [double](t_int_val(_x)) end
  in _r end
end)
local t_int_of    = macro(function(x)
  return quote
    var _x : Val = [x]
    var _r : int64
    if t_is_int(_x) then _r = [int64](t_int_val(_x)) else _r = [int64](t_dbl_val(_x)) end
  in _r end
end)
local t_box       = macro(function(x) return `([&Box]([uint64]([x] and PAYLOAD))) end)
local t_payload   = macro(function(b) return `([&Val]([b] + 1) + HEADER_WORDS) end)
local t_pointer   = macro(function(b) return `(PTR_TAG or [Val]([uint64]([b]))) end)
local t_raw_base  = macro(function(x)
  return quote
    var _x : Val = [x]
    var _p : &int8
    if t_is_ptr(_x) then _p = [&int8](t_payload(t_box(_x))) else _p = [&int8]([uint64](t_int_of(_x))) end
  in _p end
end)
local t_tag       = macro(function(x)
  return quote
    var _x : Val = [x]
    var _r : Val
    if t_is_double(_x) then _r = t_mkint(C.FLOAT)
    elseif t_is_int(_x) then _r = t_mkint(C.INT)
    else _r = t_payload(t_box(_x))[-1] end
  in _r end
end)
local t_truth     = macro(function(x)
  return quote
    var _x : Val = [x]
    var _r : bool = true
    if t_is_int(_x) then _r = (t_int_val(_x) ~= 0)
    elseif t_is_double(_x) then _r = (t_dbl_val(_x) ~= 0.0) end
  in _r end
end)
local t_iadd      = macro(function(a, b) return `t_mknumber([int64](t_int_val([a])) + [int64](t_int_val([b]))) end)
local t_isub      = macro(function(a, b) return `t_mknumber([int64](t_int_val([a])) - [int64](t_int_val([b]))) end)
local t_imul      = macro(function(a, b) return `t_mknumber([int64](t_int_val([a])) * [int64](t_int_val([b]))) end)
local t_imod      = macro(function(a, b)
  return quote
    var _x : int32 = t_int_val([a])
    var _y : int32 = t_int_val([b])
    var _r : int32 = 0
    if _y ~= -1 then
      _r = _x % _y
      if _r ~= 0 and (_r ^ _y) < 0 then _r = _r + _y end
    end
  in t_mkint(_r) end
end)
local t_fabs      = macro(function(x)
  return quote var _u : DblBits; _u.d = [x]; _u.w = _u.w and 0x7fffffffffffffffULL in _u.d end
end)

-- Lua-callable pack/unpack helpers
local terra l_mkint(n : int32) : Val return t_mkint(n) end
local terra l_mkdouble(d : double) : Val return t_mkdouble(d) end
local terra l_is_int(x : Val) : bool return t_is_int(x) end
local terra l_is_double(x : Val) : bool return t_is_double(x) end
local terra l_int_val(x : Val) : int32 return t_int_val(x) end
local terra l_dbl_val(x : Val) : double return t_dbl_val(x) end

local function pack_val(v)
  if alu.kind(v) == "float" then return l_mkdouble(v.float) end
  return l_mkint(v)
end

local function unpack_val(w)
  if l_is_int(w) then return tonumber(l_int_val(w)) end
  if l_is_double(w) then return alu.float(tonumber(l_dbl_val(w))) end
  return w
end

local CTYPE_MAP = {
  i8 = int8, u8 = uint8, i16 = int16, u16 = uint16,
  i32 = int32, u32 = uint32, i64 = int64, u64 = uint64,
  f32 = float, f64 = double, bool = uint8, ptr = int64, cstr = int64,
}

local struct LinkSlot {
  fn : EntryFn
  entry : int32
}

return function(dump)
  return function(fields, args)
    local state = C.rt_new(fields)
    assert(state ~= nil, "rt_new failed")
    assert(C.rt_code(state, 64) ~= 0, "rt_code failed")

    local function set_args(arglist)
      local n = #arglist
      if n > 0 then
        local arr = ffi.new("uint64_t[?]", n)
        for i = 1, n do arr[i - 1] = pack_val(arglist[i]) end
        assert(C.rt_args(state, n, arr) ~= 0, "rt_args failed")
      else
        assert(C.rt_args(state, 0, nil) ~= 0, "rt_args failed")
      end
    end
    set_args(args)

    -- Entry table: entry_id -> { fn = compiled_terra_fn, entry = member_idx }
    local entry_table = {}
    local pinned_slots = {} -- prevent GC of LinkSlot buffers

    local function new_entry(fn, idx)
      local id = #entry_table + 1
      entry_table[id] = { fn = fn, entry = idx }
      return id
    end

    local function compile(bodies, destinations, exit_id, _, exit_live, bases)
      local work_bodies = {}
      for i, body in ipairs(bodies) do
        work_bodies[i] = regalloc.run(body, exit_live)
      end

      -- Collect all frame-spill temporaries and compute max frame extent
      local temp_syms = {}
      local max_extent = 0
      for i, body in ipairs(work_bodies) do
        local base = bases and bases[i] or 0
        if base > max_extent then max_extent = base end
        local function scan(list)
          for _, st in ipairs(list) do
            local op = st[1]
            if op == "bump" and st[3] > 0 and st[3] > max_extent then max_extent = st[3] end
            local f = hir.form(st)
            local function touch(x)
              if type(x) ~= "string" then return end
              local cell = x:match("^S(%-?%d+)$")
              if cell then
                local o = tonumber(cell)
                if o >= 0 and o + 1 > max_extent then max_extent = o + 1 end
                return
              end
              if not (vm.is_reg(x) or vm.is_freg(x)) then
                if not temp_syms[x] then temp_syms[x] = symbol(Val, x) end
              end
            end
            if f.dst then touch(f.dst) end
            for _, x in ipairs(f.ops) do touch(x) end
            if f.nested then for _, sub in ipairs(f.nested) do scan(sub) end end
          end
        end
        scan(body)
      end

      local s = symbol(&State, "s")
      local entry_arg = symbol(int32, "entry_idx")
      local fp = symbol(&Val, "fp")
      local regs, fregs = {}, {}
      for i = 0, 7 do regs["r" .. i] = symbol(Val, "r" .. i) end
      for i = 0, 2 do regs["t" .. i] = symbol(Val, "t" .. i) end
      for i = 0, 7 do fregs["f" .. i] = symbol(double, "f" .. i) end

      local member_labels = {}
      for i = 1, #work_bodies do member_labels[i] = label("M" .. i) end

      local sites = {}
      local init_stmts = terralib.newlist()
      init_stmts:insert(quote var [fp] = s.fp end)
      for i = 0, 7 do init_stmts:insert(quote var [regs["r" .. i]] = s.r[i] end) end
      for i = 0, 2 do init_stmts:insert(quote var [regs["t" .. i]] = s.t[i] end) end
      for i = 0, 7 do init_stmts:insert(quote var [fregs["f" .. i]] = s.f[i] end) end
      for _, sym in pairs(temp_syms) do init_stmts:insert(quote var [sym] = [l_mkint(0)] end) end
      if max_extent > 0 then
        init_stmts:insert(quote
          if [uint64](fp + max_extent) > [uint64](s.mend) then
            fp = s.grow(s, fp, [max_extent * 8])
          end
        end)
      end

      local function save_state()
        local q = terralib.newlist()
        q:insert(quote s.fp = fp end)
        for i = 0, 7 do q:insert(quote s.r[i] = [regs["r" .. i]] end) end
        for i = 0, 2 do q:insert(quote s.t[i] = [regs["t" .. i]] end) end
        for i = 0, 7 do q:insert(quote s.f[i] = [fregs["f" .. i]] end) end
        return q
      end

      local function compile_body(body)
        local fp_delta = 0
        local loops = {}

        local function is_freg(x) return type(x) == "string" and fregs[x] ~= nil end
        local function read_word(x)
          if alu.is(x) then return `[Val]([pack_val(x)]) end
          if regs[x] then return `[regs[x]] end
          if fregs[x] then return `t_mkdouble([fregs[x]]) end
          if temp_syms[x] then return `[temp_syms[x]] end
          local off = assert(x:match("^S(%-?%d+)$"), "unknown operand: " .. tostring(x))
          return `fp[ [tonumber(off) - fp_delta] ]
        end
        local function read_double(x)
          if alu.is(x) then local dv = alu.kind(x) == "float" and x.float or x; return `[double]([dv]) end
          if fregs[x] then return `[fregs[x]] end
          return `t_num_of([read_word(x)])
        end
        local function write_word(dst, expr)
          if regs[dst] then return quote [regs[dst]] = [expr] end end
          if fregs[dst] then return quote [fregs[dst]] = t_dbl_val([expr]) end end
          if temp_syms[dst] then return quote [temp_syms[dst]] = [expr] end end
          local off = assert(dst:match("^S(%-?%d+)$"), "unknown dst: " .. tostring(dst))
          return quote fp[ [tonumber(off) - fp_delta] ] = [expr] end
        end
        local function write_double(dst, expr)
          if fregs[dst] then return quote [fregs[dst]] = [expr] end end
          return write_word(dst, `t_mkdouble([expr]))
        end

        local function is_int_in(st, x)
          if alu.is(x) then return alu.kind(x) == "int" end
          local f = st.inputs and st.inputs[x]
          return f and f.tag == hir.INT
        end
        local function is_float_in(st, x)
          if alu.is(x) then return alu.kind(x) == "float" end
          if is_freg(x) then return true end
          local f = st.inputs and st.inputs[x]
          return f and f.tag == hir.FLOAT
        end

        local function gen(list)
          local q = terralib.newlist()
          for _, st in ipairs(list) do
            local op = st[1]
            if op == "const" then
              if is_freg(st[2]) then
                local v = alu.kind(st[3]) == "float" and st[3].float or st[3]
                q:insert(quote [fregs[st[2]]] = [double](v) end)
              else
                q:insert(write_word(st[2], `[Val]([pack_val(st[3])])))
              end
            elseif op == "mov" then
              if is_freg(st[2]) and is_freg(st[3]) then
                q:insert(quote [fregs[st[2]]] = [fregs[st[3]]] end)
              elseif is_freg(st[2]) then
                q:insert(quote [fregs[st[2]]] = t_dbl_val([read_word(st[3])]) end)
              else
                q:insert(write_word(st[2], read_word(st[3])))
              end
            elseif op == "tag" then
              q:insert(write_word(st[2], `t_tag([read_word(st[3])])))
            elseif op == "bin" then
              local p, d, a, b = st[2], st[3], st[4], st[5]
              local both_int = is_int_in(st, a) and is_int_in(st, b)
              local any_flt = is_float_in(st, a) or is_float_in(st, b) or p == "div"
              if not any_flt and both_int then
                local wa, wb = read_word(a), read_word(b)
                if p == "add" then
                  if st.kind == hir.INT then q:insert(write_word(d, `t_mkint(t_int_val([wa]) + t_int_val([wb]))))
                  else q:insert(write_word(d, `t_iadd([wa], [wb]))) end
                elseif p == "sub" then
                  if st.kind == hir.INT then q:insert(write_word(d, `t_mkint(t_int_val([wa]) - t_int_val([wb]))))
                  else q:insert(write_word(d, `t_isub([wa], [wb]))) end
                elseif p == "mul" then
                  if st.kind == hir.INT then q:insert(write_word(d, `t_mkint(t_int_val([wa]) * t_int_val([wb]))))
                  else q:insert(write_word(d, `t_imul([wa], [wb]))) end
                elseif p == "mod" then q:insert(write_word(d, `t_imod([wa], [wb])))
                elseif p == "lt" then q:insert(write_word(d, `t_mkint(terralib.select(t_int_val([wa]) < t_int_val([wb]), 1, 0))))
                elseif p == "le" then q:insert(write_word(d, `t_mkint(terralib.select(t_int_val([wa]) <= t_int_val([wb]), 1, 0))))
                elseif p == "eq" then q:insert(write_word(d, `t_mkint(terralib.select([wa] == [wb], 1, 0))))
                elseif p == "ne" then q:insert(write_word(d, `t_mkint(terralib.select([wa] ~= [wb], 1, 0))))
                end
              elseif (p == "eq" or p == "ne") and not any_flt then
                local wa, wb = read_word(a), read_word(b)
                if p == "eq" then q:insert(write_word(d, `t_mkint(terralib.select([wa] == [wb], 1, 0))))
                else q:insert(write_word(d, `t_mkint(terralib.select([wa] ~= [wb], 1, 0)))) end
              else
                local da, db = read_double(a), read_double(b)
                if p == "add" then q:insert(write_double(d, `[da] + [db]))
                elseif p == "sub" then q:insert(write_double(d, `[da] - [db]))
                elseif p == "mul" then q:insert(write_double(d, `[da] * [db]))
                elseif p == "div" then q:insert(write_double(d, `[da] / [db]))
                elseif p == "lt" then q:insert(write_word(d, `t_mkint(terralib.select([da] < [db], 1, 0))))
                elseif p == "le" then q:insert(write_word(d, `t_mkint(terralib.select([da] <= [db], 1, 0))))
                elseif p == "eq" then q:insert(write_word(d, `t_mkint(terralib.select([da] == [db], 1, 0))))
                elseif p == "ne" then q:insert(write_word(d, `t_mkint(terralib.select([da] ~= [db], 1, 0))))
                end
              end
            elseif op == "un" then
              local p, d, a = st[2], st[3], st[4]
              local da = read_double(a)
              if p == "sqrt" then q:insert(write_double(d, `C.sqrt([da])))
              elseif p == "abs" then q:insert(write_double(d, `t_fabs([da])))
              elseif p == "floor" then q:insert(write_double(d, `C.floor([da])))
              elseif p == "ceil" then q:insert(write_double(d, `C.ceil([da])))
              end
            elseif op == "load" then
              local b, off = read_word(st[3]), read_word(st[4])
              q:insert(write_word(st[2], `t_payload(t_box([b]))[t_int_val([off])]))
            elseif op == "store" then
              local b, off, v = read_word(st[2]), read_word(st[3]), read_word(st[4])
              q:insert(quote t_payload(t_box([b]))[t_int_val([off])] = [v] end)
            elseif op == "alloc" or op == "ralloc" then
              local r = st[4] or 0
              local len = read_word(st[3])
              if r == 0 then
                local mask = st.mask or 0x7ff
                local fn_field = op == "alloc" and "alloc_slow" or "ralloc_slow"
                q:insert(quote
                  [save_state()]
                  var _res = s.[fn_field](s, fp, [len], [max_extent], [mask])
                  [write_word(st[2], `_res)]
                end)
              else
                local sidx = r - 1
                local fn_field = op == "alloc" and "salloc_slow" or "sralloc_slow"
                q:insert(write_word(st[2], `s.[fn_field](s, [sidx], [len])))
              end
            elseif op == "smark" then
              local sidx = (st[3] or 1) - 1
              q:insert(write_word(st[2], `t_mknumber([int64](s.scope[sidx].base_offset + [uint64](s.scope[sidx].cur - s.scope[sidx].slab_start)))))
            elseif op == "sreset" then
              local sidx = (st[3] or 1) - 1
              local mk = read_word(st[2])
              q:insert(quote
                var _m : uint64 = [uint64](t_int_of([mk]))
                if s.audit == 0 and _m >= s.scope[sidx].base_offset and s.scope[sidx].slab ~= nil then
                  s.scope[sidx].cur = s.scope[sidx].slab_start + (_m - s.scope[sidx].base_offset)
                else
                  s.scope_reset(s, [sidx], _m)
                end
              end)
            elseif op == "addr" then
              q:insert(write_word(st[2], `t_mknumber([int64]([uint64](t_raw_base([read_word(st[3])]))))))
            elseif op == "rload" then
              local ct = CTYPE_MAP[st[3]]
              local base, off = read_word(st[4]), read_word(st[5])
              local raw_is_ptr = st.inputs and st.inputs[st[4]] and st.inputs[st[4]].tag == hir.RAW
              local ptr
              if raw_is_ptr then ptr = `([&int8](t_payload(t_box([base]))) + t_int_val([off]))
              else ptr = `(t_raw_base([base]) + t_int_val([off])) end
              if st[3] == "f32" or st[3] == "f64" then
                q:insert(write_double(st[2], `[double](([&ct]([ptr]))[0])))
              else
                q:insert(write_word(st[2], `t_mknumber([int64](([&ct]([ptr]))[0]))))
              end
            elseif op == "rstore" then
              local ct = CTYPE_MAP[st[2]]
              local base, off = read_word(st[3]), read_word(st[4])
              local raw_is_ptr = st.inputs and st.inputs[st[3]] and st.inputs[st[3]].tag == hir.RAW
              local ptr
              if raw_is_ptr then ptr = `([&int8](t_payload(t_box([base]))) + t_int_val([off]))
              else ptr = `(t_raw_base([base]) + t_int_val([off])) end
              if st[2] == "f32" or st[2] == "f64" then
                local dv = read_double(st[5])
                q:insert(quote ([&ct]([ptr]))[0] = [ct]([dv]) end)
              else
                local wv = read_word(st[5])
                q:insert(quote ([&ct]([ptr]))[0] = [ct](t_int_of([wv])) end)
              end
            elseif op == "cstr" then
              local ptr = C.rt_cstr(state, st[3], #st[3])
              q:insert(write_word(st[2], `t_mknumber([int64]([uint64](ptr)))))
            elseif op == "ffi" then
              local args_t, res_t = hir.signature(st[4])
              local fn_ptr = assert(C.rt_symbol(st[3]), "symbol not found: " .. st[3])
              local param_types = terralib.newlist()
              local call_args = terralib.newlist()
              for k, tname in ipairs(args_t) do
                local ct = CTYPE_MAP[tname]
                param_types:insert(ct)
                if tname == "f32" or tname == "f64" then
                  call_args:insert(`[ct]([read_double(st[4 + k])]))
                else
                  call_args:insert(`[ct](t_int_of([read_word(st[4 + k])])))
                end
              end
              local ret_ct = res_t == "void" and {} or CTYPE_MAP[res_t]
              local fn_type = param_types -> ret_ct
              if res_t == "void" then
                q:insert(quote
                  ([fn_type](fn_ptr))([call_args])
                  [write_word(st[2], `t_mkint(0))]
                end)
              elseif res_t == "f32" or res_t == "f64" then
                q:insert(write_double(st[2], `[double](([fn_type](fn_ptr))([call_args]))))
              else
                q:insert(write_word(st[2], `t_mknumber([int64](([fn_type](fn_ptr))([call_args])))))
              end
            elseif op == "bump" then
              local dm = st[3]
              if dm > 0 then
                q:insert(quote
                  fp = fp + [dm]
                  if [uint64](fp + [max_extent]) > [uint64](s.mend) then
                    fp = s.grow(s, fp, [max_extent * 8])
                  end
                end)
              else
                q:insert(quote fp = fp + [dm] end)
              end
              fp_delta = fp_delta + dm
            elseif op == "if" then
              local cond = read_word(st[2])
              local saved = fp_delta
              local t_arm = gen(st[3])
              fp_delta = saved
              local e_arm = gen(st[4])
              fp_delta = saved
              q:insert(quote
                if t_truth([cond]) then [t_arm] else [e_arm] end
              end)
            elseif op == "loop" or op == "block" then
              local head, after = label(), label()
              loops[#loops + 1] = { head = head, after = after }
              local b = gen(st[2])
              loops[#loops] = nil
              if op == "loop" then
                q:insert(quote ::[head]:: [b]; goto [head]; ::[after]:: end)
              else
                q:insert(quote ::[head]:: [b]; ::[after]:: end)
              end
            elseif op == "break" then
              q:insert(quote goto [loops[#loops - (st[2] or 0)].after] end)
            elseif op == "cont" then
              q:insert(quote goto [loops[#loops - (st[2] or 0)].head] end)
            elseif op == "exit" then
              local target = destinations[st[2]]
              if target then
                q:insert(quote goto [member_labels[target]] end)
              else
                local eid = exit_id(st[2])
                if st[3] ~= nil then
                  local v = read_word(st[3])
                  q:insert(quote
                    s.out = [v]
                    [save_state()]
                    return [uint64](eid)
                  end)
                else
                  local slot = terralib.new(LinkSlot[1])
                  slot[0].fn = nil
                  slot[0].entry = 0
                  pinned_slots[#pinned_slots + 1] = slot
                  sites[eid] = { slot = slot, insn = eid }
                  q:insert(quote
                    [save_state()]
                    if [slot][0].fn ~= nil then
                      return [slot][0].fn(s, [slot][0].entry)
                    end
                    return [uint64](eid)
                  end)
                end
              end
            elseif op == "halt" then
              local v = read_word(st[2])
              q:insert(quote
                s.out = [v]
                [save_state()]
                return 0ULL
              end)
            else
              error("terra backend: unsupported op " .. tostring(op))
            end
          end
          return q
        end

        return gen(body)
      end

      local dispatch = terralib.newlist()
      for i = 1, #work_bodies do
        dispatch:insert(quote if [entry_arg] == [i] then goto [member_labels[i]] end end)
      end
      local member_blocks = terralib.newlist()
      for i, body in ipairs(work_bodies) do
        member_blocks:insert(quote
          ::[member_labels[i]]::
          [compile_body(body)]
        end)
      end

      local terra compiled([s], [entry_arg]) : uint64
        [init_stmts]
        [dispatch]
        [member_blocks]
        return 0ULL
      end
      if dump then compiled:printpretty() end
      local fn_ptr = compiled:getpointer()
      local entries = {}
      for i = 1, #work_bodies do
        entries[i] = new_entry(fn_ptr, i)
      end
      return entries, sites, false
    end

    return {
      compile = compile,
      patch = function(site, target_id)
        local e = entry_table[target_id]
        site.slot[0].fn = e.fn
        site.slot[0].entry = e.entry
      end,
      last = function() return false end,
      flip = function() return nil end,
      redirect = function(from_id, to_id)
        entry_table[from_id] = entry_table[to_id]
      end,
      enter = function(entry_id)
        local e = entry_table[entry_id]
        local id = tonumber(e.fn(state, e.entry))
        return id, unpack_val(state.out)
      end,
      reset = function(arglist) set_args(arglist) end,
      gc_audit = function(on) C.rt_gc_audit(state, on and 1 or 0) end,
      gc_stress = function(every) C.rt_gc_stress(state, every or 0) end,
      gc_collections = function() return tonumber(C.rt_gc_collections(state)) end,
    }
  end
end
