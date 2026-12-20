-- The runtime for the backend, over rt.c through LuaJIT's FFI: `api(lib)` -> { new, slot,
-- write, enter, stencils, nregs, symbol, ccall, cload, cstore, cstr }. `lib` is rt.c: `ffi.load` of
-- rt.so, or `ffi.C` when it is linked into the executable. Numbers cross as alu numbers (an INT is a
-- Lua number, a FLOAT an `alu.float`); addresses as Lua numbers (exact: they are below 2^48).
local ffi = require "ffi"
local alu = require "alu"

ffi.cdef [[
typedef struct State State;
typedef uint64_t Val;
State *rt_new(size_t frame, size_t fields);
void rt_free(State *s);
const char *rt_error(State *s);
int rt_nregs(void);
extern const unsigned char rt_stencils[];
extern const uint32_t rt_stencils_size;
Val rt_int(int64_t n);
Val rt_float(double d);
int rt_args(State *s, int n, const Val *v);
long rt_slot(State *s, Val v);
int rt_code(State *s, size_t size);
int rt_write(State *s, size_t at, const void *bytes, size_t n);
long rt_run(State *s, size_t at, int64_t *i, double *d, int *kind);
void *rt_symbol(const char *name);
int rt_ctype(const char *t);
int64_t rt_cint(int t, int64_t v);
double rt_cfloat(int t, double v);
void rt_ccall(void *fn, int t, const int64_t *i, const double *d, int64_t *ri, double *rd);
int rt_cload(int t, const void *p, int64_t *ri, double *rd);
void rt_cstore(int t, void *p, int64_t i, double d);
]]

return function(lib)
  -- The linker maps the records read-only. Decode the index once, then only
  -- the templates actually selected by the backend.
  local buf = require("string.buffer").new()
  local size = lib.rt_stencils_size
  local index = buf:set(lib.rt_stencils, size):decode()
  local start = size - #buf
  local stencils = setmetatable({}, { __index = function(t, name)
    local offset = index[name]
    if not offset then return nil end
    local template = buf:set(lib.rt_stencils, size):skip(start + offset):decode()
    t[name] = template
    return template
  end })
  local native = { stencils = stencils, nregs = lib.rt_nregs() }

  -- An alu number as a word.
  local function encode(n)
    if alu.kind(n) == "int" then return lib.rt_int(n) end
    assert(alu.kind(n) == "float", "not a number")
    return lib.rt_float(n.float)
  end
  local function address(p) return tonumber(ffi.cast("uintptr_t", p)) end

  -- A run: `frame` cells per frame, `fields` table slots, the arguments in the first registers, and a
  -- code arena of `code` bytes. It is freed with the Lua value.
  function native.new(frame, fields, args, code)
    local s = lib.rt_new(frame, fields)
    assert(s ~= nil, "lassojit: cannot start a run")
    s = ffi.gc(s, lib.rt_free)
    assert(lib.rt_code(s, code) ~= 0, "lassojit: cannot map the code arena")
    assert(#args <= 3, "too many arguments")
    local w = ffi.new("Val[3]")
    for i, a in ipairs(args) do w[i - 1] = encode(a) end
    lib.rt_args(s, #args, w)
    return s
  end
  -- A global cell, initialized to a number or zero: its offset from S.
  function native.slot(s, n)
    local at = tonumber(lib.rt_slot(s, n == nil and lib.rt_int(0) or encode(n)))
    assert(at >= 0, "lassojit: out of global cells")
    return at
  end
  -- Machine code written into the arena at `at`: new code, or a patch of code already there.
  function native.write(s, at, bytes)
    assert(at >= 0 and lib.rt_write(s, at, bytes, #bytes) ~= 0, "lassojit: code arena full")
  end
  -- Run from `at` in the arena to the next exit: its id and its value.
  local ri, rd, kind = ffi.new("int64_t[1]"), ffi.new("double[1]"), ffi.new("int[1]")
  function native.enter(s, at)
    local id = tonumber(lib.rt_run(s, at, ri, rd, kind))
    if id < 0 then error("lassojit: " .. ffi.string(lib.rt_error(s)), 0) end
    if kind[0] == 1 then return id, tonumber(ri[0]) end
    if kind[0] == 2 then return id, alu.float(rd[0]) end
    error("lassojit: the result is not a number", 0)
  end

  -- C, for the reference interpreter (the stencils do the same, generate.lua). A C function is named
  -- "symbol", or "library:symbol". C integers cross as Lua numbers, floats as doubles.
  function native.symbol(name)
    local p = lib.rt_symbol(name)
    if p ~= nil then return address(p) end
  end
  local function ctype(t)
    local c = lib.rt_ctype(t)
    assert(c >= 0, "not a C type: " .. tostring(t))
    return c
  end
  local function is_float(c) return c >= 8 end   -- f32, f64 (rt.c)
  local ci, cd = ffi.new("int64_t[6]"), ffi.new("double[8]")
  -- Call the C function at `fn` with `values` of the C `types`; `result` is its C type, or "void".
  function native.ccall(fn, types, result, values)
    local r = result == "void" and -1 or ctype(result)
    local ni, nd = 0, 0
    for k = 0, 5 do ci[k] = 0 end
    for k = 0, 7 do cd[k] = 0 end
    for j, t in ipairs(types) do
      local c = ctype(t)
      if is_float(c) then assert(nd < 8, "at most 8 doubles"); cd[nd] = lib.rt_cfloat(c, values[j]); nd = nd + 1
      else assert(ni < 6, "at most 6 integers"); ci[ni] = lib.rt_cint(c, values[j]); ni = ni + 1 end
    end
    lib.rt_ccall(ffi.cast("void *", fn), r, ci, cd, ri, rd)
    if r < 0 then return 0 end
    if is_float(r) then return rd[0] end
    return tonumber(ri[0])
  end
  -- The C value of type t at address p, and a store of one.
  function native.cload(t, p)
    local c = ctype(t)
    if lib.rt_cload(c, ffi.cast("const void *", p), ri, rd) ~= 0 then return rd[0] end
    return tonumber(ri[0])
  end
  function native.cstore(t, p, v)
    local c = ctype(t)
    if is_float(c) then lib.rt_cstore(c, ffi.cast("void *", p), 0, v) else lib.rt_cstore(c, ffi.cast("void *", p), v, 0) end
  end
  -- A C string with that text, kept as long as this runtime: its address.
  local strings = {}
  function native.cstr(text)
    local b = strings[text]
    if not b then
      b = ffi.new("char[?]", #text + 1)
      ffi.copy(b, text, #text)
      strings[text] = b
    end
    return address(b)
  end
  return native
end
