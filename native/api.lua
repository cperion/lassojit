-- The runtime (rt.c) for Lua, through LuaJIT's FFI: `api(lib, stencils)` -> { new, slot, link, entry, stencils }.
-- `lib` is where the rt_ functions are: the shared object built beside the stencils, or ffi.C in the
-- executable, which links rt.c in and exports it.
local ffi = require "ffi"
local alu = require "alu"

ffi.cdef [[
typedef struct State State;
State *rt_new(size_t frame, size_t fields);
void rt_free(State *s);
const char *rt_error(State *s);
uint64_t rt_int(int64_t n);
uint64_t rt_float(State *s, double d);
int rt_args(State *s, int n, const uint64_t *v);
long rt_slot(State *s, uint64_t v);
void *rt_link(const void *bytes, size_t size);
void rt_unlink(void *code, size_t size);
long rt_run(State *s, void *fn, int64_t *i, double *d, int *kind);
]]

return function(lib, stencils)
  local native = { stencils = stencils }
  local I, D, K = ffi.new("int64_t[1]"), ffi.new("double[1]"), ffi.new("int[1]")

  -- An alu number as a word of the state. A float outside the flonum range lives in the state's heap.
  local function word(s, v)
    if v == nil then return 0 end
    if alu.kind(v) == "int" then return lib.rt_int(alu.i64(v)) end
    local w = lib.rt_float(s, v.float)
    if w == 0 and lib.rt_error(s)[0] ~= 0 then error(ffi.string(lib.rt_error(s)), 0) end
    return w
  end

  -- a run with `frame` cells per frame and `fields` table slots, and `args` in the first registers
  function native.new(frame, fields, args)
    local s = lib.rt_new(frame, fields)
    if s == nil then error("lassojit: cannot start a run", 0) end
    s = ffi.gc(s, lib.rt_free)
    local w = ffi.new("uint64_t[3]")
    for i, a in ipairs(args) do w[i - 1] = word(s, a) end
    assert(lib.rt_args(s, #args, w) == 1, "too many arguments")
    return s
  end

  -- a global cell, initialized to a number or zero: its offset from the state
  function native.slot(s, v)
    local at = lib.rt_slot(s, word(s, v))
    if at < 0 then error("lassojit: out of global cells", 0) end
    return tonumber(at)
  end

  -- machine code made executable; it belongs to the state's run
  function native.link(s, bytes)
    local size = #bytes
    local p = lib.rt_link(bytes, size)
    if p == nil then error("lassojit: cannot make code executable", 0) end
    return { code = ffi.gc(p, function(c) lib.rt_unlink(c, size) end), size = size, state = s }
  end

  -- a function running from `offset` in the image to the next exit: returns its id and its value
  function native.entry(image, offset)
    assert(offset >= 0 and offset < image.size, "invalid entry point")
    local s, fn = image.state, ffi.cast("char *", image.code) + offset
    return function()
      local id = lib.rt_run(s, fn, I, D, K)
      if id < 0 then error("lassojit: " .. ffi.string(lib.rt_error(s)), 0) end
      local kind = K[0]
      if kind == 1 then return tonumber(id), alu.int(I[0]) end
      if kind == 2 then return tonumber(id), alu.float(D[0]) end
      error("lassojit: the result is not a number", 0)
    end
  end
  return native
end
