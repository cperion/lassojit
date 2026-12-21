// Lua 5.4 / 5.5 C binding for the native runtime (rt.c) and embedded stencil data (stencils.s).
// Compiled into rt.so for `lua lassojit.lua`, and linked directly into the standalone executable
// (main.c) where it is preloaded as "native.rt".
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <lua.h>
#include <lauxlib.h>

typedef struct State State;
typedef uint64_t Val;

extern State *rt_new(size_t fields);
extern void rt_free(State *s);
extern const char *rt_error(State *s);
extern int rt_nregs(void);
extern void rt_gc_config(State *s, int audit, size_t stress_every);
extern void rt_gc_stats(State *s, size_t *collections, size_t *used_bytes);
extern const unsigned char rt_stencils[];
extern const uint32_t rt_stencils_size;
extern Val rt_int(int64_t n);
extern Val rt_float(double d);
extern Val rt_nil(void);
extern Val rt_bool(int b);
extern int rt_args(State *s, int n, const Val *v);
extern long rt_slot(State *s, Val v);
extern int rt_code(State *s, size_t size);
extern unsigned char *rt_code_ptr(State *s, size_t *size);
extern long rt_run(State *s, size_t at, int64_t *i, double *d, int *kind);
extern void rt_pcall_push(State *s, int64_t catch_ip);
extern void rt_pcall_pop(State *s);
extern int rt_pcall_throw(State *s, int64_t *catch_ip_out);
extern const char *rt_out_str(State *s, size_t *len_out);
extern void *rt_symbol(const char *name);
extern int rt_ctype(const char *t);
extern int64_t rt_cint(int t, int64_t v);
extern double rt_cfloat(int t, double v);
extern void rt_ccall(void *fn, int t, const int64_t *i, const double *d, int64_t *ri, double *rd);
extern int rt_cload(int t, const void *p, int64_t *ri, double *rd);
extern void rt_cstore(int t, void *p, int64_t i, double d);

#define STATE_MT "lassojit.State"

static State *check_state(lua_State *L, int idx) {
    State **ud = (State **)luaL_checkudata(L, idx, STATE_MT);
    if (!*ud) luaL_error(L, "lassojit: closed runtime state");
    return *ud;
}

static int l_state_gc(lua_State *L) {
    State **ud = (State **)luaL_checkudata(L, 1, STATE_MT);
    if (*ud) { rt_free(*ud); *ud = NULL; }
    return 0;
}

static int load_args(lua_State *L, State *s, int idx, lua_Integer nargs) {
    luaL_checktype(L, idx, LUA_TTABLE);
    if (nargs < 0) return luaL_error(L, "lassojit: invalid argument count");
    Val stack_args[16];
    Val *w = nargs <= 16 ? stack_args : (Val *)malloc((size_t)nargs * sizeof(Val));
    if (!w) return luaL_error(L, "lassojit: out of memory");
    for (lua_Integer i = 0; i < nargs; i++) {
        lua_rawgeti(L, idx, i + 1);
        if (lua_isnil(L, -1)) {
            w[i] = rt_nil();
        } else if (lua_isboolean(L, -1)) {
            w[i] = rt_bool(lua_toboolean(L, -1));
        } else if (lua_isinteger(L, -1)) {
            w[i] = rt_int((int64_t)lua_tointeger(L, -1));
        } else if (lua_isnumber(L, -1)) {
            w[i] = rt_float((double)lua_tonumber(L, -1));
        } else {
            if (w != stack_args) free(w);
            return luaL_error(L, "unsupported argument value");
        }
        lua_pop(L, 1);
    }
    int ok = rt_args(s, (int)nargs, w);
    if (w != stack_args) free(w);
    if (!ok) return luaL_error(L, "lassojit: cannot allocate argument frame");
    return 0;
}

// new(fields, code_size, args [, nargs]) -> State userdata
static int l_new(lua_State *L) {
    lua_Integer fields = luaL_checkinteger(L, 1);
    lua_Integer code = luaL_checkinteger(L, 2);
    luaL_checktype(L, 3, LUA_TTABLE);
    lua_Integer nargs = lua_isnoneornil(L, 4) ? luaL_len(L, 3) : luaL_checkinteger(L, 4);
    if (fields < 0 || code <= 0)
        return luaL_error(L, "lassojit: invalid runtime arguments");

    State **ud = (State **)lua_newuserdatauv(L, sizeof(State *), 0);
    *ud = NULL;
    luaL_setmetatable(L, STATE_MT);

    State *s = rt_new((size_t)fields);
    if (!s) return luaL_error(L, "lassojit: cannot start a run");
    *ud = s;

    if (!rt_code(s, (size_t)code))
        return luaL_error(L, "lassojit: cannot map the code arena");

    load_args(L, s, 3, nargs);
    return 1;
}

static int l_args(lua_State *L) {
    State *s = check_state(L, 1);
    lua_Integer nargs = lua_isnoneornil(L, 3) ? luaL_len(L, 2) : luaL_checkinteger(L, 3);
    load_args(L, s, 2, nargs);
    return 0;
}

static int l_gc_config(lua_State *L) {
    State *s = check_state(L, 1);
    int audit = lua_toboolean(L, 2);
    lua_Integer stress = luaL_optinteger(L, 3, 0);
    rt_gc_config(s, audit, stress > 0 ? (size_t)stress : 0);
    return 0;
}

static int l_gc_stats(lua_State *L) {
    State *s = check_state(L, 1);
    size_t collections = 0, used = 0;
    rt_gc_stats(s, &collections, &used);
    lua_pushinteger(L, (lua_Integer)collections);
    lua_pushinteger(L, (lua_Integer)used);
    return 2;
}

static int l_slot_int(lua_State *L) {
    State *s = check_state(L, 1);
    int64_t n = (int64_t)luaL_checkinteger(L, 2);
    long at = rt_slot(s, rt_int(n));
    if (at < 0) return luaL_error(L, "lassojit: out of global cells");
    lua_pushinteger(L, (lua_Integer)at);
    return 1;
}

static int l_slot_float(lua_State *L) {
    State *s = check_state(L, 1);
    double d = (double)luaL_checknumber(L, 2);
    long at = rt_slot(s, rt_float(d));
    if (at < 0) return luaL_error(L, "lassojit: out of global cells");
    lua_pushinteger(L, (lua_Integer)at);
    return 1;
}

static int l_slot_nil(lua_State *L) {
    State *s = check_state(L, 1);
    long at = rt_slot(s, rt_nil());
    if (at < 0) return luaL_error(L, "lassojit: out of global cells");
    lua_pushinteger(L, (lua_Integer)at);
    return 1;
}

static int l_slot_bool(lua_State *L) {
    State *s = check_state(L, 1);
    int b = lua_toboolean(L, 2);
    long at = rt_slot(s, rt_bool(b));
    if (at < 0) return luaL_error(L, "lassojit: out of global cells");
    lua_pushinteger(L, (lua_Integer)at);
    return 1;
}

static int l_enter(lua_State *L) {
    State *s = check_state(L, 1);
    lua_Integer at = luaL_checkinteger(L, 2);
    int64_t ri = 0;
    double rd = 0.0;
    int kind = 0;
    long id = rt_run(s, (size_t)at, &ri, &rd, &kind);
    if (id < 0) {
        lua_pushfstring(L, "lassojit: %s", rt_error(s));
        return lua_error(L);
    }
    lua_pushinteger(L, (lua_Integer)id);
    lua_pushinteger(L, (lua_Integer)kind);
    if (kind == 1) {
        lua_pushinteger(L, (lua_Integer)ri);
        return 3;
    }
    if (kind == 2) {
        lua_pushnumber(L, (lua_Number)rd);
        return 3;
    }
    if (kind == 3) {
        lua_pushnil(L);
        return 3;
    }
    if (kind == 4) {
        lua_pushboolean(L, ri != 0);
        return 3;
    }
    if (id != 0) {
        lua_pushnil(L);
        return 3;
    }
    lua_pushliteral(L, "lassojit: the result is not a scalar value");
    return lua_error(L);
}

// Sorted read-only stencil table (little-endian, written by native/build.lua + native/extract.lua):
//   uint32_t count;
//   uint32_t entry_off[count];        // sorted lexicographically by name
//   Entry (at entry_off[i]):
//     uint16_t name_len, char name[name_len],
//     uint16_t code_len, uint8_t code[code_len],
//     uint8_t  nholes,
//     Hole[nholes]: uint16_t pos, uint8_t key_id, int32_t add;
enum {
    KEY_RUNSTATE = 0, KEY_LIMIT = 1, KEY_GD = 2, KEY_GA = 3, KEY_GB = 4,
    KEY_D = 5, KEY_A = 6, KEY_B = 7, KEY_ID = 8, KEY_NEXT = 9, KEY_TARGET = 10
};

static inline uint16_t read_u16(const unsigned char *p) {
    uint16_t v; memcpy(&v, p, sizeof(v)); return v;
}
static inline uint32_t read_u32(const unsigned char *p) {
    uint32_t v; memcpy(&v, p, sizeof(v)); return v;
}
static inline int32_t read_i32(const unsigned char *p) {
    int32_t v; memcpy(&v, p, sizeof(v)); return v;
}
static inline void write_i32(unsigned char *p, int32_t v) {
    memcpy(p, &v, sizeof(v));
}

// Binary search rt_stencils for `name`; returns pointer to code_len field, or NULL.
static const unsigned char *find_stencil(const char *name, size_t nlen) {
    const unsigned char *buf = rt_stencils;
    size_t size = (size_t)rt_stencils_size;
    if (size < 4) return NULL;
    uint32_t count = read_u32(buf);
    uint32_t lo = 0, hi = count;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        uint32_t off = read_u32(buf + 4 + (size_t)mid * 4);
        const unsigned char *e = buf + off;
        uint16_t elen = read_u16(e);
        size_t m = nlen < elen ? nlen : elen;
        int cmp = memcmp(name, e + 2, m);
        if (cmp == 0) cmp = (nlen < elen) ? -1 : (nlen > elen) ? 1 : 0;
        if (cmp == 0) return e + 2 + elen;
        if (cmp < 0) hi = mid; else lo = mid + 1;
    }
    return NULL;
}

static int l_has_stencil(lua_State *L) {
    size_t nlen = 0;
    const char *name = luaL_checklstring(L, 1, &nlen);
    lua_pushboolean(L, find_stencil(name, nlen) != NULL);
    return 1;
}

static int32_t check_i32(lua_State *L, int64_t v) {
    if (v < -2147483648LL || v > 2147483647LL)
        luaL_error(L, "not a 32-bit integer: %I", (lua_Integer)v);
    return (int32_t)v;
}

// emit(state, at, name, d, a, b, id) -> new_pc [, target_at, target_base, ...]
// Copies the stencil's machine code directly into the code arena at `at` and patches all
// relocations in place. Any TARGET relocation is returned as (patch_at, base) for later fixup.
static int l_emit(lua_State *L) {
    State *s = check_state(L, 1);
    lua_Integer at = luaL_checkinteger(L, 2);
    size_t nlen = 0;
    const char *name = luaL_checklstring(L, 3, &nlen);
    int has_d  = !lua_isnoneornil(L, 4); lua_Integer vd  = has_d  ? luaL_checkinteger(L, 4) : 0;
    int has_a  = !lua_isnoneornil(L, 5); lua_Integer va  = has_a  ? luaL_checkinteger(L, 5) : 0;
    int has_b  = !lua_isnoneornil(L, 6); lua_Integer vb  = has_b  ? luaL_checkinteger(L, 6) : 0;
    int has_id = !lua_isnoneornil(L, 7); lua_Integer vid = has_id ? luaL_checkinteger(L, 7) : 0;

    const unsigned char *p = find_stencil(name, nlen);
    if (!p) return luaL_error(L, "no stencil: %s", name);

    uint16_t clen = read_u16(p);
    const unsigned char *code = p + 2;
    uint8_t nholes = code[clen];
    const unsigned char *holes = code + clen + 1;

    size_t arena_size = 0;
    unsigned char *arena = rt_code_ptr(s, &arena_size);
    if (!arena || at < 0 || (size_t)at > arena_size || clen > arena_size - (size_t)at)
        return luaL_error(L, "lassojit: code arena full");

    unsigned char *dst = arena + at;
    memcpy(dst, code, clen);

    lua_pushinteger(L, at + (lua_Integer)clen);
    int nret = 1;

    for (uint8_t i = 0; i < nholes; i++, holes += 7) {
        uint16_t pos = read_u16(holes);
        uint8_t key = holes[2];
        int32_t add = read_i32(holes + 3);
        int64_t val = 0;
        switch (key) {
            case KEY_RUNSTATE: val = 0 + (int64_t)add - (int64_t)at - pos; break;
            case KEY_LIMIT:    val = 8 + (int64_t)add - (int64_t)at - pos; break;
            case KEY_GD:
                if (!has_d) return luaL_error(L, "%s: missing D", name);
                val = (int64_t)vd + add - (int64_t)at - pos;
                break;
            case KEY_GA:
                if (!has_a) return luaL_error(L, "%s: missing A", name);
                val = (int64_t)va + add - (int64_t)at - pos;
                break;
            case KEY_GB:
                if (!has_b) return luaL_error(L, "%s: missing B", name);
                val = (int64_t)vb + add - (int64_t)at - pos;
                break;
            case KEY_D:
                if (!has_d) return luaL_error(L, "%s: missing D", name);
                val = (int64_t)vd + add;
                break;
            case KEY_A:
                if (!has_a) return luaL_error(L, "%s: missing A", name);
                val = (int64_t)va + add;
                break;
            case KEY_B:
                if (!has_b) return luaL_error(L, "%s: missing B", name);
                val = (int64_t)vb + add;
                break;
            case KEY_ID:
                if (!has_id) return luaL_error(L, "%s: missing ID", name);
                val = (int64_t)vid + add;
                break;
            case KEY_NEXT:
                val = (int64_t)(clen - pos) + add;
                break;
            case KEY_TARGET:
                lua_pushinteger(L, at + (lua_Integer)pos);
                lua_pushinteger(L, at + (lua_Integer)pos - (lua_Integer)add);
                nret += 2;
                continue;
            default:
                return luaL_error(L, "%s: bad relocation key %d", name, (int)key);
        }
        write_i32(dst + pos, check_i32(L, val));
    }
    return nret;
}

static int l_patch_rel32(lua_State *L) {
    State *s = check_state(L, 1);
    lua_Integer at = luaL_checkinteger(L, 2);
    int32_t rel = check_i32(L, (int64_t)luaL_checkinteger(L, 3));
    size_t arena_size = 0;
    unsigned char *arena = rt_code_ptr(s, &arena_size);
    if (!arena || at < 0 || (size_t)at + 4 > arena_size)
        return luaL_error(L, "lassojit: code arena full");
    write_i32(arena + at, rel);
    return 0;
}

static int l_patch_jmp(lua_State *L) {
    State *s = check_state(L, 1);
    lua_Integer from = luaL_checkinteger(L, 2);
    lua_Integer to = luaL_checkinteger(L, 3);
    int32_t rel = check_i32(L, (int64_t)to - ((int64_t)from + 5));
    size_t arena_size = 0;
    unsigned char *arena = rt_code_ptr(s, &arena_size);
    if (!arena || from < 0 || (size_t)from + 5 > arena_size)
        return luaL_error(L, "lassojit: code arena full");
    arena[from] = 0xe9;
    write_i32(arena + from + 1, rel);
    return 0;
}

static int check_ctype(lua_State *L, const char *t) {
    int c = rt_ctype(t);
    if (c < 0) luaL_error(L, "not a C type: %s", t);
    return c;
}

static int is_cfloat(int c) { return c >= 8; } // f32, f64 (rt.c)

static int l_symbol(lua_State *L) {
    const char *name = luaL_checkstring(L, 1);
    void *p = rt_symbol(name);
    if (!p) return 0;
    lua_pushinteger(L, (lua_Integer)(uintptr_t)p);
    return 1;
}

static int l_ccall(lua_State *L) {
    void *fn = (void *)(uintptr_t)luaL_checkinteger(L, 1);
    luaL_checktype(L, 2, LUA_TTABLE);
    const char *res = luaL_checkstring(L, 3);
    luaL_checktype(L, 4, LUA_TTABLE);

    int r = strcmp(res, "void") == 0 ? -1 : check_ctype(L, res);
    int64_t ci[6] = {0};
    double cd[8] = {0};
    int ni = 0, nd = 0;
    lua_Integer n = luaL_len(L, 2);
    for (lua_Integer j = 1; j <= n; j++) {
        lua_rawgeti(L, 2, j);
        const char *t = luaL_checkstring(L, -1);
        int c = check_ctype(L, t);
        lua_pop(L, 1);
        lua_rawgeti(L, 4, j);
        if (is_cfloat(c)) {
            if (nd >= 8) return luaL_error(L, "at most 8 doubles");
            cd[nd++] = rt_cfloat(c, (double)luaL_checknumber(L, -1));
        } else {
            if (ni >= 6) return luaL_error(L, "at most 6 integers");
            int64_t iv = lua_isinteger(L, -1) ? (int64_t)lua_tointeger(L, -1)
                                              : (int64_t)luaL_checknumber(L, -1);
            ci[ni++] = rt_cint(c, iv);
        }
        lua_pop(L, 1);
    }
    int64_t ri = 0;
    double rd = 0.0;
    rt_ccall(fn, r, ci, cd, &ri, &rd);
    if (r < 0) { lua_pushinteger(L, 0); return 1; }
    if (is_cfloat(r)) { lua_pushnumber(L, (lua_Number)rd); return 1; }
    lua_pushinteger(L, (lua_Integer)ri);
    return 1;
}

static int l_cload(lua_State *L) {
    int c = check_ctype(L, luaL_checkstring(L, 1));
    const void *p = (const void *)(uintptr_t)luaL_checkinteger(L, 2);
    int64_t ri = 0;
    double rd = 0.0;
    if (rt_cload(c, p, &ri, &rd) != 0) {
        lua_pushnumber(L, (lua_Number)rd);
        return 1;
    }
    lua_pushinteger(L, (lua_Integer)ri);
    return 1;
}

static int l_cstore(lua_State *L) {
    int c = check_ctype(L, luaL_checkstring(L, 1));
    void *p = (void *)(uintptr_t)luaL_checkinteger(L, 2);
    if (is_cfloat(c)) {
        rt_cstore(c, p, 0, (double)luaL_checknumber(L, 3));
    } else {
        int64_t iv = lua_isinteger(L, 3) ? (int64_t)lua_tointeger(L, 3)
                                         : (int64_t)luaL_checknumber(L, 3);
        rt_cstore(c, p, iv, 0.0);
    }
    return 0;
}

// Upvalue 1: table mapping Lua string -> pinned NUL-terminated userdata buffer.
static int l_cstr(lua_State *L) {
    size_t len = 0;
    const char *text = luaL_checklstring(L, 1, &len);
    lua_pushvalue(L, 1);
    lua_rawget(L, lua_upvalueindex(1));
    void *buf = lua_touserdata(L, -1);
    if (!buf) {
        lua_pop(L, 1);
        buf = lua_newuserdatauv(L, len + 1, 0);
        memcpy(buf, text, len);
        ((char *)buf)[len] = '\0';
        lua_pushvalue(L, 1);
        lua_pushvalue(L, -2);
        lua_rawset(L, lua_upvalueindex(1));
    }
    lua_pushinteger(L, (lua_Integer)(uintptr_t)buf);
    return 1;
}

// GC-managed zeroed byte buffer for the reference interpreter's `ralloc`.
static int l_raw_alloc(lua_State *L) {
    lua_Integer n = luaL_checkinteger(L, 1);
    if (n < 0) return luaL_error(L, "negative raw allocation");
    size_t sz = n > 0 ? (size_t)n : 1;
    void *p = lua_newuserdatauv(L, sz, 0);
    memset(p, 0, sz);
    return 1;
}

static int l_raw_addr(lua_State *L) {
    void *p = lua_touserdata(L, 1);
    if (!p) return luaL_argerror(L, 1, "expected raw buffer userdata");
    lua_pushinteger(L, (lua_Integer)(uintptr_t)p);
    return 1;
}

static int l_pcall_push(lua_State *L) {
    State *s = check_state(L, 1);
    int64_t catch_ip = (int64_t)luaL_checkinteger(L, 2);
    rt_pcall_push(s, catch_ip);
    return 0;
}

static int l_pcall_pop(lua_State *L) {
    State *s = check_state(L, 1);
    rt_pcall_pop(s);
    return 0;
}

static int l_pcall_throw(lua_State *L) {
    State *s = check_state(L, 1);
    int64_t catch_ip = 0;
    if (rt_pcall_throw(s, &catch_ip)) {
        lua_pushinteger(L, (lua_Integer)catch_ip);
        return 1;
    }
    lua_pushnil(L);
    size_t len = 0;
    const char *msg = rt_out_str(s, &len);
    if (msg) lua_pushlstring(L, msg, len);
    else lua_pushnil(L);
    return 2;
}

static const luaL_Reg funcs[] = {
    { "new",         l_new },
    { "args",        l_args },
    { "gc_config",   l_gc_config },
    { "gc_stats",    l_gc_stats },
    { "slot_int",    l_slot_int },
    { "slot_float",  l_slot_float },
    { "slot_nil",    l_slot_nil },
    { "slot_bool",   l_slot_bool },
    { "enter",       l_enter },
    { "has_stencil", l_has_stencil },
    { "emit",        l_emit },
    { "patch_rel32", l_patch_rel32 },
    { "patch_jmp",   l_patch_jmp },
    { "symbol",      l_symbol },
    { "ccall",       l_ccall },
    { "cload",       l_cload },
    { "cstore",      l_cstore },
    { "raw_alloc",   l_raw_alloc },
    { "raw_addr",    l_raw_addr },
    { "pcall_push",  l_pcall_push },
    { "pcall_pop",   l_pcall_pop },
    { "pcall_throw", l_pcall_throw },
    { NULL, NULL }
};

int luaopen_lassojit_rt(lua_State *L) {
    if (luaL_newmetatable(L, STATE_MT)) {
        lua_pushcfunction(L, l_state_gc);
        lua_setfield(L, -2, "__gc");
    }
    lua_pop(L, 1);

    luaL_newlib(L, funcs);
    lua_newtable(L);
    lua_pushcclosure(L, l_cstr, 1);
    lua_setfield(L, -2, "cstr");
    lua_pushinteger(L, (lua_Integer)rt_nregs());
    lua_setfield(L, -2, "nregs");
    return 1;
}
