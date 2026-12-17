// The runtime (rt.c) as a Lua C module: the same four functions that native/runtime.lua wraps.
//
//   new(frame, fields, args, code) -> run   `frame` cells per frame, `fields` table slots, the arguments
//                                           (numbers: Lua integers, or alu floats) in the first
//                                           registers, and a code arena of `code` bytes
//   slot(run, number) -> offset             a global cell, initialized to a number or zero
//   write(run, offset, bytes)               machine code written into the arena at `offset`: new code,
//                                           or a patch of code already there
//   enter(run, offset)                      runs from `offset` to the next exit: returns its id, the
//                                           result's kind and value
//   symbol(name) -> address                 a C function's address ("symbol", or "library:symbol"), or nil
//   ccall(address, types, result, args)     calls it: `types` the C types of `args` (Lua integers for
//                                           integer types, numbers for float types), `result` the C type
//                                           of what it returns, or "void"
//   cload(type, address) -> number          the C value of that type at address
//   cstore(type, address, number)           writes one
//   cstr(text) -> address                   a C string with that text, which lives as long as Lua does
//
// Lua owns the lifetime of a run, and with it its code.
#include "abi.h"
#include <lua.h>
#include <lauxlib.h>
#include <string.h>

State *rt_new(size_t frame, size_t fields);
void rt_free(State *s);
const char *rt_error(State *s);
uint64_t rt_int(int64_t n);
uint64_t rt_float(State *s, double d);
int rt_args(State *s, int n, const uint64_t *v);
long rt_slot(State *s, uint64_t v);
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

typedef struct { State *state; } Run;
static const char RUN[] = "lassojit.run";

// An alu number as a word: a Lua integer, or { float = x }.
static Val encode(lua_State *L, State *s, int index) {
    if (lua_isinteger(L, index)) return rt_int(lua_tointeger(L, index));
    luaL_argcheck(L, lua_istable(L, index), index, "a number");
    lua_getfield(L, index, "float");
    luaL_argcheck(L, lua_isnumber(L, -1), index, "a number");
    double d = lua_tonumber(L, -1); lua_pop(L, 1);
    Val w = rt_float(s, d);
    if (w == 0) luaL_error(L, "lassojit: %s", rt_error(s));
    return w;
}

static int release_run(lua_State *L) {
    Run *run = luaL_checkudata(L, 1, RUN);
    rt_free(run->state); run->state = NULL; return 0;
}
static int new_run(lua_State *L) {
    lua_Integer frame = luaL_checkinteger(L, 1), fields = luaL_checkinteger(L, 2);
    luaL_checktype(L, 3, LUA_TTABLE);
    lua_Integer code = luaL_checkinteger(L, 4);
    luaL_argcheck(L, code > 0, 4, "a code size");
    Run *run = lua_newuserdatauv(L, sizeof(Run), 0);
    run->state = NULL;
    luaL_setmetatable(L, RUN);
    State *s = rt_new((size_t)frame, (size_t)fields);
    if (!s) return luaL_error(L, "lassojit: cannot start a run");
    run->state = s;
    if (!rt_code(s, (size_t)code)) return luaL_error(L, "lassojit: cannot map the code arena");
    int n = (int)luaL_len(L, 3);
    luaL_argcheck(L, n <= 3, 3, "too many arguments");
    uint64_t w[3] = { 0, 0, 0 };
    for (int i = 0; i < n; i++) { lua_rawgeti(L, 3, i + 1); w[i] = encode(L, s, -1); lua_pop(L, 1); }
    rt_args(s, n, w);
    return 1;
}
static int slot(lua_State *L) {
    Run *run = luaL_checkudata(L, 1, RUN);
    long at = rt_slot(run->state, lua_isnoneornil(L, 2) ? 0 : encode(L, run->state, 2));
    if (at < 0) return luaL_error(L, "lassojit: out of global cells");
    lua_pushinteger(L, at); return 1;
}
static int write_code(lua_State *L) {
    Run *run = luaL_checkudata(L, 1, RUN);
    lua_Integer at = luaL_checkinteger(L, 2);
    size_t size; const char *bytes = luaL_checklstring(L, 3, &size);
    if (at < 0 || !rt_write(run->state, (size_t)at, bytes, size)) return luaL_error(L, "lassojit: code arena full");
    return 0;
}
static int enter(lua_State *L) {
    Run *run = luaL_checkudata(L, 1, RUN);
    lua_Integer at = luaL_checkinteger(L, 2);
    luaL_argcheck(L, at >= 0, 2, "invalid entry point");
    int64_t i; double d; int kind;
    long id = rt_run(run->state, (size_t)at, &i, &d, &kind);
    if (id < 0) return luaL_error(L, "lassojit: %s", rt_error(run->state));
    lua_pushinteger(L, id);
    if (kind == 1) { lua_pushinteger(L, 1); lua_pushinteger(L, i); }
    else if (kind == 2) { lua_pushinteger(L, 2); lua_pushnumber(L, d); }
    else return luaL_error(L, "lassojit: the result is not a number");
    return 3;
}

static int symbol(lua_State *L) {
    void *p = rt_symbol(luaL_checkstring(L, 1));
    if (!p) return 0;
    lua_pushinteger(L, (lua_Integer)(uintptr_t)p); return 1;
}
static int ctype(lua_State *L, int index, int void_ok) {
    const char *name = luaL_checkstring(L, index);
    int t = rt_ctype(name);
    if (t < 0 && !(void_ok && !strcmp(name, "void"))) luaL_argerror(L, index, "not a C type");
    return t;
}
static int is_float(int t) { return t >= 8; }    // f32, f64 (rt.c)
static int push_c(lua_State *L, int t, int64_t i, double d) {
    if (t >= 0 && is_float(t)) lua_pushnumber(L, d); else lua_pushinteger(L, t < 0 ? 0 : i);
    return 1;
}
static int ccall(lua_State *L) {
    void *fn = (void *)(uintptr_t)luaL_checkinteger(L, 1);
    luaL_checktype(L, 2, LUA_TTABLE);
    int r = ctype(L, 3, 1);
    luaL_checktype(L, 4, LUA_TTABLE);
    int64_t i[6] = { 0 }; double d[8] = { 0 };
    int ni = 0, nd = 0, n = (int)luaL_len(L, 2);
    for (int k = 1; k <= n; k++) {
        lua_rawgeti(L, 2, k); int t = rt_ctype(luaL_checkstring(L, -1)); lua_pop(L, 1);
        luaL_argcheck(L, t >= 0, 2, "not a C type");
        lua_rawgeti(L, 4, k);
        if (is_float(t)) { luaL_argcheck(L, nd < 8, 2, "at most 8 doubles"); d[nd++] = rt_cfloat(t, lua_tonumber(L, -1)); }
        else { luaL_argcheck(L, ni < 6, 2, "at most 6 integers"); i[ni++] = rt_cint(t, lua_tointeger(L, -1)); }
        lua_pop(L, 1);
    }
    int64_t ri = 0; double rd = 0;
    rt_ccall(fn, r, i, d, &ri, &rd);
    return push_c(L, r, ri, rd);
}
static int cload(lua_State *L) {
    int t = ctype(L, 1, 0);
    int64_t ri = 0; double rd = 0;
    rt_cload(t, (void *)(uintptr_t)luaL_checkinteger(L, 2), &ri, &rd);
    return push_c(L, t, ri, rd);
}
static int cstore(lua_State *L) {
    int t = ctype(L, 1, 0);
    void *p = (void *)(uintptr_t)luaL_checkinteger(L, 2);
    if (is_float(t)) rt_cstore(t, p, 0, luaL_checknumber(L, 3));
    else rt_cstore(t, p, luaL_checkinteger(L, 3), 0);
    return 0;
}
static int cstr(lua_State *L) {
    size_t n; const char *text = luaL_checklstring(L, 1, &n);
    lua_getfield(L, LUA_REGISTRYINDEX, "lassojit.cstr");
    if (lua_isnil(L, -1)) {
        lua_pop(L, 1); lua_newtable(L);
        lua_pushvalue(L, -1); lua_setfield(L, LUA_REGISTRYINDEX, "lassojit.cstr");
    }
    lua_pushvalue(L, 1);
    if (lua_rawget(L, -2) == LUA_TNIL) {            // a copy with a zero byte, kept by the registry
        lua_pop(L, 1);
        char *copy = lua_newuserdatauv(L, n + 1, 0);
        memcpy(copy, text, n); copy[n] = 0;
        lua_pushvalue(L, 1); lua_pushvalue(L, -2); lua_rawset(L, -4);
    }
    lua_pushinteger(L, (lua_Integer)(uintptr_t)lua_touserdata(L, -1));
    return 1;
}

int luaopen_native(lua_State *L) {
    luaL_checkversion(L);
    luaL_newmetatable(L, RUN); lua_pushcfunction(L, release_run); lua_setfield(L, -2, "__gc"); lua_pop(L, 1);
    static const luaL_Reg api[] = { {"new", new_run}, {"slot", slot}, {"write", write_code}, {"enter", enter},
                                    {"symbol", symbol}, {"ccall", ccall}, {"cload", cload}, {"cstore", cstore},
                                    {"cstr", cstr}, {NULL, NULL} };
    luaL_newlib(L, api);
    lua_pushinteger(L, NREGS); lua_setfield(L, -2, "nregs");    // the size of the register bank
    return 1;
}
