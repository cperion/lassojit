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
//
// Lua owns the lifetime of a run, and with it its code.
#include "abi.h"
#include <lua.h>
#include <lauxlib.h>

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

int luaopen_native(lua_State *L) {
    luaL_checkversion(L);
    luaL_newmetatable(L, RUN); lua_pushcfunction(L, release_run); lua_setfield(L, -2, "__gc"); lua_pop(L, 1);
    static const luaL_Reg api[] = { {"new", new_run}, {"slot", slot}, {"write", write_code}, {"enter", enter}, {NULL, NULL} };
    luaL_newlib(L, api);
    lua_pushinteger(L, NREGS); lua_setfield(L, -2, "nregs");    // the size of the register bank
    return 1;
}
