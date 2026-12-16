// The runtime (rt.c) as a Lua C module: the same four functions that native/runtime.lua wraps.
//
//   new(frame, fields, args) -> run     `frame` cells per frame, `fields` table slots, the arguments
//                                       (numbers: Lua integers, or alu floats) in the first registers
//   slot(run, number) -> offset         a global cell, initialized to a number or zero
//   link(run, bytes) -> image           machine code made executable; it belongs to the run
//   entry(image, offset) -> function    runs to the next exit: returns its id, the result's kind and value
//
// Lua owns the lifetime of a run and of each RX code image.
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
void *rt_link(const void *bytes, size_t size);
void rt_unlink(void *code, size_t size);
long rt_run(State *s, void *fn, int64_t *i, double *d, int *kind);

typedef struct { State *state; } Run;
typedef struct { unsigned char *code; size_t size; State *state; } Image;
static const char RUN[] = "lassojit.run", IMAGE[] = "lassojit.image";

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
    Run *run = lua_newuserdatauv(L, sizeof(Run), 0);
    run->state = NULL;
    luaL_setmetatable(L, RUN);
    State *s = rt_new((size_t)frame, (size_t)fields);
    if (!s) return luaL_error(L, "lassojit: cannot start a run");
    run->state = s;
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

static int release_image(lua_State *L) {
    Image *im = luaL_checkudata(L, 1, IMAGE);
    if (im->code) rt_unlink(im->code, im->size);
    im->code = NULL; return 0;
}
static int link_image(lua_State *L) {
    Run *run = luaL_checkudata(L, 1, RUN);
    size_t size; const char *buffer = luaL_checklstring(L, 2, &size);
    Image *im = lua_newuserdatauv(L, sizeof(Image), 1);
    *im = (Image){ .state = run->state, .size = size };
    luaL_setmetatable(L, IMAGE); lua_pushvalue(L, 1); lua_setiuservalue(L, -2, 1);
    im->code = rt_link(buffer, size);
    if (!im->code) return luaL_error(L, "lassojit: cannot make code executable");
    return 1;
}
static int execute(lua_State *L) {
    Image *im = lua_touserdata(L, lua_upvalueindex(1));
    int64_t i; double d; int kind;
    long id = rt_run(im->state, im->code + lua_tointeger(L, lua_upvalueindex(2)), &i, &d, &kind);
    if (id < 0) return luaL_error(L, "lassojit: %s", rt_error(im->state));
    lua_pushinteger(L, id);
    if (kind == 1) { lua_pushinteger(L, 1); lua_pushinteger(L, i); }
    else if (kind == 2) { lua_pushinteger(L, 2); lua_pushnumber(L, d); }
    else return luaL_error(L, "lassojit: the result is not a number");
    return 3;
}
static int entry(lua_State *L) {
    Image *im = luaL_checkudata(L, 1, IMAGE);
    lua_Integer offset = luaL_checkinteger(L, 2);
    luaL_argcheck(L, offset >= 0 && (size_t)offset < im->size, 2, "invalid entry point");
    lua_settop(L, 2); lua_pushcclosure(L, execute, 2); return 1;
}

int luaopen_native(lua_State *L) {
    luaL_checkversion(L);
    luaL_newmetatable(L, RUN); lua_pushcfunction(L, release_run); lua_setfield(L, -2, "__gc"); lua_pop(L, 1);
    luaL_newmetatable(L, IMAGE); lua_pushcfunction(L, release_image); lua_setfield(L, -2, "__gc"); lua_pop(L, 1);
    static const luaL_Reg api[] = { {"new", new_run}, {"slot", slot}, {"link", link_image}, {"entry", entry}, {NULL, NULL} };
    luaL_newlib(L, api); return 1;
}
