// lassojit as an executable: Lua 5.4/5.5, the native runtime (rt.c + lua_rt.c) and lassojit's Lua
// code with its stencils (bundle.lua --exe) in one program. It runs lassojit.lua with its own
// command line:
//
//   lassojit run program.img 100000 22 1000
#include <stdio.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

extern const unsigned char lassojit_bundle[];
extern const size_t lassojit_bundle_size;
extern int luaopen_lassojit_rt(lua_State *L);

static int traceback(lua_State *L) {
    luaL_traceback(L, L, lua_tostring(L, 1), 1);
    return 1;
}

int main(int argc, char **argv) {
    lua_State *L = luaL_newstate();
    if (!L) { fputs("lassojit: cannot create a Lua state\n", stderr); return 1; }
    luaL_openlibs(L);
    // Register the linked-in native runtime C module as package.preload["native.rt"].
    luaL_getsubtable(L, LUA_REGISTRYINDEX, LUA_PRELOAD_TABLE);
    lua_pushcfunction(L, luaopen_lassojit_rt);
    lua_setfield(L, -2, "native.rt");
    lua_pop(L, 1);
    // `arg`, as the lua interpreter sets it for a script.
    lua_createtable(L, argc, 0);
    for (int i = 0; i < argc; i++) { lua_pushstring(L, argv[i]); lua_rawseti(L, -2, i); }
    lua_setglobal(L, "arg");

    lua_pushcfunction(L, traceback);
    int status = luaL_loadbuffer(L, (const char *)lassojit_bundle, lassojit_bundle_size, "=lassojit");
    if (status == LUA_OK) {
        for (int i = 1; i < argc; i++) lua_pushstring(L, argv[i]);
        status = lua_pcall(L, argc - 1, 0, 1);
    }
    if (status != LUA_OK) fprintf(stderr, "lassojit: %s\n", lua_tostring(L, -1));
    lua_close(L);
    return status == LUA_OK ? 0 : 1;
}
