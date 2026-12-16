// lassojit as an executable: LuaJIT, the native runtime (rt.c) and lassojit's Lua code with its
// stencils (bundle.lua --exe) in one program. It runs lassojit.lua with its own command line:
//
//   lassojit run program.img 100000 22 1000
//
// The executable exports the runtime's symbols: the bundle reaches them through ffi.C.
#include <stdio.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>

extern const unsigned char lassojit_bundle[];
extern const size_t lassojit_bundle_size;

static int traceback(lua_State *L) {
    const char *m = lua_tostring(L, 1);
    luaL_traceback(L, L, m ? m : "(error)", 1);
    return 1;
}

int main(int argc, char **argv) {
    lua_State *L = luaL_newstate();
    if (!L) { fputs("lassojit: cannot create a Lua state\n", stderr); return 1; }
    luaL_openlibs(L);
    lua_createtable(L, argc, 0);
    for (int i = 0; i < argc; i++) { lua_pushstring(L, argv[i]); lua_rawseti(L, -2, i); }
    lua_setglobal(L, "arg");

    lua_pushcfunction(L, traceback);
    int status = luaL_loadbuffer(L, (const char *)lassojit_bundle, lassojit_bundle_size, "=lassojit");
    if (status == 0) {
        for (int i = 1; i < argc; i++) lua_pushstring(L, argv[i]);
        status = lua_pcall(L, argc - 1, 0, 1);
    }
    if (status != 0) fprintf(stderr, "lassojit: %s\n", lua_tostring(L, -1));
    lua_close(L);
    return status == 0 ? 0 : 1;
}
