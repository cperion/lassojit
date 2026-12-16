// Lua owns the lifetime of a run and of each RX code image. Only the trusted
// in-process stencil linker supplies machine code to this module.
#include "abi.h"
#include <lauxlib.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <errno.h>

// The globals follow the state: a cell is addressed by its offset from S.
typedef struct { size_t used; State state; } Run;
typedef struct { unsigned char *code; size_t size; State *state; } Image;
static const char RUN[] = "lassojit.run", IMAGE[] = "lassojit.image";
enum { GLOBALS = 1 << 16 };

static Box *allocate(State *s, size_t count) {
    if (count > (SIZE_MAX - sizeof(Box))/sizeof(Val)) luaL_error(s->L, "object too large");
    Box *p = calloc(1, sizeof(Box) + count*sizeof(Val));
    if (!p) luaL_error(s->L, "out of memory");
    p->size = count; p->next = s->heap; s->heap = p;
    return p;
}

static Val encode(State *s, int index) {
    lua_State *L = s->L;
    if (lua_isinteger(L, index)) {
        int64_t n = lua_tointeger(L, index);
        if (n >= INT64_MIN/2 && n <= INT64_MAX/2) return (Val)n << 1;
        Box *p = allocate(s, 0); p->header[3] = 2*INT; p->integer = n;
        return (uintptr_t)p | 1;
    }
    double n = luaL_checknumber(L, index);
    Val x;
    if (flonum_of(n, &x)) return x;
    Box *p = allocate(s, 0); p->header[3] = 2*FLOAT; p->number = n;
    return (uintptr_t)p | 1;
}

static int64_t integer(State *s, Val x) {
    if (!(x & 1)) return (int64_t)x / 2;
    if (tag(x) != 2*INT) luaL_error(s->L, "expected integer");
    return box(x)->integer;
}
static void number(State *s, Val x) {
    if (is_flonum(x)) lua_pushnumber(s->L, flonum_value(x));
    else if (tag(x) == 2*FLOAT) lua_pushnumber(s->L, box(x)->number);
    else lua_pushinteger(s->L, integer(s, x));
}

// Only slow arithmetic leaves the register world. Reuse Lua's numeric rules
// for mixed comparisons, integer wraparound and floor-modulo.
static Val arithmetic(State *s, int op, Val a, Val b) {
    lua_State *L = s->L;
    if ((op == EQ || op == NE) && (tag(a) == 2*ARRAY || tag(a) == 2*TABLE ||
                                    tag(b) == 2*ARRAY || tag(b) == 2*TABLE))
        return 2*((a == b) != (op == NE));
    number(s, a); number(s, b);
    if (op >= LT) {
        int cmp = op == LT ? LUA_OPLT : op == LE ? LUA_OPLE : LUA_OPEQ;
        int result = lua_compare(L, -2, -1, cmp); lua_pop(L, 2);
        return 2*(result != (op == NE));
    }
    static const int ops[] = { LUA_OPADD, LUA_OPSUB, LUA_OPMUL, LUA_OPDIV, LUA_OPMOD };
    lua_arith(L, ops[op]);
    Val result = encode(s, -1); lua_pop(L, 1); return result;
}

static Val object(State *s, Val length) {
    int64_t n = integer(s, length);
    if (n < 0) luaL_error(s->L, "negative allocation");
    // Tables begin empty; their largest possible shape is the symbol pool.
    return (uintptr_t)allocate(s, n ? (size_t)n : s->fields) | 1;
}
static Val *word(State *s, Val obj, Val index) {
    if (!(obj & 1)) luaL_error(s->L, "not a heap object");
    Box *p = box(obj); int64_t i = integer(s, index);
    if (i < -4 || (i >= 0 && (size_t)i >= p->size)) luaL_error(s->L, "invalid word index");
    return i < 0 ? &p->header[4+i] : &p->data[i];
}
static Val load(State *s, Val obj, Val i) { return *word(s,obj,i); }
static void store(State *s, Val obj, Val i, Val v) { *word(s,obj,i) = v; }

// Both stacks double until the bytes asked for fit. Only offsets survive a
// move: F and M are returned to the stencil that asked.
static Val *enlarge(State *s, Val **base, Val **end, Val *p, size_t bytes, const char *what) {
    size_t n = *end - *base, at = p - *base, need = at + (bytes + sizeof(Val) - 1)/sizeof(Val);
    while (n < need) n *= 2;
    Val *b = reallocarray(*base, n, sizeof(Val));
    if (!b) luaL_error(s->L, "%s allocation failed", what);
    *base = b; *end = b + n;
    return b + at;
}
static Val *frames(State *s, Val *F, size_t n) { return enlarge(s, &s->rbase, &s->rend, F, n, "return stack"); }
static Val *grow(State *s, Val *M, size_t n) { return enlarge(s, &s->mbase, &s->mend, M, n, "data stack"); }

static int release_run(lua_State *L) {
    Run *run = luaL_checkudata(L, 1, RUN); State *s = &run->state;
    while (s->heap) { Box *p = s->heap; s->heap = p->next; free(p); }
    free(s->rbase); free(s->mbase); s->rbase = s->mbase = NULL;
    return 0;
}
static int new_run(lua_State *L) {
    int nargs = lua_gettop(L)-2;
    lua_Integer frame = luaL_checkinteger(L,1), fields = luaL_checkinteger(L,2);
    luaL_argcheck(L, frame > 0 && frame < INT32_MAX/8, 1, "invalid frame");
    luaL_argcheck(L, fields >= 0 && nargs <= 3, 2, "invalid arguments");
    Run *run = lua_newuserdatauv(L, sizeof(Run) + GLOBALS*sizeof(Val), 0);
    memset(run, 0, sizeof(Run));
    luaL_setmetatable(L, RUN);
    State *s = &run->state;
    *s = (State){ .L=L, .frame=frame, .fields=fields, .nglobals=GLOBALS, .alloc=object, .load=load,
                  .store=store, .arith=arithmetic, .frames=frames, .grow=grow };
    size_t n = 64*frame;
    s->rbase = calloc(n, sizeof(Val)); s->mbase = calloc(n, sizeof(Val));
    if (!s->rbase || !s->mbase) return luaL_error(L,"stack allocation failed");
    s->rend = s->rbase + n; s->mend = s->mbase + n;
    // The arguments are the cached top of the data stack: their cells are below M.
    s->F = s->rbase; s->M = s->mbase + nargs;
    for (int i=0; i<nargs; i++) s->r[i] = encode(s,3+i);
    return 1;
}
// A global cell: its offset from S, initialized to a number or zero.
static int slot(lua_State *L) {
    Run *run = luaL_checkudata(L,1,RUN); State *s = &run->state; s->L = L;
    if (run->used == s->nglobals) return luaL_error(L,"out of global cells");
    s->globals[run->used] = lua_isnoneornil(L,2) ? 0 : encode(s,2);
    lua_pushinteger(L,(char *)&s->globals[run->used++] - (char *)s); return 1;
}

static int release_image(lua_State *L) {
    Image *im = luaL_checkudata(L,1,IMAGE);
    if (im->code) munmap(im->code,im->size);
    im->code = NULL; return 0;
}
static int link_image(lua_State *L) {
    Run *run = luaL_checkudata(L,1,RUN);
    size_t size; const char *buffer = luaL_checklstring(L,2,&size);
    Image *im = lua_newuserdatauv(L,sizeof(Image),1);
    *im = (Image){ .state=&run->state, .size=size };
    luaL_setmetatable(L,IMAGE); lua_pushvalue(L,1); lua_setiuservalue(L,-2,1);
    void *p = mmap(NULL,size,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (p == MAP_FAILED) return luaL_error(L,"mmap: %s",strerror(errno));
    im->code = p; memcpy(p,buffer,size);
    if (mprotect(p,size,PROT_READ|PROT_EXEC)) return luaL_error(L,"mprotect: %s",strerror(errno));
    return 1;
}
static int execute(lua_State *L) {
    Image *im = lua_touserdata(L,lua_upvalueindex(1));
    State *s = im->state; s->L = L;
    Handler *fn = (Handler *)(im->code + lua_tointeger(L,lua_upvalueindex(2)));
    uintptr_t exit_id = fn(s,s->F,s->M,s->r[0],s->r[1],s->r[2]);
    lua_pushinteger(L,exit_id); number(s,s->out); return 2;
}
static int entry(lua_State *L) {
    Image *im = luaL_checkudata(L,1,IMAGE);
    lua_Integer offset = luaL_checkinteger(L,2);
    luaL_argcheck(L,offset >= 0 && (size_t)offset < im->size,2,"invalid entry point");
    lua_settop(L,2); lua_pushcclosure(L,execute,2); return 1;
}
int luaopen_native(lua_State *L) {
    luaL_checkversion(L);
    luaL_newmetatable(L,RUN); lua_pushcfunction(L,release_run); lua_setfield(L,-2,"__gc"); lua_pop(L,1);
    luaL_newmetatable(L,IMAGE); lua_pushcfunction(L,release_image); lua_setfield(L,-2,"__gc"); lua_pop(L,1);
    static const luaL_Reg api[] = { {"new",new_run}, {"slot",slot}, {"link",link_image}, {"entry",entry}, {NULL,NULL} };
    luaL_newlib(L,api); return 1;
}
