// The runtime: plain C, no Lua API (native/api.lua binds it through LuaJIT's FFI). The stencils call the
// helpers in State. A helper that fails longjmps back to rt_run, which returns -1 and the message.
// The Lua side owns the lifetime of a run (rt_free), and with it its code arena.
#include "abi.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <dlfcn.h>
#include <errno.h>

typedef struct {
    size_t used; jmp_buf jump; char error[160];
    unsigned char *code; size_t size;            // the code arena
    State state;
} Run;
enum { GLOBALS = 1 << 16 };
#define RUN(s) ((Run *)((char *)(s) - offsetof(Run, state)))

static void fail(State *s, const char *what) {
    snprintf(RUN(s)->error, sizeof RUN(s)->error, "%s", what);
    longjmp(RUN(s)->jump, 1);
}

static Box *allocate(State *s, size_t count) {
    if (count > (SIZE_MAX - sizeof(Box)) / sizeof(Val) - HEADER_WORDS) fail(s, "object too large");
    size_t words = HEADER_WORDS + count;
    Box *p = malloc(sizeof(Box) + words * sizeof(Val));
    if (!p) fail(s, "out of memory");
    // PE omits stores of integer zero. All-zero bits would be FLOAT +0.0.
    for (size_t i = 0; i < words; ++i) p->words[i] = mkint(0);
    p->size = count; p->next = s->heap; s->heap = p;
    return p;
}

// ---- values: an INT is a 32-bit integer, a FLOAT a double (see abi.h)
static Val object(State *s, Val length) {
    if (!is_int(length)) fail(s, "expected integer");
    int64_t n = int_value(length);
    if (n < 0) fail(s, "negative allocation");
    // Tables begin empty; their largest possible shape is the symbol pool.
    return pointer(allocate(s, n ? (size_t)n : s->fields));
}

static void publish_limit(State *s) {
    *(Val **)(RUN(s)->code + 8) = s->mend;
}
static Val *grow(State *s, Val *fp, size_t bytes) {
    size_t at = fp - s->mbase, n = s->mend - s->mbase;
    while (n < at + bytes / sizeof(Val)) n *= 2;
    Val *base = realloc(s->mbase, n * sizeof(Val));
    if (!base) fail(s, "frame stack allocation failed");
    s->mbase = base; s->mend = base + n;
    publish_limit(s);
    return base + at;
}

// ---- the FFI surface
State *rt_new(size_t fields) {
    Run *run = calloc(1, sizeof(Run));
    if (!run) return NULL;
    State *s = &run->state;
    s->fields = fields; s->alloc = object; s->grow = grow;
    s->mbase = calloc(64, sizeof(Val));
    if (!s->mbase) { free(run); return NULL; }
    s->mend = s->mbase + 64;
    return s;
}
void rt_free(State *s) {
    if (!s) return;
    if (RUN(s)->code) munmap(RUN(s)->code, RUN(s)->size + GLOBALS * sizeof(Val));
    while (s->heap) { Box *p = s->heap; s->heap = p->next; free(p); }
    free(s->mbase);
    free(RUN(s));
}
const char *rt_error(State *s) { return RUN(s)->error; }

// The size of the register bank (abi.h), for the backend to check its stencils against.
int rt_nregs(void) { return NREGS; }

// Values for Lua.
Val rt_int(int64_t n) { return mknumber(n); }
Val rt_float(double d) { return mkdouble(d); }
// 1: an INT in *i, 2: a FLOAT in *d, 0: not a number
int rt_unpack(Val x, int64_t *i, double *d) {
    if (is_int(x)) { *i = int_value(x); return 1; }
    if (is_double(x)) { *d = double_value(x); return 2; }
    return 0;
}
// The entry block receives its first arguments in r0..r7.
int rt_args(State *s, int n, const Val *v) {
    if (n > s->mend - s->mbase) {
        Val *p = realloc(s->mbase, (size_t)n * sizeof(Val));
        if (!p) return 0;
        s->mbase = p; s->mend = p + n;
    }
    for (int i = 0; i < n; i++) {
        if (i < NREGS) s->r[i] = v[i];
        else s->mbase[i] = v[i];
    }
    s->fp = s->mbase + n;
    publish_limit(s);
    return 1;
}
// The literal and scratch pool follows the code, within rel32 reach.
long rt_slot(State *s, Val v) {
    Run *run = RUN(s);
    if (run->used == GLOBALS) return -1;
    size_t at = run->size + run->used++ * sizeof(Val);
    *(Val *)(run->code + at) = v;
    return (long)at;
}
// The FFI, for the reference interpreter: the same conversions as the stencils (generate.lua). A C
// function is named "symbol", or "library:symbol" for one in a library, which is loaded the first time.
void *rt_symbol(const char *name) {
    const char *colon = strrchr(name, ':');
    if (!colon) return dlsym(RTLD_DEFAULT, name);
    char lib[512];
    size_t n = (size_t)(colon - name);
    if (n >= sizeof lib) return NULL;
    memcpy(lib, name, n); lib[n] = 0;
    void *h = dlopen(lib, RTLD_NOW | RTLD_GLOBAL);
    return h ? dlsym(h, colon + 1) : NULL;
}
// A C type by name, as a code: its scalar, or -1 for void. ptr and cstr are i64, bool u8.
enum { CI8, CU8, CI16, CU16, CI32, CU32, CI64, CU64, CF32, CF64 };
int rt_ctype(const char *t) {
    static const char *names[] = { "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "f32", "f64" };
    for (int k = 0; k < 10; k++) if (!strcmp(t, names[k])) return k;
    if (!strcmp(t, "ptr") || !strcmp(t, "cstr")) return CI64;
    if (!strcmp(t, "bool")) return CU8;
    return -1;
}
// An integer as the C integer type `t` sees it, back in 64 bits.
int64_t rt_cint(int t, int64_t v) {
    switch (t) {
    case CI8: return (int8_t)v;   case CU8: return (uint8_t)v;
    case CI16: return (int16_t)v; case CU16: return (uint16_t)v;
    case CI32: return (int32_t)v; case CU32: return (uint32_t)v;
    default: return v;
    }
}
// A double in the cell a double argument takes: a float is its bits in the low half.
double rt_cfloat(int t, double v) {
    if (t != CF32) return v;
    float f = (float)v; double d = 0; memcpy(&d, &f, sizeof f); return d;
}
void rt_ccall(void *fn, int t, const int64_t *i, const double *d, int64_t *ri, double *rd) {
    if (t == CF64) *rd = ((CFunD *)fn)(CARGS(i, d));
    else if (t == CF32) *rd = ((CFunF *)fn)(CARGS(i, d));
    else { int64_t r = ((CFunI *)fn)(CARGS(i, d)); *ri = t < 0 ? 0 : rt_cint(t, r); }
}
// The C value of type t at address p, as an int (*ri) or a double (*rd); returns whether a double.
int rt_cload(int t, const void *p, int64_t *ri, double *rd) {
    if (t == CF32) { float f; memcpy(&f, p, sizeof f); *rd = f; return 1; }
    if (t == CF64) { memcpy(rd, p, sizeof *rd); return 1; }
    int64_t v = 0;
    memcpy(&v, p, (size_t)1 << (t / 2));          // little-endian: the low bytes
    *ri = rt_cint(t, v);
    return 0;
}
void rt_cstore(int t, void *p, int64_t i, double d) {
    if (t == CF32) { float f = (float)d; memcpy(p, &f, sizeof f); }
    else if (t == CF64) memcpy(p, &d, sizeof d);
    else memcpy(p, &i, (size_t)1 << (t / 2));
}

// The code arena: one mapping, so that every jump between units fits a rel32. Code is appended to it
// and patched in place (an exit linked to its target), so it stays writable and executable. Only
// the trusted in-process stencil linker writes it.
int rt_code(State *s, size_t size) {
    void *p = mmap(NULL, size + GLOBALS * sizeof(Val), PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) return 0;
    *(State **)p = s;
    RUN(s)->code = p; RUN(s)->size = size;
    return 1;
}
int rt_write(State *s, size_t at, const void *bytes, size_t n) {
    Run *run = RUN(s);
    if (!run->code || at > run->size || n > run->size - at) return 0;
    memcpy(run->code + at, bytes, n);
    return 1;
}
// Run from offset `at` of the arena. Returns the exit id, or -1 and rt_error. `out` is the exit's value.
long rt_run(State *s, size_t at, int64_t *i, double *d, int *kind) {
    Run *run = RUN(s);
    if (!run->code || at >= run->size) { snprintf(run->error, sizeof run->error, "invalid entry point"); return -1; }
    if (setjmp(run->jump)) return -1;
    Val *r = s->r;
    double *f = s->f;
    uintptr_t id = ((Handler *)(run->code + at))(s->fp, r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7],
                                                 s->t[0], s->t[1], s->t[2],
                                                 f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]);
    *kind = rt_unpack(s->out, i, d);
    return (long)id;
}
