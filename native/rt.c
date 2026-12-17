// The runtime: plain C, no Lua API (luart.c is the Lua module over it). The stencils call the
// helpers in State. A helper that fails longjmps back to rt_run, which returns -1 and the message.
// The Lua side owns the lifetime of a run (rt_free), and with it its code arena.
#include "abi.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <errno.h>

typedef struct {
    size_t used; jmp_buf jump; char error[160];
    unsigned char *code; size_t size;            // the code arena
    State state;                                 // last: globals follow
} Run;
enum { GLOBALS = 1 << 16 };
#define RUN(s) ((Run *)((char *)(s) - offsetof(Run, state)))

static void fail(State *s, const char *what) {
    snprintf(RUN(s)->error, sizeof RUN(s)->error, "%s", what);
    longjmp(RUN(s)->jump, 1);
}

static Box *allocate(State *s, size_t count) {
    if (count > (SIZE_MAX - sizeof(Box)) / sizeof(Val)) fail(s, "object too large");
    Box *p = calloc(1, sizeof(Box) + count * sizeof(Val));
    if (!p) fail(s, "out of memory");
    p->size = count; p->next = s->heap; s->heap = p;
    return p;
}

// ---- values: an INT is a 63-bit integer, a FLOAT a double (see abi.h)
static Val from_float(State *s, double d) {
    Val x;
    if (flonum_of(d, &x)) return x;
    Box *p = allocate(s, 0); p->header[3] = 2 * FLOAT; p->number = d;
    return (uintptr_t)p | 1;
}
static inline Val from_int(int64_t n) { return (Val)n << 1; }
static inline int64_t int_of(Val x) { return (int64_t)x >> 1; }

static int64_t integer(State *s, Val x) {
    if (x & 1) fail(s, "expected integer");
    return int_of(x);
}

static inline Val floor_mod(int64_t a, int64_t b) {
    if (b == -1) return 0;
    int64_t m = a % b;
    if (m != 0 && (m ^ b) < 0) m += b;
    return from_int(m);
}

// What the stencils do not: results that are not flonums, objects compared by identity, and errors.
static Val arithmetic(State *s, int op, Val a, Val b) {
    int object = 0;
    for (int i = 0; i < 2; i++) {
        Val x = i ? b : a;
        if ((x & 1) && !is_flonum(x) && tag(x) != 2 * FLOAT) object = 1;
    }
    if (object) {
        if (op == EQ || op == NE) return from_int((a == b) != (op == NE));
        fail(s, "arithmetic on an object");
    }
    if (!((a | b) & 1)) {                         // two ints
        int64_t x = int_of(a), y = int_of(b);
        switch (op) {
        case ADD: return a + b;
        case SUB: return a - b;
        case MUL: return a * (Val)y;
        case MOD: if (y == 0) fail(s, "modulo by zero"); return floor_mod(x, y);
        case DIV: return from_float(s, (double)x / (double)y);
        case LT: return from_int(x < y);
        case LE: return from_int(x <= y);
        case EQ: return from_int(x == y);
        default: return from_int(x != y);
        }
    }
    double p, q;
    number_of(a, &p); number_of(b, &q);
    switch (op) {
    case ADD: return from_float(s, p + q);
    case SUB: return from_float(s, p - q);
    case MUL: return from_float(s, p * q);
    case DIV: return from_float(s, p / q);
    case MOD: fail(s, "modulo needs two integers");
    case LT: return from_int(p < q);
    case LE: return from_int(p <= q);
    case EQ: return from_int(p == q);
    default: return from_int(p != q);
    }
}

static Val object(State *s, Val length) {
    int64_t n = integer(s, length);
    if (n < 0) fail(s, "negative allocation");
    // Tables begin empty; their largest possible shape is the symbol pool.
    return (uintptr_t)allocate(s, n ? (size_t)n : s->fields) | 1;
}
static Val *word(State *s, Val obj, Val index) {
    if (!(obj & 1) || is_flonum(obj)) fail(s, "not a heap object");
    Box *p = box(obj); int64_t i = integer(s, index);
    if (i < -4 || (i >= 0 && (size_t)i >= p->size)) fail(s, "invalid word index");
    return i < 0 ? &p->header[4 + i] : &p->data[i];
}
static Val load(State *s, Val obj, Val i) { return *word(s, obj, i); }
static void store(State *s, Val obj, Val i, Val v) { *word(s, obj, i) = v; }

// Both stacks double until the bytes asked for fit. Only offsets survive a
// move: F and M are returned to the stencil that asked.
static Val *enlarge(State *s, Val **base, Val **end, Val *p, size_t bytes, const char *what) {
    size_t n = *end - *base, at = p - *base, need = at + (bytes + sizeof(Val) - 1) / sizeof(Val);
    while (n < need) n *= 2;
    Val *b = realloc(*base, n * sizeof(Val));
    if (!b) fail(s, what);
    *base = b; *end = b + n;
    return b + at;
}
static Val *frames(State *s, Val *F, size_t n) { return enlarge(s, &s->rbase, &s->rend, F, n, "return stack allocation failed"); }
static Val *grow(State *s, Val *M, size_t n) { return enlarge(s, &s->mbase, &s->mend, M, n, "data stack allocation failed"); }

// ---- the FFI surface
State *rt_new(size_t frame, size_t fields) {
    Run *run = calloc(1, sizeof(Run) + GLOBALS * sizeof(Val));
    if (!run || frame == 0 || frame >= INT32_MAX / 8) { free(run); return NULL; }
    State *s = &run->state;
    s->frame = frame; s->fields = fields; s->nglobals = GLOBALS;
    s->alloc = object; s->load = load; s->store = store; s->arith = arithmetic; s->frames = frames; s->grow = grow;
    s->box = from_float;
    s->jump = &run->jump;
    size_t n = 64 * frame;
    s->rbase = calloc(n, sizeof(Val)); s->mbase = calloc(n, sizeof(Val));
    if (!s->rbase || !s->mbase) { free(s->rbase); free(s->mbase); free(run); return NULL; }
    s->rend = s->rbase + n; s->mend = s->mbase + n;
    s->F = s->rbase; s->M = s->mbase;
    return s;
}
void rt_free(State *s) {
    if (!s) return;
    if (RUN(s)->code) munmap(RUN(s)->code, RUN(s)->size);
    while (s->heap) { Box *p = s->heap; s->heap = p->next; free(p); }
    free(s->rbase); free(s->mbase);
    free(RUN(s));
}
const char *rt_error(State *s) { return RUN(s)->error; }

// Values for Lua: these may allocate, and so may fail.
Val rt_int(int64_t n) { return from_int(n); }
Val rt_float(State *s, double d) {
    if (setjmp(RUN(s)->jump)) return 0;
    return from_float(s, d);
}
// 1: an INT in *i, 2: a FLOAT in *d, 0: not a number
int rt_unpack(Val x, int64_t *i, double *d) {
    if (!(x & 1)) { *i = int_of(x); return 1; }
    if (number_of(x, d)) return 2;
    return 0;
}
// The arguments are the cached top of the data stack: their cells are below M.
int rt_args(State *s, int n, const Val *v) {
    if (n > 3) return 0;
    for (int i = 0; i < n; i++) s->r[i] = v[i];
    s->M = s->mbase + n;
    return 1;
}
// A global cell, initialized to `v`: its offset from S, or -1.
long rt_slot(State *s, Val v) {
    Run *run = RUN(s);
    if (run->used == s->nglobals) return -1;
    s->globals[run->used] = v;
    return (char *)&s->globals[run->used++] - (char *)s;
}
// The code arena: one mapping, so that every jump between units fits a rel32. Code is appended to it
// and patched in place (an exit linked to its target), so it stays writable and executable. Only
// the trusted in-process stencil linker writes it.
int rt_code(State *s, size_t size) {
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) return 0;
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
    // float registers never hold anything across an exit (backend.lua): they start empty
    uintptr_t id = ((Handler *)(run->code + at))(s, s->F, s->M, r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8],
                                                 0, 0, 0, 0, 0, 0, 0, 0);
    *kind = rt_unpack(s->out, i, d);
    return (long)id;
}
