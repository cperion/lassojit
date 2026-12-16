#pragma once
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#if !defined(__linux__) || !defined(__x86_64__) || defined(__ILP32__)
#error lassojit requires Linux x86-64 System V
#endif

typedef uint64_t Val;
typedef struct State State;
typedef struct Box Box;
typedef struct lua_State lua_State;
enum { INT = 1, ARRAY, TABLE, FLOAT };
enum { ADD, SUB, MUL, DIV, MOD, LT, LE, EQ, NE };

// A word is one of three things, by its low bits:
//   ...0  a signed 63-bit integer, shifted left by one
//   ...01 a pointer into the run's heap, plus one
//   ...11 a flonum: a double whose exponent is within about 2^-255 .. 2^256, and +0.0
// Every other double (NaN, infinities, -0.0, tiny and huge ones) and every integer beyond 63 bits is a
// Box. The last four header words of a Box are exactly the offsets used in HIR.
struct Box {
    Box *next;
    size_t size;
    union { int64_t integer; double number; };
    Val header[4];
    Val data[];
};
static inline __attribute__((always_inline)) Box *box(Val x) { return (Box *)(uintptr_t)(x - 1); }

// A flonum is the double's bits rotated left by three, with the two low bits set. The exponent's top
// bits b62 b61 b60 must be 011 or 100: then b61 = b60 = ~b62, so they are recovered from b60, which
// lands in the top bit of the word. (This is Ruby's flonum, with the tag 11 instead of 10.) +0.0 has a
// code of its own, which the double 0x3000000000000000 would also give: that one stays boxed.
#define FLONUM_ZERO 0x8000000000000003ull
static inline __attribute__((always_inline)) int is_flonum(Val x) { return (x & 3) == 3; }
static inline __attribute__((always_inline)) double flonum_value(Val x) {
    uint64_t t = 0;
    if (x != FLONUM_ZERO) {
        t = (2 - (x >> 63)) | (x & ~(Val)3);
        t = (t >> 3) | (t << 61);
    }
    double d; memcpy(&d, &t, sizeof d); return d;
}
// Does the double have a flonum? If so, it is `*x`.
static inline __attribute__((always_inline)) int flonum_of(double d, Val *x) {
    uint64_t t; memcpy(&t, &d, sizeof t);
    if (t == 0) { *x = FLONUM_ZERO; return 1; }
    if (t == 0x3000000000000000ull || ((unsigned)((t >> 60) & 7) - 3) & ~1u) return 0;
    *x = ((t << 3) | (t >> 61)) | 3;
    return 1;
}
// An integer or a flonum as a double (an integer converts as Lua converts it in arithmetic).
static inline __attribute__((always_inline)) int number_of(Val x, double *d) {
    if (!(x & 1)) { *d = (double)((int64_t)x >> 1); return 1; }
    if (is_flonum(x)) { *d = flonum_value(x); return 1; }
    return 0;
}
// Two numbers for a comparison, as doubles, when at least one of them is not an integer. An integer
// that meets a float must convert without rounding: it fits in 53 bits.
static inline __attribute__((always_inline)) int compare_pair(Val u, Val v, double *p, double *q) {
    if (!number_of(u, p) || !number_of(v, q)) return 0;
    Val i = !(u & 1) ? u : !(v & 1) ? v : 1;
    return (i & 1) || (uint64_t)(((int64_t)i >> 1) + (1ll << 53)) <= (1ull << 54);
}

static inline __attribute__((always_inline)) Val tag(Val x) {
    return is_flonum(x) ? 2 * FLOAT : (x & 1) ? box(x)->header[3] : 2 * INT;
}
static inline __attribute__((always_inline)) int truth(Val x) {
    if (!(x & 1)) return x != 0;
    if (is_flonum(x)) return x != FLONUM_ZERO;
    return tag(x) == 2 * FLOAT ? box(x)->number != 0 : 1;
}

// The VM state: the frame F of the running function on the return stack, the
// top M of the data stack, and the registers r0 .. r2, which cache cells.
// A frame is its locals followed by the return address of the call it makes.
// Helper addresses travel with S; moving a stencil never invalidates a call.
// Scratch and literal cells (`globals`) are addressed from S: F moves on calls.
struct State {
    Val (*arith)(State *, int, Val, Val);
    Val (*alloc)(State *, Val);
    Val (*load)(State *, Val, Val);
    void (*store)(State *, Val, Val, Val);
    Val *(*frames)(State *, Val *, size_t);   // room for n bytes past F; returns the moved F
    Val *(*grow)(State *, Val *, size_t);     // room for n bytes past M; returns the moved M
    Val *F, *M;
    Val *rbase, *rend, *mbase, *mend;
    size_t frame, fields, nglobals;          // words per frame, table capacity, global cells
    Box *heap;
    lua_State *L;
    Val r[3], out;
    Val globals[];
};

#define PARAMS State *S, Val *F, Val *M, Val r0, Val r1, Val r2
#define ARGS S, F, M, r0, r1, r2
typedef uintptr_t Handler(PARAMS);
