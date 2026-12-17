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
enum { INT = 1, ARRAY, TABLE, FLOAT };
enum { ADD, SUB, MUL, DIV, MOD, LT, LE, EQ, NE };

// A word is one of three things, by its low bits:
//   ...0  an INT: a signed 63-bit integer, shifted left by one. + - * wrap around at 63 bits
//         (the shifted words add, subtract and, with one operand unshifted, multiply as they are).
//   ...01 a pointer into the run's heap, plus one
//   ...11 a flonum: a double whose exponent is within about 2^-255 .. 2^256, and +0.0
// A FLOAT outside that range (NaN, infinities, -0.0, tiny and huge ones) is a Box. So is an object.
// The last four header words of a Box are exactly the offsets used in HIR.
struct Box {
    Box *next;
    size_t size;
    double number;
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
// A number as a double: an INT converts to its nearest double.
static inline __attribute__((always_inline)) int number_of(Val x, double *d) {
    if (!(x & 1)) { *d = (double)((int64_t)x >> 1); return 1; }
    if (is_flonum(x)) { *d = flonum_value(x); return 1; }
    if (box(x)->header[3] == 2 * FLOAT) { *d = box(x)->number; return 1; }
    return 0;
}

static inline __attribute__((always_inline)) Val tag(Val x) {
    return is_flonum(x) ? 2 * FLOAT : (x & 1) ? box(x)->header[3] : 2 * INT;
}
static inline __attribute__((always_inline)) int truth(Val x) {
    if (!(x & 1)) return x != 0;
    if (is_flonum(x)) return x != FLONUM_ZERO;
    return tag(x) == 2 * FLOAT ? box(x)->number != 0 : 1;
}

// The VM's registers: a handler's parameters. preserve_none passes S, F, M and r0 .. r8 in machine
// registers (Clang: r12-r15, rdi, rsi, rdx, rcx, r8, r9, r11, rax) and saves none of them, and the
// float registers f0 .. f7 (unboxed doubles) in xmm0 .. xmm7, so control passes from handler to handler
// with the whole bank in place.
#define NREGS 9
#define NFREGS 8
#if !defined(__clang__)
#error lassojit's handlers need Clang's preserve_none with 12 argument registers
#endif
#define VM_CC __attribute__((preserve_none))

// The VM state: the frame F of the running function on the return stack, the
// top M of the data stack, and the registers r0 .. r8, which cache cells.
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
    Val (*box)(State *, double);              // a double outside the flonum range, boxed
    Val *F, *M;
    Val *rbase, *rend, *mbase, *mend;
    size_t frame, fields, nglobals;          // words per frame, table capacity, global cells
    Box *heap;
    void *jump;                              // where a helper's error returns to (rt_run)
    Val r[NREGS], out;
    Val globals[];
};

// A C function, called through the FFI. System V passes integers in rdi, rsi, ... and doubles in xmm0,
// xmm1, ... whatever their order, so one prototype of 6 integers and 8 doubles calls any function that
// takes at most that many of each; it reads the ones it has. The doubles are passed as variadic
// arguments: the same registers, and `al` says 8 of them may be used, so a variadic function (printf)
// is called the same way, declared with the types of the call. A float argument is its bits in the
// low half of its double.
typedef int64_t CFunI(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, ...);
typedef double CFunD(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, ...);
typedef float CFunF(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, ...);
#define CARGS(i, d) i[0], i[1], i[2], i[3], i[4], i[5], d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]

#define PARAMS State *S, Val *F, Val *M, Val r0, Val r1, Val r2, Val r3, Val r4, Val r5, Val r6, Val r7, Val r8, \
    double f0, double f1, double f2, double f3, double f4, double f5, double f6, double f7
#define ARGS S, F, M, r0, r1, r2, r3, r4, r5, r6, r7, r8, f0, f1, f2, f3, f4, f5, f6, f7
typedef VM_CC uintptr_t Handler(PARAMS);
