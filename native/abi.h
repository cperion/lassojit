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

// A word is one of three things (NaN-boxing):
//   a double      its own bits, any but a NaN other than CANON_NAN: every word below INT_TAG
//   an INT        INT_TAG | the 32 bits of a signed integer
//   an object     PTR_TAG | its 48-bit address
// Doubles cost nothing: a float register and a word hold the same bits. The NaNs a double can be are
// made one (canon), so the words above it are free for the tags.
enum { HEADER_WORDS = 4 };
struct Box {
    Box *next;
    size_t size;
    Val words[];  // Header and payload share one array so HIR offsets -4..-1 are valid.
};
#define CANON_NAN 0x7ff8000000000000ull
#define INT_TAG   0xfff9000000000000ull
#define PTR_TAG   0xfffa000000000000ull
#define PAYLOAD   0x0000ffffffffffffull
#define AI __attribute__((always_inline))
static inline AI Val *payload(Box *p) { return p->words + HEADER_WORDS; }
static inline AI Box *box(Val x) { return (Box *)(uintptr_t)(x & PAYLOAD); }
static inline AI Val pointer(const Box *p) { return PTR_TAG | (Val)(uintptr_t)p; }
static inline AI int is_int(Val x) { return (x >> 48) == (INT_TAG >> 48); }
static inline AI int is_double(Val x) { return x < INT_TAG; }
static inline AI Val mkint(int32_t n) { return INT_TAG | (uint32_t)n; }
static inline AI int32_t int_value(Val x) { return (int32_t)(uint32_t)x; }
static inline AI double double_value(Val x) { double d; memcpy(&d, &x, sizeof d); return d; }
static inline AI Val mkdouble(double d) {
    if (d != d) return CANON_NAN;
    Val x; memcpy(&x, &d, sizeof x); return x;
}
// An integer as a number: an INT if it is one, else the nearest double.
static inline AI Val mknumber(int64_t n) { return n == (int32_t)n ? mkint((int32_t)n) : mkdouble((double)n); }
// A number as a double: an INT converts exactly.
static inline AI int number_of(Val x, double *d) {
    if (is_double(x)) { *d = double_value(x); return 1; }
    if (is_int(x)) { *d = int_value(x); return 1; }
    return 0;
}
// A number as an integer, as C takes it: a double is truncated.
static inline AI int64_t integer_of(Val x) { return is_int(x) ? int_value(x) : (int64_t)double_value(x); }

static inline AI Val tag(Val x) {
    return is_double(x) ? mkint(FLOAT) : is_int(x) ? mkint(INT) : payload(box(x))[-1];
}
static inline AI int truth(Val x) {
    if (is_int(x)) return int_value(x) != 0;
    if (is_double(x)) return double_value(x) != 0;
    return 1;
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
    Val (*alloc)(State *, Val);
    Val *(*frames)(State *, Val *, size_t);   // room for n bytes past F; returns the moved F
    Val *(*grow)(State *, Val *, size_t);     // room for n bytes past M; returns the moved M
    Val *F, *M;
    Val *rbase, *rend, *mbase, *mend;
    size_t frame, fields, nglobals;          // words per frame, table capacity, global cells
    Box *heap;
    void *jump;                              // where a helper's error returns to (rt_run)
    Val r[NREGS], out;
    double f[NFREGS];                        // the float registers, across an exit (vm.lua: cells' homes)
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
