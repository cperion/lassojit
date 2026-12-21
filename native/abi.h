#pragma once
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <immintrin.h>
#if !defined(__linux__) || !defined(__x86_64__) || defined(__ILP32__)
#error lassojit requires Linux x86-64 System V
#endif

typedef uint64_t Val;
typedef struct State State;
typedef struct Box Box;
enum { INT = 1, ARRAY, TABLE, FLOAT, RAW, NIL, BOOL };

// A word is one of three things (NaN-boxing):
//   a double      its own bits, any but a NaN other than CANON_NAN: every word below INT_TAG
//   an INT        INT_TAG | the 32 bits of a signed integer
//   an object     PTR_TAG | its 48-bit address
// Doubles cost nothing: a float register and a word hold the same bits. The NaNs a double can be are
// made one (canon), so the words above it are free for the tags.
enum { HEADER_WORDS = 4 };
// Physical header flags for the Immix collector (docs/MEMORY.md §1).
#define BOX_RAW    0x01u   // payload is raw bytes (not traced)
#define BOX_LARGE  0x02u   // large object (> 8 KiB), individually allocated
#define BOX_S0     0x04u   // on scope stack S0 (not heap-managed)
#define BOX_S1     0x08u   // on scope stack S1 (not heap-managed)

struct Box {
    uint32_t size;     // payload size: Val words (traced) or bytes (BOX_RAW)
    uint32_t mark;     // mark epoch (live iff mark == heap.epoch)
    uint32_t flags;    // BOX_RAW | BOX_LARGE | BOX_S0 | BOX_S1
    uint32_t pad;      // 16-byte physical header, 8-byte aligned payload
    Val words[];       // Header (-4..-1) and payload (0..size-1) share one array.
};
#define CANON_NAN 0x7ff8000000000000ull
#define INT_TAG   0xfff9000000000000ull
#define PTR_TAG   0xfffa000000000000ull
#define NIL_TAG   0xfffb000000000000ull
#define BOOL_TAG  0xfffc000000000000ull
#define PAYLOAD   0x0000ffffffffffffull
#define AI __attribute__((always_inline))
static inline AI Val *payload(Box *p) { return p->words + HEADER_WORDS; }
static inline AI Box *box(Val x) { return (Box *)(uintptr_t)(x & PAYLOAD); }
static inline AI Val pointer(const Box *p) { return PTR_TAG | (Val)(uintptr_t)p; }
static inline AI int is_int(Val x) { return (x >> 48) == (INT_TAG >> 48); }
static inline AI int is_ptr(Val x) { return (x >> 48) == (PTR_TAG >> 48); }
static inline AI int is_nil(Val x) { return (x >> 48) == (NIL_TAG >> 48); }
static inline AI int is_bool(Val x) { return (x >> 48) == (BOOL_TAG >> 48); }
static inline AI int is_double(Val x) { return x < INT_TAG; }
static inline AI Val mkint(int32_t n) { return INT_TAG | (uint32_t)n; }
static inline AI Val mknil(void) { return NIL_TAG; }
static inline AI Val mkbool(int b) { return BOOL_TAG | (Val)(b != 0); }
static inline AI int bool_value(Val x) { return (int)((uint32_t)x != 0); }
static inline AI int32_t int_value(Val x) { return (int32_t)(uint32_t)x; }
static inline AI int32_t bit_shl(int32_t x, int32_t y) {
    if (y >= 32 || y <= -32) return 0;
    uint32_t u = (uint32_t)x;
    return (int32_t)(y >= 0 ? (u << y) : (u >> (-y)));
}
static inline AI int32_t bit_shr(int32_t x, int32_t y) {
    if (y >= 32 || y <= -32) return 0;
    uint32_t u = (uint32_t)x;
    return (int32_t)(y >= 0 ? (u >> y) : (u << (-y)));
}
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
static inline AI double fast_fabs(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof u);
    __asm__("" : "+r"(u));
    u &= 0x7fffffffffffffffULL;
    memcpy(&x, &u, sizeof x);
    return x;
}
// A number as an integer, as C takes it: a double is truncated.
static inline AI int64_t integer_of(Val x) { return is_int(x) ? int_value(x) : (int64_t)double_value(x); }
// Base byte pointer of raw memory: payload of a RAW object, or a C address (number).
static inline AI char *raw_base(Val x) {
    return is_ptr(x) ? (char *)payload(box(x)) : (char *)(uintptr_t)integer_of(x);
}

static inline AI Val tag(Val x) {
    if (is_double(x)) return mkint(FLOAT);
    if (is_int(x)) return mkint(INT);
    if (is_nil(x)) return mkint(NIL);
    if (is_bool(x)) return mkint(BOOL);
    return payload(box(x))[-1];
}
static inline AI int truth(Val x) {
    if (is_int(x)) return int_value(x) != 0;
    if (is_double(x)) return double_value(x) != 0;
    if (is_nil(x)) return 0;
    if (is_bool(x)) return bool_value(x) != 0;
    return 1;
}

// preserve_none: fp and eleven words consume all twelve integer arguments.
// All eight double arguments are VM homes, including the three evaluation slots.
#define NREGS 8
#define NTEMPS 3
#define NFREGS 8
#if !defined(__clang__)
#error lassojit's handlers need Clang's preserve_none with 12 argument registers
#endif
#define VM_CC __attribute__((preserve_none))
typedef double Vec4 __attribute__((vector_size(32)));
typedef int64_t Vec4l __attribute__((vector_size(32)));
static inline AI Vec4 mkvec4(double x) { return (Vec4){ x, 0.0, 0.0, 0.0 }; }
static inline AI Vec4 mkscalar(double x) { Vec4 u; u[0] = x; return u; }
static inline AI Vec4l v4_to_l4(Vec4 v) { Vec4l r; memcpy(&r, &v, 32); return r; }
static inline AI Vec4  l4_to_v4(Vec4l v) { Vec4 r; memcpy(&r, &v, 32); return r; }
static inline AI int v4i32_ok(Vec4 v) {
    __m256i x = (__m256i)v4_to_l4(v);
    __m256i s = _mm256_shuffle_epi32(_mm256_srai_epi32(x, 31), 0xa0);
    __m256i d = _mm256_srli_epi64(_mm256_xor_si256(x, s), 32);
    return _mm256_testz_si256(d, d);
}
static inline AI int v4i29_ok(Vec4 v) {
    __m256i x = (__m256i)v4_to_l4(v);
    __m256i s29 = _mm256_srai_epi32(x, 29);
    __m256i s31 = _mm256_srai_epi32(x, 31);
    __m256i d1 = _mm256_xor_si256(s29, s31);
    __m256i d2 = _mm256_srli_epi64(_mm256_xor_si256(x, _mm256_shuffle_epi32(s29, 0xa0)), 32);
    __m256i d = _mm256_or_si256(_mm256_slli_epi64(d1, 32), d2);
    return _mm256_testz_si256(d, d);
}

typedef struct Slab Slab;
typedef struct {
    char *cur, *limit, *slab_start;
    Slab *slab;
    size_t base_offset;
} Scope;

// Code header: the run pointer for helpers and the current frame-stack limit.
struct State {
    char *cur, *limit;                       // Immix small-object bump pointer
    Val (*alloc_slow)(State *, Val *, Val, uint32_t, uint32_t);
    Val (*ralloc_slow)(State *, Val *, Val, uint32_t, uint32_t);
    Val (*salloc_slow)(State *, int, Val);
    Val (*sralloc_slow)(State *, int, Val);
    void (*scope_reset)(State *, int, size_t);
    Val *(*grow)(State *, Val *, size_t);
    Val *fp, *mbase, *mend;
    size_t fields;
    int audit;                               // mirror of heap.audit for fast sreset check
    Scope scope[2];                          // Goose-style destination scope stacks S0, S1
    Val r[NREGS], t[NTEMPS], out;
    Vec4 f[NFREGS];                          // 256-bit YMM registers (lane 0 = scalar double, lanes 0..3 = Vec4)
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

#define PARAMS Val *fp, Val r0, Val r1, Val r2, Val r3, Val r4, Val r5, Val r6, Val r7, Val t0, Val t1, Val t2, \
    Vec4 f0, Vec4 f1, Vec4 f2, Vec4 f3, Vec4 f4, Vec4 f5, Vec4 f6, Vec4 f7
#define ARGS fp, r0, r1, r2, r3, r4, r5, r6, r7, t0, t1, t2, f0, f1, f2, f3, f4, f5, f6, f7
typedef VM_CC uintptr_t Handler(PARAMS);
