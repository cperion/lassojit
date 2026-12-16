#pragma once
#include <stdint.h>
#include <stddef.h>
#if !defined(__linux__) || !defined(__x86_64__) || defined(__ILP32__)
#error lassojit requires Linux x86-64 System V
#endif

typedef uint64_t Val;
typedef struct State State;
typedef struct Box Box;
typedef struct lua_State lua_State;
enum { INT = 1, ARRAY, TABLE, FLOAT };
enum { ADD, SUB, MUL, DIV, MOD, LT, LE, EQ, NE };

// Even words encode signed 63-bit integers. Odd words point into the run's
// heap. The last four header words are exactly the offsets used in HIR.
struct Box {
    Box *next;
    size_t size;
    union { int64_t integer; double number; };
    Val header[4];
    Val data[];
};
static inline Box *box(Val x) { return (Box *)(uintptr_t)(x - 1); }
static inline Val tag(Val x) { return (x & 1) ? box(x)->header[3] : 2 * INT; }
static inline int truth(Val x) { return tag(x) == 2 * FLOAT ? box(x)->number != 0 : x != 0; }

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
