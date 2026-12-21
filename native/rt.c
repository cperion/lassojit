// The runtime: plain C, bound to PUC Lua 5.4/5.5 via native/lua_rt.c. The stencils call the
// helpers in State. A helper that fails longjmps back to rt_run, which returns -1 and the message.
// The Lua side owns the lifetime of a run (rt_free), and with it its code arena.
#define _GNU_SOURCE
#include "abi.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>
#include <dlfcn.h>

// ---- Immix non-moving mark-region heap (docs/MEMORY.md §2) ----
#define BLOCK_SHIFT     15
#define BLOCK_SIZE      (1u << BLOCK_SHIFT)          // 32 KiB
#define LINE_SHIFT      7
#define LINE_SIZE       (1u << LINE_SHIFT)           // 128 B
#define LINES_PER_BLOCK (BLOCK_SIZE / LINE_SIZE)     // 256
#define LARGE_THRESHOLD 8192u                        // 8 KiB
#define HEAP_MIN_LIMIT  (1u << 20)                   // 1 MiB minimum GC threshold

enum { BLK_FREE = 0, BLK_RECYCLABLE = 1, BLK_FULL = 2 };

typedef struct Block {
    struct Block *next;                 // all blocks allocated by this heap
    struct Block *pool_next;            // free or recyclable list
    uint16_t free_lines;
    uint8_t state;
    uint8_t pad;
    uint32_t line_mark[LINES_PER_BLOCK];
} Block;

#define FIRST_LINE   ((sizeof(Block) + LINE_SIZE - 1) / LINE_SIZE)
#define USABLE_LINES (LINES_PER_BLOCK - FIRST_LINE)

typedef struct LargeObj {
    struct LargeObj *next;
    size_t bytes;                       // sizeof(Box) + header + payload bytes
    Box box;                            // 16-byte aligned (next + bytes = 16)
} LargeObj;

typedef struct {
    Block *blocks;                      // all blocks ever allocated
    Block *free_list;                   // completely free blocks
    Block *recyclable;                  // blocks with unmarked lines
    Block *cur_block;                   // active small-object block
    size_t cur_line;                    // next line index to scan for a hole
    Block *ovf_block;                   // active overflow block (129..8192 B)
    char *ovf_cur, *ovf_limit;
    char *saved_cur, *saved_limit;      // saved hole pointers during stress mode
    LargeObj *large;                    // large objects (> 8 KiB)

    Box **mark_stack;
    size_t mark_top, mark_cap;

    uint32_t epoch;                     // incremented on every collection
    size_t used_bytes;                  // live blocks * BLOCK_SIZE + large_bytes
    size_t large_bytes;
    size_t gc_limit;
    size_t collections;

    int audit;                          // poison swept lines and freed large objects
    size_t stress_every;                // if > 0, collect every N allocations
    size_t alloc_count;
} Heap;

typedef struct {
    size_t fp_off;
    int64_t catch_ip;
    size_t s0_mark, s1_mark;
} PcallFrame;

typedef struct {
    size_t used; jmp_buf jump; char error[160];
    unsigned char *code, *rx_code; size_t size, globals_size; // dual-mapped W^X code arena (RW + RX)
    Heap heap;
    Slab *scope_head[2];                         // bottom slab of S0, S1 (for cleanup)
    PcallFrame *pcalls; size_t npcalls, cap_pcalls;
    State state;
} Run;

// ---- Scope stacks S0 and S1 (docs/MEMORY.md §3) ----
struct Slab {
    Slab *prev;
    Slab *next;          // cached free slab for reuse
    char *used_end;      // end of live objects when below top slab
    size_t base_offset;  // cumulative byte offset of slab->data
    size_t cap;          // payload capacity in bytes
    char data[];         // 8-byte aligned
};
#define SLAB_SIZE    32768u
#define SLAB_HEADER  offsetof(Slab, data)
#define SLAB_PAYLOAD (SLAB_SIZE - SLAB_HEADER)
enum { GLOBALS = 1 << 16 };
#define RUN(s) ((Run *)((char *)(s) - offsetof(Run, state)))

static void fail(State *s, const char *what) {
    snprintf(RUN(s)->error, sizeof RUN(s)->error, "%s", what);
    longjmp(RUN(s)->jump, 1);
}

static inline size_t box_bytes(const Box *b) {
    if (b->flags & BOX_RAW) {
        size_t raw = ((size_t)b->size + 7u) & ~(size_t)7u;
        return sizeof(Box) + HEADER_WORDS * sizeof(Val) + raw;
    }
    return sizeof(Box) + (HEADER_WORDS + (size_t)b->size) * sizeof(Val);
}

static Block *heap_new_block(State *s) {
    void *mem = NULL;
    if (posix_memalign(&mem, BLOCK_SIZE, BLOCK_SIZE) != 0) fail(s, "out of memory");
    Block *b = (Block *)mem;
    memset(b, 0, sizeof(Block));
    Heap *h = &RUN(s)->heap;
    b->next = h->blocks;
    h->blocks = b;
    b->free_lines = USABLE_LINES;
    b->state = BLK_FREE;
    return b;
}

static void heap_next_hole(State *s) {
    Heap *h = &RUN(s)->heap;
    for (;;) {
        if (h->cur_block) {
            Block *b = h->cur_block;
            size_t l = h->cur_line;
            while (l < LINES_PER_BLOCK && b->line_mark[l] == h->epoch) ++l;
            if (l < LINES_PER_BLOCK) {
                size_t e = l + 1;
                while (e < LINES_PER_BLOCK && b->line_mark[e] != h->epoch) ++e;
                h->cur_line = e;
                s->cur = (char *)b + l * LINE_SIZE;
                s->limit = (char *)b + e * LINE_SIZE;
                return;
            }
            h->cur_block = NULL;
        }
        if (h->recyclable) {
            Block *b = h->recyclable;
            h->recyclable = b->pool_next;
            b->pool_next = NULL;
            h->cur_block = b;
            h->cur_line = FIRST_LINE;
        } else if (h->free_list) {
            Block *b = h->free_list;
            h->free_list = b->pool_next;
            b->pool_next = NULL;
            b->state = BLK_FULL;
            h->used_bytes += BLOCK_SIZE;
            h->cur_block = b;
            h->cur_line = FIRST_LINE;
        } else {
            Block *b = heap_new_block(s);
            b->state = BLK_FULL;
            h->used_bytes += BLOCK_SIZE;
            h->cur_block = b;
            h->cur_line = FIRST_LINE;
        }
    }
}

static Box *heap_alloc_medium(State *s, size_t bytes) {
    Heap *h = &RUN(s)->heap;
    if ((uintptr_t)h->ovf_limit - (uintptr_t)h->ovf_cur < bytes) {
        Block *b;
        if (h->free_list) {
            b = h->free_list;
            h->free_list = b->pool_next;
            b->pool_next = NULL;
        } else {
            b = heap_new_block(s);
        }
        b->state = BLK_FULL;
        h->used_bytes += BLOCK_SIZE;
        h->ovf_block = b;
        h->ovf_cur = (char *)b + FIRST_LINE * LINE_SIZE;
        h->ovf_limit = (char *)b + BLOCK_SIZE;
    }
    char *p = h->ovf_cur;
    h->ovf_cur = p + bytes;
    return (Box *)p;
}

static Box *heap_alloc_large(State *s, size_t bytes) {
    Heap *h = &RUN(s)->heap;
    LargeObj *lo = calloc(1, offsetof(LargeObj, box) + bytes);
    if (!lo) fail(s, "out of memory");
    lo->next = h->large;
    h->large = lo;
    lo->bytes = bytes;
    h->large_bytes += bytes;
    h->used_bytes += bytes;
    return &lo->box;
}

static void heap_mark_box(State *s, Box *b) {
    if (b->flags & (BOX_S0 | BOX_S1)) return;
    Heap *h = &RUN(s)->heap;
    if (b->mark == h->epoch) return;
    b->mark = h->epoch;
    if (!(b->flags & BOX_LARGE)) {
        size_t bytes = box_bytes(b);
        Block *blk = (Block *)((uintptr_t)b & ~(uintptr_t)(BLOCK_SIZE - 1));
        size_t l0 = ((uintptr_t)b - (uintptr_t)blk) >> LINE_SHIFT;
        size_t l1 = (((uintptr_t)b + bytes - 1) - (uintptr_t)blk) >> LINE_SHIFT;
        for (size_t l = l0; l <= l1; ++l) blk->line_mark[l] = h->epoch;
    }
    if (h->mark_top == h->mark_cap) {
        size_t cap = h->mark_cap ? h->mark_cap * 2 : 256;
        Box **ns = realloc(h->mark_stack, cap * sizeof(Box *));
        if (!ns) fail(s, "out of memory");
        h->mark_stack = ns;
        h->mark_cap = cap;
    }
    h->mark_stack[h->mark_top++] = b;
}

static void heap_drain(State *s) {
    Heap *h = &RUN(s)->heap;
    while (h->mark_top > 0) {
        Box *b = h->mark_stack[--h->mark_top];
        for (size_t i = 0; i < HEADER_WORDS; ++i) {
            Val w = b->words[i];
            if (is_ptr(w)) heap_mark_box(s, box(w));
        }
        if (!(b->flags & BOX_RAW)) {
            size_t n = b->size;
            Val *p = payload(b);
            for (size_t i = 0; i < n; ++i) {
                Val w = p[i];
                if (is_ptr(w)) heap_mark_box(s, box(w));
            }
        }
    }
}

static void heap_sweep(State *s) {
    Heap *h = &RUN(s)->heap;
    h->free_list = NULL;
    h->recyclable = NULL;
    h->cur_block = NULL;
    h->cur_line = 0;
    h->ovf_block = NULL;
    h->ovf_cur = NULL;
    h->ovf_limit = NULL;
    h->saved_cur = NULL;
    h->saved_limit = NULL;
    s->cur = NULL;
    s->limit = NULL;

    size_t live_bytes = 0;
    for (Block *b = h->blocks; b; b = b->next) {
        size_t marked = 0;
        for (size_t l = FIRST_LINE; l < LINES_PER_BLOCK; ++l) {
            if (b->line_mark[l] == h->epoch) {
                marked++;
            } else if (h->audit) {
                memset((char *)b + l * LINE_SIZE, 0xde, LINE_SIZE);
            }
        }
        b->free_lines = (uint16_t)(USABLE_LINES - marked);
        if (marked == 0) {
            b->state = BLK_FREE;
            b->pool_next = h->free_list;
            h->free_list = b;
        } else if (b->free_lines > 0) {
            b->state = BLK_RECYCLABLE;
            b->pool_next = h->recyclable;
            h->recyclable = b;
            live_bytes += BLOCK_SIZE;
        } else {
            b->state = BLK_FULL;
            b->pool_next = NULL;
            live_bytes += BLOCK_SIZE;
        }
    }

    size_t large_live = 0;
    LargeObj **pp = &h->large;
    while (*pp) {
        LargeObj *lo = *pp;
        if (lo->box.mark == h->epoch) {
            large_live += lo->bytes;
            pp = &lo->next;
        } else {
            *pp = lo->next;
            if (h->audit) memset(&lo->box, 0xde, lo->bytes);
            free(lo);
        }
    }
    h->large_bytes = large_live;
    h->used_bytes = live_bytes + large_live;
    size_t next_limit = h->used_bytes * 2;
    if (next_limit < HEAP_MIN_LIMIT) next_limit = HEAP_MIN_LIMIT;
    h->gc_limit = next_limit;
}

static void heap_collect(State *s, Val *fp, uint32_t extent, uint32_t mask) {
    Heap *h = &RUN(s)->heap;
    h->epoch++;
    if (h->epoch == 0) {
        for (Block *b = h->blocks; b; b = b->next) memset(b->line_mark, 0, sizeof b->line_mark);
        for (LargeObj *lo = h->large; lo; lo = lo->next) lo->box.mark = 0;
        h->epoch = 1;
    }
    h->collections++;

    // Precise roots: frame stack [mbase, fp + extent) and live word registers in 11-bit mask.
    Val *end = fp + extent;
    if (end > s->mend) end = s->mend;
    for (Val *p = s->mbase; p < end; ++p) {
        if (is_ptr(*p)) heap_mark_box(s, box(*p));
    }
    for (int i = 0; i < NREGS; ++i) {
        if ((mask & (1u << i)) && is_ptr(s->r[i])) heap_mark_box(s, box(s->r[i]));
    }
    for (int i = 0; i < NTEMPS; ++i) {
        if ((mask & (1u << (NREGS + i))) && is_ptr(s->t[i])) heap_mark_box(s, box(s->t[i]));
    }
    // Live parts of scope stacks S0 and S1 are roots (a scope object may point into the heap).
    for (int sidx = 0; sidx < 2; ++sidx) {
        Scope *sc = &s->scope[sidx];
        for (Slab *sl = sc->slab; sl; sl = sl->prev) {
            char *sl_end = (sl == sc->slab) ? sc->cur : sl->used_end;
            char *p = sl->data;
            while (p < sl_end) {
                Box *b = (Box *)p;
                for (size_t i = 0; i < HEADER_WORDS; ++i) {
                    if (is_ptr(b->words[i])) heap_mark_box(s, box(b->words[i]));
                }
                if (!(b->flags & BOX_RAW)) {
                    Val *pay = payload(b);
                    for (size_t i = 0; i < b->size; ++i) {
                        if (is_ptr(pay[i])) heap_mark_box(s, box(pay[i]));
                    }
                }
                p += box_bytes(b);
            }
        }
    }
    heap_drain(s);

    // Zero unused frame stack tail so no future frame or spill can ever see a dangling pointer.
    if (end < s->mend) memset(end, 0, (size_t)(s->mend - end) * sizeof(Val));

    heap_sweep(s);
}

// ---- allocation slow paths (docs/MEMORY.md §1.3, §2.2) ----
static Box *heap_alloc_box(State *s, Val *fp, size_t bytes, uint32_t extent, uint32_t mask, uint32_t *flags_out) {
    Heap *h = &RUN(s)->heap;
    if (h->stress_every > 0 && s->cur == NULL && h->saved_cur != NULL) {
        s->cur = h->saved_cur;
        s->limit = h->saved_limit;
        h->saved_cur = h->saved_limit = NULL;
    }

    int should_gc = 0;
    if (h->stress_every > 0) {
        if (++h->alloc_count >= h->stress_every) {
            h->alloc_count = 0;
            should_gc = 1;
        }
    } else if (h->used_bytes + bytes >= h->gc_limit) {
        should_gc = 1;
    }
    if (should_gc) heap_collect(s, fp, extent, mask);

    Box *b;
    uint32_t flags = 0;
    if (bytes <= LINE_SIZE) {
        while ((uintptr_t)s->limit - (uintptr_t)s->cur < bytes) heap_next_hole(s);
        b = (Box *)s->cur;
        s->cur += bytes;
    } else if (bytes <= LARGE_THRESHOLD) {
        b = heap_alloc_medium(s, bytes);
    } else {
        b = heap_alloc_large(s, bytes);
        flags = BOX_LARGE;
    }

    if (h->stress_every > 0) {
        h->saved_cur = s->cur;
        h->saved_limit = s->limit;
        s->cur = s->limit = NULL;
    }
    *flags_out = flags;
    return b;
}

static Val init_word_box(Box *b, size_t count, uint32_t flags) {
    b->size = (uint32_t)count;
    b->mark = 0;
    b->flags = flags;
    b->pad = 0;
    // PE omits stores of integer zero. All-zero bits would be FLOAT +0.0.
    size_t words = HEADER_WORDS + count;
    for (size_t i = 0; i < words; ++i) b->words[i] = mkint(0);
    return pointer(b);
}

static Val init_raw_box(Box *b, size_t n, uint32_t flags) {
    b->size = (uint32_t)n;
    b->mark = 0;
    b->flags = flags | BOX_RAW;
    b->pad = 0;
    Val *pay = payload(b);
    pay[-1] = mkint(RAW);
    pay[-2] = mkint(0);
    pay[-3] = mkint(0);
    pay[-4] = mkint((int32_t)n);
    if (n > 0 && !(flags & BOX_LARGE)) memset(pay, 0, n);
    return pointer(b);
}

static size_t check_word_count(State *s, Val length, size_t *bytes_out) {
    if (!is_int(length)) fail(s, "expected integer");
    int64_t n = int_value(length);
    if (n < 0) fail(s, "negative allocation");
    size_t count = n ? (size_t)n : s->fields;
    if (count > (SIZE_MAX - sizeof(Box)) / sizeof(Val) - HEADER_WORDS) fail(s, "object too large");
    *bytes_out = sizeof(Box) + (HEADER_WORDS + count) * sizeof(Val);
    return count;
}

static size_t check_raw_count(State *s, Val length, size_t *bytes_out) {
    if (!is_int(length)) fail(s, "expected integer");
    int64_t n = int_value(length);
    if (n < 0) fail(s, "negative allocation");
    size_t raw = ((size_t)n + 7u) & ~(size_t)7u;
    *bytes_out = sizeof(Box) + HEADER_WORDS * sizeof(Val) + raw;
    return (size_t)n;
}

static Val alloc_slow(State *s, Val *fp, Val length, uint32_t extent, uint32_t mask) {
    size_t bytes, count = check_word_count(s, length, &bytes);
    uint32_t flags = 0;
    Box *b = heap_alloc_box(s, fp, bytes, extent, mask, &flags);
    return init_word_box(b, count, flags);
}

static Val ralloc_slow(State *s, Val *fp, Val length, uint32_t extent, uint32_t mask) {
    size_t bytes, n = check_raw_count(s, length, &bytes);
    uint32_t flags = 0;
    Box *b = heap_alloc_box(s, fp, bytes, extent, mask, &flags);
    return init_raw_box(b, n, flags);
}

// ---- Scope stack slow paths (S0 and S1, never trigger GC) ----
static void free_slab_chain(Slab *sl) {
    while (sl) { Slab *next = sl->next; free(sl); sl = next; }
}

static Box *scope_alloc_bytes(State *s, int sidx, size_t bytes) {
    Run *run = RUN(s);
    Scope *sc = &s->scope[sidx];
    if (!sc->slab || (uintptr_t)sc->limit - (uintptr_t)sc->cur < bytes) {
        size_t next_off = 0;
        if (sc->slab) {
            sc->slab->used_end = sc->cur;
            next_off = sc->slab->base_offset + (size_t)(sc->cur - sc->slab->data);
        }
        Slab *next = sc->slab ? sc->slab->next : run->scope_head[sidx];
        if (next && next->cap >= bytes) {
            next->base_offset = next_off;
            next->used_end = next->data;
        } else {
            if (next) {
                if (sc->slab) sc->slab->next = NULL; else run->scope_head[sidx] = NULL;
                free_slab_chain(next);
            }
            size_t cap = bytes > SLAB_PAYLOAD ? bytes : SLAB_PAYLOAD;
            next = malloc(SLAB_HEADER + cap);
            if (!next) fail(s, "out of memory");
            next->prev = sc->slab;
            next->next = NULL;
            next->used_end = next->data;
            next->base_offset = next_off;
            next->cap = cap;
            if (sc->slab) sc->slab->next = next; else run->scope_head[sidx] = next;
        }
        sc->slab = next;
        sc->slab_start = next->data;
        sc->cur = next->data;
        sc->limit = next->data + next->cap;
        sc->base_offset = next->base_offset;
    }
    char *p = sc->cur;
    sc->cur = p + bytes;
    return (Box *)p;
}

static Val salloc_slow(State *s, int sidx, Val length) {
    size_t bytes, count = check_word_count(s, length, &bytes);
    return init_word_box(scope_alloc_bytes(s, sidx, bytes), count, sidx == 0 ? BOX_S0 : BOX_S1);
}

static Val sralloc_slow(State *s, int sidx, Val length) {
    size_t bytes, n = check_raw_count(s, length, &bytes);
    return init_raw_box(scope_alloc_bytes(s, sidx, bytes), n, sidx == 0 ? BOX_S0 : BOX_S1);
}

static void scope_reset(State *s, int sidx, size_t mark) {
    Scope *sc = &s->scope[sidx];
    while (sc->slab && mark < sc->base_offset) {
        if (s->audit && sc->cur > sc->slab_start) {
            memset(sc->slab_start, 0xde, (size_t)(sc->cur - sc->slab_start));
        }
        Slab *prev = sc->slab->prev;
        sc->slab->used_end = sc->slab->data;
        sc->slab = prev;
        if (prev) {
            sc->slab_start = prev->data;
            sc->cur = prev->used_end;
            sc->limit = prev->data + prev->cap;
            sc->base_offset = prev->base_offset;
        } else {
            sc->slab_start = sc->cur = sc->limit = NULL;
            sc->base_offset = 0;
        }
    }
    if (sc->slab) {
        char *new_cur = sc->slab_start + (mark - sc->base_offset);
        if (s->audit && sc->cur > new_cur) memset(new_cur, 0xde, (size_t)(sc->cur - new_cur));
        sc->cur = new_cur;
    }
}

static void publish_limit(State *s) {
    *(Val **)(RUN(s)->code + 8) = s->mend;
}
static Val *grow(State *s, Val *fp, size_t bytes) {
    size_t at = (size_t)(fp - s->mbase), old_n = (size_t)(s->mend - s->mbase), n = old_n;
    while (n < at + bytes / sizeof(Val)) n *= 2;
    Val *base = realloc(s->mbase, n * sizeof(Val));
    if (!base) fail(s, "frame stack allocation failed");
    memset(base + old_n, 0, (n - old_n) * sizeof(Val));
    s->mbase = base; s->mend = base + n;
    publish_limit(s);
    return base + at;
}

// ---- the FFI surface
State *rt_new(size_t fields) {
    size_t sz = (sizeof(Run) + 63u) & ~(size_t)63u;
    Run *run = aligned_alloc(64, sz);
    if (!run) return NULL;
    memset(run, 0, sz);
    run->heap.epoch = 1;
    run->heap.gc_limit = HEAP_MIN_LIMIT;
    State *s = &run->state;
    s->fields = fields; s->alloc_slow = alloc_slow; s->ralloc_slow = ralloc_slow;
    s->salloc_slow = salloc_slow; s->sralloc_slow = sralloc_slow; s->scope_reset = scope_reset;
    s->grow = grow;
    s->mbase = calloc(64, sizeof(Val));
    if (!s->mbase) { free(run); return NULL; }
    s->mend = s->mbase + 64;
    return s;
}
void rt_free(State *s) {
    if (!s) return;
    Run *run = RUN(s);
    if (run->code) munmap(run->code, run->size);
    if (run->rx_code) munmap(run->rx_code, run->size + run->globals_size);
    Heap *h = &run->heap;
    while (h->blocks) { Block *b = h->blocks; h->blocks = b->next; free(b); }
    while (h->large) { LargeObj *lo = h->large; h->large = lo->next; free(lo); }
    free_slab_chain(run->scope_head[0]);
    free_slab_chain(run->scope_head[1]);
    free(run->pcalls);
    free(h->mark_stack);
    free(s->mbase);
    free(run);
}
void rt_gc_config(State *s, int audit, size_t stress_every) {
    Heap *h = &RUN(s)->heap;
    h->audit = audit;
    s->audit = audit;
    h->stress_every = stress_every;
    h->alloc_count = 0;
    if (stress_every > 0 && s->cur != NULL) {
        h->saved_cur = s->cur;
        h->saved_limit = s->limit;
        s->cur = s->limit = NULL;
    } else if (stress_every == 0 && s->cur == NULL && h->saved_cur != NULL) {
        s->cur = h->saved_cur;
        s->limit = h->saved_limit;
        h->saved_cur = h->saved_limit = NULL;
    }
}
void rt_gc_stats(State *s, size_t *collections, size_t *used_bytes) {
    Heap *h = &RUN(s)->heap;
    if (collections) *collections = h->collections;
    if (used_bytes) *used_bytes = h->used_bytes;
}
const char *rt_error(State *s) { return RUN(s)->error; }

// The size of the register bank (abi.h), for the backend to check its stencils against.
int rt_nregs(void) { return NREGS; }

// Values for Lua.
Val rt_int(int64_t n) { return mknumber(n); }
Val rt_float(double d) { return mkdouble(d); }
Val rt_nil(void) { return mknil(); }
Val rt_bool(int b) { return mkbool(b); }
// 1: INT in *i, 2: FLOAT in *d, 3: NIL, 4: BOOL in *i, 0: object
int rt_unpack(Val x, int64_t *i, double *d) {
    if (is_int(x)) { *i = int_value(x); return 1; }
    if (is_double(x)) { *d = double_value(x); return 2; }
    if (is_nil(x)) return 3;
    if (is_bool(x)) { *i = bool_value(x); return 4; }
    return 0;
}
// The entry block receives its first arguments in r0..r7.
int rt_args(State *s, int n, const Val *v) {
    if (n > s->mend - s->mbase) {
        Val *p = realloc(s->mbase, (size_t)n * sizeof(Val));
        if (!p) return 0;
        s->mbase = p; s->mend = p + n;
    }
    memset(s->mbase, 0, (size_t)(s->mend - s->mbase) * sizeof(Val));
    memset(s->r, 0, sizeof(s->r));
    memset(s->t, 0, sizeof(s->t));
    memset(s->f, 0, sizeof(s->f));
    for (int i = 0; i < n; i++) {
        if (i < NREGS) s->r[i] = v[i];
        else s->mbase[i] = v[i];
    }
    s->fp = s->mbase;
    RUN(s)->npcalls = 0;
    publish_limit(s);
    return 1;
}

static size_t scope_mark_of(State *s, int sidx) {
    Scope *sc = &s->scope[sidx];
    return sc->slab ? sc->base_offset + (size_t)(sc->cur - sc->slab_start) : 0;
}

void rt_pcall_push(State *s, int64_t catch_ip) {
    Run *run = RUN(s);
    if (run->npcalls == run->cap_pcalls) {
        size_t ncap = run->cap_pcalls ? run->cap_pcalls * 2 : 16;
        PcallFrame *p = realloc(run->pcalls, ncap * sizeof(PcallFrame));
        if (!p) fail(s, "pcall stack allocation failed");
        run->pcalls = p;
        run->cap_pcalls = ncap;
    }
    PcallFrame *f = &run->pcalls[run->npcalls++];
    f->fp_off = (size_t)(s->fp - s->mbase);
    f->catch_ip = catch_ip;
    f->s0_mark = scope_mark_of(s, 0);
    f->s1_mark = scope_mark_of(s, 1);
}

void rt_pcall_pop(State *s) {
    Run *run = RUN(s);
    if (run->npcalls > 0) run->npcalls--;
}

int rt_pcall_throw(State *s, int64_t *catch_ip_out) {
    Run *run = RUN(s);
    if (run->npcalls == 0) return 0;
    PcallFrame f = run->pcalls[--run->npcalls];
    scope_reset(s, 0, f.s0_mark);
    scope_reset(s, 1, f.s1_mark);
    Val msg = s->out;
    s->fp = s->mbase + f.fp_off;
    memset(s->r, 0, sizeof(s->r));
    memset(s->t, 0, sizeof(s->t));
    s->r[0] = mknumber(2);
    s->t[0] = msg;
    *catch_ip_out = f.catch_ip;
    return 1;
}

const char *rt_out_str(State *s, size_t *len_out) {
    if (!is_ptr(s->out)) return NULL;
    Box *b = box(s->out);
    if ((b->flags & BOX_RAW) || b->size < 2) return NULL;
    Val *p = payload(b);
    if (!is_int(p[-1]) || int_value(p[-1]) != ARRAY) return NULL; // GROW == ARRAY == 2
    if (!is_int(p[-2]) || int_value(p[-2]) != 5) return NULL;     // G_STR == 5
    if (!is_int(p[-4]) || !is_ptr(p[1])) return NULL;
    int32_t len = int_value(p[-4]);
    if (len < 0) return NULL;
    Box *rb = box(p[1]);
    if (!(rb->flags & BOX_RAW) || (size_t)len > rb->size) return NULL;
    if (len_out) *len_out = (size_t)len;
    return (const char *)payload(rb);
}
// The literal and scratch pool follows the RX code arena, mapped RW and within rel32 reach.
long rt_slot(State *s, Val v) {
    Run *run = RUN(s);
    if (run->used == GLOBALS) return -1;
    size_t at = run->size + run->used++ * sizeof(Val);
    *(Val *)(run->rx_code + at) = v;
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

// Dual-mapped W^X code arena: no page is ever simultaneously writable and executable.
//   run->code    [0, size)                  PROT_READ|PROT_WRITE (stencil copying, patching, header)
//   run->rx_code [0, size)                  PROT_READ|PROT_EXEC  (execution alias of the same pages)
//   run->rx_code [size, size+globals_size)  PROT_READ|PROT_WRITE (literals & FFI staging, rel32 reach)
int rt_code(State *s, size_t size) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = ps > 0 ? (size_t)ps : 4096u;
    size = (size + page - 1) & ~(page - 1);
    size_t gsize = (GLOBALS * sizeof(Val) + page - 1) & ~(page - 1);

    int fd = memfd_create("lassojit-code", MFD_CLOEXEC);
    if (fd < 0) return 0;
    if (ftruncate(fd, (off_t)size) != 0) { close(fd); return 0; }

    unsigned char *rx = mmap(NULL, size + gsize, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (rx == MAP_FAILED) { close(fd); return 0; }
    if (mmap(rx, size, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED, fd, 0) == MAP_FAILED ||
        mmap(rx + size, gsize, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED | MAP_NORESERVE, -1, 0) == MAP_FAILED) {
        munmap(rx, size + gsize); close(fd); return 0;
    }
    unsigned char *rw = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    close(fd);
    if (rw == MAP_FAILED) { munmap(rx, size + gsize); return 0; }

    *(State **)rw = s;
    Run *run = RUN(s);
    run->code = rw; run->rx_code = rx; run->size = size; run->globals_size = gsize;
    return 1;
}
unsigned char *rt_code_ptr(State *s, size_t *size) {
    Run *run = RUN(s);
    if (size) *size = run->size;
    return run->code;
}
// Run from offset `at` of the RX arena. Returns the exit id, or -1 and rt_error. `out` is the exit's value.
long rt_run(State *s, size_t at, int64_t *i, double *d, int *kind) {
    Run *run = RUN(s);
    if (!run->rx_code || at >= run->size) { snprintf(run->error, sizeof run->error, "invalid entry point"); return -1; }
    if (setjmp(run->jump)) return -1;
    Val *r = s->r;
    Vec4 *f = s->f;
    uintptr_t id = ((Handler *)(run->rx_code + at))(s->fp, r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7],
                                                    s->t[0], s->t[1], s->t[2],
                                                    f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]);
    *kind = rt_unpack(s->out, i, d);
    return (long)id;
}
