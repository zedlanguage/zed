/* Minimal standalone C99 runtime shim for self-compiled Zed `stage2`/`stage3` executables.
 * Zero Rust runtime, zero Cranelift, zero non-determinism.
 * Provides: deterministic BiBOP mark-sweep GC, persistent 8-way vector trie (`[T]`),
 * persistent AVL tree (`Map`/`Set`), inline UTF-8 strings & `Bytes`, and POSIX CLI/FS I/O. */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef struct S1Word { int64_t tag; int64_t val; } S1Word;

/* --- 1. Deterministic Non-Moving BiBOP Conservative Mark-Sweep GC --- */
#define S1_BLK_SHIFT 16u
#define S1_BLK_SIZE  (1u << S1_BLK_SHIFT)
#define S1_BLK_MASK  (~(uintptr_t)(S1_BLK_SIZE - 1u))
#define S1_BLK_HDR   1280u
#define S1_GC_NCLS   14u
#define S1_GC_MIN_THRESH (64u * 1024u * 1024u)

static const uint16_t k_s1_cls_sz[S1_GC_NCLS] = {
    16, 24, 32, 40, 48, 64, 72, 96, 128, 160, 192, 256, 384, 512
};

typedef struct S1GcBlk {
    struct S1GcBlk *next;
    uint16_t obj_size;
    uint16_t cap;
    uint8_t cls;
    uint8_t no_scan;
    uint16_t pad;
    uint64_t alloc_bits[64];
    uint64_t mark_bits[64];
} S1GcBlk;

typedef struct S1GcLarge {
    struct S1GcLarge *next;
    size_t size;
    uint8_t marked;
    uint8_t no_scan;
    uint16_t pad16;
    uint32_t pad32;
    uint64_t data[];
} S1GcLarge;

typedef struct S1GcMarkItem {
    const uintptr_t *lo;
    const uintptr_t *hi;
} S1GcMarkItem;

static S1GcBlk *g_gc_blks = NULL;
static S1GcLarge *g_gc_large = NULL;
static void *g_gc_free[S1_GC_NCLS][2];
static S1GcBlk **g_gc_ht = NULL;
static size_t g_gc_ht_cap = 0u;
static unsigned g_gc_ht_bits = 0u;
static size_t g_gc_nblks = 0u;
static uintptr_t g_gc_min_addr = ~(uintptr_t)0u;
static uintptr_t g_gc_max_addr = 0u;
static S1GcMarkItem *g_gc_mstack = NULL;
static size_t g_gc_mstack_len = 0u;
static size_t g_gc_mstack_cap = 0u;
static size_t g_gc_bytes_since_gc = 0u;
static size_t g_gc_thresh = S1_GC_MIN_THRESH;
static uintptr_t g_stack_hi = 0u;
static int g_gc_in_progress = 0;
static int g_atexit_reg = 0;

static void s1_gc_teardown(void) {
    S1GcBlk *b = g_gc_blks;
    g_gc_blks = NULL;
    while (b != NULL) { S1GcBlk *nx = b->next; free(b); b = nx; }
    S1GcLarge *lg = g_gc_large;
    g_gc_large = NULL;
    while (lg != NULL) { S1GcLarge *nx = lg->next; free(lg); lg = nx; }
    free(g_gc_ht); g_gc_ht = NULL; g_gc_ht_cap = 0u;
    free(g_gc_mstack); g_gc_mstack = NULL; g_gc_mstack_len = 0u; g_gc_mstack_cap = 0u;
}

static inline size_t s1_gc_ht_slot(uintptr_t key, unsigned bits) {
    uint64_t h = ((uint64_t)key >> S1_BLK_SHIFT) * 11400714819323198485ULL;
    return (size_t)(h >> (64u - bits));
}

static void s1_gc_ht_rebuild(size_t min_cap) {
    size_t cap = 2048u;
    unsigned bits = 11u;
    while (cap < min_cap) { cap <<= 1; bits++; }
    S1GcBlk **ht = (S1GcBlk **)calloc(cap, sizeof(S1GcBlk *));
    if (ht == NULL) abort();
    size_t mask = cap - 1u;
    uintptr_t lo = ~(uintptr_t)0u, hi = 0u;
    for (S1GcBlk *b = g_gc_blks; b != NULL; b = b->next) {
        uintptr_t k = (uintptr_t)b;
        if (k < lo) lo = k;
        if (k + S1_BLK_SIZE > hi) hi = k + S1_BLK_SIZE;
        size_t s = s1_gc_ht_slot(k, bits);
        while (ht[s] != NULL) s = (s + 1u) & mask;
        ht[s] = b;
    }
    for (S1GcLarge *lg = g_gc_large; lg != NULL; lg = lg->next) {
        uintptr_t a = (uintptr_t)lg->data;
        if (a < lo) lo = a;
        if (a + lg->size > hi) hi = a + lg->size;
    }
    free(g_gc_ht);
    g_gc_ht = ht; g_gc_ht_cap = cap; g_gc_ht_bits = bits;
    g_gc_min_addr = lo; g_gc_max_addr = hi;
}

static void s1_gc_ht_insert(S1GcBlk *b) {
    if (g_gc_ht == NULL || (g_gc_nblks + 1u) * 2u >= g_gc_ht_cap) {
        size_t need = g_gc_ht_cap == 0u ? 2048u : g_gc_ht_cap * 2u;
        s1_gc_ht_rebuild(need);
        return;
    }
    uintptr_t k = (uintptr_t)b;
    if (k < g_gc_min_addr) g_gc_min_addr = k;
    if (k + S1_BLK_SIZE > g_gc_max_addr) g_gc_max_addr = k + S1_BLK_SIZE;
    size_t mask = g_gc_ht_cap - 1u;
    size_t s = s1_gc_ht_slot(k, g_gc_ht_bits);
    while (g_gc_ht[s] != NULL) s = (s + 1u) & mask;
    g_gc_ht[s] = b;
}

static inline S1GcBlk *s1_gc_ht_find(uintptr_t blk_addr) {
    if (g_gc_ht == NULL) return NULL;
    size_t mask = g_gc_ht_cap - 1u;
    size_t s = s1_gc_ht_slot(blk_addr, g_gc_ht_bits);
    for (;;) {
        S1GcBlk *b = g_gc_ht[s];
        if (b == NULL) return NULL;
        if ((uintptr_t)b == blk_addr) return b;
        s = (s + 1u) & mask;
    }
}

static void s1_gc_mpush(const uintptr_t *lo, const uintptr_t *hi) {
    if (lo >= hi) return;
    if (g_gc_mstack_len == g_gc_mstack_cap) {
        size_t ncap = g_gc_mstack_cap == 0u ? 4096u : g_gc_mstack_cap * 2u;
        S1GcMarkItem *ns = (S1GcMarkItem *)realloc(g_gc_mstack, ncap * sizeof(S1GcMarkItem));
        if (ns == NULL) abort();
        g_gc_mstack = ns; g_gc_mstack_cap = ncap;
    }
    g_gc_mstack[g_gc_mstack_len].lo = lo;
    g_gc_mstack[g_gc_mstack_len].hi = hi;
    g_gc_mstack_len++;
}

static void s1_gc_mark_word(uintptr_t w) {
    uintptr_t p = w & ~(uintptr_t)7u;
    if (p < g_gc_min_addr || p >= g_gc_max_addr) return;
    S1GcBlk *b = s1_gc_ht_find(p & S1_BLK_MASK);
    if (b != NULL) {
        uintptr_t base = (uintptr_t)b + S1_BLK_HDR;
        if (p < base) return;
        uint32_t idx = (uint32_t)((p - base) / (uintptr_t)b->obj_size);
        if (idx >= (uint32_t)b->cap) return;
        uint64_t bit = (uint64_t)1u << (idx & 63u);
        uint32_t wi = idx >> 6;
        if ((b->alloc_bits[wi] & bit) == 0u || (b->mark_bits[wi] & bit) != 0u) return;
        b->mark_bits[wi] |= bit;
        if (!b->no_scan) {
            uintptr_t obj = base + (uintptr_t)idx * (uintptr_t)b->obj_size;
            s1_gc_mpush((const uintptr_t *)obj, (const uintptr_t *)(obj + (uintptr_t)b->obj_size));
        }
        return;
    }
    for (S1GcLarge *lg = g_gc_large; lg != NULL; lg = lg->next) {
        uintptr_t a = (uintptr_t)lg->data;
        if (p >= a && p < a + lg->size) {
            if (!lg->marked) {
                lg->marked = 1u;
                if (!lg->no_scan) {
                    s1_gc_mpush((const uintptr_t *)a, (const uintptr_t *)(a + (lg->size & ~(size_t)7u)));
                }
            }
            return;
        }
    }
}

static void s1_gc_scan_range(const uintptr_t *lo, const uintptr_t *hi) {
    for (const uintptr_t *q = lo; q < hi; ++q) s1_gc_mark_word(*q);
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void s1_gc_collect(void) {
    if (g_stack_hi == 0u || g_gc_in_progress) return;
    g_gc_in_progress = 1;
    jmp_buf jb;
    (void)setjmp(jb);
    uintptr_t sp_lo = (uintptr_t)&jb;
    uintptr_t lo = sp_lo < g_stack_hi ? sp_lo : g_stack_hi;
    uintptr_t hi = sp_lo < g_stack_hi ? g_stack_hi : sp_lo;
    lo = (lo + 7u) & ~(uintptr_t)7u;
    hi = hi & ~(uintptr_t)7u;
    s1_gc_scan_range((const uintptr_t *)(const void *)&jb,
                     (const uintptr_t *)(const void *)((const uint8_t *)&jb + (sizeof(jb) & ~(size_t)7u)));
    s1_gc_scan_range((const uintptr_t *)lo, (const uintptr_t *)hi);
    while (g_gc_mstack_len > 0u) {
        S1GcMarkItem it = g_gc_mstack[--g_gc_mstack_len];
        s1_gc_scan_range(it.lo, it.hi);
    }
    memset(g_gc_free, 0, sizeof(g_gc_free));
    size_t live_bytes = 0u;
    int freed_any = 0;
    S1GcBlk **bp = &g_gc_blks;
    while (*bp != NULL) {
        S1GcBlk *b = *bp;
        uint64_t any_live = 0u;
        for (uint32_t wi = 0u; wi < 64u; ++wi) {
            uint64_t m = b->alloc_bits[wi] & b->mark_bits[wi];
            b->alloc_bits[wi] = m;
            b->mark_bits[wi] = 0u;
            any_live |= m;
        }
        if (any_live == 0u) {
            *bp = b->next;
            free(b);
            g_gc_nblks--;
            freed_any = 1;
            continue;
        }
        uintptr_t base = (uintptr_t)b + S1_BLK_HDR;
        uint32_t cap = (uint32_t)b->cap;
        uintptr_t osz = (uintptr_t)b->obj_size;
        void **fl = &g_gc_free[b->cls][b->no_scan];
        for (uint32_t i = 0u; i < cap; ++i) {
            if ((b->alloc_bits[i >> 6] & ((uint64_t)1u << (i & 63u))) != 0u) {
                live_bytes += (size_t)osz;
            } else {
                void *slot = (void *)(base + (uintptr_t)i * osz);
                *(void **)slot = *fl;
                *fl = slot;
            }
        }
        bp = &b->next;
    }
    S1GcLarge **lp = &g_gc_large;
    while (*lp != NULL) {
        S1GcLarge *lg = *lp;
        if (!lg->marked) {
            *lp = lg->next;
            free(lg);
            freed_any = 1;
        } else {
            lg->marked = 0u;
            live_bytes += lg->size;
            lp = &lg->next;
        }
    }
    if (freed_any) s1_gc_ht_rebuild(g_gc_nblks * 2u + 16u);
    g_gc_bytes_since_gc = 0u;
    g_gc_thresh = live_bytes > S1_GC_MIN_THRESH ? live_bytes : S1_GC_MIN_THRESH;
    g_gc_in_progress = 0;
}

static inline uint8_t s1_gc_size_cls(size_t nb) {
    if (nb <= 48u) return (uint8_t)((nb <= 16u) ? 0u : ((nb - 9u) >> 3));
    if (nb <= 72u) return (uint8_t)(nb <= 64u ? 5u : 6u);
    if (nb <= 192u) return (uint8_t)(7u + ((nb - 65u) >> 5));
    if (nb <= 256u) return 11u;
    return (uint8_t)(nb <= 384u ? 12u : 13u);
}

static void s1_gc_refill(uint8_t cls, uint8_t no_scan) {
    void *raw = NULL;
    if (posix_memalign(&raw, S1_BLK_SIZE, S1_BLK_SIZE) != 0 || raw == NULL) abort();
    S1GcBlk *b = (S1GcBlk *)raw;
    memset(b, 0, sizeof(S1GcBlk));
    uint16_t osz = k_s1_cls_sz[cls];
    uint16_t cap = (uint16_t)((S1_BLK_SIZE - S1_BLK_HDR) / (size_t)osz);
    b->obj_size = osz; b->cap = cap; b->cls = cls; b->no_scan = no_scan;
    b->next = g_gc_blks; g_gc_blks = b; g_gc_nblks++;
    s1_gc_ht_insert(b);
    uintptr_t base = (uintptr_t)b + S1_BLK_HDR;
    void *fl = g_gc_free[cls][no_scan];
    for (int i = (int)cap - 1; i >= 0; --i) {
        void *slot = (void *)(base + (uintptr_t)i * (uintptr_t)osz);
        *(void **)slot = fl;
        fl = slot;
    }
    g_gc_free[cls][no_scan] = fl;
}

static void *s1_alloc_raw(size_t nbytes, uint8_t no_scan) {
    size_t aligned = (nbytes + 7u) & ~(size_t)7u;
    if (aligned < 16u) aligned = 16u;
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_gc_teardown); }
    if (g_gc_bytes_since_gc >= g_gc_thresh && g_stack_hi != 0u && !g_gc_in_progress) {
        s1_gc_collect();
    }
    if (aligned <= 512u) {
        uint8_t cls = s1_gc_size_cls(aligned);
        if (g_gc_free[cls][no_scan] == NULL) s1_gc_refill(cls, no_scan);
        void *p = g_gc_free[cls][no_scan];
        g_gc_free[cls][no_scan] = *(void **)p;
        S1GcBlk *b = (S1GcBlk *)((uintptr_t)p & S1_BLK_MASK);
        uint32_t idx = (uint32_t)(((uintptr_t)p - ((uintptr_t)b + S1_BLK_HDR)) / (uintptr_t)b->obj_size);
        b->alloc_bits[idx >> 6] |= ((uint64_t)1u << (idx & 63u));
        if (!no_scan && (size_t)b->obj_size > aligned) {
            memset((uint8_t *)p + aligned, 0, (size_t)b->obj_size - aligned);
        }
        g_gc_bytes_since_gc += (size_t)b->obj_size;
        return p;
    }
    S1GcLarge *lg = (S1GcLarge *)malloc(sizeof(S1GcLarge) + aligned);
    if (lg == NULL) abort();
    lg->next = g_gc_large; lg->size = aligned; lg->marked = 0u; lg->no_scan = no_scan;
    lg->pad16 = 0u; lg->pad32 = 0u;
    g_gc_large = lg;
    uintptr_t a = (uintptr_t)lg->data;
    if (a < g_gc_min_addr) g_gc_min_addr = a;
    if (a + aligned > g_gc_max_addr) g_gc_max_addr = a + aligned;
    g_gc_bytes_since_gc += aligned;
    return (void *)lg->data;
}

static void *s1_alloc_bytes(size_t nbytes) { return s1_alloc_raw(nbytes, 0u); }
static void *s1_alloc_atomic(size_t nbytes) { return s1_alloc_raw(nbytes, 1u); }

int64_t zed_s1_alloc(int64_t nwords) {
    if (nwords <= 0) nwords = 1;
    size_t nb = (size_t)nwords * 8u;
    void *p = s1_alloc_bytes(nb);
    memset(p, 0, nb);
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_clone(int64_t src_ptr, int64_t nwords) {
    if (nwords <= 0) return zed_s1_alloc(1);
    size_t nb = (size_t)nwords * 8u;
    void *dst = s1_alloc_bytes(nb);
    if (src_ptr != 0) memcpy(dst, (const void *)(uintptr_t)src_ptr, nb);
    else memset(dst, 0, nb);
    return (int64_t)(uintptr_t)dst;
}

int64_t s1_box_pair(int64_t a, int64_t b) {
    int64_t *p = (int64_t *)s1_alloc_bytes(16u);
    p[0] = a; p[1] = b;
    return (int64_t)(uintptr_t)p;
}

/* --- 2. UTF-8 Strings & Bytes (exact `.rodata` inline layout) --- */
typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;
static const struct { int64_t len; uint8_t bytes[8]; } g_empty_str = {0, {0}};

static S1Str *s1_str_alloc(int64_t len) {
    if (len <= 0) return (S1Str *)(uintptr_t)&g_empty_str;
    S1Str *s = (S1Str *)s1_alloc_atomic(sizeof(S1Str) + (size_t)len + 1u);
    s->len = len; s->bytes[len] = 0u;
    return s;
}

static const S1Str *s1_as_str(int64_t p) {
    return p != 0 ? (const S1Str *)(uintptr_t)p : (const S1Str *)(uintptr_t)&g_empty_str;
}

int64_t s1_bytes_empty(void) { return (int64_t)(uintptr_t)&g_empty_str; }

int64_t s1_bytes_single(int64_t b) {
    S1Str *s = s1_str_alloc(1);
    s->bytes[0] = (uint8_t)(b & 0xFF);
    return (int64_t)(uintptr_t)s;
}

int64_t s1_str_concat(int64_t a_ptr, int64_t b_ptr) {
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    if (a->len == 0) return (int64_t)(uintptr_t)b;
    if (b->len == 0) return (int64_t)(uintptr_t)a;
    S1Str *out = s1_str_alloc(a->len + b->len);
    memcpy(out->bytes, a->bytes, (size_t)a->len);
    memcpy(out->bytes + a->len, b->bytes, (size_t)b->len);
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 1;
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    if (a->len != b->len) return 0;
    return a->len == 0 || memcmp(a->bytes, b->bytes, (size_t)a->len) == 0 ? 1 : 0;
}

int64_t s1_str_cmp(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 0;
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    int64_t mn = a->len < b->len ? a->len : b->len;
    if (mn > 0) {
        int c = memcmp(a->bytes, b->bytes, (size_t)mn);
        if (c != 0) return c < 0 ? -1 : 1;
    }
    return a->len < b->len ? -1 : (a->len > b->len ? 1 : 0);
}

S1Word s1_str_byte_at(int64_t s_ptr, int64_t idx, int64_t oob_tag) {
    const S1Str *s = s1_as_str(s_ptr);
    if (idx < 0 || idx >= s->len) { S1Word w = {oob_tag, 0}; return w; }
    S1Word w = {0, (int64_t)s->bytes[idx]};
    return w;
}

int64_t s1_str_byte_at_unchecked(int64_t s_ptr, int64_t idx) {
    const S1Str *s = s1_as_str(s_ptr);
    if (idx < 0 || idx >= s->len) return 0;
    return (int64_t)s->bytes[idx];
}

static inline int64_t s1_utf8_char_width(uint8_t b0) {
    if (b0 < 0x80u) return 1;
    if (b0 < 0xE0u) return 2;
    if (b0 < 0xF0u) return 3;
    return 4;
}

int64_t s1_str_char_len(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    int64_t cnt = 0;
    for (int64_t i = 0; i < s->len; ++i) {
        if ((s->bytes[i] & 0xC0u) != 0x80u) cnt += 1;
    }
    return cnt;
}

S1Word s1_str_char_at(int64_t s_ptr, int64_t idx, int64_t oob_tag) {
    const S1Str *s = s1_as_str(s_ptr);
    if (idx < 0) { S1Word w = {oob_tag, 0}; return w; }
    int64_t off = 0, cur = 0;
    while (off < s->len) {
        int64_t cw = s1_utf8_char_width(s->bytes[off]);
        if (off + cw > s->len) cw = s->len - off;
        if (cur == idx) {
            S1Str *out = s1_str_alloc(cw);
            memcpy(out->bytes, s->bytes + off, (size_t)cw);
            S1Word w = {0, (int64_t)(uintptr_t)out};
            return w;
        }
        off += cw;
        cur += 1;
    }
    S1Word w = {oob_tag, 0};
    return w;
}

int64_t s1_str_char_at_unchecked(int64_t s_ptr, int64_t idx) {
    S1Word w = s1_str_char_at(s_ptr, idx, 1);
    return w.tag == 0 ? w.val : (int64_t)(uintptr_t)&g_empty_str;
}

int64_t s1_bytes_slice(int64_t s_ptr, int64_t lo, int64_t hi) {
    const S1Str *s = s1_as_str(s_ptr);
    if (lo < 0) lo = 0;
    if (hi > s->len) hi = s->len;
    if (lo >= hi) return (int64_t)(uintptr_t)&g_empty_str;
    if (lo == 0 && hi == s->len) return (int64_t)(uintptr_t)s;
    S1Str *out = s1_str_alloc(hi - lo);
    memcpy(out->bytes, s->bytes + lo, (size_t)(hi - lo));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_slice(int64_t s_ptr, int64_t lo, int64_t hi) {
    const S1Str *s = s1_as_str(s_ptr);
    if (lo < 0) lo = 0;
    if (hi <= lo || s->len == 0) return (int64_t)(uintptr_t)&g_empty_str;
    int64_t off = 0, cur = 0, b_lo = -1, b_hi = s->len;
    while (off < s->len) {
        if (cur == lo) b_lo = off;
        if (cur == hi) { b_hi = off; break; }
        int64_t cw = s1_utf8_char_width(s->bytes[off]);
        if (off + cw > s->len) cw = s->len - off;
        off += cw;
        cur += 1;
    }
    if (b_lo < 0 || b_lo >= b_hi) return (int64_t)(uintptr_t)&g_empty_str;
    if (b_lo == 0 && b_hi == s->len) return (int64_t)(uintptr_t)s;
    S1Str *out = s1_str_alloc(b_hi - b_lo);
    memcpy(out->bytes, s->bytes + b_lo, (size_t)(b_hi - b_lo));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_trim(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    int64_t lo = 0, hi = s->len;
    while (lo < hi) {
        uint8_t c = s->bytes[lo];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == 0x0b || c == 0x0c) lo += 1;
        else break;
    }
    while (hi > lo) {
        uint8_t c = s->bytes[hi - 1];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == 0x0b || c == 0x0c) hi -= 1;
        else break;
    }
    if (lo == 0 && hi == s->len) return (int64_t)(uintptr_t)s;
    if (lo >= hi) return (int64_t)(uintptr_t)&g_empty_str;
    S1Str *out = s1_str_alloc(hi - lo);
    memcpy(out->bytes, s->bytes + lo, (size_t)(hi - lo));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_f64_to_bits(double x) {
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

double s1_f64_from_bits(int64_t bits) {
    double x = 0.0;
    memcpy(&x, &bits, sizeof(x));
    return x;
}

static int s1_valid_utf8(const uint8_t *p, int64_t n) {
    int64_t i = 0;
    while (i < n) {
        uint8_t b0 = p[i];
        if (b0 < 0x80u) { i += 1; }
        else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1 >= n || (p[i + 1] & 0xC0u) != 0x80u) return 0;
            i += 2;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2 >= n) return 0;
            uint8_t b1 = p[i + 1], b2 = p[i + 2];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return 0;
            if ((b0 == 0xE0u && b1 < 0xA0u) || (b0 == 0xEDu && b1 >= 0xA0u)) return 0;
            i += 3;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3 >= n) return 0;
            uint8_t b1 = p[i + 1], b2 = p[i + 2], b3 = p[i + 3];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return 0;
            if ((b0 == 0xF0u && b1 < 0x90u) || (b0 == 0xF4u && b1 > 0x8Fu)) return 0;
            i += 4;
        } else { return 0; }
    }
    return 1;
}

S1Word s1_str_from_bytes(int64_t bs_ptr, int64_t bad_tag) {
    const S1Str *bs = s1_as_str(bs_ptr);
    if (!s1_valid_utf8(bs->bytes, bs->len)) { S1Word w = {bad_tag, 0}; return w; }
    S1Word w = {0, (int64_t)(uintptr_t)bs};
    return w;
}

int64_t s1_str_from_codepoint(int64_t cp) {
    if (cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return (int64_t)(uintptr_t)&g_empty_str;
    if (cp < 0x80) { S1Str *s = s1_str_alloc(1); s->bytes[0] = (uint8_t)cp; return (int64_t)(uintptr_t)s; }
    if (cp < 0x800) {
        S1Str *s = s1_str_alloc(2);
        s->bytes[0] = (uint8_t)(0xC0 | (cp >> 6)); s->bytes[1] = (uint8_t)(0x80 | (cp & 0x3F));
        return (int64_t)(uintptr_t)s;
    }
    if (cp < 0x10000) {
        S1Str *s = s1_str_alloc(3);
        s->bytes[0] = (uint8_t)(0xE0 | (cp >> 12));
        s->bytes[1] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F));
        s->bytes[2] = (uint8_t)(0x80 | (cp & 0x3F));
        return (int64_t)(uintptr_t)s;
    }
    S1Str *s = s1_str_alloc(4);
    s->bytes[0] = (uint8_t)(0xF0 | (cp >> 18)); s->bytes[1] = (uint8_t)(0x80 | ((cp >> 12) & 0x3F));
    s->bytes[2] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F)); s->bytes[3] = (uint8_t)(0x80 | (cp & 0x3F));
    return (int64_t)(uintptr_t)s;
}

/* --- 3. Persistent 8-way Bitmapped Vector Trie (`[T]`, inline <=2 elems, 24B header) --- */
typedef struct S1ArrNode { int64_t slots[8]; int64_t used; } S1ArrNode;
typedef struct S1Arr {
    int64_t len;
    union {
        struct { uintptr_t rs; S1ArrNode *tail; } t;
        int64_t inl[2];
    } u;
} S1Arr;
static const S1Arr g_empty_arr = {0, {{0, NULL}}};

static inline S1ArrNode *s1_arr_root(const S1Arr *a) { return (S1ArrNode *)(a->u.t.rs & ~(uintptr_t)7u); }
static inline int64_t s1_arr_shift(const S1Arr *a) { return (int64_t)((a->u.t.rs & (uintptr_t)7u) * 3u); }
static inline uintptr_t s1_pack_rs(S1ArrNode *root, int64_t shift) {
    return ((uintptr_t)root) | (uintptr_t)((shift / 3) & 7);
}

static S1ArrNode *s1_node_alloc(void) {
    S1ArrNode *n = (S1ArrNode *)s1_alloc_bytes(sizeof(S1ArrNode));
    memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1ArrNode *s1_inner_alloc(void) {
    S1ArrNode *n = (S1ArrNode *)s1_alloc_bytes(64u);
    memset(n, 0, 64u);
    return n;
}

static S1ArrNode *s1_inner_clone(const S1ArrNode *src) {
    S1ArrNode *n = (S1ArrNode *)s1_alloc_bytes(64u);
    if (src != NULL) memcpy(n, src, 64u);
    else memset(n, 0, 64u);
    return n;
}

static S1ArrNode *s1_node_clone(const S1ArrNode *src) {
    S1ArrNode *n = (S1ArrNode *)s1_alloc_bytes(sizeof(S1ArrNode));
    if (src != NULL) memcpy(n, src, sizeof(S1ArrNode));
    else memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1Arr *s1_arr_alloc_tree(int64_t len, int64_t shift, S1ArrNode *root, S1ArrNode *tail) {
    S1Arr *a = (S1Arr *)s1_alloc_bytes(sizeof(S1Arr));
    a->len = len; a->u.t.rs = s1_pack_rs(root, shift); a->u.t.tail = tail;
    return a;
}

static S1Arr *s1_arr_alloc_inl(int64_t len, int64_t v0, int64_t v1) {
    S1Arr *a = (S1Arr *)s1_alloc_bytes(sizeof(S1Arr));
    a->len = len; a->u.inl[0] = v0; a->u.inl[1] = v1;
    return a;
}

static inline int64_t s1_tail_off(int64_t len) { return len <= 0 ? 0 : (((len - 1) >> 3) << 3); }

static S1ArrNode *s1_new_path(int64_t level, S1ArrNode *leaf) {
    S1ArrNode *cur = leaf;
    for (int64_t lv = 3; lv <= level; lv += 3) {
        S1ArrNode *p = s1_inner_alloc();
        p->slots[0] = (int64_t)(uintptr_t)cur;
        cur = p;
    }
    return cur;
}

static S1ArrNode *s1_push_tail(int64_t level, S1ArrNode *parent, int64_t toff, S1ArrNode *leaf) {
    int64_t sub = (toff >> level) & 7;
    S1ArrNode *ret = s1_inner_clone(parent);
    if (level == 3) { ret->slots[sub] = (int64_t)(uintptr_t)leaf; }
    else {
        S1ArrNode *ch = (parent != NULL) ? (S1ArrNode *)(uintptr_t)parent->slots[sub] : NULL;
        ret->slots[sub] = (int64_t)(uintptr_t)(ch ? s1_push_tail(level - 3, ch, toff, leaf)
                                                  : s1_new_path(level - 3, leaf));
    }
    return ret;
}

static S1ArrNode *s1_leaf_for(const S1Arr *a, int64_t idx) {
    if (idx >= s1_tail_off(a->len)) return a->u.t.tail;
    S1ArrNode *node = s1_arr_root(a);
    for (int64_t lv = s1_arr_shift(a); lv > 0; lv -= 3)
        node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> lv) & 7];
    return node;
}

static inline int64_t s1_arr_at(const S1Arr *a, int64_t idx) {
    if (a->len <= 2) return a->u.inl[idx];
    return s1_leaf_for(a, idx)->slots[idx & 7];
}

static S1ArrNode *s1_do_assoc(int64_t level, const S1ArrNode *node, int64_t idx, int64_t val) {
    S1ArrNode *ret = s1_inner_clone(node);
    if (level == 0) { ret->slots[idx & 7] = val; }
    else {
        int64_t sub = (idx >> level) & 7;
        ret->slots[sub] = (int64_t)(uintptr_t)s1_do_assoc(
            level - 3, (const S1ArrNode *)(uintptr_t)node->slots[sub], idx, val);
    }
    return ret;
}

static S1ArrNode *s1_pop_tail(int64_t level, const S1ArrNode *node, int64_t idx) {
    int64_t sub = (idx >> level) & 7;
    if (level > 3) {
        S1ArrNode *nc = s1_pop_tail(level - 3, (const S1ArrNode *)(uintptr_t)node->slots[sub], idx);
        if (nc == NULL && sub == 0) return NULL;
        S1ArrNode *ret = s1_inner_clone(node);
        ret->slots[sub] = (int64_t)(uintptr_t)nc;
        return ret;
    }
    if (sub == 0) return NULL;
    S1ArrNode *ret = s1_inner_clone(node);
    ret->slots[sub] = 0;
    return ret;
}

int64_t s1_arr_empty(void) { return (int64_t)(uintptr_t)&g_empty_arr; }

int64_t zed_s1_arr_push(int64_t a_ptr, int64_t val) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    int64_t len = a->len;
    if (len == 0) return (int64_t)(uintptr_t)s1_arr_alloc_inl(1, val, 0);
    if (len == 1) return (int64_t)(uintptr_t)s1_arr_alloc_inl(2, a->u.inl[0], val);
    if (len == 2) {
        S1ArrNode *nt = s1_node_alloc();
        nt->slots[0] = a->u.inl[0]; nt->slots[1] = a->u.inl[1]; nt->slots[2] = val; nt->used = 3;
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(3, 0, NULL, nt);
    }
    int64_t toff = s1_tail_off(len);
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    if (len - toff < 8) {
        int64_t slot = len - toff;
        S1ArrNode *nt = a->u.t.tail;
        if (nt == NULL || nt->used != slot) nt = s1_node_clone(a->u.t.tail);
        nt->slots[slot] = val;
        nt->used = slot + 1;
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, shift, root, nt);
    }
    S1ArrNode *nt = s1_node_alloc();
    nt->slots[0] = val; nt->used = 1;
    if (root == NULL) return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, 0, a->u.t.tail, nt);
    int64_t nshift = shift;
    S1ArrNode *nroot;
    if ((toff >> 3) >= ((int64_t)1 << nshift)) {
        nroot = s1_inner_alloc();
        nroot->slots[0] = (int64_t)(uintptr_t)root;
        nroot->slots[1] = (int64_t)(uintptr_t)s1_new_path(nshift, a->u.t.tail);
        nshift += 3;
    } else {
        nroot = s1_push_tail(nshift, root, toff, a->u.t.tail);
    }
    return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, nshift, nroot, nt);
}

static void s1_arr_push_into(S1Arr *a, int64_t val) {
    int64_t len = a->len;
    if (len == 0) { a->len = 1; a->u.inl[0] = val; a->u.inl[1] = 0; return; }
    if (len == 1) { a->len = 2; a->u.inl[1] = val; return; }
    if (len == 2) {
        S1ArrNode *nt = s1_node_alloc();
        nt->slots[0] = a->u.inl[0]; nt->slots[1] = a->u.inl[1]; nt->slots[2] = val; nt->used = 3;
        a->len = 3; a->u.t.rs = 0; a->u.t.tail = nt; return;
    }
    int64_t toff = s1_tail_off(len);
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    if (len - toff < 8) {
        int64_t slot = len - toff;
        S1ArrNode *nt = a->u.t.tail;
        if (nt == NULL || nt->used != slot) nt = s1_node_clone(a->u.t.tail);
        nt->slots[slot] = val; nt->used = slot + 1;
        a->len = len + 1; a->u.t.tail = nt; return;
    }
    S1ArrNode *nt = s1_node_alloc();
    nt->slots[0] = val; nt->used = 1;
    if (root == NULL) { a->len = len + 1; a->u.t.rs = s1_pack_rs(a->u.t.tail, 0); a->u.t.tail = nt; return; }
    int64_t nshift = shift;
    S1ArrNode *nroot;
    if ((toff >> 3) >= ((int64_t)1 << nshift)) {
        nroot = s1_inner_alloc();
        nroot->slots[0] = (int64_t)(uintptr_t)root;
        nroot->slots[1] = (int64_t)(uintptr_t)s1_new_path(nshift, a->u.t.tail);
        nshift += 3;
    } else {
        nroot = s1_push_tail(nshift, root, toff, a->u.t.tail);
    }
    a->len = len + 1; a->u.t.rs = s1_pack_rs(nroot, nshift); a->u.t.tail = nt;
}

int64_t s1_arr_from_words(int64_t buf_ptr, int64_t len) {
    if (len <= 0) return s1_arr_empty();
    const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
    S1Arr *out = s1_arr_alloc_inl(0, 0, 0);
    for (int64_t i = 0; i < len; ++i) s1_arr_push_into(out, ws[i]);
    return (int64_t)(uintptr_t)out;
}

int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    return s1_arr_at(a, idx);
}

S1Word s1_arr_get_checked(int64_t a_ptr, int64_t idx, int64_t oob_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (idx < 0 || idx >= a->len) { S1Word w = {oob_tag, 0}; return w; }
    S1Word w = {0, s1_arr_at(a, idx)};
    return w;
}

S1Word s1_arr_set_checked(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (idx < 0 || idx >= a->len) { S1Word w = {oob_tag, 0}; return w; }
    if (s1_arr_at(a, idx) == val) { S1Word w = {0, a_ptr}; return w; }
    if (a->len <= 2) {
        int64_t v0 = idx == 0 ? val : a->u.inl[0];
        int64_t v1 = idx == 1 ? val : a->u.inl[1];
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_inl(a->len, v0, v1)};
        return w;
    }
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    if (idx >= s1_tail_off(a->len)) {
        S1ArrNode *nt = s1_node_clone(a->u.t.tail);
        nt->slots[idx & 7] = val;
        nt->used = a->len - s1_tail_off(a->len);
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_tree(a->len, shift, root, nt)};
        return w;
    }
    S1ArrNode *nr = s1_do_assoc(shift, root, idx, val);
    S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_tree(a->len, shift, nr, a->u.t.tail)};
    return w;
}

S1Word s1_arr_pop_checked(int64_t a_ptr, int64_t empty_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (a->len <= 0) { S1Word w = {empty_tag, 0}; return w; }
    if (a->len == 1) { S1Word w = {0, s1_box_pair(s1_arr_empty(), a->u.inl[0])}; return w; }
    if (a->len == 2) {
        S1Word w = {0, s1_box_pair((int64_t)(uintptr_t)s1_arr_alloc_inl(1, a->u.inl[0], 0), a->u.inl[1])};
        return w;
    }
    if (a->len == 3) {
        S1ArrNode *tl = a->u.t.tail;
        S1Word w = {0, s1_box_pair((int64_t)(uintptr_t)s1_arr_alloc_inl(2, tl->slots[0], tl->slots[1]), tl->slots[2])};
        return w;
    }
    int64_t nlen = a->len - 1;
    int64_t last = a->u.t.tail->slots[nlen & 7];
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    if (nlen > s1_tail_off(a->len)) {
        S1Word w = {0, s1_box_pair((int64_t)(uintptr_t)s1_arr_alloc_tree(nlen, shift, root, a->u.t.tail), last)};
        return w;
    }
    S1ArrNode *nt = s1_leaf_for(a, nlen - 1);
    int64_t nshift = shift;
    S1ArrNode *nroot = (nshift == 0) ? NULL : s1_pop_tail(nshift, root, nlen - 1);
    if (nroot != NULL && nshift > 0 && nroot->slots[1] == 0) {
        nroot = (S1ArrNode *)(uintptr_t)nroot->slots[0]; nshift -= 3;
    }
    S1Word w = {0, s1_box_pair((int64_t)(uintptr_t)s1_arr_alloc_tree(nlen, nshift, nroot, nt), last)};
    return w;
}

int64_t s1_arr_slice(int64_t a_ptr, int64_t lo, int64_t hi) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (lo < 0) lo = 0;
    if (hi > a->len) hi = a->len;
    if (lo >= hi) return s1_arr_empty();
    if (lo == 0 && hi == a->len) return (int64_t)(uintptr_t)a;
    S1Arr *out = s1_arr_alloc_inl(0, 0, 0);
    for (int64_t i = lo; i < hi; ++i) s1_arr_push_into(out, s1_arr_at(a, i));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_arr_concat(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : &g_empty_arr;
    if (b->len == 0) return a_ptr != 0 ? a_ptr : s1_arr_empty();
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    S1Arr *out = (S1Arr *)s1_alloc_bytes(sizeof(S1Arr));
    *out = *a;
    for (int64_t i = 0; i < b->len; ++i) s1_arr_push_into(out, s1_arr_at(b, i));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_arr_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 1;
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : &g_empty_arr;
    if (a->len != b->len) return 0;
    for (int64_t i = 0; i < a->len; ++i) {
        if (s1_arr_at(a, i) != s1_arr_at(b, i)) return 0;
    }
    return 1;
}

int64_t s1_str_split(int64_t s_ptr, int64_t sep_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *sep = s1_as_str(sep_ptr);
    int64_t out = s1_arr_empty();
    if (sep->len == 0) return zed_s1_arr_push(out, (int64_t)(uintptr_t)s);
    int64_t start = 0, i = 0;
    while (i + sep->len <= s->len) {
        if (memcmp(s->bytes + i, sep->bytes, (size_t)sep->len) == 0) {
            out = zed_s1_arr_push(out, s1_bytes_slice((int64_t)(uintptr_t)s, start, i));
            i += sep->len; start = i;
        } else { i += 1; }
    }
    return zed_s1_arr_push(out, s1_bytes_slice((int64_t)(uintptr_t)s, start, s->len));
}

/* --- 4. Persistent AVL Tree (`Map` and `Set`, O(log N), 100% deterministic) --- */
typedef struct S1MapNode {
    int32_t size, height;
    int64_t key, val;
    struct S1MapNode *left, *right;
} S1MapNode;

static int s1_key_cmp(int64_t a, int64_t b, int64_t kkind) {
    if (kkind == 1) {
        const S1Str *sa = s1_as_str(a), *sb = s1_as_str(b);
        int64_t m = sa->len < sb->len ? sa->len : sb->len;
        int c = m > 0 ? memcmp(sa->bytes, sb->bytes, (size_t)m) : 0;
        if (c != 0) return c < 0 ? -1 : 1;
        return sa->len < sb->len ? -1 : (sa->len > sb->len ? 1 : 0);
    }
    if (kkind == 2 || kkind == 3) {
        const int64_t *ta = (const int64_t *)(uintptr_t)a, *tb = (const int64_t *)(uintptr_t)b;
        for (int64_t i = 0; i < kkind; ++i) if (ta[i] != tb[i]) return ta[i] < tb[i] ? -1 : 1;
        return 0;
    }
    return a < b ? -1 : (a > b ? 1 : 0);
}

static inline int64_t s1_m_h(const S1MapNode *n) { return n ? n->height : 0; }
static inline int64_t s1_m_sz(const S1MapNode *n) { return n ? n->size : 0; }

static S1MapNode *s1_m_make(int64_t k, int64_t v, S1MapNode *l, S1MapNode *r) {
    S1MapNode *n = (S1MapNode *)s1_alloc_bytes(sizeof(S1MapNode));
    int64_t hl = s1_m_h(l), hr = s1_m_h(r);
    n->size = (int32_t)(1 + s1_m_sz(l) + s1_m_sz(r));
    n->height = (int32_t)(1 + (hl > hr ? hl : hr));
    n->key = k; n->val = v; n->left = l; n->right = r;
    return n;
}

static S1MapNode *s1_m_rot_r(const S1MapNode *y) {
    S1MapNode *x = y->left;
    return s1_m_make(x->key, x->val, x->left, s1_m_make(y->key, y->val, x->right, y->right));
}

static S1MapNode *s1_m_rot_l(const S1MapNode *x) {
    S1MapNode *y = x->right;
    return s1_m_make(y->key, y->val, s1_m_make(x->key, x->val, x->left, y->left), y->right);
}

static S1MapNode *s1_m_balance(int64_t k, int64_t v, S1MapNode *l, S1MapNode *r) {
    int64_t bf = s1_m_h(l) - s1_m_h(r);
    if (bf > 1) {
        if (s1_m_h(l->right) > s1_m_h(l->left)) l = s1_m_rot_l(l);
        S1MapNode tmp = {0, 0, k, v, l, r};
        return s1_m_rot_r(&tmp);
    }
    if (bf < -1) {
        if (s1_m_h(r->left) > s1_m_h(r->right)) r = s1_m_rot_r(r);
        S1MapNode tmp = {0, 0, k, v, l, r};
        return s1_m_rot_l(&tmp);
    }
    return s1_m_make(k, v, l, r);
}

static S1MapNode *s1_m_insert(S1MapNode *n, int64_t k, int64_t v, int64_t kkind) {
    if (n == NULL) return s1_m_make(k, v, NULL, NULL);
    int c = s1_key_cmp(k, n->key, kkind);
    if (c == 0) return (n->val == v) ? n : s1_m_make(k, v, n->left, n->right);
    if (c < 0) {
        S1MapNode *nl = s1_m_insert(n->left, k, v, kkind);
        return (nl == n->left) ? n : s1_m_balance(n->key, n->val, nl, n->right);
    }
    S1MapNode *nr = s1_m_insert(n->right, k, v, kkind);
    return (nr == n->right) ? n : s1_m_balance(n->key, n->val, n->left, nr);
}

static S1MapNode *s1_m_pop_min(S1MapNode *n, S1MapNode **out_min) {
    if (n->left == NULL) { *out_min = n; return n->right; }
    return s1_m_balance(n->key, n->val, s1_m_pop_min(n->left, out_min), n->right);
}

static S1MapNode *s1_m_remove(S1MapNode *n, int64_t k, int64_t kkind) {
    if (n == NULL) return NULL;
    int c = s1_key_cmp(k, n->key, kkind);
    if (c < 0) {
        S1MapNode *nl = s1_m_remove(n->left, k, kkind);
        return (nl == n->left) ? n : s1_m_balance(n->key, n->val, nl, n->right);
    }
    if (c > 0) {
        S1MapNode *nr = s1_m_remove(n->right, k, kkind);
        return (nr == n->right) ? n : s1_m_balance(n->key, n->val, n->left, nr);
    }
    if (n->left == NULL) return n->right;
    if (n->right == NULL) return n->left;
    S1MapNode *succ = NULL;
    S1MapNode *nr = s1_m_pop_min(n->right, &succ);
    return s1_m_balance(succ->key, succ->val, n->left, nr);
}

int64_t s1_map_len(int64_t m_ptr) { return s1_m_sz((const S1MapNode *)(uintptr_t)m_ptr); }
int64_t s1_map_set(int64_t m_ptr, int64_t k, int64_t v, int64_t kkind) {
    return (int64_t)(uintptr_t)s1_m_insert((S1MapNode *)(uintptr_t)m_ptr, k, v, kkind);
}
int64_t s1_map_remove(int64_t m_ptr, int64_t k, int64_t kkind) {
    return (int64_t)(uintptr_t)s1_m_remove((S1MapNode *)(uintptr_t)m_ptr, k, kkind);
}

int64_t s1_map_contains(int64_t m_ptr, int64_t k, int64_t kkind) {
    const S1MapNode *cur = (const S1MapNode *)(uintptr_t)m_ptr;
    while (cur != NULL) {
        int c = s1_key_cmp(k, cur->key, kkind);
        if (c == 0) return 1;
        cur = c < 0 ? cur->left : cur->right;
    }
    return 0;
}

S1Word s1_map_get(int64_t m_ptr, int64_t k, int64_t kkind, int64_t nf_tag) {
    const S1MapNode *cur = (const S1MapNode *)(uintptr_t)m_ptr;
    while (cur != NULL) {
        int c = s1_key_cmp(k, cur->key, kkind);
        if (c == 0) { S1Word w = {0, cur->val}; return w; }
        cur = c < 0 ? cur->left : cur->right;
    }
    S1Word w = {nf_tag, 0};
    return w;
}

/* --- 5. CLI Arguments & POSIX Stdio / Filesystem I/O --- */
static int g_argc = 0;
static char **g_argv = NULL;
void s1_init_argv(int argc, char **argv) {
    g_argc = argc; g_argv = argv;
#if defined(__GNUC__) || defined(__clang__)
    g_stack_hi = (uintptr_t)__builtin_frame_address(0);
#else
    volatile uintptr_t anchor = 0u;
    g_stack_hi = (uintptr_t)&anchor;
#endif
}

int64_t s1_argv_get(void) {
    int64_t arr = s1_arr_empty();
    for (int i = 0; i < g_argc; ++i) {
        const char *arg = g_argv[i] ? g_argv[i] : "";
        size_t len = strlen(arg);
        S1Str *s = s1_str_alloc((int64_t)len);
        if (len > 0u) memcpy(s->bytes, arg, len);
        arr = zed_s1_arr_push(arr, (int64_t)(uintptr_t)s);
    }
    return arr;
}

static int64_t s1_write_fd(int fd, int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    int64_t off = 0;
    while (off < s->len) {
        ssize_t n = write(fd, s->bytes + off, (size_t)(s->len - off));
        if (n <= 0) return -1;
        off += (int64_t)n;
    }
    return 0;
}

int64_t s1_stdout_write(int64_t s_ptr) { return s1_write_fd(1, s_ptr); }
int64_t s1_stderr_write(int64_t s_ptr) { return s1_write_fd(2, s_ptr); }

S1Word s1_fs_read_file(int64_t path_ptr, int64_t nf_tag, int64_t perm_tag, int64_t utf8_tag, int64_t io_tag) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) { S1Word w = {nf_tag, 0}; return w; }
    int fd = open((const char *)p->bytes, O_RDONLY);
    if (fd < 0) {
        int e = errno;
        S1Word w = {(e == ENOENT || e == ENOTDIR) ? nf_tag : ((e == EACCES || e == EPERM) ? perm_tag : io_tag), 0};
        return w;
    }
    size_t cap = 4096u, len = 0u;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (buf == NULL) { close(fd); abort(); }
    for (;;) {
        if (len + 4096u > cap) {
            cap *= 2u;
            uint8_t *nb = (uint8_t *)realloc(buf, cap);
            if (nb == NULL) { free(buf); close(fd); abort(); }
            buf = nb;
        }
        ssize_t n = read(fd, buf + len, cap - len);
        if (n < 0) { free(buf); close(fd); S1Word w = {io_tag, 0}; return w; }
        if (n == 0) break;
        len += (size_t)n;
    }
    close(fd);
    if (!s1_valid_utf8(buf, (int64_t)len)) { free(buf); S1Word w = {utf8_tag, 0}; return w; }
    S1Str *out = s1_str_alloc((int64_t)len);
    if (len > 0u) memcpy(out->bytes, buf, len);
    free(buf);
    S1Word w = {0, (int64_t)(uintptr_t)out};
    return w;
}

S1Word s1_fs_file_exists(int64_t path_ptr, int64_t perm_tag, int64_t io_tag) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) { S1Word w = {0, 0}; return w; }
    struct stat st;
    if (stat((const char *)p->bytes, &st) == 0) { S1Word w = {0, 1}; return w; }
    int e = errno;
    if (e == ENOENT || e == ENOTDIR) { S1Word w = {0, 0}; return w; }
    S1Word w = {(e == EACCES || e == EPERM) ? perm_tag : io_tag, 0};
    return w;
}

/* --- 7. Full-Surface Runtime Helpers (stdin, case, pow, join, bytes, contains, clock) --- */
int64_t s1_str_lower(int64_t s_ptr) {
    const S1Str *a = s1_as_str(s_ptr);
    S1Str *out = s1_str_alloc(a->len);
    for (int64_t i = 0; i < a->len; ++i) {
        uint8_t c = a->bytes[i];
        out->bytes[i] = (c >= 'A' && c <= 'Z') ? (uint8_t)(c + 32) : c;
    }
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_upper(int64_t s_ptr) {
    const S1Str *a = s1_as_str(s_ptr);
    S1Str *out = s1_str_alloc(a->len);
    for (int64_t i = 0; i < a->len; ++i) {
        uint8_t c = a->bytes[i];
        out->bytes[i] = (c >= 'a' && c <= 'z') ? (uint8_t)(c - 32) : c;
    }
    return (int64_t)(uintptr_t)out;
}

int64_t s1_bytes_from_words(int64_t buf_ptr, int64_t len) {
    if (len <= 0) return s1_bytes_empty();
    const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
    S1Str *out = s1_str_alloc(len);
    for (int64_t i = 0; i < len; ++i) out->bytes[i] = (uint8_t)(ws[i] & 0xFF);
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_join(int64_t arr_ptr, int64_t sep_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    const S1Str *sep = s1_as_str(sep_ptr);
    if (a->len <= 0) return (int64_t)(uintptr_t)&g_empty_str;
    int64_t total = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *el = s1_as_str(s1_arr_get_unchecked(arr_ptr, i));
        total += el->len;
        if (i + 1 < a->len) total += sep->len;
    }
    S1Str *out = s1_str_alloc(total);
    int64_t pos = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *el = s1_as_str(s1_arr_get_unchecked(arr_ptr, i));
        if (el->len > 0) { memcpy(out->bytes + pos, el->bytes, (size_t)el->len); pos += el->len; }
        if (i + 1 < a->len && sep->len > 0) {
            memcpy(out->bytes + pos, sep->bytes, (size_t)sep->len); pos += sep->len;
        }
    }
    return (int64_t)(uintptr_t)out;
}

int64_t s1_stdin_lines(void) {
    size_t cap = 4096, len = 0;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (!buf) return s1_arr_empty();
    for (;;) {
        if (len + 4096 > cap) {
            cap *= 2;
            uint8_t *nb = (uint8_t *)realloc(buf, cap);
            if (!nb) { free(buf); return s1_arr_empty(); }
            buf = nb;
        }
        ssize_t n = read(0, buf + len, cap - len);
        if (n <= 0) break;
        len += (size_t)n;
    }
    int64_t acc = s1_arr_empty();
    size_t start = 0;
    for (size_t i = 0; i < len; ++i) {
        if (buf[i] == '\n') {
            size_t end = (i > start && buf[i - 1] == '\r') ? (i - 1) : i;
            S1Str *line = s1_str_alloc((int64_t)(end - start));
            if (end > start) memcpy(line->bytes, buf + start, end - start);
            acc = zed_s1_arr_push(acc, (int64_t)(uintptr_t)line);
            start = i + 1;
        }
    }
    if (start < len) {
        S1Str *line = s1_str_alloc((int64_t)(len - start));
        memcpy(line->bytes, buf + start, len - start);
        acc = zed_s1_arr_push(acc, (int64_t)(uintptr_t)line);
    }
    free(buf);
    return acc;
}

int64_t s1_int_pow(int64_t base, int64_t exp) {
    if (exp < 0) return 0;
    uint64_t r = 1, b = (uint64_t)base, e = (uint64_t)exp;
    while (e > 0) {
        if (e & 1u) r *= b;
        b *= b;
        e >>= 1u;
    }
    return (int64_t)r;
}


int64_t s1_arr_contains(int64_t arr_ptr, int64_t val, int64_t is_str) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_get_unchecked(arr_ptr, i);
        if (is_str ? (s1_str_eq(el, val) != 0) : (el == val)) return 1;
    }
    return 0;
}

int64_t s1_clock_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

/* --- 8. Higher-Order Array Methods & Standard Math Builtins --- */
typedef int64_t (*S1Clo1)(int64_t env, int64_t a0);
typedef int64_t (*S1Clo2)(int64_t env, int64_t a0, int64_t a1);

int64_t s1_arr_map(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) out = zed_s1_arr_push(out, fn(env, s1_arr_get_unchecked(arr_ptr, i)));
    return out;
}

int64_t s1_arr_where(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_get_unchecked(arr_ptr, i);
        if (fn(env, el) != 0) out = zed_s1_arr_push(out, el);
    }
    return out;
}

int64_t s1_arr_foldl(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t acc = init;
    for (int64_t i = 0; i < a->len; ++i) acc = fn(env, acc, s1_arr_get_unchecked(arr_ptr, i));
    return acc;
}

int64_t s1_arr_scan(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t acc = init;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        acc = fn(env, acc, s1_arr_get_unchecked(arr_ptr, i));
        out = zed_s1_arr_push(out, acc);
    }
    return out;
}

/* Self-contained IEEE-754 double math (zero -lm link dependency). */
double s1_f64_floor(double x) {
    if (!(x == x) || x >= 4503599627370496.0 || x <= -4503599627370496.0) return x;
    int64_t i = (int64_t)x;
    return (double)(x < (double)i ? i - 1 : i);
}
double s1_f64_ceil(double x) {
    if (!(x == x) || x >= 4503599627370496.0 || x <= -4503599627370496.0) return x;
    int64_t i = (int64_t)x;
    return (double)(x > (double)i ? i + 1 : i);
}
double s1_f64_round(double x) {
    return x >= 0.0 ? s1_f64_floor(x + 0.5) : s1_f64_ceil(x - 0.5);
}
double s1_f64_exp(double x) {
    if (x > 709.78) return 1.0 / 0.0;
    if (x < -745.13) return 0.0;
    const double LN2 = 0.693147180559945309417;
    int64_t k = (int64_t)s1_f64_floor(x / LN2 + 0.5);
    double r = x - (double)k * LN2;
    double term = 1.0, sum = 1.0;
    for (int i = 1; i <= 18; ++i) { term *= r / (double)i; sum += term; }
    uint64_t bits = (uint64_t)(k + 1023) << 52;
    double scale = 0.0;
    memcpy(&scale, &bits, sizeof(scale));
    return sum * scale;
}
double s1_f64_log(double x) {
    if (x <= 0.0) return (x == 0.0) ? (-1.0 / 0.0) : (0.0 / 0.0);
    uint64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    int64_t e = (int64_t)((bits >> 52) & 0x7FFu) - 1023;
    bits = (bits & 0x000FFFFFFFFFFFFFULL) | (1023ULL << 52);
    double m = 0.0;
    memcpy(&m, &bits, sizeof(m));
    double y = (m - 1.0) / (m + 1.0);
    double y2 = y * y, term = y, sum = 0.0;
    for (int i = 1; i <= 25; i += 2) { sum += term / (double)i; term *= y2; }
    return 2.0 * sum + (double)e * 0.693147180559945309417;
}
double s1_f64_pow(double base, double exp) {
    if (exp == 0.0) return 1.0;
    if (base == 0.0) return exp > 0.0 ? 0.0 : (1.0 / 0.0);
    if (base < 0.0) {
        double fe = s1_f64_floor(exp);
        if (fe != exp) return 0.0 / 0.0;
        double mag = s1_f64_exp(exp * s1_f64_log(-base));
        return (((int64_t)fe) & 1) ? -mag : mag;
    }
    return s1_f64_exp(exp * s1_f64_log(base));
}
static double s1_wrap_pi(double x) {
    const double TWO_PI = 6.283185307179586476925;
    const double PI = 3.141592653589793238463;
    double k = s1_f64_floor((x + PI) / TWO_PI);
    return x - k * TWO_PI;
}
double s1_f64_sin(double x) {
    double r = s1_wrap_pi(x);
    double r2 = r * r, term = r, sum = r;
    for (int i = 1; i <= 11; ++i) { term *= -r2 / (double)((2 * i) * (2 * i + 1)); sum += term; }
    return sum;
}
double s1_f64_cos(double x) {
    double r = s1_wrap_pi(x);
    double r2 = r * r, term = 1.0, sum = 1.0;
    for (int i = 1; i <= 11; ++i) { term *= -r2 / (double)((2 * i - 1) * (2 * i)); sum += term; }
    return sum;
}
double s1_f64_tan(double x) { return s1_f64_sin(x) / s1_f64_cos(x); }
double s1_f64_sinh(double x) { return 0.5 * (s1_f64_exp(x) - s1_f64_exp(-x)); }
double s1_f64_cosh(double x) { return 0.5 * (s1_f64_exp(x) + s1_f64_exp(-x)); }
double s1_f64_tanh(double x) {
    if (x > 20.0) return 1.0;
    if (x < -20.0) return -1.0;
    double e2 = s1_f64_exp(2.0 * x);
    return (e2 - 1.0) / (e2 + 1.0);
}
static double s1_atan_unit(double z) {
    double z2 = z * z, term = z, sum = z;
    for (int i = 1; i <= 25; ++i) { term *= -z2; sum += term / (double)(2 * i + 1); }
    return sum;
}
double s1_f64_atan2(double y, double x) {
    const double PI = 3.141592653589793238463;
    const double HALF_PI = 1.570796326794896619231;
    if (x == 0.0) return y > 0.0 ? HALF_PI : (y < 0.0 ? -HALF_PI : 0.0);
    double r = y / x;
    double ar = r >= 0.0 ? r : -r;
    double a = ar <= 1.0 ? s1_atan_unit(r) : (r > 0.0 ? HALF_PI - s1_atan_unit(1.0 / r) : -HALF_PI - s1_atan_unit(1.0 / r));
    if (x < 0.0) a += (y >= 0.0 ? PI : -PI);
    return a;
}

/* Part 2 full-surface runtime helpers (min/max f64, char32, codepoints, op_closure, scan1, reduce, sort, group). */
double s1_f64_min(double a, double b) { return a < b ? a : b; }
double s1_f64_max(double a, double b) { return a > b ? a : b; }

S1Word s1_char32_checked(int64_t cp, int64_t invalid_tag) {
    S1Word out;
    if (cp >= 0 && cp <= 0x10FFFF && !(cp >= 0xD800 && cp <= 0xDFFF)) {
        out.tag = 0;
        out.val = cp;
    } else {
        out.tag = invalid_tag;
        out.val = 0;
    }
    return out;
}

int64_t s1_str_codepoints(int64_t str_ptr) {
    int64_t out = s1_arr_empty();
    if (str_ptr == 0) return out;
    const S1Str *s = (const S1Str *)(uintptr_t)str_ptr;
    const uint8_t *p = (const uint8_t *)s->bytes;
    int64_t n = s->len, i = 0;
    while (i < n) {
        uint8_t b0 = p[i];
        int64_t cp = b0;
        int64_t step = 1;
        if ((b0 & 0x80u) == 0) {
            cp = b0; step = 1;
        } else if ((b0 & 0xE0u) == 0xC0u && i + 1 < n) {
            cp = ((int64_t)(b0 & 0x1Fu) << 6) | (int64_t)(p[i + 1] & 0x3Fu); step = 2;
        } else if ((b0 & 0xF0u) == 0xE0u && i + 2 < n) {
            cp = ((int64_t)(b0 & 0x0Fu) << 12) | ((int64_t)(p[i + 1] & 0x3Fu) << 6) | (int64_t)(p[i + 2] & 0x3Fu); step = 3;
        } else if ((b0 & 0xF8u) == 0xF0u && i + 3 < n) {
            cp = ((int64_t)(b0 & 0x07u) << 18) | ((int64_t)(p[i + 1] & 0x3Fu) << 12) | ((int64_t)(p[i + 2] & 0x3Fu) << 6) | (int64_t)(p[i + 3] & 0x3Fu); step = 4;
        }
        out = zed_s1_arr_push(out, cp);
        i += step;
    }
    return out;
}

static int64_t s1_op_trampoline(int64_t op_code, int64_t a, int64_t b) {
    switch (op_code) {
        case 0: return a + b;
        case 1: return a - b;
        case 2: return a * b;
        case 3: return b != 0 ? a / b : 0;
        case 4: return a < b ? a : b;
        case 5: return a > b ? a : b;
        case 6: return (a != 0 && b != 0) ? 1 : 0;
        case 7: return (a != 0 || b != 0) ? 1 : 0;
        case 10: { double da, db, dr; memcpy(&da, &a, 8); memcpy(&db, &b, 8); dr = da + db; int64_t r; memcpy(&r, &dr, 8); return r; }
        case 11: { double da, db, dr; memcpy(&da, &a, 8); memcpy(&db, &b, 8); dr = da - db; int64_t r; memcpy(&r, &dr, 8); return r; }
        case 12: { double da, db, dr; memcpy(&da, &a, 8); memcpy(&db, &b, 8); dr = da * db; int64_t r; memcpy(&r, &dr, 8); return r; }
        case 13: { double da, db, dr; memcpy(&da, &a, 8); memcpy(&db, &b, 8); dr = da / db; int64_t r; memcpy(&r, &dr, 8); return r; }
        default: return a + b;
    }
}

int64_t s1_op_closure(int64_t op_code) {
    int64_t *box = (int64_t *)(uintptr_t)zed_s1_alloc(2);
    box[0] = (int64_t)(uintptr_t)&s1_op_trampoline;
    box[1] = op_code;
    return (int64_t)(uintptr_t)box;
}

int64_t s1_arr_scan1(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    if (a->len <= 0) return s1_arr_empty();
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t acc = s1_arr_get_unchecked(arr_ptr, 0);
    int64_t out = zed_s1_arr_push(s1_arr_empty(), acc);
    for (int64_t i = 1; i < a->len; ++i) {
        acc = fn(env, acc, s1_arr_get_unchecked(arr_ptr, i));
        out = zed_s1_arr_push(out, acc);
    }
    return out;
}

S1Word s1_arr_reduce(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    S1Word out;
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    if (a->len <= 0) {
        out.tag = none_tag;
        out.val = 0;
        return out;
    }
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t acc = s1_arr_get_unchecked(arr_ptr, 0);
    for (int64_t i = 1; i < a->len; ++i) acc = fn(env, acc, s1_arr_get_unchecked(arr_ptr, i));
    out.tag = 0;
    out.val = acc;
    return out;
}

static int s1_cmp_i64(const void *pa, const void *pb) {
    int64_t a = *(const int64_t *)pa, b = *(const int64_t *)pb;
    return (a > b) - (a < b);
}

int64_t s1_arr_sort(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    if (a->len <= 1) return arr_ptr != 0 ? arr_ptr : s1_arr_empty();
    int64_t *tmp = (int64_t *)malloc((size_t)a->len * sizeof(int64_t));
    if (!tmp) return arr_ptr;
    for (int64_t i = 0; i < a->len; ++i) tmp[i] = s1_arr_get_unchecked(arr_ptr, i);
    qsort(tmp, (size_t)a->len, sizeof(int64_t), s1_cmp_i64);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) out = zed_s1_arr_push(out, tmp[i]);
    free(tmp);
    return out;
}

int64_t s1_arr_group(int64_t arr_ptr, int64_t clo_ptr, int64_t key_kind) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int64_t m = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_get_unchecked(arr_ptr, i);
        int64_t k = fn(env, el);
        S1Word cur = s1_map_get(m, k, key_kind, -1);
        int64_t bucket = (cur.tag == 0) ? cur.val : s1_arr_empty();
        bucket = zed_s1_arr_push(bucket, el);
        m = s1_map_set(m, k, bucket, key_kind);
    }
    return m;
}

static S1MapNode *s1_map_map_rec(const S1MapNode *n, S1Clo1 fn, int64_t env) {
    if (!n) return NULL;
    S1MapNode *out = (S1MapNode *)(uintptr_t)zed_s1_alloc(6);
    out->size = n->size;
    out->height = n->height;
    out->key = n->key;
    out->val = fn(env, n->val);
    out->left = s1_map_map_rec(n->left, fn, env);
    out->right = s1_map_map_rec(n->right, fn, env);
    return out;
}

int64_t s1_map_map_vals(int64_t map_ptr, int64_t clo_ptr) {
    if (map_ptr == 0) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    return (int64_t)(uintptr_t)s1_map_map_rec((const S1MapNode *)(uintptr_t)map_ptr, fn, env);
}

S1Word s1_str_to_int(int64_t str_ptr, int64_t invalid_tag) {
    S1Word out;
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0) { out.tag = invalid_tag; out.val = 0; return out; }
    char buf[128];
    int64_t n = s->len < 127 ? s->len : 127;
    memcpy(buf, s->bytes, (size_t)n);
    buf[n] = '\0';
    char *end = NULL;
    long long v = strtoll(buf, &end, 10);
    if (end == buf || *end != '\0') { out.tag = invalid_tag; out.val = 0; return out; }
    out.tag = 0;
    out.val = (int64_t)v;
    return out;
}

S1Word s1_str_to_f64(int64_t str_ptr, int64_t invalid_tag) {
    S1Word out;
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0) { out.tag = invalid_tag; out.val = 0; return out; }
    char buf[128];
    int64_t n = s->len < 127 ? s->len : 127;
    memcpy(buf, s->bytes, (size_t)n);
    buf[n] = '\0';
    char *end = NULL;
    double d = strtod(buf, &end);
    if (end == buf || *end != '\0') { out.tag = invalid_tag; out.val = 0; return out; }
    int64_t bits = 0;
    memcpy(&bits, &d, 8);
    out.tag = 0;
    out.val = bits;
    return out;
}

int64_t s1_port_push_lines(int64_t is_stderr, int64_t arr_ptr) {
    int fd = is_stderr ? 2 : 1;
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *s = s1_as_str(s1_arr_get_unchecked(arr_ptr, i));
        if (s->len > 0) { ssize_t _w = write(fd, s->bytes, (size_t)s->len); (void)_w; }
        { char nl = '\n'; ssize_t _w = write(fd, &nl, 1); (void)_w; }
    }
    return 0;
}

int64_t s1_arr_sum_i64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    int64_t acc = 0;
    for (int64_t i = 0; i < a->len; ++i) acc += s1_arr_get_unchecked(arr_ptr, i);
    return acc;
}

double s1_arr_sum_f64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    double acc = 0.0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t bits = s1_arr_get_unchecked(arr_ptr, i);
        double d = 0.0;
        memcpy(&d, &bits, 8);
        acc += d;
    }
    return acc;
}

int64_t s1_arr_take(int64_t arr_ptr, int64_t n) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    int64_t lim = n < 0 ? 0 : (n < a->len ? n : a->len);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < lim; ++i) out = zed_s1_arr_push(out, s1_arr_get_unchecked(arr_ptr, i));
    return out;
}

typedef struct S1SortItem { int64_t key; int64_t val; } S1SortItem;
static int s1_cmp_sort_item(const void *pa, const void *pb) {
    int64_t a = ((const S1SortItem *)pa)->key, b = ((const S1SortItem *)pb)->key;
    return (a > b) - (a < b);
}

int64_t s1_arr_sort_by(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    if (a->len <= 1) return arr_ptr != 0 ? arr_ptr : s1_arr_empty();
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    S1SortItem *tmp = (S1SortItem *)malloc((size_t)a->len * sizeof(S1SortItem));
    if (!tmp) return arr_ptr;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_get_unchecked(arr_ptr, i);
        tmp[i].key = fn(env, el);
        tmp[i].val = el;
    }
    qsort(tmp, (size_t)a->len, sizeof(S1SortItem), s1_cmp_sort_item);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) out = zed_s1_arr_push(out, tmp[i].val);
    free(tmp);
    return out;
}

int64_t s1_arr_drop(int64_t arr_ptr, int64_t n) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : &g_empty_arr;
    int64_t start = n < 0 ? 0 : (n > a->len ? a->len : n);
    int64_t out = s1_arr_empty();
    for (int64_t i = start; i < a->len; ++i) out = zed_s1_arr_push(out, s1_arr_get_unchecked(arr_ptr, i));
    return out;
}

static int64_t s1_map_vals_rec(const S1MapNode *n, int64_t out) {
    if (!n) return out;
    out = s1_map_vals_rec(n->left, out);
    out = zed_s1_arr_push(out, n->val);
    out = s1_map_vals_rec(n->right, out);
    return out;
}

int64_t s1_map_to_vals_arr(int64_t map_ptr) {
    return s1_map_vals_rec((const S1MapNode *)(uintptr_t)map_ptr, s1_arr_empty());
}

int64_t s1_str_empty(void) { return (int64_t)(uintptr_t)s1_str_alloc(0); }

/* Part 3 full-surface string, collection, and extended builtin helpers. */
int64_t s1_str_slice_cp(int64_t sp, int64_t lo, int64_t hi) {
    return s1_str_slice(sp, lo, hi);
}

int64_t s1_from_codepoint(int64_t cp) {
    if (cp < 0 || cp > 0x10FFFF) return s1_str_empty();
    return s1_str_from_codepoint(cp);
}

int64_t s1_arr_domain(int64_t ap) {
    int64_t n = ap ? *(const int64_t *)(uintptr_t)ap : 0;
    if (n < 0) n = 0;
    int64_t *dst = (int64_t *)s1_alloc_atomic((size_t)(n + 2) * sizeof(int64_t));
    dst[0] = n;
    dst[1] = n;
    for (int64_t i = 0; i < n; i++) dst[2 + i] = i;
    return (int64_t)(uintptr_t)dst;
}

int64_t s1_ext_stub1(int64_t a0) { return a0; }
int64_t s1_ext_stub2(int64_t a0, int64_t a1) { (void)a1; return a0; }
int64_t s1_ext_stub3(int64_t a0, int64_t a1, int64_t a2) { (void)a1; (void)a2; return a0; }

int64_t s1_str_first_cp(int64_t sp) {
    if (!sp) return 0;
    int64_t len = *(const int64_t *)(uintptr_t)sp;
    if (len <= 0) return 0;
    return (int64_t)(unsigned char)(*(const char *)(uintptr_t)(sp + 8));
}
