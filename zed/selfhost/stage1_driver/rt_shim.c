/* Minimal standalone C99 runtime shim for self-compiled Zed `stage2`/`stage3` executables.
 * Zero Rust runtime, zero Cranelift, zero GC, zero stack scanning, zero non-determinism.
 * Provides: exact deterministic Perceus reference counting + `rc == 1` in-place reuse
 * (`g_s1_live_objects == 0` on clean exit), persistent 8-way vector trie (`[T]`),
 * persistent AVL tree (`Map`/`Set`), inline UTF-8 strings & `Bytes`, and POSIX CLI/FS I/O. */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef struct S1Word { int64_t tag; int64_t val; } S1Word;

/* --- 1. Exact Deterministic Perceus Reference Counting (Zero GC) --- */
#define S1_RC_IMMORTAL    UINT64_MAX

#define S1_KIND_STR       0u  /* Atomic UTF-8 / Bytes / BigInt (aux=1): 0 RC children */
#define S1_AUX_BIGINT     1u  /* S1_KIND_STR aux tag for Perceus-RC arbitrary-precision int */
#define S1_KIND_ARR       1u  /* S1Arr header; aux bit 0 = elem_rc */
#define S1_KIND_ARR_LEAF  2u  /* S1ArrNode leaf (slots[0..used]); aux bit 0 = elem_rc */
#define S1_KIND_ARR_INNER 3u  /* S1ArrNode inner (8 child S1ArrNode* slots); aux bit 0 = elem_rc */
#define S1_KIND_MAP_NODE  4u  /* S1MapNode; aux bit 0 = key_rc, bit 1 = val_rc */
#define S1_KIND_BOX       5u  /* Struct/Tuple/Record/Env (nwords <= 48): aux = nwords, hi48 = ptr_mask */
#define S1_KIND_PAIR      6u  /* 2-word pair [w0, w1]; aux = rc mode (0..6), hi48 = tag if mode 6 */
#define S1_KIND_BOX_BIG   7u  /* Box with nwords > 48: aux = nwords, trailing uint64_t bitmap after payload */

#define S1_PAIR_NONE      0u
#define S1_PAIR_W0_RC     1u
#define S1_PAIR_W1_RC     2u
#define S1_PAIR_BOTH_RC   3u
#define S1_PAIR_TAG_ZERO  4u  /* w1 is RC iff w0 == 0 */
#define S1_PAIR_TAG_NZ    5u  /* w1 is RC iff w0 != 0 */
#define S1_PAIR_TAG_EQ    6u  /* w1 is RC iff w0 == (int64_t)hi48 */
#define S1_PAIR_TAG_IN    7u  /* w1 is RC iff w0 is in rodata tag list at hi48 */
#define S1_PAIR_TAG_NOTIN 8u  /* w1 is RC iff w0 is NOT in rodata tag list at hi48 */

/* 16-byte Perceus RC header directly preceding every heap and static `.rodata` payload. */
typedef struct S1RcHdr {
    uint64_t rc;
    uint64_t meta;
} S1RcHdr;

static inline uint64_t s1_meta_pack(uint32_t kind, uint32_t aux12, uint64_t hi48) {
    return ((uint64_t)(kind & 7u)) | (((uint64_t)(aux12 & 0xFFFu)) << 3) | (hi48 << 16);
}
static inline uint32_t s1_hdr_kind(const S1RcHdr *h) { return (uint32_t)(h->meta & 7u); }
static inline uint32_t s1_hdr_aux(const S1RcHdr *h) { return (uint32_t)((h->meta >> 3) & 0xFFFu); }
static inline uint64_t s1_hdr_hi48(const S1RcHdr *h) { return h->meta >> 16; }
static inline S1RcHdr *s1_hdr(void *p) { return ((S1RcHdr *)p) - 1; }
static inline const S1RcHdr *s1_chdr(const void *p) { return ((const S1RcHdr *)p) - 1; }
static inline int s1_is_unique(const void *p) {
    return p != NULL && s1_chdr(p)->rc == 1u;
}

static inline int s1_tag_in_list(int64_t tag, uint64_t list_ptr) {
    if (list_ptr == 0u) return 0;
    const int64_t *tbl = (const int64_t *)(uintptr_t)list_ptr;
    int64_t n = tbl[0];
    for (int64_t i = 0; i < n; ++i) {
        if (tbl[i + 1] == tag) return 1;
    }
    return 0;
}

static int64_t g_s1_live_objects = 0;
static int64_t g_s1_alloc_bytes = 0;
int64_t g_s1_bigint_active = 0;
static void **g_drop_stk = NULL;
static size_t g_drop_stk_cap = 0u;
static int g_atexit_reg = 0;

typedef struct S1BigInt {
    int32_t sign;
    uint32_t slot;
    uint32_t len;
    uint32_t limbs[];
} S1BigInt;

#define S1_BI_TAG_MASK 0xFFFFFFFFFF000000ULL
#define S1_BI_TAG_VAL  0x5A45444249000000ULL
#define S1_BI_SLOT_MAX 0x00FFFFFFu

static S1BigInt **g_bi_slots = NULL;
static size_t g_bi_slots_cap = 0u;
static uint32_t g_bi_next_slot = 1u;
static uint32_t *g_bi_free = NULL;
static size_t g_bi_free_len = 0u;
static size_t g_bi_free_cap = 0u;

static void s1_bi_unregister(S1BigInt *bi) {
    uint32_t sl = bi->slot;
    if (sl != 0u && (size_t)sl < g_bi_slots_cap && g_bi_slots[sl] == bi) {
        g_bi_slots[sl] = NULL;
        g_s1_bigint_active -= 1;
        if (g_bi_free_len == g_bi_free_cap) {
            size_t ncap = g_bi_free_cap == 0u ? 16u : g_bi_free_cap * 2u;
            uint32_t *nf = (uint32_t *)realloc(g_bi_free, ncap * sizeof(uint32_t));
            if (nf != NULL) { g_bi_free = nf; g_bi_free_cap = ncap; }
        }
        if (g_bi_free_len < g_bi_free_cap) g_bi_free[g_bi_free_len++] = sl;
    }
    bi->slot = 0u;
}

/* Forward declarations of container payload types needed by iterative drop. */
typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;
typedef struct S1ArrNode { int64_t slots[8]; int64_t used; } S1ArrNode;
typedef struct S1Arr {
    int64_t len;
    union {
        struct { uintptr_t rs; S1ArrNode *tail; } t;
        int64_t inl[2];
    } u;
} S1Arr;
typedef struct S1MapNode {
    int32_t size, height;
    int64_t key, val;
    struct S1MapNode *left, *right;
} S1MapNode;

static inline S1ArrNode *s1_arr_root(const S1Arr *a) { return (S1ArrNode *)(a->u.t.rs & ~(uintptr_t)7u); }

static void s1_rc_atexit(void) {
    free(g_drop_stk);
    g_drop_stk = NULL;
    g_drop_stk_cap = 0u;
    free(g_bi_slots);
    g_bi_slots = NULL;
    g_bi_slots_cap = 0u;
    free(g_bi_free);
    g_bi_free = NULL;
    g_bi_free_len = 0u;
    g_bi_free_cap = 0u;
    const char *v = getenv("ZED_S1_VERIFY_LIVE_ZERO");
    if (v != NULL && v[0] == '1' && g_s1_live_objects != 0) {
        fprintf(stderr, "zed-s1-rc: leak detected: g_s1_live_objects=%lld\n", (long long)g_s1_live_objects);
        _exit(86);
    }
}

static void *s1_rc_alloc_raw(size_t payload_bytes, uint64_t meta) {
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
    if (payload_bytes > SIZE_MAX - sizeof(S1RcHdr)) abort();
    S1RcHdr *h = (S1RcHdr *)malloc(sizeof(S1RcHdr) + payload_bytes);
    if (h == NULL) abort();
    h->rc = 1u;
    h->meta = meta;
    g_s1_live_objects += 1;
    g_s1_alloc_bytes += (int64_t)(sizeof(S1RcHdr) + payload_bytes);
    return (void *)(h + 1);
}

static inline void s1_rc_free_node(void *p) {
    g_s1_live_objects -= 1;
    free(s1_hdr(p));
}

int64_t s1_rc_live_objects(void) { return g_s1_live_objects; }

void s1_rc_dup(int64_t p_i64) {
    if (p_i64 == 0) return;
    S1RcHdr *h = s1_hdr((void *)(uintptr_t)p_i64);
    if (h->rc != S1_RC_IMMORTAL) h->rc += 1u;
}

static inline void s1_drop_push_child(
    int64_t child_i64,
    void **local_stk,
    size_t *sp,
    int *use_heap
) {
    if (child_i64 == 0) return;
    void *cp = (void *)(uintptr_t)child_i64;
    S1RcHdr *ch = s1_hdr(cp);
    if (ch->rc == S1_RC_IMMORTAL) return;
    if (--ch->rc > 0u) return;
    if (!*use_heap) {
        if (*sp < 64u) {
            local_stk[(*sp)++] = cp;
            return;
        }
        if (g_drop_stk_cap < 256u) {
            void **ns = (void **)realloc(g_drop_stk, 256u * sizeof(void *));
            if (ns == NULL) abort();
            g_drop_stk = ns;
            g_drop_stk_cap = 256u;
        }
        memcpy(g_drop_stk, local_stk, 64u * sizeof(void *));
        *use_heap = 1;
    }
    if (*sp == g_drop_stk_cap) {
        if (g_drop_stk_cap > SIZE_MAX / (2u * sizeof(void *))) abort();
        size_t ncap = g_drop_stk_cap * 2u;
        void **ns = (void **)realloc(g_drop_stk, ncap * sizeof(void *));
        if (ns == NULL) abort();
        g_drop_stk = ns;
        g_drop_stk_cap = ncap;
    }
    g_drop_stk[(*sp)++] = cp;
}

/* Iterative O(1)-C-stack Perceus drop; never overflows C stack on deep tries/maps/ASTs. */
static void s1_rc_drop_slow(void *root_p) {
    void *local_stk[64];
    size_t sp = 1u;
    int use_heap = 0;
    local_stk[0] = root_p;
    while (sp > 0u) {
        void *p = use_heap ? g_drop_stk[--sp] : local_stk[--sp];
        S1RcHdr *h = s1_hdr(p);
        uint32_t kind = s1_hdr_kind(h);
        uint32_t aux = s1_hdr_aux(h);
        if (kind == S1_KIND_STR) {
            if (aux == S1_AUX_BIGINT) s1_bi_unregister((S1BigInt *)p);
        } else if (kind == S1_KIND_ARR) {
            const S1Arr *a = (const S1Arr *)p;
            if (a->len <= 2) {
                if ((aux & 1u) != 0u) {
                    if (a->len >= 1) s1_drop_push_child(a->u.inl[0], local_stk, &sp, &use_heap);
                    if (a->len >= 2) s1_drop_push_child(a->u.inl[1], local_stk, &sp, &use_heap);
                }
            } else {
                s1_drop_push_child((int64_t)(uintptr_t)s1_arr_root(a), local_stk, &sp, &use_heap);
                s1_drop_push_child((int64_t)(uintptr_t)a->u.t.tail, local_stk, &sp, &use_heap);
            }
        } else if (kind == S1_KIND_ARR_LEAF) {
            if ((aux & 1u) != 0u) {
                const S1ArrNode *n = (const S1ArrNode *)p;
                int64_t lim = n->used;
                if (lim > 8) lim = 8;
                for (int64_t i = 0; i < lim; ++i) {
                    s1_drop_push_child(n->slots[i], local_stk, &sp, &use_heap);
                }
            }
        } else if (kind == S1_KIND_ARR_INNER) {
            const S1ArrNode *n = (const S1ArrNode *)p;
            for (int i = 0; i < 8; ++i) {
                if (n->slots[i] != 0) s1_drop_push_child(n->slots[i], local_stk, &sp, &use_heap);
            }
        } else if (kind == S1_KIND_MAP_NODE) {
            const S1MapNode *m = (const S1MapNode *)p;
            if ((aux & 1u) != 0u) s1_drop_push_child(m->key, local_stk, &sp, &use_heap);
            if ((aux & 2u) != 0u) s1_drop_push_child(m->val, local_stk, &sp, &use_heap);
            s1_drop_push_child((int64_t)(uintptr_t)m->left, local_stk, &sp, &use_heap);
            s1_drop_push_child((int64_t)(uintptr_t)m->right, local_stk, &sp, &use_heap);
        } else if (kind == S1_KIND_BOX) {
            uint64_t mask = s1_hdr_hi48(h);
            const int64_t *ws = (const int64_t *)p;
            uint32_t k = 0u;
            while (mask != 0u) {
                if ((mask & 1u) != 0u) s1_drop_push_child(ws[k], local_stk, &sp, &use_heap);
                mask >>= 1u;
                k += 1u;
            }
        } else if (kind == S1_KIND_PAIR) {
            const int64_t *ws = (const int64_t *)p;
            if (aux == S1_PAIR_W0_RC) {
                s1_drop_push_child(ws[0], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_W1_RC) {
                s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_BOTH_RC) {
                s1_drop_push_child(ws[0], local_stk, &sp, &use_heap);
                s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_TAG_ZERO) {
                if (ws[0] == 0) s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_TAG_NZ) {
                if (ws[0] != 0) s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_TAG_EQ) {
                if (ws[0] == (int64_t)s1_hdr_hi48(h)) s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_TAG_IN) {
                if (s1_tag_in_list(ws[0], s1_hdr_hi48(h))) s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            } else if (aux == S1_PAIR_TAG_NOTIN) {
                if (!s1_tag_in_list(ws[0], s1_hdr_hi48(h))) s1_drop_push_child(ws[1], local_stk, &sp, &use_heap);
            }
        } else if (kind == S1_KIND_BOX_BIG) {
            size_t nw = (size_t)s1_hdr_hi48(h);
            const int64_t *ws = (const int64_t *)p;
            const uint64_t *bm = (const uint64_t *)(ws + nw);
            for (size_t k = 0u; k < nw; ++k) {
                if (((bm[k >> 6] >> (k & 63u)) & 1u) != 0u) {
                    s1_drop_push_child(ws[k], local_stk, &sp, &use_heap);
                }
            }
        }
        s1_rc_free_node(p);
    }
}

void s1_rc_drop(int64_t p_i64) {
    if (p_i64 == 0) return;
    void *p = (void *)(uintptr_t)p_i64;
    S1RcHdr *h = s1_hdr(p);
    if (h->rc == S1_RC_IMMORTAL) return;
    if (--h->rc == 0u) s1_rc_drop_slow(p);
}

static inline int s1_tagged_is_rc(int64_t tag, int64_t mode_enc) {
    if (mode_enc == 0) return tag == 0;
    if (mode_enc == 1) return tag != 0;
    if (mode_enc >= 2) return tag == (mode_enc >> 2);
    return 0;
}

void s1_rc_dup_tagged(int64_t tag, int64_t pay, int64_t mode_enc) {
    if (s1_tagged_is_rc(tag, mode_enc)) s1_rc_dup(pay);
}

void s1_rc_drop_tagged(int64_t tag, int64_t pay, int64_t mode_enc) {
    if (s1_tagged_is_rc(tag, mode_enc)) s1_rc_drop(pay);
}

void s1_rc_dup_taglist(int64_t tag, int64_t pay, int64_t list_ptr, int64_t is_neg) {
    int hit = s1_tag_in_list(tag, (uint64_t)(uintptr_t)list_ptr);
    if (is_neg ? !hit : hit) s1_rc_dup(pay);
}

void s1_rc_drop_taglist(int64_t tag, int64_t pay, int64_t list_ptr, int64_t is_neg) {
    int hit = s1_tag_in_list(tag, (uint64_t)(uintptr_t)list_ptr);
    if (is_neg ? !hit : hit) s1_rc_drop(pay);
}

/* --- Box & Pair Allocation + `rc == 1` In-Place Reuse --- */
int64_t s1_box_alloc(int64_t nwords, int64_t ptr_mask48) {
    if (nwords <= 0) nwords = 1;
    if ((uint64_t)nwords > SIZE_MAX / 8u) abort();
    size_t nb = (size_t)nwords * 8u;
    uint64_t meta = s1_meta_pack(S1_KIND_BOX, (uint32_t)nwords, (uint64_t)ptr_mask48);
    void *p = s1_rc_alloc_raw(nb, meta);
    memset(p, 0, nb);
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_alloc_big(int64_t nwords, int64_t rodata_bm_ptr) {
    if (nwords <= 0) nwords = 1;
    if ((uint64_t)nwords > 0x0000FFFFFFFFFFFFULL || (uint64_t)nwords > SIZE_MAX / 16u) abort();
    size_t nw = (size_t)nwords;
    size_t bm_words = (nw + 63u) / 64u;
    size_t total = (nw + bm_words) * 8u;
    uint64_t meta = s1_meta_pack(S1_KIND_BOX_BIG, 0u, (uint64_t)nw);
    int64_t *p = (int64_t *)s1_rc_alloc_raw(total, meta);
    memset(p, 0, nw * 8u);
    if (rodata_bm_ptr != 0) {
        memcpy(p + nw, (const void *)(uintptr_t)rodata_bm_ptr, bm_words * 8u);
    } else {
        memset(p + nw, 0, bm_words * 8u);
    }
    return (int64_t)(uintptr_t)p;
}

int64_t zed_s1_alloc(int64_t nwords) { return s1_box_alloc(nwords, 0); }

int64_t s1_heap_alloc(int64_t nbytes) {
    if (nbytes <= 0) nbytes = 8;
    size_t nb = ((size_t)nbytes + 7u) & ~(size_t)7u;
    void *p = s1_rc_alloc_raw(nb, s1_meta_pack(S1_KIND_STR, 0u, 0u));
    memset(p, 0, nb);
    return (int64_t)(uintptr_t)p;
}

static inline int s1_box_slot_is_rc(const S1RcHdr *h, const int64_t *ws, uint32_t fpos) {
    uint32_t kind = s1_hdr_kind(h);
    if (kind == S1_KIND_BOX) {
        return fpos < 48u && (((s1_hdr_hi48(h) >> fpos) & 1u) != 0u);
    }
    if (kind == S1_KIND_BOX_BIG) {
        size_t nw = (size_t)s1_hdr_hi48(h);
        if ((size_t)fpos >= nw) return 0;
        const uint64_t *bm = (const uint64_t *)(ws + nw);
        return ((bm[fpos >> 6] >> (fpos & 63u)) & 1u) != 0u;
    }
    return 0;
}

/* Perceus `rc == 1` in-place struct/record `with` update.
 * Ownership: `src_ptr` OWNED, `val_w` OWNED; returns OWNED updated box. */
int64_t s1_box_set(int64_t src_ptr, int64_t nwords, int64_t fpos, int64_t val_w) {
    if (src_ptr == 0 || nwords <= 0) {
        if (src_ptr != 0) s1_rc_drop(src_ptr);
        int64_t dst = s1_box_alloc(nwords > 0 ? nwords : 1, 0);
        if (fpos >= 0 && fpos < (nwords > 0 ? nwords : 1)) {
            ((int64_t *)(uintptr_t)dst)[fpos] = val_w;
        }
        return dst;
    }
    if (fpos < 0 || fpos >= nwords) {
        return src_ptr;
    }
    int64_t *src = (int64_t *)(uintptr_t)src_ptr;
    S1RcHdr *h = s1_hdr(src);
    if (h->rc == 1u) {
        if (s1_box_slot_is_rc(h, src, (uint32_t)fpos)) {
            int64_t old = src[fpos];
            src[fpos] = val_w;
            s1_rc_drop(old);
        } else {
            src[fpos] = val_w;
        }
        return src_ptr;
    }
    uint32_t kind = s1_hdr_kind(h);
    size_t nw = (size_t)nwords;
    int64_t *dst = NULL;
    if (kind == S1_KIND_BOX_BIG) {
        size_t bm_words = (nw + 63u) / 64u;
        dst = (int64_t *)s1_rc_alloc_raw((nw + bm_words) * 8u, h->meta);
        memcpy(dst, src, (nw + bm_words) * 8u);
        const uint64_t *bm = (const uint64_t *)(dst + nw);
        for (uint32_t k = 0u; k < (uint32_t)nw; ++k) {
            if (k != (uint32_t)fpos && (((bm[k >> 6] >> (k & 63u)) & 1u) != 0u)) {
                s1_rc_dup(dst[k]);
            }
        }
    } else {
        dst = (int64_t *)s1_rc_alloc_raw(nw * 8u, h->meta);
        memcpy(dst, src, nw * 8u);
        uint64_t mask = s1_hdr_hi48(h);
        for (uint32_t k = 0u; mask != 0u; ++k, mask >>= 1u) {
            if (k != (uint32_t)fpos && (mask & 1u) != 0u) s1_rc_dup(dst[k]);
        }
    }
    dst[fpos] = val_w;
    s1_rc_drop(src_ptr);
    return (int64_t)(uintptr_t)dst;
}

int64_t s1_box_clone(int64_t src_ptr, int64_t nwords) {
    if (nwords <= 0) return s1_box_alloc(1, 0);
    if (src_ptr == 0) return s1_box_alloc(nwords, 0);
    int64_t *src = (int64_t *)(uintptr_t)src_ptr;
    const S1RcHdr *h = s1_chdr(src);
    size_t nw = (size_t)nwords;
    if (s1_hdr_kind(h) == S1_KIND_BOX_BIG) {
        size_t bm_words = (nw + 63u) / 64u;
        int64_t *dst = (int64_t *)s1_rc_alloc_raw((nw + bm_words) * 8u, h->meta);
        memcpy(dst, src, (nw + bm_words) * 8u);
        const uint64_t *bm = (const uint64_t *)(dst + nw);
        for (uint32_t k = 0u; k < (uint32_t)nw; ++k) {
            if (((bm[k >> 6] >> (k & 63u)) & 1u) != 0u) s1_rc_dup(dst[k]);
        }
        return (int64_t)(uintptr_t)dst;
    }
    int64_t *dst = (int64_t *)s1_rc_alloc_raw(nw * 8u, h->meta);
    memcpy(dst, src, nw * 8u);
    uint64_t mask = s1_hdr_hi48(h);
    for (uint32_t k = 0u; mask != 0u; ++k, mask >>= 1u) {
        if ((mask & 1u) != 0u) s1_rc_dup(dst[k]);
    }
    return (int64_t)(uintptr_t)dst;
}

/* Packed pair RC flags: low 4 bits = mode (0..6), bits 4..35 = tag if mode 6. */
int64_t s1_box_pair_rc(int64_t a, int64_t b, int64_t rc_enc) {
    uint32_t mode = (uint32_t)(rc_enc & 0xFu);
    uint64_t hi = (uint64_t)((uint64_t)rc_enc >> 4);
    uint64_t meta = s1_meta_pack(S1_KIND_PAIR, mode, hi);
    int64_t *p = (int64_t *)s1_rc_alloc_raw(16u, meta);
    p[0] = a;
    p[1] = b;
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_pair_taglist(int64_t a, int64_t b, int64_t list_ptr, int64_t is_neg) {
    uint32_t mode = is_neg ? S1_PAIR_TAG_NOTIN : S1_PAIR_TAG_IN;
    uint64_t meta = s1_meta_pack(S1_KIND_PAIR, mode, (uint64_t)(uintptr_t)list_ptr);
    int64_t *p = (int64_t *)s1_rc_alloc_raw(16u, meta);
    p[0] = a; p[1] = b;
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_pair(int64_t a, int64_t b) { return s1_box_pair_rc(a, b, S1_PAIR_NONE); }

/* --- 2. UTF-8 Strings & Bytes (exact `.rodata` inline layout with 16B immortal header) --- */
static const struct { S1RcHdr hdr; int64_t len; uint8_t bytes[8]; } g_empty_str_obj = {
    { S1_RC_IMMORTAL, S1_KIND_STR }, 0, {0}
};
#define g_empty_str_ptr ((const S1Str *)(const void *)&g_empty_str_obj.len)

static S1Str *s1_str_alloc(int64_t len) {
    if (len <= 0) return (S1Str *)(uintptr_t)g_empty_str_ptr;
    S1Str *s = (S1Str *)s1_rc_alloc_raw(sizeof(S1Str) + (size_t)len + 1u, s1_meta_pack(S1_KIND_STR, 0u, 0u));
    s->len = len;
    s->bytes[len] = 0u;
    return s;
}

static const S1Str *s1_as_str(int64_t p) {
    return p != 0 ? (const S1Str *)(uintptr_t)p : g_empty_str_ptr;
}

int64_t s1_bytes_empty(void) { return (int64_t)(uintptr_t)g_empty_str_ptr; }

int64_t s1_bytes_single(int64_t b) {
    S1Str *s = s1_str_alloc(1);
    s->bytes[0] = (uint8_t)(b & 0xFF);
    return (int64_t)(uintptr_t)s;
}

int64_t s1_str_concat(int64_t a_ptr, int64_t b_ptr) {
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    if (a->len == 0) { s1_rc_dup((int64_t)(uintptr_t)b); return (int64_t)(uintptr_t)b; }
    if (b->len == 0) { s1_rc_dup((int64_t)(uintptr_t)a); return (int64_t)(uintptr_t)a; }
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
    return w.tag == 0 ? w.val : (int64_t)(uintptr_t)g_empty_str_ptr;
}

int64_t s1_bytes_slice(int64_t s_ptr, int64_t lo, int64_t hi) {
    const S1Str *s = s1_as_str(s_ptr);
    if (lo < 0) lo = 0;
    if (hi > s->len) hi = s->len;
    if (lo >= hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (lo == 0 && hi == s->len) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    S1Str *out = s1_str_alloc(hi - lo);
    memcpy(out->bytes, s->bytes + lo, (size_t)(hi - lo));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_slice(int64_t s_ptr, int64_t lo, int64_t hi) {
    const S1Str *s = s1_as_str(s_ptr);
    if (lo < 0) lo = 0;
    if (hi <= lo || s->len == 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    int64_t off = 0, cur = 0, b_lo = -1, b_hi = s->len;
    while (off < s->len) {
        if (cur == lo) b_lo = off;
        if (cur == hi) { b_hi = off; break; }
        int64_t cw = s1_utf8_char_width(s->bytes[off]);
        if (off + cw > s->len) cw = s->len - off;
        off += cw;
        cur += 1;
    }
    if (b_lo < 0 || b_lo >= b_hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (b_lo == 0 && b_hi == s->len) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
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
    if (lo == 0 && hi == s->len) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    if (lo >= hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
    S1Str *out = s1_str_alloc(hi - lo);
    memcpy(out->bytes, s->bytes + lo, (size_t)(hi - lo));
    return (int64_t)(uintptr_t)out;
}

static inline int64_t s1_canon_f64_bits(double x) {
    if (x != x) return (int64_t)0x7FF8000000000000ULL;
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

int64_t s1_f64_to_bits(double x) { return s1_canon_f64_bits(x); }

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
    s1_rc_dup((int64_t)(uintptr_t)bs);
    S1Word w = {0, (int64_t)(uintptr_t)bs};
    return w;
}

int64_t s1_str_from_codepoint(int64_t cp) {
    if (cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return (int64_t)(uintptr_t)g_empty_str_ptr;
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

/* --- 3. Persistent 8-way Vector Trie (`[T]`, Perceus RC + `rc == 1` In-Place Reuse) --- */
static const struct { S1RcHdr hdr; S1Arr arr; } g_empty_arr_obj = {
    { S1_RC_IMMORTAL, S1_KIND_ARR }, { 0, {{0, NULL}} }
};
#define g_empty_arr_ptr (&g_empty_arr_obj.arr)

static inline int64_t s1_arr_shift(const S1Arr *a) { return (int64_t)((a->u.t.rs & (uintptr_t)7u) * 3u); }
static inline uintptr_t s1_pack_rs(S1ArrNode *root, int64_t shift) {
    if (shift < 0 || shift > 21) abort();
    return ((uintptr_t)root) | (uintptr_t)((shift / 3) & 7);
}
static inline uint32_t s1_arr_elem_rc(const S1Arr *a) { return s1_hdr_aux(s1_chdr(a)) & 1u; }
static inline int64_t s1_tail_off(int64_t len) { return len <= 0 ? 0 : (((len - 1) >> 3) << 3); }

static S1ArrNode *s1_leaf_alloc(uint32_t elem_rc) {
    S1ArrNode *n = (S1ArrNode *)s1_rc_alloc_raw(sizeof(S1ArrNode), s1_meta_pack(S1_KIND_ARR_LEAF, elem_rc & 1u, 0u));
    memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1ArrNode *s1_inner_alloc(uint32_t elem_rc) {
    S1ArrNode *n = (S1ArrNode *)s1_rc_alloc_raw(sizeof(S1ArrNode), s1_meta_pack(S1_KIND_ARR_INNER, elem_rc & 1u, 0u));
    memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1ArrNode *s1_leaf_clone_rc(const S1ArrNode *src, int64_t used, uint32_t elem_rc) {
    S1ArrNode *n = s1_leaf_alloc(elem_rc);
    if (src != NULL) {
        if (used > 8) used = 8;
        for (int64_t i = 0; i < used; ++i) {
            n->slots[i] = src->slots[i];
            if (elem_rc) s1_rc_dup(n->slots[i]);
        }
        n->used = used;
    }
    return n;
}

static S1ArrNode *s1_inner_clone_rc(const S1ArrNode *src, uint32_t elem_rc) {
    S1ArrNode *n = s1_inner_alloc(elem_rc);
    if (src != NULL) {
        for (int i = 0; i < 8; ++i) {
            n->slots[i] = src->slots[i];
            if (n->slots[i] != 0) s1_rc_dup(n->slots[i]);
        }
    }
    return n;
}

static S1Arr *s1_arr_alloc_tree(int64_t len, int64_t shift, S1ArrNode *root, S1ArrNode *tail, uint32_t elem_rc) {
    S1Arr *a = (S1Arr *)s1_rc_alloc_raw(sizeof(S1Arr), s1_meta_pack(S1_KIND_ARR, elem_rc & 1u, 0u));
    a->len = len;
    a->u.t.rs = s1_pack_rs(root, shift);
    a->u.t.tail = tail;
    return a;
}

static S1Arr *s1_arr_alloc_inl(int64_t len, int64_t v0, int64_t v1, uint32_t elem_rc) {
    S1Arr *a = (S1Arr *)s1_rc_alloc_raw(sizeof(S1Arr), s1_meta_pack(S1_KIND_ARR, elem_rc & 1u, 0u));
    a->len = len;
    a->u.inl[0] = v0;
    a->u.inl[1] = v1;
    return a;
}

static S1ArrNode *s1_new_path(int64_t level, S1ArrNode *leaf, uint32_t elem_rc) {
    S1ArrNode *cur = leaf;
    for (int64_t lv = 3; lv <= level; lv += 3) {
        S1ArrNode *p = s1_inner_alloc(elem_rc);
        p->slots[0] = (int64_t)(uintptr_t)cur;
        cur = p;
    }
    return cur;
}

/* Consumes owned `parent` (or NULL) and owned `leaf`; reuses `parent` in place when rc == 1. */
static S1ArrNode *s1_push_tail_owned(
    int64_t level,
    S1ArrNode *parent,
    int64_t toff,
    S1ArrNode *leaf,
    uint32_t elem_rc
) {
    int64_t sub = (toff >> level) & 7;
    S1ArrNode *ret = NULL;
    int reused = (parent != NULL && s1_is_unique(parent));
    if (reused) {
        ret = parent;
    } else {
        ret = s1_inner_clone_rc(parent, elem_rc);
        if (parent != NULL) s1_rc_drop((int64_t)(uintptr_t)parent);
    }
    if (level == 3) {
        if (ret->slots[sub] != 0) s1_rc_drop(ret->slots[sub]);
        ret->slots[sub] = (int64_t)(uintptr_t)leaf;
    } else {
        S1ArrNode *ch = (S1ArrNode *)(uintptr_t)ret->slots[sub];
        ret->slots[sub] = 0; /* transfer ownership of ch into recursive call */
        ret->slots[sub] = (int64_t)(uintptr_t)(ch ? s1_push_tail_owned(level - 3, ch, toff, leaf, elem_rc)
                                                  : s1_new_path(level - 3, leaf, elem_rc));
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

/* Consumes owned `node` and owned `val`; reuses `node` in place when rc == 1. */
static S1ArrNode *s1_do_assoc_owned(
    int64_t level,
    S1ArrNode *node,
    int64_t idx,
    int64_t val,
    uint32_t elem_rc
) {
    if (level == 0) {
        S1ArrNode *ret = NULL;
        if (s1_is_unique(node)) {
            ret = node;
            if (elem_rc) s1_rc_drop(ret->slots[idx & 7]);
        } else {
            ret = s1_leaf_clone_rc(node, node->used, elem_rc);
            if (elem_rc) s1_rc_drop(ret->slots[idx & 7]);
            s1_rc_drop((int64_t)(uintptr_t)node);
        }
        ret->slots[idx & 7] = val;
        return ret;
    }
    int64_t sub = (idx >> level) & 7;
    S1ArrNode *ret = NULL;
    if (s1_is_unique(node)) {
        ret = node;
    } else {
        ret = s1_inner_clone_rc(node, elem_rc);
        s1_rc_drop((int64_t)(uintptr_t)node);
    }
    S1ArrNode *ch = (S1ArrNode *)(uintptr_t)ret->slots[sub];
    ret->slots[sub] = 0;
    ret->slots[sub] = (int64_t)(uintptr_t)s1_do_assoc_owned(level - 3, ch, idx, val, elem_rc);
    return ret;
}

/* Consumes owned `node`; reuses in place when rc == 1. Drops the popped leaf slot only if `drop_leaf`. */
static S1ArrNode *s1_pop_tail_owned(int64_t level, S1ArrNode *node, int64_t idx, uint32_t elem_rc) {
    int64_t sub = (idx >> level) & 7;
    S1ArrNode *ret = NULL;
    if (s1_is_unique(node)) {
        ret = node;
    } else {
        ret = s1_inner_clone_rc(node, elem_rc);
        s1_rc_drop((int64_t)(uintptr_t)node);
    }
    if (level > 3) {
        S1ArrNode *ch = (S1ArrNode *)(uintptr_t)ret->slots[sub];
        ret->slots[sub] = 0;
        S1ArrNode *nc = s1_pop_tail_owned(level - 3, ch, idx, elem_rc);
        if (nc == NULL && sub == 0) {
            s1_rc_drop((int64_t)(uintptr_t)ret);
            return NULL;
        }
        ret->slots[sub] = (int64_t)(uintptr_t)nc;
        return ret;
    }
    /* At level == 3, slots[sub] was extracted as the new tail (caller already holds a ref to it). */
    s1_rc_drop(ret->slots[sub]);
    ret->slots[sub] = 0;
    if (sub == 0) {
        s1_rc_drop((int64_t)(uintptr_t)ret);
        return NULL;
    }
    return ret;
}

int64_t s1_arr_empty(void) { return (int64_t)(uintptr_t)g_empty_arr_ptr; }

/* Perceus `rc == 1` in-place array push.
 * Ownership: `a_ptr` OWNED, `val` OWNED; returns OWNED updated array. */
int64_t s1_arr_push_rc(int64_t a_ptr, int64_t val, int64_t elem_rc_i) {
    uint32_t elem_rc = (uint32_t)(elem_rc_i != 0 ? 1u : 0u);
    if (a_ptr == 0) a_ptr = s1_arr_empty();
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    int64_t len = a->len;
    if (len == 0) {
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_inl(1, val, 0, elem_rc);
    }
    if (elem_rc == 0u) elem_rc = s1_arr_elem_rc(a);
    int uniq = s1_is_unique(a);
    if (len == 1) {
        if (uniq) {
            a->len = 2; a->u.inl[1] = val;
            return a_ptr;
        }
        int64_t v0 = a->u.inl[0];
        if (elem_rc) s1_rc_dup(v0);
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_inl(2, v0, val, elem_rc);
    }
    if (len == 2) {
        S1ArrNode *nt = s1_leaf_alloc(elem_rc);
        nt->slots[0] = a->u.inl[0]; nt->slots[1] = a->u.inl[1]; nt->slots[2] = val; nt->used = 3;
        if (uniq) {
            a->len = 3; a->u.t.rs = 0; a->u.t.tail = nt;
            return a_ptr;
        }
        if (elem_rc) { s1_rc_dup(nt->slots[0]); s1_rc_dup(nt->slots[1]); }
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(3, 0, NULL, nt, elem_rc);
    }
    int64_t toff = s1_tail_off(len);
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    S1ArrNode *old_tail = a->u.t.tail;
    if (len - toff < 8) {
        int64_t slot = len - toff;
        S1ArrNode *nt = NULL;
        if (uniq && s1_is_unique(old_tail) && old_tail->used == slot) {
            nt = old_tail;
            nt->slots[slot] = val;
            nt->used = slot + 1;
            a->len = len + 1;
            return a_ptr;
        }
        nt = s1_leaf_clone_rc(old_tail, slot, elem_rc);
        nt->slots[slot] = val;
        nt->used = slot + 1;
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)old_tail);
            a->len = len + 1; a->u.t.tail = nt;
            return a_ptr;
        }
        if (root != NULL) s1_rc_dup((int64_t)(uintptr_t)root);
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, shift, root, nt, elem_rc);
    }
    S1ArrNode *nt = s1_leaf_alloc(elem_rc);
    nt->slots[0] = val; nt->used = 1;
    S1ArrNode *moved_tail = old_tail;
    S1ArrNode *moved_root = root;
    if (!uniq) {
        s1_rc_dup((int64_t)(uintptr_t)moved_tail);
        if (moved_root != NULL) s1_rc_dup((int64_t)(uintptr_t)moved_root);
        s1_rc_drop(a_ptr);
    } else {
        a->u.t.rs = 0; a->u.t.tail = NULL;
    }
    if (moved_root == NULL) {
        if (uniq) {
            a->len = len + 1; a->u.t.rs = s1_pack_rs(moved_tail, 0); a->u.t.tail = nt;
            return a_ptr;
        }
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, 0, moved_tail, nt, elem_rc);
    }
    int64_t nshift = shift;
    S1ArrNode *nroot;
    if ((toff >> 3) >= ((int64_t)1 << nshift)) {
        nroot = s1_inner_alloc(elem_rc);
        nroot->slots[0] = (int64_t)(uintptr_t)moved_root;
        nroot->slots[1] = (int64_t)(uintptr_t)s1_new_path(nshift, moved_tail, elem_rc);
        nshift += 3;
    } else {
        nroot = s1_push_tail_owned(nshift, moved_root, toff, moved_tail, elem_rc);
    }
    if (uniq) {
        a->len = len + 1; a->u.t.rs = s1_pack_rs(nroot, nshift); a->u.t.tail = nt;
        return a_ptr;
    }
    return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, nshift, nroot, nt, elem_rc);
}

int64_t zed_s1_arr_push(int64_t a_ptr, int64_t val) {
    uint32_t erc = (a_ptr != 0) ? s1_arr_elem_rc((const S1Arr *)(uintptr_t)a_ptr) : 0u;
    return s1_arr_push_rc(a_ptr, val, (int64_t)erc);
}

int64_t s1_arr_from_words_rc(int64_t buf_ptr, int64_t len, int64_t elem_rc) {
    if (len <= 0) { s1_rc_drop(buf_ptr); return s1_arr_empty(); }
    const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < len; ++i) {
        out = s1_arr_push_rc(out, ws[i], elem_rc);
    }
    s1_rc_drop(buf_ptr);
    return out;
}

int64_t s1_arr_from_words(int64_t buf_ptr, int64_t len) {
    return s1_arr_from_words_rc(buf_ptr, len, 0);
}

int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    int64_t v = s1_arr_at(a, idx);
    if (s1_arr_elem_rc(a)) s1_rc_dup(v);
    return v;
}

S1Word s1_arr_get_checked(int64_t a_ptr, int64_t idx, int64_t oob_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    if (idx < 0 || idx >= a->len) { S1Word w = {oob_tag, 0}; return w; }
    int64_t v = s1_arr_at(a, idx);
    if (s1_arr_elem_rc(a)) s1_rc_dup(v);
    S1Word w = {0, v};
    return w;
}

/* Perceus `rc == 1` in-place array set.
 * Ownership: `a_ptr` OWNED, `val` OWNED; returns OWNED updated array or OOB. */
S1Word s1_arr_set_checked_rc(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag, int64_t elem_rc_i) {
    if (a_ptr == 0) a_ptr = s1_arr_empty();
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    uint32_t elem_rc = (elem_rc_i != 0 || s1_arr_elem_rc(a)) ? 1u : 0u;
    if (idx < 0 || idx >= a->len) {
        s1_rc_drop(a_ptr);
        if (elem_rc) s1_rc_drop(val);
        S1Word w = {oob_tag, 0};
        return w;
    }
    if (s1_arr_at(a, idx) == val) {
        if (elem_rc) s1_rc_drop(val);
        S1Word w = {0, a_ptr};
        return w;
    }
    int uniq = s1_is_unique(a);
    if (a->len <= 2) {
        if (uniq) {
            if (elem_rc) s1_rc_drop(a->u.inl[idx]);
            a->u.inl[idx] = val;
            S1Word w = {0, a_ptr};
            return w;
        }
        int64_t v0 = idx == 0 ? val : a->u.inl[0];
        int64_t v1 = idx == 1 ? val : a->u.inl[1];
        if (elem_rc) {
            if (idx != 0 && a->len >= 1) s1_rc_dup(v0);
            if (idx != 1 && a->len >= 2) s1_rc_dup(v1);
        }
        s1_rc_drop(a_ptr);
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_inl(a->len, v0, v1, elem_rc)};
        return w;
    }
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    int64_t toff = s1_tail_off(a->len);
    if (idx >= toff) {
        S1ArrNode *old_tail = a->u.t.tail;
        if (uniq && s1_is_unique(old_tail)) {
            if (elem_rc) s1_rc_drop(old_tail->slots[idx & 7]);
            old_tail->slots[idx & 7] = val;
            S1Word w = {0, a_ptr};
            return w;
        }
        int64_t tlen = a->len - toff;
        S1ArrNode *nt = s1_leaf_clone_rc(old_tail, tlen, elem_rc);
        if (elem_rc) s1_rc_drop(nt->slots[idx & 7]);
        nt->slots[idx & 7] = val;
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)old_tail);
            a->u.t.tail = nt;
            S1Word w = {0, a_ptr};
            return w;
        }
        if (root != NULL) s1_rc_dup((int64_t)(uintptr_t)root);
        s1_rc_drop(a_ptr);
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_tree(a->len, shift, root, nt, elem_rc)};
        return w;
    }
    S1ArrNode *moved_root = root;
    S1ArrNode *old_tail = a->u.t.tail;
    int64_t len = a->len;
    if (!uniq) {
        s1_rc_dup((int64_t)(uintptr_t)moved_root);
        s1_rc_dup((int64_t)(uintptr_t)old_tail);
        s1_rc_drop(a_ptr);
    } else {
        a->u.t.rs = 0;
    }
    S1ArrNode *nr = s1_do_assoc_owned(shift, moved_root, idx, val, elem_rc);
    if (uniq) {
        a->u.t.rs = s1_pack_rs(nr, shift);
        S1Word w = {0, a_ptr};
        return w;
    }
    S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_tree(len, shift, nr, old_tail, elem_rc)};
    return w;
}

/* Perceus `rc == 1` in-place array pop.
 * Ownership: `a_ptr` OWNED; returns OWNED pair `(new_arr, last_elem)` or `empty_tag`. */

S1Word s1_arr_set_checked(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag) {
    return s1_arr_set_checked_rc(a_ptr, idx, val, oob_tag, 0);
}

S1Word s1_arr_pop_checked(int64_t a_ptr, int64_t empty_tag) {
    if (a_ptr == 0) a_ptr = s1_arr_empty();
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    uint32_t elem_rc = s1_arr_elem_rc(a);
    int64_t pair_mode = elem_rc ? (int64_t)S1_PAIR_BOTH_RC : (int64_t)S1_PAIR_W0_RC;
    if (a->len <= 0) {
        s1_rc_drop(a_ptr);
        S1Word w = {empty_tag, 0};
        return w;
    }
    int uniq = s1_is_unique(a);
    if (a->len == 1) {
        int64_t last = a->u.inl[0];
        if (uniq) {
            a->len = 0; a->u.inl[0] = 0;
            s1_rc_drop(a_ptr);
        } else {
            if (elem_rc) s1_rc_dup(last);
            s1_rc_drop(a_ptr);
        }
        S1Word w = {0, s1_box_pair_rc(s1_arr_empty(), last, pair_mode)};
        return w;
    }
    if (a->len == 2) {
        int64_t last = a->u.inl[1];
        if (uniq) {
            a->len = 1; a->u.inl[1] = 0;
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        int64_t v0 = a->u.inl[0];
        if (elem_rc) { s1_rc_dup(v0); s1_rc_dup(last); }
        s1_rc_drop(a_ptr);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_inl(1, v0, 0, elem_rc), last, pair_mode)};
        return w;
    }
    if (a->len == 3) {
        S1ArrNode *tl = a->u.t.tail;
        int64_t v0 = tl->slots[0], v1 = tl->slots[1], last = tl->slots[2];
        if (elem_rc) { s1_rc_dup(v0); s1_rc_dup(v1); s1_rc_dup(last); }
        s1_rc_drop(a_ptr);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_inl(2, v0, v1, elem_rc), last, pair_mode)};
        return w;
    }
    int64_t nlen = a->len - 1;
    int64_t toff = s1_tail_off(a->len);
    S1ArrNode *old_tail = a->u.t.tail;
    int64_t last = old_tail->slots[nlen & 7];
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    if (nlen > toff) {
        if (uniq && s1_is_unique(old_tail)) {
            old_tail->slots[nlen & 7] = 0;
            old_tail->used = nlen - toff;
            a->len = nlen;
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        if (elem_rc) s1_rc_dup(last);
        S1ArrNode *nt = s1_leaf_clone_rc(old_tail, nlen - toff, elem_rc);
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)old_tail);
            a->len = nlen; a->u.t.tail = nt;
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        if (root != NULL) s1_rc_dup((int64_t)(uintptr_t)root);
        s1_rc_drop(a_ptr);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_tree(nlen, shift, root, nt, elem_rc), last, pair_mode)};
        return w;
    }
    if (elem_rc) s1_rc_dup(last);
    S1ArrNode *nt = s1_leaf_for(a, nlen - 1);
    s1_rc_dup((int64_t)(uintptr_t)nt);
    int64_t nshift = shift;
    S1ArrNode *moved_root = root;
    if (!uniq) {
        if (moved_root != NULL) s1_rc_dup((int64_t)(uintptr_t)moved_root);
        s1_rc_drop(a_ptr);
    } else {
        s1_rc_drop((int64_t)(uintptr_t)old_tail);
        a->u.t.rs = 0; a->u.t.tail = NULL;
    }
    S1ArrNode *nroot = NULL;
    if (nshift == 0) {
        if (moved_root != NULL) s1_rc_drop((int64_t)(uintptr_t)moved_root);
        nroot = NULL;
    } else {
        nroot = s1_pop_tail_owned(nshift, moved_root, nlen - 1, elem_rc);
    }
    if (nroot != NULL && nshift > 0 && nroot->slots[1] == 0) {
        S1ArrNode *child0 = (S1ArrNode *)(uintptr_t)nroot->slots[0];
        if (s1_is_unique(nroot)) {
            nroot->slots[0] = 0;
            s1_rc_drop((int64_t)(uintptr_t)nroot);
        } else {
            s1_rc_dup((int64_t)(uintptr_t)child0);
            s1_rc_drop((int64_t)(uintptr_t)nroot);
        }
        nroot = child0;
        nshift -= 3;
    }
    if (uniq) {
        a->len = nlen; a->u.t.rs = s1_pack_rs(nroot, nshift); a->u.t.tail = nt;
        S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
        return w;
    }
    S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_tree(nlen, nshift, nroot, nt, elem_rc), last, pair_mode)};
    return w;
}

int64_t s1_arr_slice(int64_t a_ptr, int64_t lo, int64_t hi) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    if (lo < 0) lo = 0;
    if (hi > a->len) hi = a->len;
    if (lo >= hi) return s1_arr_empty();
    if (lo == 0 && hi == a->len) {
        s1_rc_dup((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)a;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = lo; i < hi; ++i) {
        int64_t v = s1_arr_at(a, i);
        if (erc) s1_rc_dup(v);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

int64_t s1_arr_concat(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    if (b->len == 0) {
        int64_t r = a_ptr != 0 ? a_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    if (a->len == 0) {
        s1_rc_dup((int64_t)(uintptr_t)b);
        return (int64_t)(uintptr_t)b;
    }
    uint32_t erc = s1_arr_elem_rc(a) | s1_arr_elem_rc(b);
    int64_t out = (int64_t)(uintptr_t)a;
    s1_rc_dup(out);
    for (int64_t i = 0; i < b->len; ++i) {
        int64_t v = s1_arr_at(b, i);
        if (erc) s1_rc_dup(v);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

int64_t s1_arr_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 1;
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    if (a->len != b->len) return 0;
    uint32_t erc = s1_arr_elem_rc(a) | s1_arr_elem_rc(b);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t va = s1_arr_at(a, i), vb = s1_arr_at(b, i);
        if (va == vb) continue;
        if (erc && va != 0 && vb != 0) {
            uint32_t ka = s1_hdr_kind(s1_hdr((void *)(uintptr_t)va));
            uint32_t kb = s1_hdr_kind(s1_hdr((void *)(uintptr_t)vb));
            if (ka == S1_KIND_STR && kb == S1_KIND_STR) {
                if (s1_str_eq(va, vb)) continue;
            } else if (ka == S1_KIND_ARR && kb == S1_KIND_ARR) {
                if (s1_arr_eq(va, vb)) continue;
            }
        }
        return 0;
    }
    return 1;
}

int64_t s1_str_split(int64_t s_ptr, int64_t sep_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *sep = s1_as_str(sep_ptr);
    int64_t out = s1_arr_empty();
    if (sep->len == 0) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return s1_arr_push_rc(out, (int64_t)(uintptr_t)s, 1);
    }
    int64_t start = 0, i = 0;
    while (i + sep->len <= s->len) {
        if (memcmp(s->bytes + i, sep->bytes, (size_t)sep->len) == 0) {
            out = s1_arr_push_rc(out, s1_bytes_slice((int64_t)(uintptr_t)s, start, i), 1);
            i += sep->len; start = i;
        } else { i += 1; }
    }
    return s1_arr_push_rc(out, s1_bytes_slice((int64_t)(uintptr_t)s, start, s->len), 1);
}

/* --- 4. Persistent AVL Tree (`Map` and `Set`, Perceus RC + `rc == 1` In-Place Reuse) --- */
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
static inline uint32_t s1_m_flags(const S1MapNode *n) { return n ? (s1_hdr_aux(s1_chdr(n)) & 3u) : 0u; }

static inline void s1_m_fix(S1MapNode *n) {
    int64_t hl = s1_m_h(n->left), hr = s1_m_h(n->right);
    n->size = (int32_t)(1 + s1_m_sz(n->left) + s1_m_sz(n->right));
    n->height = (int32_t)(1 + (hl > hr ? hl : hr));
}

/* Takes ownership of `k`, `v`, `l`, `r`. */
static S1MapNode *s1_m_make(int64_t k, int64_t v, S1MapNode *l, S1MapNode *r, uint32_t kv_rc) {
    S1MapNode *n = (S1MapNode *)s1_rc_alloc_raw(sizeof(S1MapNode), s1_meta_pack(S1_KIND_MAP_NODE, kv_rc & 3u, 0u));
    n->key = k; n->val = v; n->left = l; n->right = r;
    s1_m_fix(n);
    return n;
}

/* Returns a unique (rc == 1) copy of `n`, consuming owned `n`. */
static S1MapNode *s1_m_ensure_unique(S1MapNode *n, uint32_t kv_rc) {
    if (s1_is_unique(n)) return n;
    if ((kv_rc & 1u) != 0u) s1_rc_dup(n->key);
    if ((kv_rc & 2u) != 0u) s1_rc_dup(n->val);
    if (n->left != NULL) s1_rc_dup((int64_t)(uintptr_t)n->left);
    if (n->right != NULL) s1_rc_dup((int64_t)(uintptr_t)n->right);
    S1MapNode *c = s1_m_make(n->key, n->val, n->left, n->right, kv_rc);
    s1_rc_drop((int64_t)(uintptr_t)n);
    return c;
}

/* Consumes unique `y` (rc == 1); rotates right in place if `y->left` is unique, else clones `y->left`. */
static S1MapNode *s1_m_rot_r_owned(S1MapNode *y, uint32_t kv_rc) {
    S1MapNode *x = s1_m_ensure_unique(y->left, kv_rc);
    y->left = x->right;
    x->right = y;
    s1_m_fix(y);
    s1_m_fix(x);
    return x;
}

static S1MapNode *s1_m_rot_l_owned(S1MapNode *x, uint32_t kv_rc) {
    S1MapNode *y = s1_m_ensure_unique(x->right, kv_rc);
    x->right = y->left;
    y->left = x;
    s1_m_fix(x);
    s1_m_fix(y);
    return y;
}

/* Rebalances unique `n` (rc == 1) in place. */
static S1MapNode *s1_m_balance_owned(S1MapNode *n, uint32_t kv_rc) {
    s1_m_fix(n);
    int64_t bf = s1_m_h(n->left) - s1_m_h(n->right);
    if (bf > 1) {
        if (s1_m_h(n->left->right) > s1_m_h(n->left->left)) {
            n->left = s1_m_rot_l_owned(s1_m_ensure_unique(n->left, kv_rc), kv_rc);
        }
        return s1_m_rot_r_owned(n, kv_rc);
    }
    if (bf < -1) {
        if (s1_m_h(n->right->left) > s1_m_h(n->right->right)) {
            n->right = s1_m_rot_r_owned(s1_m_ensure_unique(n->right, kv_rc), kv_rc);
        }
        return s1_m_rot_l_owned(n, kv_rc);
    }
    return n;
}

/* Consumes owned `n`, owned `k`, owned `v`; reuses `rc == 1` nodes in place! */
static S1MapNode *s1_m_insert_owned(S1MapNode *n, int64_t k, int64_t v, int64_t kkind, uint32_t kv_rc) {
    if (n == NULL) return s1_m_make(k, v, NULL, NULL, kv_rc);
    int c = s1_key_cmp(k, n->key, kkind);
    if (c == 0) {
        if (n->val == v) {
            if ((kv_rc & 1u) != 0u) s1_rc_drop(k);
            if ((kv_rc & 2u) != 0u) s1_rc_drop(v);
            return n;
        }
        S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
        if ((kv_rc & 1u) != 0u) s1_rc_drop(k);
        if ((kv_rc & 2u) != 0u) s1_rc_drop(u->val);
        u->val = v;
        return u;
    }
    S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
    if (c < 0) {
        u->left = s1_m_insert_owned(u->left, k, v, kkind, kv_rc);
    } else {
        u->right = s1_m_insert_owned(u->right, k, v, kkind, kv_rc);
    }
    return s1_m_balance_owned(u, kv_rc);
}

/* Consumes owned `n`; extracts owned min key/val into `*out_k`, `*out_v`. */
static S1MapNode *s1_m_pop_min_owned(S1MapNode *n, int64_t *out_k, int64_t *out_v, uint32_t kv_rc) {
    S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
    if (u->left == NULL) {
        *out_k = u->key;
        *out_v = u->val;
        S1MapNode *r = u->right;
        u->key = 0; u->val = 0; u->right = NULL;
        s1_rc_free_node(u);
        return r;
    }
    u->left = s1_m_pop_min_owned(u->left, out_k, out_v, kv_rc);
    return s1_m_balance_owned(u, kv_rc);
}

/* Consumes owned `n`; `k` is BORROWED. Reuses `rc == 1` nodes in place! */
static S1MapNode *s1_m_remove_owned(S1MapNode *n, int64_t k, int64_t kkind, uint32_t kv_rc) {
    if (n == NULL) return NULL;
    int c = s1_key_cmp(k, n->key, kkind);
    if (c < 0) {
        if (n->left == NULL) return n;
        S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
        u->left = s1_m_remove_owned(u->left, k, kkind, kv_rc);
        return s1_m_balance_owned(u, kv_rc);
    }
    if (c > 0) {
        if (n->right == NULL) return n;
        S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
        u->right = s1_m_remove_owned(u->right, k, kkind, kv_rc);
        return s1_m_balance_owned(u, kv_rc);
    }
    S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
    if ((kv_rc & 1u) != 0u) s1_rc_drop(u->key);
    if ((kv_rc & 2u) != 0u) s1_rc_drop(u->val);
    if (u->left == NULL) {
        S1MapNode *r = u->right;
        s1_rc_free_node(u);
        return r;
    }
    if (u->right == NULL) {
        S1MapNode *l = u->left;
        s1_rc_free_node(u);
        return l;
    }
    int64_t sk = 0, sv = 0;
    u->right = s1_m_pop_min_owned(u->right, &sk, &sv, kv_rc);
    u->key = sk;
    u->val = sv;
    return s1_m_balance_owned(u, kv_rc);
}

int64_t s1_map_len(int64_t m_ptr) { return s1_m_sz((const S1MapNode *)(uintptr_t)m_ptr); }

int64_t s1_map_set_rc(int64_t m_ptr, int64_t k, int64_t v, int64_t kkind, int64_t kv_rc_i) {
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    uint32_t kv_rc = (uint32_t)(kv_rc_i & 3);
    if (kv_rc == 0u && m != NULL) kv_rc = s1_m_flags(m);
    return (int64_t)(uintptr_t)s1_m_insert_owned(m, k, v, kkind, kv_rc);
}

int64_t s1_map_set(int64_t m_ptr, int64_t k, int64_t v, int64_t kkind) {
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    uint32_t kv_rc = m != NULL ? s1_m_flags(m) : (kkind != 0 ? 1u : 0u);
    return s1_map_set_rc(m_ptr, k, v, kkind, (int64_t)kv_rc);
}

int64_t s1_map_remove(int64_t m_ptr, int64_t k, int64_t kkind) {
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    if (m == NULL) return 0;
    return (int64_t)(uintptr_t)s1_m_remove_owned(m, k, kkind, s1_m_flags(m));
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
        if (c == 0) {
            if ((s1_m_flags(cur) & 2u) != 0u) s1_rc_dup(cur->val);
            S1Word w = {0, cur->val};
            return w;
        }
        cur = c < 0 ? cur->left : cur->right;
    }
    S1Word w = {nf_tag, 0};
    return w;
}

/* --- 5. CLI Arguments & POSIX Stdio / Filesystem I/O --- */
static int g_argc = 0;
static char **g_argv = NULL;
void s1_init_argv(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
}

int64_t s1_argv_get(void) {
    int64_t arr = s1_arr_empty();
    for (int i = 0; i < g_argc; ++i) {
        const char *arg = g_argv[i] ? g_argv[i] : "";
        size_t len = strlen(arg);
        S1Str *s = s1_str_alloc((int64_t)len);
        if (len > 0u) memcpy(s->bytes, arg, len);
        arr = s1_arr_push_rc(arr, (int64_t)(uintptr_t)s, 1);
    }
    return arr;
}

static int64_t s1_write_fd(int fd, int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    int64_t off = 0;
    while (off < s->len) {
        ssize_t n = write(fd, s->bytes + off, (size_t)(s->len - off));
        if (n < 0) { if (errno == EINTR) continue; return -1; }
        if (n == 0) return -1;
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
        if (n < 0) { if (errno == EINTR) continue; free(buf); close(fd); S1Word w = {io_tag, 0}; return w; }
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

/* --- 6. Full-Surface Runtime Helpers (stdin, case, pow, join, bytes, contains, clock) --- */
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
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const S1Str *sep = s1_as_str(sep_ptr);
    if (a->len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    int64_t total = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *el = s1_as_str(s1_arr_at(a, i));
        total += el->len;
        if (i + 1 < a->len) total += sep->len;
    }
    S1Str *out = s1_str_alloc(total);
    int64_t pos = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *el = s1_as_str(s1_arr_at(a, i));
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
        if (n < 0) { if (errno == EINTR) continue; break; }
        if (n == 0) break;
        len += (size_t)n;
    }
    int64_t acc = s1_arr_empty();
    size_t start = 0;
    for (size_t i = 0; i < len; ++i) {
        if (buf[i] == '\n') {
            size_t end = (i > start && buf[i - 1] == '\r') ? (i - 1) : i;
            S1Str *line = s1_str_alloc((int64_t)(end - start));
            if (end > start) memcpy(line->bytes, buf + start, end - start);
            acc = s1_arr_push_rc(acc, (int64_t)(uintptr_t)line, 1);
            start = i + 1;
        }
    }
    if (start < len) {
        S1Str *line = s1_str_alloc((int64_t)(len - start));
        memcpy(line->bytes, buf + start, len - start);
        acc = s1_arr_push_rc(acc, (int64_t)(uintptr_t)line, 1);
    }
    free(buf);
    return acc;
}

/* --- 6b. Exact Arbitrary-Precision Perceus-RC BigInt (Zero GC) --- */
static inline S1BigInt *s1_bi_lookup(int64_t v) {
    if (g_s1_bigint_active == 0) return NULL;
    uint64_t u = (uint64_t)v;
    if ((u & S1_BI_TAG_MASK) != S1_BI_TAG_VAL) return NULL;
    uint32_t sl = (uint32_t)(u & S1_BI_SLOT_MAX);
    if (sl == 0u || (size_t)sl >= g_bi_slots_cap) return NULL;
    return g_bi_slots[sl];
}

void s1_int_dup(int64_t v) {
    if (g_s1_bigint_active == 0) return;
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) s1_rc_dup((int64_t)(uintptr_t)bi);
}

void s1_int_drop(int64_t v) {
    if (g_s1_bigint_active == 0) return;
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) s1_rc_drop((int64_t)(uintptr_t)bi);
}

static int64_t s1_bi_from_mag(int32_t sign, const uint32_t *limbs, uint32_t len) {
    while (len > 0u && limbs[len - 1u] == 0u) len -= 1u;
    if (len == 0u) return 0;
    if (len <= 2u) {
        uint64_t mag = (uint64_t)limbs[0] | (len == 2u ? ((uint64_t)limbs[1] << 32) : 0ULL);
        if (sign > 0 && mag <= (uint64_t)INT64_MAX) return (int64_t)mag;
        if (sign < 0 && mag <= ((uint64_t)INT64_MAX + 1ULL)) return (int64_t)(0ULL - mag);
    }
    uint32_t sl = 0u;
    if (g_bi_free_len > 0u) {
        sl = g_bi_free[--g_bi_free_len];
    } else {
        if (g_bi_next_slot > S1_BI_SLOT_MAX) abort();
        sl = g_bi_next_slot++;
    }
    if ((size_t)sl >= g_bi_slots_cap) {
        size_t ncap = g_bi_slots_cap == 0u ? 32u : g_bi_slots_cap * 2u;
        while (ncap <= (size_t)sl) ncap *= 2u;
        S1BigInt **ns = (S1BigInt **)realloc(g_bi_slots, ncap * sizeof(S1BigInt *));
        if (ns == NULL) abort();
        memset(ns + g_bi_slots_cap, 0, (ncap - g_bi_slots_cap) * sizeof(S1BigInt *));
        g_bi_slots = ns;
        g_bi_slots_cap = ncap;
    }
    S1BigInt *bi = (S1BigInt *)s1_rc_alloc_raw(
        sizeof(S1BigInt) + (size_t)len * sizeof(uint32_t),
        s1_meta_pack(S1_KIND_STR, S1_AUX_BIGINT, 0u)
    );
    bi->sign = sign;
    bi->slot = sl;
    bi->len = len;
    memcpy(bi->limbs, limbs, (size_t)len * sizeof(uint32_t));
    g_bi_slots[sl] = bi;
    g_s1_bigint_active += 1;
    return (int64_t)(S1_BI_TAG_VAL | (uint64_t)sl);
}

typedef struct S1BiView {
    int32_t sign;
    uint32_t len;
    const uint32_t *limbs;
    uint32_t tmp[2];
} S1BiView;

static void s1_bi_view(int64_t v, S1BiView *out) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) {
        out->sign = bi->sign;
        out->len = bi->len;
        out->limbs = bi->limbs;
        return;
    }
    if (v == 0) {
        out->sign = 0;
        out->len = 0u;
        out->limbs = out->tmp;
        return;
    }
    uint64_t mag = v < 0 ? (0ULL - (uint64_t)v) : (uint64_t)v;
    out->sign = v < 0 ? -1 : 1;
    out->tmp[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
    out->tmp[1] = (uint32_t)(mag >> 32);
    out->len = out->tmp[1] != 0u ? 2u : 1u;
    out->limbs = out->tmp;
}

static int s1_bi_ucmp(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen) {
    while (alen > 0u && a[alen - 1u] == 0u) alen -= 1u;
    while (blen > 0u && b[blen - 1u] == 0u) blen -= 1u;
    if (alen != blen) return alen < blen ? -1 : 1;
    for (uint32_t i = alen; i > 0u; --i) {
        uint32_t av = a[i - 1u], bv = b[i - 1u];
        if (av != bv) return av < bv ? -1 : 1;
    }
    return 0;
}

static uint32_t s1_bi_uadd(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen, uint32_t *out) {
    uint32_t n = alen > blen ? alen : blen;
    uint64_t carry = 0ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        uint64_t sum = carry + (i < alen ? (uint64_t)a[i] : 0ULL) + (i < blen ? (uint64_t)b[i] : 0ULL);
        out[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
        carry = sum >> 32;
    }
    if (carry != 0ULL) out[n++] = (uint32_t)carry;
    return n;
}

static uint32_t s1_bi_usub(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen, uint32_t *out) {
    uint64_t borrow = 0ULL;
    for (uint32_t i = 0u; i < alen; ++i) {
        uint64_t av = (uint64_t)a[i];
        uint64_t bv = (i < blen ? (uint64_t)b[i] : 0ULL) + borrow;
        if (av >= bv) {
            out[i] = (uint32_t)(av - bv);
            borrow = 0ULL;
        } else {
            out[i] = (uint32_t)(((1ULL << 32) + av) - bv);
            borrow = 1ULL;
        }
    }
    uint32_t n = alen;
    while (n > 0u && out[n - 1u] == 0u) n -= 1u;
    return n;
}

static int64_t s1_bi_add_views(const S1BiView *a, const S1BiView *b, int32_t b_sign_mul) {
    int32_t sa = a->sign;
    int32_t sb = b->sign * b_sign_mul;
    if (sa == 0) return s1_bi_from_mag(sb, b->limbs, b->len);
    if (sb == 0) return s1_bi_from_mag(sa, a->limbs, a->len);
    uint32_t cap = (a->len > b->len ? a->len : b->len) + 1u;
    uint32_t stk[16];
    uint32_t *buf = cap <= 16u ? stk : (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (buf == NULL) abort();
    int64_t res;
    if (sa == sb) {
        uint32_t n = s1_bi_uadd(a->limbs, a->len, b->limbs, b->len, buf);
        res = s1_bi_from_mag(sa, buf, n);
    } else {
        int c = s1_bi_ucmp(a->limbs, a->len, b->limbs, b->len);
        if (c == 0) {
            res = 0;
        } else if (c > 0) {
            uint32_t n = s1_bi_usub(a->limbs, a->len, b->limbs, b->len, buf);
            res = s1_bi_from_mag(sa, buf, n);
        } else {
            uint32_t n = s1_bi_usub(b->limbs, b->len, a->limbs, a->len, buf);
            res = s1_bi_from_mag(sb, buf, n);
        }
    }
    if (buf != stk) free(buf);
    return res;
}

int64_t s1_int_add_slow(int64_t a, int64_t b) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    return s1_bi_add_views(&va, &vb, 1);
}

int64_t s1_int_sub_slow(int64_t a, int64_t b) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    return s1_bi_add_views(&va, &vb, -1);
}

int64_t s1_int_neg_slow(int64_t a) {
    S1BiView va;
    s1_bi_view(a, &va);
    if (va.sign == 0) return 0;
    return s1_bi_from_mag(-va.sign, va.limbs, va.len);
}

int64_t s1_int_mul_slow(int64_t a, int64_t b) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    if (va.sign == 0 || vb.sign == 0) return 0;
    uint32_t cap = va.len + vb.len;
    uint32_t stk[32];
    uint32_t *buf = cap <= 32u ? stk : (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (buf == NULL) abort();
    memset(buf, 0, (size_t)cap * sizeof(uint32_t));
    for (uint32_t i = 0u; i < va.len; ++i) {
        uint64_t carry = 0ULL;
        uint64_t ai = (uint64_t)va.limbs[i];
        for (uint32_t j = 0u; j < vb.len; ++j) {
            uint64_t cur = (uint64_t)buf[i + j] + ai * (uint64_t)vb.limbs[j] + carry;
            buf[i + j] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        buf[i + vb.len] = (uint32_t)carry;
    }
    int64_t res = s1_bi_from_mag(va.sign * vb.sign, buf, cap);
    if (buf != stk) free(buf);
    return res;
}

static void s1_bi_udivmod(
    const uint32_t *u, uint32_t m,
    const uint32_t *v, uint32_t n,
    uint32_t *q, uint32_t *qlen_out,
    uint32_t *r, uint32_t *rlen_out
) {
    if (n == 1u) {
        uint64_t rem = 0ULL;
        uint64_t d = (uint64_t)v[0];
        for (uint32_t i = m; i > 0u; --i) {
            uint64_t cur = (rem << 32) | (uint64_t)u[i - 1u];
            q[i - 1u] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        uint32_t ql = m;
        while (ql > 0u && q[ql - 1u] == 0u) ql -= 1u;
        *qlen_out = ql;
        if (rem != 0ULL) { r[0] = (uint32_t)rem; *rlen_out = 1u; } else { *rlen_out = 0u; }
        return;
    }
    memset(q, 0, (size_t)m * sizeof(uint32_t));
    uint32_t rl = 0u;
    uint32_t top = u[m - 1u];
    uint32_t top_bits = 0u;
    while (top != 0u) { top >>= 1u; top_bits += 1u; }
    uint32_t total_bits = (m - 1u) * 32u + top_bits;
    for (uint32_t bit = total_bits; bit > 0u; --bit) {
        uint32_t bi = bit - 1u;
        uint32_t carry = (u[bi >> 5] >> (bi & 31u)) & 1u;
        for (uint32_t j = 0u; j < rl; ++j) {
            uint32_t next_c = r[j] >> 31u;
            r[j] = (r[j] << 1u) | carry;
            carry = next_c;
        }
        if (carry != 0u) r[rl++] = carry;
        if (rl >= n && s1_bi_ucmp(r, rl, v, n) >= 0) {
            rl = s1_bi_usub(r, rl, v, n, r);
            q[bi >> 5] |= (1u << (bi & 31u));
        }
    }
    uint32_t ql = m;
    while (ql > 0u && q[ql - 1u] == 0u) ql -= 1u;
    *qlen_out = ql;
    *rlen_out = rl;
}

static int64_t s1_bi_divmod_slow(int64_t a, int64_t b, int want_rem) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    if (vb.sign == 0) __builtin_trap();
    if (va.sign == 0) return 0;
    int c = s1_bi_ucmp(va.limbs, va.len, vb.limbs, vb.len);
    if (c < 0) return want_rem ? s1_bi_from_mag(va.sign, va.limbs, va.len) : 0;
    uint32_t qcap = va.len;
    uint32_t rcap = vb.len + 2u;
    uint32_t qstk[16], rstk[16];
    uint32_t *q = qcap <= 16u ? qstk : (uint32_t *)malloc((size_t)qcap * sizeof(uint32_t));
    uint32_t *r = rcap <= 16u ? rstk : (uint32_t *)malloc((size_t)rcap * sizeof(uint32_t));
    if (q == NULL || r == NULL) abort();
    uint32_t ql = 0u, rl = 0u;
    s1_bi_udivmod(va.limbs, va.len, vb.limbs, vb.len, q, &ql, r, &rl);
    int64_t res = want_rem
        ? s1_bi_from_mag(va.sign, r, rl)
        : s1_bi_from_mag(va.sign * vb.sign, q, ql);
    if (q != qstk) free(q);
    if (r != rstk) free(r);
    return res;
}

int64_t s1_int_div_slow(int64_t a, int64_t b) { return s1_bi_divmod_slow(a, b, 0); }
int64_t s1_int_mod_slow(int64_t a, int64_t b) { return s1_bi_divmod_slow(a, b, 1); }

int64_t s1_int_cmp_slow(int64_t a, int64_t b, int64_t cc) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    int cmp;
    if (va.sign != vb.sign) {
        cmp = va.sign < vb.sign ? -1 : 1;
    } else if (va.sign == 0) {
        cmp = 0;
    } else {
        int uc = s1_bi_ucmp(va.limbs, va.len, vb.limbs, vb.len);
        cmp = va.sign > 0 ? uc : -uc;
    }
    switch (cc) {
        case 4:  return cmp == 0 ? 1 : 0; /* CC_E  */
        case 5:  return cmp != 0 ? 1 : 0; /* CC_NE */
        case 12: return cmp < 0  ? 1 : 0; /* CC_L  */
        case 13: return cmp >= 0 ? 1 : 0; /* CC_GE */
        case 14: return cmp <= 0 ? 1 : 0; /* CC_LE */
        case 15: return cmp > 0  ? 1 : 0; /* CC_G  */
        default: return 0;
    }
}

static S1Str *s1_bi_to_s1str(const S1BigInt *bi) {
    uint32_t len = bi->len;
    uint32_t *tmp = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    if (tmp == NULL) abort();
    memcpy(tmp, bi->limbs, (size_t)len * sizeof(uint32_t));
    size_t gcap = (size_t)len * 2u + 2u;
    uint32_t *groups = (uint32_t *)malloc(gcap * sizeof(uint32_t));
    if (groups == NULL) abort();
    size_t glen = 0u;
    while (len > 0u) {
        uint64_t rem = 0ULL;
        for (uint32_t i = len; i > 0u; --i) {
            uint64_t cur = (rem << 32) | (uint64_t)tmp[i - 1u];
            tmp[i - 1u] = (uint32_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        while (len > 0u && tmp[len - 1u] == 0u) len -= 1u;
        groups[glen++] = (uint32_t)rem;
    }
    free(tmp);
    char head[16];
    int hlen = snprintf(head, sizeof(head), "%s%u", bi->sign < 0 ? "-" : "", glen > 0u ? groups[glen - 1u] : 0u);
    size_t total = (size_t)hlen + (glen > 1u ? (glen - 1u) * 9u : 0u);
    S1Str *out = s1_str_alloc((int64_t)total);
    memcpy(out->bytes, head, (size_t)hlen);
    size_t pos = (size_t)hlen;
    for (size_t i = glen > 1u ? glen - 1u : 0u; i > 0u; --i) {
        char chunk[16];
        snprintf(chunk, sizeof(chunk), "%09u", groups[i - 1u]);
        memcpy(out->bytes + pos, chunk, 9u);
        pos += 9u;
    }
    free(groups);
    return out;
}

int64_t s1_int_return_main(int64_t v) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi == NULL) return v;
    S1Str *s = s1_bi_to_s1str(bi);
    if (s->len > 0) {
        size_t nw = fwrite(s->bytes, 1u, (size_t)s->len, stdout);
        (void)nw;
    }
    fputc('\n', stdout);
    fflush(stdout);
    s1_rc_drop((int64_t)(uintptr_t)s);
    s1_rc_drop((int64_t)(uintptr_t)bi);
    exit(0);
}

int64_t s1_int_pow(int64_t base, int64_t exp) {
    if (exp < 0) return 0;
    int64_t r = 1;
    int64_t b = base;
    s1_int_dup(b);
    uint64_t e = (uint64_t)exp;
    while (e > 0u) {
        if (e & 1u) {
            int64_t nr = s1_int_mul_slow(r, b);
            s1_int_drop(r);
            r = nr;
        }
        e >>= 1u;
        if (e > 0u) {
            int64_t nb = s1_int_mul_slow(b, b);
            s1_int_drop(b);
            b = nb;
        }
    }
    s1_int_drop(b);
    return r;
}

int64_t s1_arr_contains(int64_t arr_ptr, int64_t val, int64_t is_str) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (is_str ? (s1_str_eq(el, val) != 0) : (el == val)) return 1;
    }
    return 0;
}

int64_t s1_clock_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

/* --- 7. Higher-Order Array Methods & Standard Math Builtins --- */
typedef int64_t (*S1Clo1)(int64_t env, int64_t a0);
typedef int64_t (*S1Clo2)(int64_t env, int64_t a0, int64_t a1);

static inline int s1_clo_env_is_rc(int64_t clo_ptr) {
    if (clo_ptr == 0) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)clo_ptr);
    if (s1_hdr_kind(h) != S1_KIND_PAIR) return 0;
    uint32_t aux = s1_hdr_aux(h);
    return aux == S1_PAIR_W1_RC || aux == S1_PAIR_BOTH_RC;
}

int64_t s1_arr_map_rc(int64_t arr_ptr, int64_t clo_ptr, int64_t out_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t in_rc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (in_rc) s1_rc_dup(el);
        out = s1_arr_push_rc(out, fn(env, el), out_rc);
    }
    return out;
}

int64_t s1_arr_map(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    return s1_arr_map_rc(arr_ptr, clo_ptr, (int64_t)s1_arr_elem_rc(a));
}

int64_t s1_arr_where(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        if (fn(env, el) != 0) {
            if (erc) s1_rc_dup(el);
            out = s1_arr_push_rc(out, el, (int64_t)erc);
        }
    }
    return out;
}

int64_t s1_arr_foldl(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = init; /* init is OWNED by foldl */
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        acc = fn(env, acc, el);
    }
    return acc;
}

int64_t s1_arr_scan_rc(int64_t arr_ptr, int64_t init, int64_t clo_ptr, int64_t acc_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = init;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        acc = fn(env, acc, el);
        if (acc_rc) s1_rc_dup(acc);
        out = s1_arr_push_rc(out, acc, acc_rc);
    }
    if (acc_rc) s1_rc_drop(acc);
    return out;
}

int64_t s1_arr_scan(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    return s1_arr_scan_rc(arr_ptr, init, clo_ptr, (int64_t)s1_arr_elem_rc(a));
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
    if (x != x) return 0.0 / 0.0;
    if (x > 709.782712893384) return 1.0 / 0.0;
    if (x < -745.1332191019412) return 0.0;
    const double LN2 = 0.693147180559945309417;
    int64_t k = (int64_t)s1_f64_floor(x / LN2 + 0.5);
    double r = x - (double)k * LN2;
    double term = 1.0, sum = 1.0;
    for (int i = 1; i <= 18; ++i) { term *= r / (double)i; sum += term; }
    if (k < -1022) {
        int64_t k1 = k / 2, k2 = k - k1;
        uint64_t b1 = (uint64_t)(k1 + 1023) << 52, b2 = (uint64_t)(k2 + 1023) << 52;
        double s1 = 0.0, s2 = 0.0;
        memcpy(&s1, &b1, sizeof(s1));
        memcpy(&s2, &b2, sizeof(s2));
        return (sum * s1) * s2;
    }
    uint64_t bits = (uint64_t)(k + 1023) << 52;
    double scale = 0.0;
    memcpy(&scale, &bits, sizeof(scale));
    return sum * scale;
}
double s1_f64_log(double x) {
    if (x != x) return 0.0 / 0.0;
    if (x <= 0.0) return (x == 0.0) ? (-1.0 / 0.0) : (0.0 / 0.0);
    uint64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    if (((bits >> 52) & 0x7FFu) == 0x7FFu) return 1.0 / 0.0;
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
    if (exp == 0.0 || base == 1.0) return 1.0;
    if (base != base || exp != exp) return 0.0 / 0.0;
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

double s1_f64_min(double a, double b) { if (a != a || b != b) return 0.0 / 0.0; return a < b ? a : b; }
double s1_f64_max(double a, double b) { if (a != a || b != b) return 0.0 / 0.0; return a > b ? a : b; }

S1Word s1_char32_checked(int64_t cp, int64_t invalid_tag) {
    S1Word out;
    if (cp >= 0 && cp <= 0x10FFFF && !(cp >= 0xD800 && cp <= 0xDFFF)) {
        out.tag = 0; out.val = cp;
    } else {
        out.tag = invalid_tag; out.val = 0;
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
        out = s1_arr_push_rc(out, cp, 0);
        i += step;
    }
    return out;
}

static int64_t s1_op_trampoline(int64_t op_code, int64_t a, int64_t b) {
    switch (op_code) {
        case 0: return a + b;
        case 1: return a - b;
        case 2: return a * b;
        case 3: return (b == 0 || (a == INT64_MIN && b == -1)) ? 0 : a / b;
        case 4: return a < b ? a : b;
        case 5: return a > b ? a : b;
        case 6: return (a != 0 && b != 0) ? 1 : 0;
        case 7: return (a != 0 || b != 0) ? 1 : 0;
        case 8: return a & b;
        case 9: return a | b;
        case 14: return a ^ b;
        case 10: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da + db); }
        case 11: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da - db); }
        case 12: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da * db); }
        case 13: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da / db); }
        default: return a + b;
    }
}

int64_t s1_op_closure(int64_t op_code) {
    return s1_box_pair_rc((int64_t)(uintptr_t)&s1_op_trampoline, op_code, S1_PAIR_NONE);
}

int64_t s1_arr_scan1(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) return s1_arr_empty();
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = s1_arr_at(a, 0);
    if (erc) { s1_rc_dup(acc); s1_rc_dup(acc); }
    int64_t out = s1_arr_push_rc(s1_arr_empty(), acc, (int64_t)erc);
    for (int64_t i = 1; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        acc = fn(env, acc, el);
        if (erc) s1_rc_dup(acc);
        out = s1_arr_push_rc(out, acc, (int64_t)erc);
    }
    if (erc) s1_rc_drop(acc);
    return out;
}

S1Word s1_arr_reduce(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    S1Word out;
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) { out.tag = none_tag; out.val = 0; return out; }
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = s1_arr_at(a, 0);
    if (erc) s1_rc_dup(acc);
    for (int64_t i = 1; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        acc = fn(env, acc, el);
    }
    out.tag = 0; out.val = acc;
    return out;
}

static int s1_cmp_i64(const void *pa, const void *pb) {
    int64_t a = *(const int64_t *)pa, b = *(const int64_t *)pb;
    return (a > b) - (a < b);
}

static int s1_cmp_str(const void *pa, const void *pb) {
    int64_t a = *(const int64_t *)pa, b = *(const int64_t *)pb;
    int64_t c = s1_str_cmp(a, b);
    return (c > 0) - (c < 0);
}

int64_t s1_arr_sort(int64_t arr_ptr, int64_t key_kind) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 1) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    if ((uint64_t)a->len > SIZE_MAX / sizeof(int64_t)) abort();
    int64_t *tmp = (int64_t *)malloc((size_t)a->len * sizeof(int64_t));
    if (!tmp) abort();
    for (int64_t i = 0; i < a->len; ++i) tmp[i] = s1_arr_at(a, i);
    qsort(tmp, (size_t)a->len, sizeof(int64_t), key_kind == 1 ? s1_cmp_str : s1_cmp_i64);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        if (erc) s1_rc_dup(tmp[i]);
        out = s1_arr_push_rc(out, tmp[i], (int64_t)erc);
    }
    free(tmp);
    return out;
}

int64_t s1_arr_group(int64_t arr_ptr, int64_t clo_ptr, int64_t key_kind) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t kv_rc = (key_kind != 0 ? 1 : 0) | 2; /* val is always an inner S1MapNode (RC) */
    int64_t bucket_kv_rc = erc ? 2 : 0;          /* inner key is int (0), val RC iff erc */
    int64_t m = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        int64_t k = fn(env, el);
        S1Word cur = s1_map_get(m, k, key_kind, -1);
        int64_t bucket = (cur.tag == 0) ? cur.val : 0;
        if (erc) s1_rc_dup(el);
        bucket = s1_map_set_rc(bucket, i, el, 0, bucket_kv_rc);
        m = s1_map_set_rc(m, k, bucket, key_kind, kv_rc);
    }
    return m;
}

static S1MapNode *s1_map_map_rec(const S1MapNode *n, S1Clo1 fn, int64_t env, int env_rc, uint32_t in_flags, uint32_t out_flags) {
    if (!n) return NULL;
    int64_t k = n->key;
    if ((in_flags & 1u) != 0u) s1_rc_dup(k);
    int64_t v = n->val;
    if (env_rc) s1_rc_dup(env);
    if ((in_flags & 2u) != 0u) s1_rc_dup(v);
    int64_t nv = fn(env, v);
    S1MapNode *nl = s1_map_map_rec(n->left, fn, env, env_rc, in_flags, out_flags);
    S1MapNode *nr = s1_map_map_rec(n->right, fn, env, env_rc, in_flags, out_flags);
    return s1_m_make(k, nv, nl, nr, out_flags);
}

int64_t s1_map_map_vals_rc(int64_t map_ptr, int64_t clo_ptr, int64_t out_val_rc) {
    if (map_ptr == 0) return 0;
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t in_f = s1_m_flags(m);
    uint32_t out_f = (in_f & 1u) | (out_val_rc != 0 ? 2u : 0u);
    return (int64_t)(uintptr_t)s1_map_map_rec(m, fn, env, env_rc, in_f, out_f);
}

int64_t s1_map_map_vals(int64_t map_ptr, int64_t clo_ptr) {
    if (map_ptr == 0) return 0;
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    return s1_map_map_vals_rc(map_ptr, clo_ptr, (int64_t)((s1_m_flags(m) >> 1) & 1u));
}

S1Word s1_str_to_int(int64_t str_ptr, int64_t invalid_tag) {
    S1Word out;
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0 || s->len >= 128 || memchr(s->bytes, 0, (size_t)s->len) != NULL) {
        out.tag = invalid_tag; out.val = 0; return out;
    }
    char buf[128];
    memcpy(buf, s->bytes, (size_t)s->len);
    buf[s->len] = '\0';
    char *end = NULL;
    errno = 0;
    long long v = strtoll(buf, &end, 10);
    if (errno == ERANGE || end == buf || *end != '\0') { out.tag = invalid_tag; out.val = 0; return out; }
    out.tag = 0; out.val = (int64_t)v;
    return out;
}

S1Word s1_str_to_f64(int64_t str_ptr, int64_t invalid_tag) {
    S1Word out;
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0 || s->len >= 128 || memchr(s->bytes, 0, (size_t)s->len) != NULL) {
        out.tag = invalid_tag; out.val = 0; return out;
    }
    char buf[128];
    memcpy(buf, s->bytes, (size_t)s->len);
    buf[s->len] = '\0';
    char *end = NULL;
    double d = strtod(buf, &end);
    if (end == buf || *end != '\0') { out.tag = invalid_tag; out.val = 0; return out; }
    out.tag = 0; out.val = s1_canon_f64_bits(d);
    return out;
}

int64_t s1_port_push_lines(int64_t is_stderr, int64_t arr_ptr) {
    int fd = is_stderr ? 2 : 1;
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *s = s1_as_str(s1_arr_at(a, i));
        if (s->len > 0) { ssize_t _w = write(fd, s->bytes, (size_t)s->len); (void)_w; }
        { char nl = '\n'; ssize_t _w = write(fd, &nl, 1); (void)_w; }
    }
    return 0;
}

int64_t s1_arr_sum_i64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t acc = 0;
    for (int64_t i = 0; i < a->len; ++i) acc += s1_arr_at(a, i);
    return acc;
}

double s1_arr_sum_f64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    double acc = 0.0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t bits = s1_arr_at(a, i);
        double d = 0.0;
        memcpy(&d, &bits, 8);
        acc += d;
    }
    return acc;
}

int64_t s1_arr_take(int64_t arr_ptr, int64_t n) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t lim = n < 0 ? 0 : (n < a->len ? n : a->len);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < lim; ++i) {
        int64_t v = s1_arr_at(a, i);
        if (erc) s1_rc_dup(v);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

typedef struct S1SortItem { int64_t key; int64_t val; } S1SortItem;
static int s1_cmp_sort_item(const void *pa, const void *pb) {
    int64_t a = ((const S1SortItem *)pa)->key, b = ((const S1SortItem *)pb)->key;
    return (a > b) - (a < b);
}

int64_t s1_arr_sort_by_rc(int64_t arr_ptr, int64_t clo_ptr, int64_t key_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 1) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    if ((uint64_t)a->len > SIZE_MAX / sizeof(S1SortItem)) abort();
    S1SortItem *tmp = (S1SortItem *)malloc((size_t)a->len * sizeof(S1SortItem));
    if (!tmp) abort();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        tmp[i].key = fn(env, el);
        tmp[i].val = el;
    }
    qsort(tmp, (size_t)a->len, sizeof(S1SortItem), s1_cmp_sort_item);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        if (key_rc) s1_rc_drop(tmp[i].key);
        if (erc) s1_rc_dup(tmp[i].val);
        out = s1_arr_push_rc(out, tmp[i].val, (int64_t)erc);
    }
    free(tmp);
    return out;
}

int64_t s1_arr_sort_by(int64_t arr_ptr, int64_t clo_ptr) {
    return s1_arr_sort_by_rc(arr_ptr, clo_ptr, 0);
}

int64_t s1_arr_drop(int64_t arr_ptr, int64_t n) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t start = n < 0 ? 0 : (n > a->len ? a->len : n);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = start; i < a->len; ++i) {
        int64_t v = s1_arr_at(a, i);
        if (erc) s1_rc_dup(v);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

static int64_t s1_map_vals_rec(const S1MapNode *n, int64_t out, uint32_t val_rc) {
    if (!n) return out;
    out = s1_map_vals_rec(n->left, out, val_rc);
    if (val_rc) s1_rc_dup(n->val);
    out = s1_arr_push_rc(out, n->val, (int64_t)val_rc);
    out = s1_map_vals_rec(n->right, out, val_rc);
    return out;
}

int64_t s1_map_to_vals_arr(int64_t map_ptr) {
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    uint32_t val_rc = m != NULL ? ((s1_m_flags(m) >> 1) & 1u) : 0u;
    return s1_map_vals_rec(m, s1_arr_empty(), val_rc);
}

int64_t s1_str_empty(void) { return (int64_t)(uintptr_t)g_empty_str_ptr; }

int64_t s1_str_slice_cp(int64_t sp, int64_t lo, int64_t hi) { return s1_str_slice(sp, lo, hi); }

int64_t s1_from_codepoint(int64_t cp) {
    if (cp < 0 || cp > 0x10FFFF) return s1_str_empty();
    return s1_str_from_codepoint(cp);
}

int64_t s1_arr_domain(int64_t ap) {
    int64_t n = ap ? *(const int64_t *)(uintptr_t)ap : 0;
    if (n < 0) n = 0;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < n; ++i) out = s1_arr_push_rc(out, i, 0);
    return out;
}

/* --- 8. Extended Runtime: Structural Equality, Membership, Streams, Math, Codecs & Dynamic Dispatch --- */
static inline int s1_is_bi(int64_t w) { return s1_bi_lookup(w) != NULL; }
static inline int s1_is_heap_ptr(int64_t w) {
    uintptr_t u = (uintptr_t)w;
    return u >= 0x10000u && (u & 7u) == 0u && !s1_is_bi(w);
}
int64_t s1_int_to_dec(int64_t x) {
    char buf[32];
    int n = snprintf(buf, sizeof(buf), "%lld", (long long)x);
    if (n <= 0) return s1_str_empty();
    S1Str *s = s1_str_alloc((int64_t)n);
    memcpy(s->bytes, buf, (size_t)n);
    return (int64_t)(uintptr_t)s;
}

int64_t s1_bin_is_big_endian(void) {
    uint16_t probe = 1u;
    return (*(const uint8_t *)&probe) == 0u ? 1 : 0;
}

int64_t s1_heap_live_objects(void) { return g_s1_live_objects; }
int64_t s1_heap_alloc_bytes(void) { return g_s1_alloc_bytes; }

int64_t s1_pmu_open(int64_t kind) { (void)kind; return s1_clock_now(); }
int64_t s1_pmu_start(int64_t handle) { (void)handle; return s1_clock_now(); }
int64_t s1_pmu_stop(int64_t handle) { (void)handle; return s1_clock_now(); }
int64_t s1_pmu_reset(int64_t handle) { (void)handle; return s1_clock_now(); }
int64_t s1_pmu_close(int64_t handle) { (void)handle; return 0; }
int64_t s1_pmu_delta(int64_t a, int64_t b) { return b - a; }
int64_t s1_pmu_read(int64_t handle) {
    int64_t now = s1_clock_now();
    return handle > 0 && now >= handle ? (now - handle) : now;
}
int64_t s1_pmu_stop_read(int64_t handle) { return s1_pmu_read(handle); }

static int64_t s1_val_eq_depth(int64_t a, int64_t b, int depth);

static int64_t s1_map_eq_depth(const S1MapNode *ma, const S1MapNode *mb, int depth) {
    if (ma == mb) return 1;
    int64_t sa = s1_m_sz(ma), sb = s1_m_sz(mb);
    if (sa != sb) return 0;
    if (sa == 0) return 1;
    uint32_t fa = s1_m_flags(ma), fb = s1_m_flags(mb);
    int krc = (int)((fa | fb) & 1u), vrc = (int)(((fa | fb) >> 1) & 1u);
    const S1MapNode *stka[64], *stkb[64];
    int ta = 0, tb = 0;
    const S1MapNode *ca = ma, *cb = mb;
    for (;;) {
        while (ca != NULL && ta < 64) { stka[ta++] = ca; ca = ca->left; }
        while (cb != NULL && tb < 64) { stkb[tb++] = cb; cb = cb->left; }
        if (ta == 0 && tb == 0) return 1;
        if (ta == 0 || tb == 0) return 0;
        ca = stka[--ta];
        cb = stkb[--tb];
        int keq = krc ? (s1_val_eq_depth(ca->key, cb->key, depth + 1) != 0) : (ca->key == cb->key);
        int veq = vrc ? (s1_val_eq_depth(ca->val, cb->val, depth + 1) != 0) : (ca->val == cb->val);
        if (!keq || !veq) return 0;
        ca = ca->right;
        cb = cb->right;
    }
}

static int64_t s1_val_eq_depth(int64_t a, int64_t b, int depth) {
    if (a == b) return 1;
    if (s1_is_bi(a) || s1_is_bi(b)) return s1_int_cmp_slow(a, b, 0);
    if (depth > 32 || !s1_is_heap_ptr(a) || !s1_is_heap_ptr(b)) return 0;
    const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a);
    const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)b);
    uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
    if (ka != kb) return 0;
    if (ka == S1_KIND_STR) return s1_str_eq(a, b);
    if (ka == S1_KIND_ARR) {
        const S1Arr *aa = (const S1Arr *)(uintptr_t)a;
        const S1Arr *ab = (const S1Arr *)(uintptr_t)b;
        if (aa->len != ab->len) return 0;
        uint32_t erc = s1_arr_elem_rc(aa) | s1_arr_elem_rc(ab);
        for (int64_t i = 0; i < aa->len; ++i) {
            int64_t va = s1_arr_at(aa, i), vb = s1_arr_at(ab, i);
            if (va == vb) continue;
            if (erc && s1_val_eq_depth(va, vb, depth + 1)) continue;
            return 0;
        }
        return 1;
    }
    if (ka == S1_KIND_MAP_NODE) {
        return s1_map_eq_depth((const S1MapNode *)(uintptr_t)a, (const S1MapNode *)(uintptr_t)b, depth);
    }
    if (ka == S1_KIND_PAIR) {
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        uint32_t aux = s1_hdr_aux(ha);
        int w0_rc = (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC);
        int w1_rc = (aux == S1_PAIR_W1_RC || aux == S1_PAIR_BOTH_RC ||
                     (aux == S1_PAIR_TAG_ZERO && pa[0] == 0) ||
                     (aux == S1_PAIR_TAG_NZ && pa[0] != 0) ||
                     (aux == S1_PAIR_TAG_EQ && pa[0] == (int64_t)s1_hdr_hi48(ha)));
        if (pa[0] != pb[0] && !(w0_rc && s1_val_eq_depth(pa[0], pb[0], depth + 1))) return 0;
        if (pa[1] != pb[1] && !(w1_rc && s1_val_eq_depth(pa[1], pb[1], depth + 1))) return 0;
        return 1;
    }
    if (ka == S1_KIND_BOX) {
        uint32_t nw = s1_hdr_aux(ha);
        if (nw != s1_hdr_aux(hb)) return 0;
        uint64_t mask = s1_hdr_hi48(ha) | s1_hdr_hi48(hb);
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        for (uint32_t i = 0; i < nw; ++i) {
            if (pa[i] == pb[i]) continue;
            if (((mask >> i) & 1u) && s1_val_eq_depth(pa[i], pb[i], depth + 1)) continue;
            return 0;
        }
        return 1;
    }
    if (ka == S1_KIND_BOX_BIG) {
        uint32_t nw = s1_hdr_aux(ha);
        if (nw != s1_hdr_aux(hb)) return 0;
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        const uint64_t *bma = (const uint64_t *)(pa + nw);
        const uint64_t *bmb = (const uint64_t *)(pb + nw);
        for (uint32_t i = 0; i < nw; ++i) {
            if (pa[i] == pb[i]) continue;
            uint64_t bit = (bma[i >> 6] | bmb[i >> 6]) & (1ULL << (i & 63u));
            if (bit && s1_val_eq_depth(pa[i], pb[i], depth + 1)) continue;
            return 0;
        }
        return 1;
    }
    return 0;
}

int64_t s1_val_eq(int64_t a, int64_t b) { return s1_val_eq_depth(a, b, 0); }

int64_t s1_str_starts_with(int64_t s_ptr, int64_t p_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *p = s1_as_str(p_ptr);
    if (p->len > s->len) return 0;
    return p->len == 0 || memcmp(s->bytes, p->bytes, (size_t)p->len) == 0 ? 1 : 0;
}

int64_t s1_str_ends_with(int64_t s_ptr, int64_t p_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *p = s1_as_str(p_ptr);
    if (p->len > s->len) return 0;
    return p->len == 0 || memcmp(s->bytes + (s->len - p->len), p->bytes, (size_t)p->len) == 0 ? 1 : 0;
}

int64_t s1_str_contains(int64_t s_ptr, int64_t needle_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *n = s1_as_str(needle_ptr);
    if (n->len == 0) return 1;
    if (n->len > s->len) return 0;
    for (int64_t i = 0; i + n->len <= s->len; ++i) {
        if (memcmp(s->bytes + i, n->bytes, (size_t)n->len) == 0) return 1;
    }
    return 0;
}

int64_t s1_str_replace(int64_t s_ptr, int64_t from_ptr, int64_t to_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *f = s1_as_str(from_ptr), *t = s1_as_str(to_ptr);
    if (f->len <= 0 || f->len > s->len) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    int64_t hits = 0, i = 0;
    while (i + f->len <= s->len) {
        if (memcmp(s->bytes + i, f->bytes, (size_t)f->len) == 0) { hits += 1; i += f->len; }
        else { i += 1; }
    }
    if (hits == 0) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    int64_t nlen = s->len + hits * (t->len - f->len);
    S1Str *out = s1_str_alloc(nlen);
    int64_t pos = 0;
    i = 0;
    while (i < s->len) {
        if (i + f->len <= s->len && memcmp(s->bytes + i, f->bytes, (size_t)f->len) == 0) {
            if (t->len > 0) { memcpy(out->bytes + pos, t->bytes, (size_t)t->len); pos += t->len; }
            i += f->len;
        } else {
            out->bytes[pos++] = s->bytes[i++];
        }
    }
    return (int64_t)(uintptr_t)out;
}

int64_t s1_coll_contains(int64_t coll_ptr, int64_t val) {
    if (coll_ptr == 0) return 0;
    if (!s1_is_heap_ptr(coll_ptr)) return coll_ptr == val ? 1 : 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)coll_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)coll_ptr;
        for (int64_t i = 0; i < a->len; ++i) {
            if (s1_val_eq(s1_arr_at(a, i), val)) return 1;
        }
        return 0;
    }
    if (k == S1_KIND_MAP_NODE) {
        uint32_t fl = s1_m_flags((const S1MapNode *)(uintptr_t)coll_ptr);
        return s1_map_contains(coll_ptr, val, (int64_t)(fl & 1u));
    }
    if (k == S1_KIND_STR) return s1_str_contains(coll_ptr, val);
    if (k == S1_KIND_PAIR) {
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        if (s1_hdr_aux(h) == S1_PAIR_NONE && !s1_is_heap_ptr(val)) {
            return (val >= p[0] && val <= p[1]) ? 1 : 0;
        }
        return (s1_val_eq(p[0], val) || s1_val_eq(p[1], val)) ? 1 : 0;
    }
    if (k == S1_KIND_BOX) {
        uint32_t nw = s1_hdr_aux(h);
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        for (uint32_t i = 0; i < nw; ++i) {
            if (s1_val_eq(p[i], val)) return 1;
        }
        return 0;
    }
    return 0;
}

S1Word s1_coll_reduce(int64_t coll_ptr, int64_t clo_ptr, int64_t none_tag) {
    S1Word out = {none_tag, 0};
    if (coll_ptr == 0 || !s1_is_heap_ptr(coll_ptr)) return out;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)coll_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_ARR) return s1_arr_reduce(coll_ptr, clo_ptr, none_tag);
    if (k == S1_KIND_MAP_NODE) {
        int64_t arr = s1_map_to_vals_arr(coll_ptr);
        out = s1_arr_reduce(arr, clo_ptr, none_tag);
        s1_rc_drop(arr);
        return out;
    }
    if (k == S1_KIND_BOX || k == S1_KIND_PAIR) {
        uint32_t nw = (k == S1_KIND_PAIR) ? 2u : s1_hdr_aux(h);
        if (nw == 0u) return out;
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
        S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
        int64_t env = clo[1];
        int env_rc = s1_clo_env_is_rc(clo_ptr);
        int64_t acc = p[0];
        for (uint32_t i = 1u; i < nw; ++i) {
            if (env_rc) s1_rc_dup(env);
            acc = fn(env, acc, p[i]);
        }
        out.tag = 0;
        out.val = acc;
        return out;
    }
    return out;
}

int64_t s1_arr_zip(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    int64_t n = a->len < b->len ? a->len : b->len;
    uint32_t rca = s1_arr_elem_rc(a), rcb = s1_arr_elem_rc(b);
    int64_t pmode = (rca && rcb) ? S1_PAIR_BOTH_RC : (rca ? S1_PAIR_W0_RC : (rcb ? S1_PAIR_W1_RC : S1_PAIR_NONE));
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < n; ++i) {
        int64_t va = s1_arr_at(a, i), vb = s1_arr_at(b, i);
        if (rca) s1_rc_dup(va);
        if (rcb) s1_rc_dup(vb);
        int64_t pr = s1_box_pair_rc(va, vb, pmode);
        out = s1_arr_push_rc(out, pr, 1);
    }
    return out;
}

int64_t s1_arr_foldr(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = init;
    for (int64_t i = a->len - 1; i >= 0; --i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        if (erc) s1_rc_dup(el);
        acc = fn(env, el, acc);
    }
    return acc;
}

int64_t s1_arr_integrate(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t out = s1_arr_empty(), acc = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        acc += s1_arr_at(a, i);
        out = s1_arr_push_rc(out, acc, 0);
    }
    return out;
}

int64_t s1_arr_differentiate(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t out = s1_arr_empty(), prev = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t cur = s1_arr_at(a, i);
        out = s1_arr_push_rc(out, cur - prev, 0);
        prev = cur;
    }
    return out;
}

int64_t s1_arr_delay(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) return s1_arr_empty();
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_push_rc(s1_arr_empty(), 0, (int64_t)erc);
    for (int64_t i = 0; i + 1 < a->len; ++i) {
        int64_t v = s1_arr_at(a, i);
        if (erc) s1_rc_dup(v);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

int64_t s1_arr_stream_distinct(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t v = s1_arr_at(a, i);
        if (!s1_coll_contains(out, v)) {
            if (erc) s1_rc_dup(v);
            out = s1_arr_push_rc(out, v, (int64_t)erc);
        }
    }
    return out;
}

int64_t s1_arr_stream_join(int64_t a_ptr, int64_t b_ptr) {
    if (b_ptr == 0) {
        int64_t r = a_ptr != 0 ? a_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    return s1_arr_zip(a_ptr, b_ptr);
}

int64_t s1_arr_window(int64_t arr_ptr, int64_t wsize) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (wsize <= 0 || a->len <= 0) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; i += wsize) {
        int64_t hi = (i + wsize < a->len) ? (i + wsize) : a->len;
        out = s1_arr_push_rc(out, s1_arr_slice(arr_ptr, i, hi), 1);
    }
    return out;
}

int64_t s1_arr_sliding_window(int64_t arr_ptr, int64_t wsize) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (wsize <= 0 || a->len <= 0) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    if (wsize > a->len) return s1_arr_empty();
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i + wsize <= a->len; ++i) {
        out = s1_arr_push_rc(out, s1_arr_slice(arr_ptr, i, i + wsize), 1);
    }
    return out;
}

int64_t s1_wave_advance(int64_t arr_ptr) {
    if (arr_ptr == 0) return s1_arr_empty();
    if (s1_is_heap_ptr(arr_ptr)) s1_rc_dup(arr_ptr);
    return arr_ptr;
}

int64_t s1_wave_validate_graph(int64_t graph_ptr) {
    return (graph_ptr == 0 || s1_is_heap_ptr(graph_ptr)) ? 1 : 0;
}

int64_t s1_any_index(int64_t coll_ptr, int64_t idx) {
    if (!s1_is_heap_ptr(coll_ptr)) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)coll_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)coll_ptr;
        return (idx >= 0 && idx < a->len) ? s1_arr_at(a, idx) : 0;
    }
    if (k == S1_KIND_MAP_NODE) {
        uint32_t fl = s1_m_flags((const S1MapNode *)(uintptr_t)coll_ptr);
        S1Word w = s1_map_get(coll_ptr, idx, (int64_t)(fl & 1u), 1);
        return w.tag == 0 ? w.val : 0;
    }
    if (k == S1_KIND_STR) {
        const S1Str *s = (const S1Str *)(uintptr_t)coll_ptr;
        return (idx >= 0 && idx < s->len) ? (int64_t)s->bytes[idx] : 0;
    }
    if (k == S1_KIND_PAIR) {
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        return (idx >= 0 && idx < 2) ? p[idx] : 0;
    }
    if (k == S1_KIND_BOX || k == S1_KIND_BOX_BIG) {
        int64_t nw = (int64_t)s1_hdr_aux(h);
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        return (idx >= 0 && idx < nw) ? p[idx] : 0;
    }
    return 0;
}

int64_t s1_val_abs(int64_t x) {
    if (s1_is_bi(x)) return s1_int_cmp_slow(x, 0, 2) ? s1_int_neg_slow(x) : x;
    if (x == INT64_MIN) return s1_int_neg_slow(x);
    return x < 0 ? -x : x;
}

int64_t s1_val_units(int64_t x) {
    if (s1_is_heap_ptr(x)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)x);
        uint32_t k = s1_hdr_kind(h);
        if ((k == S1_KIND_PAIR || (k == S1_KIND_BOX && s1_hdr_aux(h) >= 2u))) {
            int64_t u = ((const int64_t *)(uintptr_t)x)[1];
            if (s1_is_heap_ptr(u) && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)u)) == S1_KIND_STR) {
                s1_rc_dup(u);
                return u;
            }
        }
    }
    return s1_str_empty();
}

int64_t s1_any_field(int64_t x, int64_t slot) {
    if (!s1_is_heap_ptr(x) || slot < 0) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)x);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_PAIR && slot < 2) return ((const int64_t *)(uintptr_t)x)[slot];
    if ((k == S1_KIND_BOX || k == S1_KIND_BOX_BIG) && slot < (int64_t)s1_hdr_aux(h)) {
        return ((const int64_t *)(uintptr_t)x)[slot];
    }
    return 0;
}

static int64_t s1_str_from_cstr(const char *cs) {
    int64_t n = (int64_t)strlen(cs);
    if (n == 0) return s1_str_empty();
    S1Str *s = s1_str_alloc(n);
    memcpy(s->bytes, cs, (size_t)n);
    return (int64_t)(uintptr_t)s;
}

int64_t s1_serialize_text(int64_t val) {
    if (val == 0) return s1_str_from_cstr("0");
    if (s1_is_bi(val)) return s1_int_to_dec(val);
    if (!s1_is_heap_ptr(val)) return s1_int_to_dec(val);
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)val);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_STR) {
        s1_rc_dup(val);
        return val;
    }
    if (k == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)val;
        int64_t parts = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            parts = s1_arr_push_rc(parts, s1_serialize_text(s1_arr_at(a, i)), 1);
        }
        int64_t sep = s1_str_from_cstr(",");
        int64_t body = s1_str_join(parts, sep);
        s1_rc_drop(parts); s1_rc_drop(sep);
        int64_t lb = s1_str_from_cstr("["), rb = s1_str_from_cstr("]");
        int64_t t1 = s1_str_concat(lb, body);
        int64_t out = s1_str_concat(t1, rb);
        s1_rc_drop(lb); s1_rc_drop(rb); s1_rc_drop(body); s1_rc_drop(t1);
        return out;
    }
    if (k == S1_KIND_BOX || k == S1_KIND_PAIR) {
        uint32_t nw = (k == S1_KIND_PAIR) ? 2u : s1_hdr_aux(h);
        const int64_t *p = (const int64_t *)(uintptr_t)val;
        int64_t parts = s1_arr_empty();
        for (uint32_t i = 0; i < nw; ++i) {
            parts = s1_arr_push_rc(parts, s1_serialize_text(p[i]), 1);
        }
        int64_t sep = s1_str_from_cstr(",");
        int64_t body = s1_str_join(parts, sep);
        s1_rc_drop(parts); s1_rc_drop(sep);
        int64_t lb = s1_str_from_cstr("{"), rb = s1_str_from_cstr("}");
        int64_t t1 = s1_str_concat(lb, body);
        int64_t out = s1_str_concat(t1, rb);
        s1_rc_drop(lb); s1_rc_drop(rb); s1_rc_drop(body); s1_rc_drop(t1);
        return out;
    }
    return s1_str_from_cstr("{}");
}

int64_t s1_serialize_bytes(int64_t val) { return s1_serialize_text(val); }

typedef int64_t (*S1Clo0)(int64_t env);
typedef int64_t (*S1Clo3)(int64_t env, int64_t a0, int64_t a1, int64_t a2);

int64_t s1_dyn_call0(int64_t clo_ptr) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo0)(uintptr_t)clo[0])(clo[1]);
}

int64_t s1_dyn_call1(int64_t clo_ptr, int64_t a0) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo1)(uintptr_t)clo[0])(clo[1], a0);
}

int64_t s1_dyn_call2(int64_t clo_ptr, int64_t a0, int64_t a1) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo2)(uintptr_t)clo[0])(clo[1], a0, a1);
}

int64_t s1_dyn_call3(int64_t clo_ptr, int64_t a0, int64_t a1, int64_t a2) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo3)(uintptr_t)clo[0])(clo[1], a0, a1, a2);
}

int64_t s1_any_slice(int64_t ptr, int64_t lo, int64_t hi) {
    if (!s1_is_heap_ptr(ptr)) return s1_arr_empty();
    uint32_t k = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ptr));
    if (k == S1_KIND_STR) return s1_str_slice(ptr, lo, hi);
    if (k == S1_KIND_ARR) return s1_arr_slice(ptr, lo, hi);
    return s1_arr_empty();
}

int64_t s1_any_push(int64_t ptr, int64_t val) {
    if (ptr == 0) return s1_arr_push_rc(s1_arr_empty(), val, 0);
    s1_rc_dup(ptr);
    uint32_t erc = s1_arr_elem_rc((const S1Arr *)(uintptr_t)ptr);
    if (erc) s1_rc_dup(val);
    return s1_arr_push_rc(ptr, val, (int64_t)erc);
}

int64_t s1_any_pop(int64_t ptr) {
    const S1Arr *a = ptr != 0 ? (const S1Arr *)(uintptr_t)ptr : g_empty_arr_ptr;
    return a->len > 0 ? s1_arr_slice(ptr, 0, a->len - 1) : s1_arr_empty();
}

int64_t s1_any_set(int64_t ptr, int64_t k, int64_t v) {
    if (ptr == 0) return s1_map_set(0, k, v, 0);
    uint32_t kind = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ptr));
    if (kind == S1_KIND_MAP_NODE) {
        s1_rc_dup(ptr);
        uint32_t fl = s1_m_flags((const S1MapNode *)(uintptr_t)ptr);
        return s1_map_set_rc(ptr, k, v, (int64_t)(fl & 1u), (int64_t)fl);
    }
    if (kind == S1_KIND_ARR) {
        s1_rc_dup(ptr);
        S1Word w = s1_arr_set_checked(ptr, k, v, 1);
        return w.tag == 0 ? w.val : s1_arr_empty();
    }
    return ptr;
}

static int64_t s1_set_union_rec(const S1MapNode *n, int64_t acc, int64_t kkind, int64_t kv_rc) {
    if (!n) return acc;
    acc = s1_set_union_rec(n->left, acc, kkind, kv_rc);
    if (kv_rc & 1) s1_rc_dup(n->key);
    if (kv_rc & 2) s1_rc_dup(n->val);
    acc = s1_map_set_rc(acc, n->key, n->val, kkind, kv_rc);
    return s1_set_union_rec(n->right, acc, kkind, kv_rc);
}

int64_t s1_set_union(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0) { if (b_ptr) s1_rc_dup(b_ptr); return b_ptr; }
    if (b_ptr == 0) { s1_rc_dup(a_ptr); return a_ptr; }
    uint32_t ka = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)a_ptr));
    if (ka == S1_KIND_ARR) {
        int64_t cat = s1_arr_concat(a_ptr, b_ptr);
        int64_t res = s1_arr_stream_distinct(cat);
        s1_rc_drop(cat);
        return res;
    }
    uint32_t fl = s1_m_flags((const S1MapNode *)(uintptr_t)a_ptr);
    s1_rc_dup(a_ptr);
    return s1_set_union_rec((const S1MapNode *)(uintptr_t)b_ptr, a_ptr, (int64_t)(fl & 1u), (int64_t)fl);
}

static int64_t s1_set_diff_rec(const S1MapNode *n, int64_t acc, int64_t kkind) {
    if (!n) return acc;
    acc = s1_set_diff_rec(n->left, acc, kkind);
    acc = s1_map_remove(acc, n->key, kkind);
    return s1_set_diff_rec(n->right, acc, kkind);
}

int64_t s1_set_diff(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0) return 0;
    if (b_ptr == 0) { s1_rc_dup(a_ptr); return a_ptr; }
    uint32_t ka = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)a_ptr));
    if (ka == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        uint32_t erc = s1_arr_elem_rc(a);
        int64_t out = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            if (!s1_coll_contains(b_ptr, v)) {
                if (erc) s1_rc_dup(v);
                out = s1_arr_push_rc(out, v, (int64_t)erc);
            }
        }
        return out;
    }
    uint32_t fl = s1_m_flags((const S1MapNode *)(uintptr_t)a_ptr);
    s1_rc_dup(a_ptr);
    return s1_set_diff_rec((const S1MapNode *)(uintptr_t)b_ptr, a_ptr, (int64_t)(fl & 1u));
}

static int64_t s1_set_inter_rec(const S1MapNode *n, int64_t b_ptr, int64_t acc, int64_t kkind, int64_t kv_rc) {
    if (!n) return acc;
    acc = s1_set_inter_rec(n->left, b_ptr, acc, kkind, kv_rc);
    if (s1_map_contains(b_ptr, n->key, kkind)) {
        if (kv_rc & 1) s1_rc_dup(n->key);
        if (kv_rc & 2) s1_rc_dup(n->val);
        acc = s1_map_set_rc(acc, n->key, n->val, kkind, kv_rc);
    }
    return s1_set_inter_rec(n->right, b_ptr, acc, kkind, kv_rc);
}

int64_t s1_set_intersect(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0 || b_ptr == 0) return 0;
    uint32_t ka = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)a_ptr));
    if (ka == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        uint32_t erc = s1_arr_elem_rc(a);
        int64_t out = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            if (s1_coll_contains(b_ptr, v) && !s1_coll_contains(out, v)) {
                if (erc) s1_rc_dup(v);
                out = s1_arr_push_rc(out, v, (int64_t)erc);
            }
        }
        return out;
    }
    uint32_t fl = s1_m_flags((const S1MapNode *)(uintptr_t)a_ptr);
    return s1_set_inter_rec((const S1MapNode *)(uintptr_t)a_ptr, b_ptr, 0, (int64_t)(fl & 1u), (int64_t)fl);
}

/* ZSet (key -> int64 weight stored in S1MapNode) */
int64_t s1_zset_insert(int64_t z_ptr, int64_t k, int64_t w) {
    int64_t kkind = z_ptr ? (int64_t)(s1_m_flags((const S1MapNode *)(uintptr_t)z_ptr) & 1u) : 0;
    S1Word prev = s1_map_get(z_ptr, k, kkind, 1);
    int64_t nw = (prev.tag == 0 ? prev.val : 0) + w;
    if (z_ptr) s1_rc_dup(z_ptr);
    if (nw == 0) return s1_map_remove(z_ptr, k, kkind);
    if (kkind) s1_rc_dup(k);
    return s1_map_set_rc(z_ptr, k, nw, kkind, kkind);
}

static int64_t s1_zset_neg_rec(const S1MapNode *n, int64_t acc, int64_t kkind) {
    if (!n) return acc;
    acc = s1_zset_neg_rec(n->left, acc, kkind);
    if (kkind) s1_rc_dup(n->key);
    acc = s1_map_set_rc(acc, n->key, -n->val, kkind, kkind);
    return s1_zset_neg_rec(n->right, acc, kkind);
}

int64_t s1_zset_negate(int64_t z_ptr) {
    if (z_ptr == 0) return 0;
    int64_t kkind = (int64_t)(s1_m_flags((const S1MapNode *)(uintptr_t)z_ptr) & 1u);
    return s1_zset_neg_rec((const S1MapNode *)(uintptr_t)z_ptr, 0, kkind);
}

static int64_t s1_zset_add_rec(const S1MapNode *n, int64_t acc, int64_t kkind) {
    if (!n) return acc;
    acc = s1_zset_add_rec(n->left, acc, kkind);
    int64_t next = s1_zset_insert(acc, n->key, n->val);
    s1_rc_drop(acc);
    return s1_zset_add_rec(n->right, next, kkind);
}

int64_t s1_zset_add(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0) { if (b_ptr) s1_rc_dup(b_ptr); return b_ptr; }
    if (b_ptr == 0) { s1_rc_dup(a_ptr); return a_ptr; }
    int64_t kkind = (int64_t)(s1_m_flags((const S1MapNode *)(uintptr_t)a_ptr) & 1u);
    s1_rc_dup(a_ptr);
    return s1_zset_add_rec((const S1MapNode *)(uintptr_t)b_ptr, a_ptr, kkind);
}

static int64_t s1_zset_dist_rec(const S1MapNode *n, int64_t acc, int64_t kkind) {
    if (!n) return acc;
    acc = s1_zset_dist_rec(n->left, acc, kkind);
    if (n->val > 0) {
        if (kkind) s1_rc_dup(n->key);
        acc = s1_map_set_rc(acc, n->key, 1, kkind, kkind);
    }
    return s1_zset_dist_rec(n->right, acc, kkind);
}

int64_t s1_zset_distinct(int64_t z_ptr) {
    if (z_ptr == 0) return 0;
    int64_t kkind = (int64_t)(s1_m_flags((const S1MapNode *)(uintptr_t)z_ptr) & 1u);
    return s1_zset_dist_rec((const S1MapNode *)(uintptr_t)z_ptr, 0, kkind);
}

int64_t s1_zset_count(int64_t z_ptr, int64_t k) {
    if (z_ptr == 0) return 0;
    int64_t kkind = (int64_t)(s1_m_flags((const S1MapNode *)(uintptr_t)z_ptr) & 1u);
    S1Word w = s1_map_get(z_ptr, k, kkind, 1);
    return w.tag == 0 ? w.val : 0;
}

int64_t s1_interval_from_range(int64_t lo, int64_t hi) { return s1_box_pair_rc(lo, hi, S1_PAIR_NONE); }
int64_t s1_interval_is_empty(int64_t iv_ptr) {
    if (!s1_is_heap_ptr(iv_ptr)) return 1;
    const int64_t *p = (const int64_t *)(uintptr_t)iv_ptr;
    return p[0] > p[1] ? 1 : 0;
}
int64_t s1_interval_count(int64_t iv_ptr) {
    if (!s1_is_heap_ptr(iv_ptr)) return 0;
    const int64_t *p = (const int64_t *)(uintptr_t)iv_ptr;
    return p[0] > p[1] ? 0 : (p[1] - p[0] + 1);
}

/* Integer / Bitwise / Saturating Math Builtins */
int64_t s1_math_gcd(int64_t a, int64_t b) {
    uint64_t ua = a < 0 ? (uint64_t)(-(a + 1)) + 1u : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)(-(b + 1)) + 1u : (uint64_t)b;
    while (ub != 0u) { uint64_t t = ua % ub; ua = ub; ub = t; }
    return (int64_t)ua;
}

int64_t s1_math_lcm(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    int64_t g = s1_math_gcd(a, b);
    uint64_t ua = a < 0 ? (uint64_t)(-(a + 1)) + 1u : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)(-(b + 1)) + 1u : (uint64_t)b;
    return (int64_t)((ua / (uint64_t)g) * ub);
}

int64_t s1_math_factorial(int64_t n) {
    if (n <= 1) return 1;
    int64_t acc = 1;
    for (int64_t i = 2; i <= n && i <= 20; ++i) acc *= i;
    return acc;
}

int64_t s1_math_isqrt(int64_t n) {
    if (n <= 0) return 0;
    uint64_t x = (uint64_t)n, r = 0u, bit = 1ULL << 62;
    while (bit > x) bit >>= 2;
    while (bit != 0u) {
        if (x >= r + bit) { x -= r + bit; r = (r >> 1) + bit; }
        else { r >>= 1; }
        bit >>= 2;
    }
    return (int64_t)r;
}

int64_t s1_math_clamp(int64_t x, int64_t lo, int64_t hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

int64_t s1_math_sign(int64_t x) { return (x > 0) - (x < 0); }

int64_t s1_math_abs_diff(int64_t a, int64_t b) {
    return a >= b ? (a - b) : (b - a);
}

int64_t s1_math_is_even(int64_t x) { return (x & 1) == 0 ? 1 : 0; }
int64_t s1_math_is_odd(int64_t x) { return (x & 1) != 0 ? 1 : 0; }
int64_t s1_bit_not(int64_t x) { return ~x; }
int64_t s1_math_alg_div(int64_t a, int64_t b) { return b == 0 ? 0 : (a / b); }
int64_t s1_math_midpoint(int64_t a, int64_t b) { return (a & b) + ((a ^ b) >> 1); }

int64_t s1_math_sat_add(int64_t a, int64_t b) {
    if (b > 0 && a > INT64_MAX - b) return INT64_MAX;
    if (b < 0 && a < INT64_MIN - b) return INT64_MIN;
    return a + b;
}

int64_t s1_math_sat_sub(int64_t a, int64_t b) {
    if (b < 0 && a > INT64_MAX + b) return INT64_MAX;
    if (b > 0 && a < INT64_MIN + b) return INT64_MIN;
    return a - b;
}

int64_t s1_math_sat_mul(int64_t a, int64_t b) {
    __int128 p = (__int128)a * (__int128)b;
    if (p > (__int128)INT64_MAX) return INT64_MAX;
    if (p < (__int128)INT64_MIN) return INT64_MIN;
    return (int64_t)p;
}

/* IEEE-754 Float Bit-Pattern Operations */
static double s1_f64_sqrt_impl(double x) {
    if (x < 0.0) return 0.0 / 0.0;
    if (x == 0.0 || x != x) return x;
    double g = x > 1.0 ? x : 1.0;
    for (int i = 0; i < 64; ++i) {
        double ng = 0.5 * (g + x / g);
        if (ng == g) break;
        g = ng;
    }
    return g;
}

int64_t s1_f64_bits_unary(int64_t op, int64_t x_bits) {
    double x = s1_f64_from_bits(x_bits);
    double r = x;
    switch (op) {
        case 0: r = x < 0.0 ? -x : x; break;                    /* fabs */
        case 1: r = s1_f64_sin(x); break;                       /* sin */
        case 2: r = s1_f64_cos(x); break;                       /* cos */
        case 3: r = s1_f64_tan(x); break;                       /* tan */
        case 4: r = s1_f64_exp(x); break;                       /* exp */
        case 5: r = s1_f64_log(x); break;                       /* log */
        case 6: r = s1_f64_sqrt_impl(x); break;                 /* sqrt */
        case 7: r = s1_f64_floor(x); break;                     /* floor */
        case 8: r = s1_f64_ceil(x); break;                      /* ceil */
        case 9: r = s1_f64_round(x); break;                     /* round */
        case 10: r = s1_f64_exp(x) - 1.0; break;                /* expm1 */
        case 11: r = s1_f64_log(1.0 + x); break;                /* log1p */
        case 12: r = (x >= 0.0) ? s1_f64_floor(x) : s1_f64_ceil(x); break; /* trunc */
        case 13: r = (x == 0.0) ? (0.0 / 0.0) : (1.0 / x); break;          /* inv */
        case 14: { float f = (float)x; r = (double)f; break; }  /* f32 */
        case 15: {                                              /* round_even */
            double fl = s1_f64_floor(x);
            double frac = x - fl;
            if (frac < 0.5) r = fl;
            else if (frac > 0.5) r = fl + 1.0;
            else { int64_t iv = (int64_t)fl; r = (iv & 1) ? (fl + 1.0) : fl; }
            break;
        }
        default: r = x; break;
    }
    return s1_f64_to_bits(r);
}

int64_t s1_f64_bits_binary(int64_t op, int64_t a_bits, int64_t b_bits) {
    double a = s1_f64_from_bits(a_bits), b = s1_f64_from_bits(b_bits), r = a;
    switch (op) {
        case 0: r = s1_f64_pow(a, b); break;                    /* pow */
        case 1: {                                               /* copysign */
            uint64_t ua = (uint64_t)a_bits, ub = (uint64_t)b_bits;
            return (int64_t)((ua & ~(1ULL << 63)) | (ub & (1ULL << 63)));
        }
        case 2: r = (a != a) ? b : ((b != b) ? a : (a < b ? a : b)); break; /* min_ieee */
        case 3: r = (a != a) ? b : ((b != b) ? a : (a > b ? a : b)); break; /* max_ieee */
        default: r = a; break;
    }
    return s1_f64_to_bits(r);
}

/* Wire-Format & Text Codec Helpers */
int64_t s1_bin_zigzag_encode(int64_t x) {
    return (int64_t)(((uint64_t)x << 1) ^ (uint64_t)(x >> 63));
}

int64_t s1_bin_zigzag_decode(int64_t x) {
    uint64_t u = (uint64_t)x;
    return (int64_t)((u >> 1) ^ (uint64_t)(-(int64_t)(u & 1u)));
}

int64_t s1_bin_uleb128_size(int64_t x) {
    uint64_t u = (uint64_t)x;
    int64_t n = 1;
    while (u >= 0x80u) { u >>= 7; n += 1; }
    return n;
}

int64_t s1_text_escape_needed(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c < 0x20u || c == '"' || c == '\\') return 1;
    }
    return 0;
}

int64_t s1_text_csv_needs_quote(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == ',' || c == '"' || c == '\n' || c == '\r') return 1;
    }
    return 0;
}

int64_t s1_text_tsv_forbidden_strict(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == '\t' || c == '\n' || c == '\r') return 1;
    }
    return 0;
}

int64_t s1_text_tsv_needs_escape(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == '\t' || c == '\n' || c == '\r' || c == '\\') return 1;
    }
    return 0;
}

int64_t s1_byte_to_hex(int64_t b) {
    static const char HEX[] = "0123456789abcdef";
    uint8_t u = (uint8_t)(b & 0xFF);
    S1Str *s = s1_str_alloc(2);
    s->bytes[0] = (uint8_t)HEX[u >> 4];
    s->bytes[1] = (uint8_t)HEX[u & 0x0Fu];
    return (int64_t)(uintptr_t)s;
}

int64_t s1_bytes_to_hex(int64_t bs_ptr) {
    static const char HEX[] = "0123456789abcdef";
    const S1Str *bs = s1_as_str(bs_ptr);
    if (bs->len <= 0) return s1_str_empty();
    S1Str *out = s1_str_alloc(bs->len * 2);
    for (int64_t i = 0; i < bs->len; ++i) {
        uint8_t u = bs->bytes[i];
        out->bytes[2 * i] = (uint8_t)HEX[u >> 4];
        out->bytes[2 * i + 1] = (uint8_t)HEX[u & 0x0Fu];
    }
    return (int64_t)(uintptr_t)out;
}

int64_t s1_codec_desc(int64_t tag, int64_t a0) { return s1_box_pair_rc(tag, a0, S1_PAIR_NONE); }
int64_t s1_codec_then(int64_t c0, int64_t c1) {
    if (s1_is_heap_ptr(c0)) s1_rc_dup(c0);
    if (s1_is_heap_ptr(c1)) s1_rc_dup(c1);
    return s1_box_pair_rc(c0, c1, S1_PAIR_BOTH_RC);
}
int64_t s1_codec_apply(int64_t codec, int64_t val) {
    (void)codec;
    return s1_serialize_text(val);
}

int64_t s1_linalg_dot(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    int64_t n = a->len < b->len ? a->len : b->len;
    double acc = 0.0;
    for (int64_t i = 0; i < n; ++i) {
        acc += s1_f64_from_bits(s1_arr_at(a, i)) * s1_f64_from_bits(s1_arr_at(b, i));
    }
    return s1_f64_to_bits(acc);
}

int64_t s1_linalg_norm2(int64_t a_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    double acc = 0.0;
    for (int64_t i = 0; i < a->len; ++i) {
        double v = s1_f64_from_bits(s1_arr_at(a, i));
        acc += v * v;
    }
    return s1_f64_to_bits(s1_f64_sqrt_impl(acc));
}

int64_t s1_rt_pair(int64_t a, int64_t b) { return s1_box_pair_rc(a, b, S1_PAIR_NONE); }
int64_t s1_rt_triple(int64_t a, int64_t b, int64_t c) {
    int64_t p = s1_box_alloc(3, 0);
    int64_t *w = (int64_t *)(uintptr_t)p;
    w[0] = a; w[1] = b; w[2] = c;
    return p;
}

int64_t s1_flush_stdout(void) { fflush(stdout); return 0; }
int64_t s1_read_line(void) {
    char buf[4096];
    if (!fgets(buf, (int)sizeof(buf), stdin)) return s1_str_empty();
    size_t n = strlen(buf);
    while (n > 0 && (buf[n - 1] == '\n' || buf[n - 1] == '\r')) --n;
    S1Str *s = s1_str_alloc((int64_t)n);
    if (n > 0) memcpy(s->bytes, buf, n);
    return (int64_t)(uintptr_t)s;
}
int64_t s1_io_read_file(int64_t path_ptr) {
    S1Word w = s1_fs_read_file(path_ptr, 1, 2, 3, 4);
    return w.tag == 0 ? w.val : s1_str_empty();
}
int64_t s1_io_write_file(int64_t path_ptr, int64_t data_ptr) {
    const S1Str *ps = s1_as_str(path_ptr), *ds = s1_as_str(data_ptr);
    char *cpath = (char *)malloc((size_t)ps->len + 1u);
    if (!cpath) return 0;
    if (ps->len > 0) memcpy(cpath, ps->bytes, (size_t)ps->len);
    cpath[ps->len] = '\0';
    int fd = open(cpath, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    free(cpath);
    if (fd < 0) return 0;
    int64_t off = 0;
    while (off < ds->len) {
        ssize_t n = write(fd, ds->bytes + off, (size_t)(ds->len - off));
        if (n <= 0) { close(fd); return 0; }
        off += (int64_t)n;
    }
    close(fd);
    return 1;
}
int64_t s1_ad_eval(int64_t fn_or_val, int64_t arg0) {
    if (s1_is_heap_ptr(fn_or_val)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)fn_or_val);
        if (s1_hdr_kind(h) == S1_KIND_PAIR) {
            return s1_dyn_call1(fn_or_val, arg0);
        }
    }
    return fn_or_val;
}

int64_t s1_map_new(void) { return 0; }

int64_t s1_str_first_cp(int64_t sp) {
    if (!sp) return 0;
    const S1Str *s = (const S1Str *)(uintptr_t)sp;
    if (s->len <= 0) return 0;
    uint8_t b0 = s->bytes[0];
    if (b0 < 0x80u) return (int64_t)b0;
    if ((b0 & 0xE0u) == 0xC0u && s->len >= 2) {
        return (int64_t)(((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(s->bytes[1] & 0x3Fu));
    }
    if ((b0 & 0xF0u) == 0xE0u && s->len >= 3) {
        return (int64_t)(((uint32_t)(b0 & 0x0Fu) << 12) | ((uint32_t)(s->bytes[1] & 0x3Fu) << 6) |
                         (uint32_t)(s->bytes[2] & 0x3Fu));
    }
    if ((b0 & 0xF8u) == 0xF0u && s->len >= 4) {
        return (int64_t)(((uint32_t)(b0 & 0x07u) << 18) | ((uint32_t)(s->bytes[1] & 0x3Fu) << 12) |
                         ((uint32_t)(s->bytes[2] & 0x3Fu) << 6) | (uint32_t)(s->bytes[3] & 0x3Fu));
    }
    return (int64_t)b0;
}
