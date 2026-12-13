/* Minimal standalone C99 runtime shim for self-compiled Zed `stage2`/`stage3` executables.
 * Zero Rust runtime, zero Cranelift, zero non-determinism.
 * Provides: chunked bump arena, persistent 32-way bitmapped vector trie (`[T]`),
 * persistent AVL tree (`Map`/`Set`), inline UTF-8 strings & `Bytes`, and POSIX CLI/FS I/O. */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef struct S1Word { int64_t tag; int64_t val; } S1Word;

/* --- 1. Chunked Deterministic Bump Arena (clean `atexit` teardown) --- */
#define S1_SLAB_BYTES (32u * 1024u * 1024u)

typedef struct S1Slab { struct S1Slab *prev; size_t cap; size_t used; uint64_t data[]; } S1Slab;
static S1Slab *g_slab = NULL;
static int g_atexit_reg = 0;

static void s1_arena_teardown(void) {
    S1Slab *cur = g_slab;
    g_slab = NULL;
    while (cur != NULL) { S1Slab *prev = cur->prev; free(cur); cur = prev; }
}

static void *s1_alloc_bytes(size_t nbytes) {
    size_t aligned = (nbytes + 7u) & ~(size_t)7u;
    if (aligned == 0u) aligned = 8u;
    if (g_slab == NULL || g_slab->used + aligned > g_slab->cap) {
        size_t cap = aligned > S1_SLAB_BYTES ? aligned : S1_SLAB_BYTES;
        S1Slab *slab = (S1Slab *)malloc(sizeof(S1Slab) + cap);
        if (slab == NULL) abort();
        slab->prev = g_slab; slab->cap = cap; slab->used = 0u;
        g_slab = slab;
        if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_arena_teardown); }
    }
    uint8_t *ptr = ((uint8_t *)g_slab->data) + g_slab->used;
    g_slab->used += aligned;
    return (void *)ptr;
}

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
    S1Str *s = (S1Str *)s1_alloc_bytes(sizeof(S1Str) + (size_t)len + 1u);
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

/* --- 3. Persistent 32-way Bitmapped Vector Trie (`[T]`, O(log_32 N)) --- */
typedef struct S1ArrNode { int64_t slots[32]; int64_t used; } S1ArrNode;
typedef struct S1Arr { int64_t len; int64_t shift; S1ArrNode *root; S1ArrNode *tail; } S1Arr;
static const S1Arr g_empty_arr = {0, 0, NULL, NULL};

static S1ArrNode *s1_node_alloc(void) {
    S1ArrNode *n = (S1ArrNode *)s1_alloc_bytes(sizeof(S1ArrNode));
    memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1ArrNode *s1_node_clone(const S1ArrNode *src) {
    S1ArrNode *n = (S1ArrNode *)s1_alloc_bytes(sizeof(S1ArrNode));
    if (src != NULL) memcpy(n, src, sizeof(S1ArrNode));
    else memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1Arr *s1_arr_alloc(int64_t len, int64_t shift, S1ArrNode *root, S1ArrNode *tail) {
    S1Arr *a = (S1Arr *)s1_alloc_bytes(sizeof(S1Arr));
    a->len = len; a->shift = shift; a->root = root; a->tail = tail;
    return a;
}

static inline int64_t s1_tail_off(int64_t len) { return len <= 0 ? 0 : (((len - 1) >> 5) << 5); }

static S1ArrNode *s1_new_path(int64_t level, S1ArrNode *leaf) {
    S1ArrNode *cur = leaf;
    for (int64_t lv = 5; lv <= level; lv += 5) {
        S1ArrNode *p = s1_node_alloc();
        p->slots[0] = (int64_t)(uintptr_t)cur;
        cur = p;
    }
    return cur;
}

static S1ArrNode *s1_push_tail(int64_t level, S1ArrNode *parent, int64_t toff, S1ArrNode *leaf) {
    int64_t sub = (toff >> level) & 31;
    S1ArrNode *ret = s1_node_clone(parent);
    if (level == 5) { ret->slots[sub] = (int64_t)(uintptr_t)leaf; }
    else {
        S1ArrNode *ch = (parent != NULL) ? (S1ArrNode *)(uintptr_t)parent->slots[sub] : NULL;
        ret->slots[sub] = (int64_t)(uintptr_t)(ch ? s1_push_tail(level - 5, ch, toff, leaf)
                                                  : s1_new_path(level - 5, leaf));
    }
    return ret;
}

static S1ArrNode *s1_leaf_for(const S1Arr *a, int64_t idx) {
    if (idx >= s1_tail_off(a->len)) return a->tail;
    S1ArrNode *node = a->root;
    for (int64_t lv = a->shift; lv > 0; lv -= 5) node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> lv) & 31];
    return node;
}

static S1ArrNode *s1_do_assoc(int64_t level, const S1ArrNode *node, int64_t idx, int64_t val) {
    S1ArrNode *ret = s1_node_clone(node);
    if (level == 0) { ret->slots[idx & 31] = val; }
    else {
        int64_t sub = (idx >> level) & 31;
        ret->slots[sub] = (int64_t)(uintptr_t)s1_do_assoc(
            level - 5, (const S1ArrNode *)(uintptr_t)node->slots[sub], idx, val);
    }
    return ret;
}

static S1ArrNode *s1_pop_tail(int64_t level, const S1ArrNode *node, int64_t idx) {
    int64_t sub = (idx >> level) & 31;
    if (level > 5) {
        S1ArrNode *nc = s1_pop_tail(level - 5, (const S1ArrNode *)(uintptr_t)node->slots[sub], idx);
        if (nc == NULL && sub == 0) return NULL;
        S1ArrNode *ret = s1_node_clone(node);
        ret->slots[sub] = (int64_t)(uintptr_t)nc;
        return ret;
    }
    if (sub == 0) return NULL;
    S1ArrNode *ret = s1_node_clone(node);
    ret->slots[sub] = 0;
    return ret;
}

int64_t s1_arr_empty(void) { return (int64_t)(uintptr_t)&g_empty_arr; }

int64_t zed_s1_arr_push(int64_t a_ptr, int64_t val) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    int64_t len = a->len, toff = s1_tail_off(len);
    if (len - toff < 32) {
        int64_t slot = len - toff;
        S1ArrNode *nt = a->tail;
        if (nt == NULL || nt->used != slot) {
            nt = s1_node_clone(a->tail);
        }
        nt->slots[slot] = val;
        nt->used = slot + 1;
        return (int64_t)(uintptr_t)s1_arr_alloc(len + 1, a->shift, a->root, nt);
    }
    S1ArrNode *nt = s1_node_alloc();
    nt->slots[0] = val;
    nt->used = 1;
    if (a->root == NULL) return (int64_t)(uintptr_t)s1_arr_alloc(len + 1, 0, a->tail, nt);
    int64_t nshift = a->shift;
    S1ArrNode *nroot;
    if ((toff >> 5) >= ((int64_t)1 << nshift)) {
        nroot = s1_node_alloc();
        nroot->slots[0] = (int64_t)(uintptr_t)a->root;
        nroot->slots[1] = (int64_t)(uintptr_t)s1_new_path(nshift, a->tail);
        nshift += 5;
    } else {
        nroot = s1_push_tail(nshift, a->root, toff, a->tail);
    }
    return (int64_t)(uintptr_t)s1_arr_alloc(len + 1, nshift, nroot, nt);
}

int64_t s1_arr_from_words(int64_t buf_ptr, int64_t len) {
    int64_t acc = s1_arr_empty();
    const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
    for (int64_t i = 0; i < len; ++i) acc = zed_s1_arr_push(acc, ws[i]);
    return acc;
}

int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    return s1_leaf_for(a, idx)->slots[idx & 31];
}

S1Word s1_arr_get_checked(int64_t a_ptr, int64_t idx, int64_t oob_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (idx < 0 || idx >= a->len) { S1Word w = {oob_tag, 0}; return w; }
    S1Word w = {0, s1_leaf_for(a, idx)->slots[idx & 31]};
    return w;
}

S1Word s1_arr_set_checked(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (idx < 0 || idx >= a->len) { S1Word w = {oob_tag, 0}; return w; }
    if (s1_leaf_for(a, idx)->slots[idx & 31] == val) { S1Word w = {0, a_ptr}; return w; }
    if (idx >= s1_tail_off(a->len)) {
        S1ArrNode *nt = s1_node_clone(a->tail);
        nt->slots[idx & 31] = val;
        nt->used = a->len - s1_tail_off(a->len);
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc(a->len, a->shift, a->root, nt)};
        return w;
    }
    S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc(a->len, a->shift,
                                                    s1_do_assoc(a->shift, a->root, idx, val), a->tail)};
    return w;
}

S1Word s1_arr_pop_checked(int64_t a_ptr, int64_t empty_tag) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (a->len <= 0) { S1Word w = {empty_tag, 0}; return w; }
    int64_t last = s1_leaf_for(a, a->len - 1)->slots[(a->len - 1) & 31];
    if (a->len == 1) { S1Word w = {0, s1_box_pair(s1_arr_empty(), last)}; return w; }
    int64_t nlen = a->len - 1;
    if ((nlen & 31) != 0) {
        S1Word w = {0, s1_box_pair((int64_t)(uintptr_t)s1_arr_alloc(nlen, a->shift, a->root, a->tail), last)};
        return w;
    }
    S1ArrNode *nt = s1_leaf_for(a, nlen - 1);
    int64_t nshift = a->shift;
    S1ArrNode *nroot = (nshift == 0) ? NULL : s1_pop_tail(nshift, a->root, nlen - 1);
    if (nroot != NULL && nshift > 0 && nroot->slots[1] == 0) {
        nroot = (S1ArrNode *)(uintptr_t)nroot->slots[0]; nshift -= 5;
    }
    S1Word w = {0, s1_box_pair((int64_t)(uintptr_t)s1_arr_alloc(nlen, nshift, nroot, nt), last)};
    return w;
}

int64_t s1_arr_slice(int64_t a_ptr, int64_t lo, int64_t hi) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    if (lo < 0) lo = 0;
    if (hi > a->len) hi = a->len;
    if (lo >= hi) return s1_arr_empty();
    if (lo == 0 && hi == a->len) return (int64_t)(uintptr_t)a;
    int64_t out = s1_arr_empty();
    for (int64_t i = lo; i < hi; ++i) out = zed_s1_arr_push(out, s1_leaf_for(a, i)->slots[i & 31]);
    return out;
}

int64_t s1_arr_concat(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : &g_empty_arr;
    int64_t out = a_ptr != 0 ? a_ptr : s1_arr_empty();
    for (int64_t i = 0; i < b->len; ++i) out = zed_s1_arr_push(out, s1_leaf_for(b, i)->slots[i & 31]);
    return out;
}

int64_t s1_arr_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 1;
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : &g_empty_arr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : &g_empty_arr;
    if (a->len != b->len) return 0;
    for (int64_t i = 0; i < a->len; ++i) {
        if (s1_leaf_for(a, i)->slots[i & 31] != s1_leaf_for(b, i)->slots[i & 31]) return 0;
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
    int64_t size, height, key, val;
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
    n->size = 1 + s1_m_sz(l) + s1_m_sz(r); n->height = 1 + (hl > hr ? hl : hr);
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
    if (c == 0) return s1_m_make(k, v, n->left, n->right);
    if (c < 0) return s1_m_balance(n->key, n->val, s1_m_insert(n->left, k, v, kkind), n->right);
    return s1_m_balance(n->key, n->val, n->left, s1_m_insert(n->right, k, v, kkind));
}

static S1MapNode *s1_m_pop_min(S1MapNode *n, S1MapNode **out_min) {
    if (n->left == NULL) { *out_min = n; return n->right; }
    return s1_m_balance(n->key, n->val, s1_m_pop_min(n->left, out_min), n->right);
}

static S1MapNode *s1_m_remove(S1MapNode *n, int64_t k, int64_t kkind) {
    if (n == NULL) return NULL;
    int c = s1_key_cmp(k, n->key, kkind);
    if (c < 0) return s1_m_balance(n->key, n->val, s1_m_remove(n->left, k, kkind), n->right);
    if (c > 0) return s1_m_balance(n->key, n->val, n->left, s1_m_remove(n->right, k, kkind));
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
void s1_init_argv(int argc, char **argv) { g_argc = argc; g_argv = argv; }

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
