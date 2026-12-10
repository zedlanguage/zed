#define ZED_NATIVE_HOST 1
static std::mutex str_mu;
static std::deque<std::string> str_pool;
static bool slice_view(W v, const uint8_t **ptr, size_t *len) {
    if (v.x != 9 && v.x != 10)
        return false;
    if (v.y < 0) {
        size_t idx = size_t(-1 - v.y);
        if (idx >= LIT_COUNT)
            return false;
        *ptr = reinterpret_cast<const uint8_t *>(lit_data[idx]);
        *len = lit_len[idx];
        return true;
    }
    size_t idx = size_t(v.y);
    std::lock_guard<std::mutex> g(str_mu);
    if (idx >= str_pool.size())
        return false;
    *ptr = reinterpret_cast<const uint8_t *>(str_pool[idx].data());
    *len = str_pool[idx].size();
    return true;
}
static W slice_alloc(I tag, const uint8_t *data, size_t len) {
    std::lock_guard<std::mutex> g(str_mu);
    size_t idx = str_pool.size();
    str_pool.emplace_back(reinterpret_cast<const char *>(data), len);
    return word(tag, I(idx));
}
static bool valid_utf8(const uint8_t *p, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t b0 = p[i];
        if (b0 < 0x80) {
            i += 1;
        } else if (b0 >= 0xC2 && b0 <= 0xDF) {
            if (i + 1 >= n || (p[i + 1] & 0xC0) != 0x80)
                return false;
            i += 2;
        } else if (b0 >= 0xE0 && b0 <= 0xEF) {
            if (i + 2 >= n || (p[i + 1] & 0xC0) != 0x80 || (p[i + 2] & 0xC0) != 0x80)
                return false;
            if ((b0 == 0xE0 && p[i + 1] < 0xA0) || (b0 == 0xED && p[i + 1] >= 0xA0))
                return false;
            i += 3;
        } else if (b0 >= 0xF0 && b0 <= 0xF4) {
            if (i + 3 >= n || (p[i + 1] & 0xC0) != 0x80 || (p[i + 2] & 0xC0) != 0x80 ||
                (p[i + 3] & 0xC0) != 0x80)
                return false;
            if ((b0 == 0xF0 && p[i + 1] < 0x90) || (b0 == 0xF4 && p[i + 1] >= 0x90))
                return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}
static size_t utf8_step(uint8_t b) {
    return b < 0x80 ? 1 : (b & 0xE0) == 0xC0 ? 2 : (b & 0xF0) == 0xE0 ? 3 : 4;
}
static uint32_t utf8_decode(const uint8_t *p, size_t *step) {
    uint8_t b0 = p[0];
    if (b0 < 0x80) {
        *step = 1;
        return b0;
    }
    if ((b0 & 0xE0) == 0xC0) {
        *step = 2;
        return ((uint32_t(b0 & 0x1F) << 6) | uint32_t(p[1] & 0x3F));
    }
    if ((b0 & 0xF0) == 0xE0) {
        *step = 3;
        return ((uint32_t(b0 & 0x0F) << 12) | (uint32_t(p[1] & 0x3F) << 6) |
                uint32_t(p[2] & 0x3F));
    }
    *step = 4;
    return ((uint32_t(b0 & 0x07) << 18) | (uint32_t(p[1] & 0x3F) << 12) |
            (uint32_t(p[2] & 0x3F) << 6) | uint32_t(p[3] & 0x3F));
}
static bool is_ws_cp(uint32_t cp) {
    return cp == ' ' || cp == '\t' || cp == '\n' || cp == '\r' || cp == 0x0B || cp == 0x0C ||
           cp == 0x85 || cp == 0xA0 || (cp >= 0x2000 && cp <= 0x200A) || cp == 0x2028 ||
           cp == 0x2029 || cp == 0x202F || cp == 0x205F || cp == 0x3000;
}
static int z_slice_cmp(W a, W b) {
    const uint8_t *pa = nullptr, *pb = nullptr;
    size_t la = 0, lb = 0;
    if (!slice_view(a, &pa, &la) || !slice_view(b, &pb, &lb))
        fault();
    size_t n = la < lb ? la : lb;
    int c = n ? memcmp(pa, pb, n) : 0;
    return c != 0 ? c : (la < lb ? -1 : la > lb ? 1 : 0);
}
static W z_str_concat(W a, W b) {
    const uint8_t *pa = nullptr, *pb = nullptr;
    size_t la = 0, lb = 0;
    if (!slice_view(a, &pa, &la) || !slice_view(b, &pb, &lb))
        return word(4, TYPE_MISMATCH);
    std::string out;
    out.reserve(la + lb);
    out.append(reinterpret_cast<const char *>(pa), la);
    out.append(reinterpret_cast<const char *>(pb), lb);
    return slice_alloc(a.x, reinterpret_cast<const uint8_t *>(out.data()), out.size());
}
FN W z_str_from_cp(W a) {
    if (a.x == 4)
        return a;
    if (a.x != 0)
        return word(4, TYPE_MISMATCH);
    if (a.y < 0 || a.y > 0x10FFFF || (a.y >= 0xD800 && a.y <= 0xDFFF))
        return word(4, INVALID);
    uint32_t cp = uint32_t(a.y);
    uint8_t buf[4];
    size_t n = 0;
    if (cp <= 0x7F) {
        buf[0] = uint8_t(cp);
        n = 1;
    } else if (cp <= 0x7FF) {
        buf[0] = uint8_t(0xC0 | (cp >> 6));
        buf[1] = uint8_t(0x80 | (cp & 0x3F));
        n = 2;
    } else if (cp <= 0xFFFF) {
        buf[0] = uint8_t(0xE0 | (cp >> 12));
        buf[1] = uint8_t(0x80 | ((cp >> 6) & 0x3F));
        buf[2] = uint8_t(0x80 | (cp & 0x3F));
        n = 3;
    } else {
        buf[0] = uint8_t(0xF0 | (cp >> 18));
        buf[1] = uint8_t(0x80 | ((cp >> 12) & 0x3F));
        buf[2] = uint8_t(0x80 | ((cp >> 6) & 0x3F));
        buf[3] = uint8_t(0x80 | (cp & 0x3F));
        n = 4;
    }
    return slice_alloc(9, buf, n);
}
FN W z_str_byte_len(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    return word(0, I(n));
}
FN W z_str_byte_at(W s, W idx) {
    if (s.x == 4)
        return s;
    if (idx.x == 4)
        return idx;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n) || idx.x != 0)
        return word(4, TYPE_MISMATCH);
    if (idx.y < 0 || size_t(idx.y) >= n)
        return word(4, BOUNDS);
    return word(0, I(p[size_t(idx.y)]));
}
FN W z_str_len(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    I chars = 0;
    for (size_t i = 0; i < n; i++)
        if ((p[i] & 0xC0) != 0x80)
            chars++;
    return word(0, chars);
}
FN W z_str_char_at(W s, W idx) {
    if (s.x == 4)
        return s;
    if (idx.x == 4)
        return idx;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n) || idx.x != 0)
        return word(4, TYPE_MISMATCH);
    if (idx.y < 0)
        return word(4, BOUNDS);
    I cur = 0;
    for (size_t i = 0; i < n;) {
        size_t step = utf8_step(p[i]);
        if (cur == idx.y)
            return slice_alloc(9, p + i, step);
        i += step;
        cur++;
    }
    return word(4, BOUNDS);
}
FN W z_str_slice(W s, W lo, W hi) {
    if (s.x == 4)
        return s;
    if (lo.x == 4)
        return lo;
    if (hi.x == 4)
        return hi;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n) || lo.x != 0 || hi.x != 0)
        return word(4, TYPE_MISMATCH);
    I c_lo = lo.y < 0 ? 0 : lo.y;
    I c_hi = hi.y < c_lo ? c_lo : hi.y;
    size_t b_lo = n, b_hi = n;
    I cur = 0;
    for (size_t i = 0; i < n;) {
        if (cur == c_lo)
            b_lo = i;
        if (cur == c_hi) {
            b_hi = i;
            break;
        }
        i += utf8_step(p[i]);
        cur++;
    }
    if (b_lo > b_hi)
        b_lo = b_hi;
    return slice_alloc(9, p + b_lo, b_hi - b_lo);
}
FN W z_str_bytes(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    return word(10, s.y);
}
FN W z_str_from_bytes(W bs) {
    if (bs.x == 4)
        return bs;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (bs.x != 10 || !slice_view(bs, &p, &n))
        return word(4, TYPE_MISMATCH);
    if (!valid_utf8(p, n))
        return word(4, BAD_ENCODING);
    return word(9, bs.y);
}
FN W z_str_codepoints(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    I cnt = 0;
    for (size_t i = 0; i < n; i++)
        if ((p[i] & 0xC0) != 0x80)
            cnt++;
    W out = z_alloc(word(6, cnt));
    I pos = 0;
    for (size_t i = 0; i < n;) {
        size_t step = 0;
        uint32_t cp = utf8_decode(p + i, &step);
        heap[int(out.y + 1 + pos)] = word(0, I(cp));
        i += step;
        pos++;
    }
    return out;
}
FN W z_str_split(W s, W sep) {
    if (s.x == 4)
        return s;
    if (sep.x == 4)
        return sep;
    const uint8_t *p = nullptr, *q = nullptr;
    size_t n = 0, m = 0;
    if (s.x != 9 || sep.x != 9 || !slice_view(s, &p, &n) || !slice_view(sep, &q, &m))
        return word(4, TYPE_MISMATCH);
    std::vector<W> parts;
    if (m == 0) {
        for (size_t i = 0; i < n;) {
            size_t step = utf8_step(p[i]);
            parts.push_back(slice_alloc(9, p + i, step));
            i += step;
        }
    } else {
        size_t start = 0;
        for (size_t i = 0; i + m <= n;) {
            if (memcmp(p + i, q, m) == 0) {
                parts.push_back(slice_alloc(9, p + start, i - start));
                i += m;
                start = i;
            } else {
                i++;
            }
        }
        parts.push_back(slice_alloc(9, p + start, n - start));
    }
    W out = z_alloc(word(6, I(parts.size())));
    for (size_t i = 0; i < parts.size(); i++)
        heap[int(out.y + 1 + I(i))] = parts[i];
    return out;
}
FN W z_str_lower(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    std::string out(reinterpret_cast<const char *>(p), n);
    for (char &c : out)
        if (c >= 'A' && c <= 'Z')
            c = char(c - 'A' + 'a');
    return slice_alloc(9, reinterpret_cast<const uint8_t *>(out.data()), out.size());
}
FN W z_str_upper(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    std::string out(reinterpret_cast<const char *>(p), n);
    for (char &c : out)
        if (c >= 'a' && c <= 'z')
            c = char(c - 'a' + 'A');
    return slice_alloc(9, reinterpret_cast<const uint8_t *>(out.data()), out.size());
}
FN W z_str_trim(W s) {
    if (s.x == 4)
        return s;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (s.x != 9 || !slice_view(s, &p, &n))
        return word(4, TYPE_MISMATCH);
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t step = 0;
        if (!is_ws_cp(utf8_decode(p + lo, &step)))
            break;
        lo += step;
    }
    while (hi > lo) {
        size_t prev = hi - 1;
        while (prev > lo && (p[prev] & 0xC0) == 0x80)
            prev--;
        size_t step = 0;
        if (!is_ws_cp(utf8_decode(p + prev, &step)))
            break;
        hi = prev;
    }
    return slice_alloc(9, p + lo, hi - lo);
}
FN W z_bytes_new(W n) {
    if (n.x != 0 || n.y < 0)
        return fault();
    std::lock_guard<std::mutex> g(str_mu);
    size_t idx = str_pool.size();
    str_pool.emplace_back(size_t(n.y), '\0');
    return word(10, I(idx));
}
FN W z_bytes_put(W b, W i, W v) {
    if (b.x != 10 || b.y < 0 || i.x != 0 || v.x != 0)
        return fault();
    std::lock_guard<std::mutex> g(str_mu);
    if (size_t(b.y) >= str_pool.size() || i.y < 0 || size_t(i.y) >= str_pool[size_t(b.y)].size())
        return fault();
    str_pool[size_t(b.y)][size_t(i.y)] = char(uint8_t(v.y & 0xFF));
    return b;
}
FN W z_bytes_len(W bs) {
    if (bs.x == 4)
        return bs;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (bs.x != 10 || !slice_view(bs, &p, &n))
        return word(4, TYPE_MISMATCH);
    return word(0, I(n));
}
FN W z_bytes_get(W bs, W idx) {
    if (bs.x == 4)
        return bs;
    if (idx.x == 4)
        return idx;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (bs.x != 10 || !slice_view(bs, &p, &n) || idx.x != 0)
        return word(4, TYPE_MISMATCH);
    if (idx.y < 0 || size_t(idx.y) >= n)
        return word(4, BOUNDS);
    return word(0, I(p[size_t(idx.y)]));
}
FN W z_bytes_slice(W bs, W lo, W hi) {
    if (bs.x == 4)
        return bs;
    if (lo.x == 4)
        return lo;
    if (hi.x == 4)
        return hi;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (bs.x != 10 || !slice_view(bs, &p, &n) || lo.x != 0 || hi.x != 0)
        return word(4, TYPE_MISMATCH);
    size_t a = lo.y < 0 ? 0 : (size_t(lo.y) > n ? n : size_t(lo.y));
    size_t b = hi.y < 0 ? 0 : (size_t(hi.y) > n ? n : size_t(hi.y));
    if (b < a)
        b = a;
    return slice_alloc(10, p + a, b - a);
}
FN W z_bytes_concat(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    if (a.x != 10 || b.x != 10)
        return word(4, TYPE_MISMATCH);
    return z_str_concat(a, b);
}
FN W z_bit_and(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    return a.x == 0 && b.x == 0 ? word(0, a.y & b.y) : fault();
}
FN W z_bit_or(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    return a.x == 0 && b.x == 0 ? word(0, a.y | b.y) : fault();
}
FN W z_bit_xor(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    return a.x == 0 && b.x == 0 ? word(0, a.y ^ b.y) : fault();
}
FN W z_bit_not(W a) {
    return a.x == 4 ? a : a.x == 0 ? word(0, ~a.y) : fault();
}
FN W z_shl(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    if (a.x != 0 || b.x != 0 || b.y < 0)
        return fault();
    return b.y >= 64 ? word(0, 0) : word(0, I(uint64_t(a.y) << unsigned(b.y)));
}
FN W z_shr(W a, W b) {
    if (a.x == 4)
        return a;
    if (b.x == 4)
        return b;
    if (a.x != 0 || b.x != 0 || b.y < 0)
        return fault();
    return b.y >= 64 ? word(0, a.y < 0 ? -1 : 0) : word(0, a.y >> unsigned(b.y));
}
FN W z_asint(W a) {
    if (a.x == 4 || a.x == 0)
        return a;
    if (a.x == 2 || a.x == 3) {
        double d = a.x == 2 ? D64(a.y) : double(D32(a.y));
        if (!std::isfinite(d))
            return word(4, NOT_FINITE);
        double t = std::trunc(d);
        if (t < -9223372036854775808.0 || t >= 9223372036854775808.0)
            return fault();
        return word(0, I(t));
    }
    return word(4, TYPE_MISMATCH);
}
static W cast_str_impl(W a, bool as_f32) {
    if (a.x == 4 || a.x == 9)
        return a;
    char buf[64];
    if (a.x == 0) {
        auto r = std::to_chars(buf, buf + 64, (long long)a.y);
        return slice_alloc(9, reinterpret_cast<const uint8_t *>(buf), size_t(r.ptr - buf));
    }
    if (a.x == 1) {
        const char *t = a.y ? "true" : "false";
        return slice_alloc(9, reinterpret_cast<const uint8_t *>(t), a.y ? 4 : 5);
    }
    if (a.x == 2 || a.x == 3) {
        double dv = a.x == 2 ? D64(a.y) : double(D32(a.y));
        if (std::isnan(dv))
            return slice_alloc(9, reinterpret_cast<const uint8_t *>("NaN"), 3);
        if (std::isinf(dv)) {
            const char *t = std::signbit(dv) ? "-inf" : "inf";
            return slice_alloc(9, reinterpret_cast<const uint8_t *>(t), std::signbit(dv) ? 4 : 3);
        }
        auto r = (as_f32 || a.x == 3) ? std::to_chars(buf, buf + 64, float(dv))
                                      : std::to_chars(buf, buf + 64, dv);
        return slice_alloc(9, reinterpret_cast<const uint8_t *>(buf), size_t(r.ptr - buf));
    }
    return word(4, TYPE_MISMATCH);
}
FN W z_asstr(W a) {
    return cast_str_impl(a, false);
}
FN W z_asf32str(W a) {
    return cast_str_impl(a, true);
}
FN W z_arr_slice(W a, W lo, W hi) {
    if (a.x == 4)
        return a;
    if (lo.x == 4)
        return lo;
    if (hi.x == 4)
        return hi;
    if (a.x != 6 || lo.x != 0 || hi.x != 0)
        return fault();
    I n = heap[int(a.y)].y;
    I s = lo.y < 0 ? 0 : (lo.y > n ? n : lo.y);
    I e = hi.y < s ? s : (hi.y > n ? n : hi.y);
    W res = z_alloc(word(6, e - s));
    for (I i = 0; i < e - s; i++)
        heap[int(res.y + 1 + i)] = heap[int(a.y + 1 + s + i)];
    return res;
}
FN W z_atom_tag(W a) {
    if (a.x == 4)
        return a;
    if (a.x == 11)
        return heap[int(a.y + 1)];
    return word(4, TYPE_MISMATCH);
}
FN W z_atom_payload(W a) {
    if (a.x == 11)
        return heap[int(a.y + 2)];
    return word(4, TYPE_MISMATCH);
}
FN W z_port_push(W port, W val) {
    if (val.x == 4)
        return val;
    const uint8_t *p = nullptr;
    size_t n = 0;
    if (val.x != 9 || !slice_view(val, &p, &n))
        return fault();
    FILE *dst = (port.y == STDERR_PORT) ? stderr : (port.y == STDOUT_PORT) ? stdout : nullptr;
    if (!dst)
        return fault();
    if (n > 0 && fwrite(p, 1, n, dst) != n)
        return fault();
    return word(5, 0);
}
static W make_range(W lo, W hi, I flags) {
    if (lo.x == 4)
        return lo;
    if (hi.x == 4)
        return hi;
    if (lo.x != 0 || (flags != 2 && hi.x != 0))
        return word(4, TYPE_MISMATCH);
    W r = z_alloc(word(12, 3));
    heap[int(r.y + 1)] = lo;
    heap[int(r.y + 2)] = hi;
    heap[int(r.y + 3)] = word(0, flags);
    return r;
}
FN W z_range_excl(W lo, W hi) {
    return make_range(lo, hi, 0);
}
FN W z_range_incl(W lo, W hi) {
    return make_range(lo, hi, 1);
}
FN W z_range_open(W lo) {
    return make_range(lo, word(0, 0), 2);
}
static I range_count(W r) {
    I lo = heap[int(r.y + 1)].y, hi = heap[int(r.y + 2)].y, fl = heap[int(r.y + 3)].y;
    if (fl == 2)
        fault();
    if (fl == 1)
        return hi < lo ? 0 : (hi - lo + 1);
    return hi <= lo ? 0 : (hi - lo);
}
FN W z_range_len(W r) {
    if (r.x == 4)
        return r;
    if (r.x != 12)
        return word(4, TYPE_MISMATCH);
    return word(0, range_count(r));
}
FN W z_range_get(W r, W idx) {
    if (r.x == 4)
        return r;
    if (idx.x == 4)
        return idx;
    if (r.x != 12 || idx.x != 0)
        return word(4, TYPE_MISMATCH);
    I lo = heap[int(r.y + 1)].y, fl = heap[int(r.y + 3)].y;
    if (idx.y < 0)
        return word(4, BOUNDS);
    if (fl != 2 && idx.y >= range_count(r))
        return word(4, BOUNDS);
    return word(0, lo + idx.y);
}
FN W z_range_contains(W r, W v) {
    if (r.x == 4)
        return r;
    if (v.x == 4)
        return v;
    if (r.x == 10) {
        const uint8_t *p = nullptr;
        size_t n = 0;
        if (slice_view(r, &p, &n) && n >= 16 && memcmp(p, "ZEDIS\x01\x00\x00", 8) == 0) {
            bool neg = (p[8] & 1) != 0;
            if (v.x != 0)
                return word(1, neg ? 1 : 0);
            uint32_t cnt = 0;
            memcpy(&cnt, p + 12, 4);
            size_t lo = 0, hi = size_t(cnt);
            bool hit = false;
            while (lo < hi) {
                size_t mid = lo + (hi - lo) / 2;
                I a = 0, b = 0;
                memcpy(&a, p + 16 + mid * 16, 8);
                memcpy(&b, p + 24 + mid * 16, 8);
                if (v.y < a)
                    hi = mid;
                else if (v.y > b)
                    lo = mid + 1;
                else {
                    hit = true;
                    break;
                }
            }
            return word(1, (hit ^ neg) ? 1 : 0);
        }
    }
    if (r.x != 12 || v.x != 0)
        return word(4, TYPE_MISMATCH);
    I lo = heap[int(r.y + 1)].y, hi = heap[int(r.y + 2)].y, fl = heap[int(r.y + 3)].y;
    bool ok = fl == 2 ? (v.y >= lo) : fl == 1 ? (v.y >= lo && v.y <= hi) : (v.y >= lo && v.y < hi);
    return word(1, ok ? 1 : 0);
}
FN W z_range_slice(W r, W s, W e) {
    if (r.x == 4)
        return r;
    if (s.x == 4)
        return s;
    if (e.x == 4)
        return e;
    if (r.x != 12 || s.x != 0 || e.x != 0)
        return word(4, TYPE_MISMATCH);
    I lo = heap[int(r.y + 1)].y, n = range_count(r);
    I a = s.y < 0 ? 0 : (s.y > n ? n : s.y);
    I b = e.y < a ? a : (e.y > n ? n : e.y);
    return make_range(word(0, lo + a), word(0, lo + b), 0);
}
