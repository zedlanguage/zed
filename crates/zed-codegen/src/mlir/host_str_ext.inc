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
    constexpr size_t kHeapCap = sizeof(heap) / sizeof(heap[0]);
    if (a.y < 0 || size_t(a.y) >= kHeapCap)
        return fault();
    size_t base = size_t(a.y);
    I n = heap[base].y;
    if (n < 0 || size_t(n) > kHeapCap - 1 - base)
        return fault();
    I s = lo.y < 0 ? 0 : (lo.y > n ? n : lo.y);
    I e = hi.y < s ? s : (hi.y > n ? n : hi.y);
    W res = z_alloc(word(6, e - s));
    for (I i = 0; i < e - s; i++)
        heap[size_t(res.y) + 1 + size_t(i)] = heap[base + 1 + size_t(s + i)];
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
static bool range_in_bounds_u(I lo, I hi, I fl, uint64_t idx) {
    if (fl == 2)
        return true;
    if (fl == 1)
        return hi >= lo && idx <= (uint64_t(hi) - uint64_t(lo));
    return hi > lo && idx < (uint64_t(hi) - uint64_t(lo));
}
static bool range_count_checked(W r, I *out_n) {
    I lo = heap[int(r.y + 1)].y, hi = heap[int(r.y + 2)].y, fl = heap[int(r.y + 3)].y;
    if (fl == 2)
        return false;
    if (fl == 1) {
        if (hi < lo) {
            *out_n = 0;
            return true;
        }
        uint64_t diff = uint64_t(hi) - uint64_t(lo);
        if (diff >= uint64_t(INT64_MAX))
            return false;
        *out_n = I(diff + 1);
        return true;
    }
    if (hi <= lo) {
        *out_n = 0;
        return true;
    }
    uint64_t diff = uint64_t(hi) - uint64_t(lo);
    if (diff > uint64_t(INT64_MAX))
        return false;
    *out_n = I(diff);
    return true;
}
FN W z_range_len(W r) {
    if (r.x == 4 || r.x == 11)
        return r;
    if (r.x != 12)
        return word(4, TYPE_MISMATCH);
    I n = 0;
    if (!range_count_checked(r, &n))
        return word(4, BOUNDS);
    return word(0, n);
}
FN W z_range_get(W r, W idx) {
    if (r.x == 4 || r.x == 11)
        return r;
    if (idx.x == 4 || idx.x == 11)
        return idx;
    if (r.x != 12 || idx.x != 0)
        return word(4, TYPE_MISMATCH);
    I lo = heap[int(r.y + 1)].y, hi = heap[int(r.y + 2)].y, fl = heap[int(r.y + 3)].y;
    if (idx.y < 0 || !range_in_bounds_u(lo, hi, fl, uint64_t(idx.y)))
        return word(4, BOUNDS);
    return word(0, I(uint64_t(lo) + uint64_t(idx.y)));
}
FN W z_range_contains(W r, W v) {
    if (r.x == 4 || r.x == 11)
        return r;
    if (v.x == 4 || v.x == 11)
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
            if (size_t(cnt) > (n - 16) / 16)
                return word(4, TYPE_MISMATCH);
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
    if (r.x == 4 || r.x == 11)
        return r;
    if (s.x == 4 || s.x == 11)
        return s;
    if (e.x == 4 || e.x == 11)
        return e;
    if (r.x != 12 || s.x != 0 || e.x != 0)
        return word(4, TYPE_MISMATCH);
    I lo = heap[int(r.y + 1)].y, fl = heap[int(r.y + 3)].y;
    I a = s.y < 0 ? 0 : s.y;
    I b = e.y < a ? a : e.y;
    if (fl != 2) {
        I n = 0;
        if (range_count_checked(r, &n)) {
            if (a > n) a = n;
            if (b > n) b = n;
        }
    }
    return make_range(word(0, I(uint64_t(lo) + uint64_t(a))), word(0, I(uint64_t(lo) + uint64_t(b))), 0);
}
