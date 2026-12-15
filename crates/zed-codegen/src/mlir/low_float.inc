FN uint64_t z_fmt_pack_f64(bool neg, int be, uint64_t mant, int mb, int bias, bool has_sz) {
    uint64_t sign64 = neg ? 0x8000000000000000UL : 0UL;
    if (be == 0 && mant == 0UL)
        return has_sz ? sign64 : 0UL;
    if (mb == 52 && bias == 1023)
        return sign64 | (uint64_t(be) << 52) | mant;
    if (be > 0)
        return sign64 | (uint64_t((be - bias) + 1023) << 52) | (mant << (52 - mb));
    int e_unb = 1 - bias;
    uint64_t top = 1UL << mb;
    uint64_t m = mant;
    while ((m & top) == 0UL) {
        m <<= 1;
        e_unb -= 1;
    }
    return sign64 | (uint64_t(e_unb + 1023) << 52) | ((m & (top - 1UL)) << (52 - mb));
}

FN uint64_t z_fmt_overflow_f64(
    bool neg, int mb, int bias, int max_e, uint64_t max_m, bool has_inf, bool has_nan, bool has_sz, bool sat
) {
    if (sat || (!has_inf && !has_nan))
        return z_fmt_pack_f64(neg, max_e, max_m, mb, bias, has_sz);
    if (has_inf)
        return (neg ? 0x8000000000000000UL : 0UL) | 0x7ff0000000000000UL;
    return 0x7ff8000000000000UL;
}

FN uint64_t z_fmt_round_mag(
    bool neg,
    int unb_e,
    uint64_t sig64,
    int mb,
    int bias,
    int emin,
    int max_e,
    uint64_t max_m,
    bool has_inf,
    bool has_nan,
    bool has_sz,
    bool sat
) {
    uint64_t zero_out = (neg && has_sz) ? 0x8000000000000000UL : 0UL;
    int be = 0;
    uint64_t mant = 0UL;
    if (unb_e >= emin) {
        int shift = 63 - mb;
        uint64_t q = sig64 >> shift;
        uint64_t rem = sig64 & ((1UL << shift) - 1UL);
        uint64_t half_ulp = 1UL << (shift - 1);
        if (rem > half_ulp || (rem == half_ulp && (q & 1UL) != 0UL))
            q += 1UL;
        be = unb_e + bias;
        if (q == (2UL << mb)) {
            q = 1UL << mb;
            be += 1;
        }
        mant = q & ((1UL << mb) - 1UL);
    } else {
        int shift_i = (63 - mb) + (emin - unb_e);
        if (shift_i >= 65)
            return zero_out;
        uint64_t q = 0UL;
        if (shift_i == 64) {
            q = (sig64 > 0x8000000000000000UL) ? 1UL : 0UL;
        } else {
            q = sig64 >> shift_i;
            uint64_t rem = sig64 & ((1UL << shift_i) - 1UL);
            uint64_t half_ulp = 1UL << (shift_i - 1);
            if (rem > half_ulp || (rem == half_ulp && (q & 1UL) != 0UL))
                q += 1UL;
        }
        if (q == 0UL)
            return zero_out;
        if (q == (1UL << mb)) {
            be = 1;
            mant = 0UL;
        } else {
            be = 0;
            mant = q;
        }
    }
    if (be > max_e || (be == max_e && mant > max_m))
        return z_fmt_overflow_f64(neg, mb, bias, max_e, max_m, has_inf, has_nan, has_sz, sat);
    return z_fmt_pack_f64(neg, be, mant, mb, bias, has_sz);
}

FN uint64_t z_fmt_e8m0_mag(bool neg, int unb_e, uint64_t sig64, bool sat) {
    if (neg)
        return 0x7ff8000000000000UL;
    uint64_t frac = sig64 & 0x7fffffffffffffffUL;
    int e = unb_e;
    if (frac > 0x4000000000000000UL || (frac == 0x4000000000000000UL && ((e + 127) & 1) != 0))
        e += 1;
    if (e < -127)
        return uint64_t(1023 - 127) << 52;
    if (e > 127)
        return sat ? (uint64_t(1023 + 127) << 52) : 0x7ff8000000000000UL;
    return uint64_t(e + 1023) << 52;
}

FN uint64_t z_fmt_dispatch(
    int fmt, bool sat, bool is_nan, bool is_inf, bool is_zero, bool neg, int unb_e, uint64_t sig64
) {
    if (fmt == 0) {
        if (is_nan)
            return 0x7ff8000000000000UL;
        if (is_inf)
            return (neg ? 0x8000000000000000UL : 0UL) | 0x7ff0000000000000UL;
        if (is_zero)
            return neg ? 0x8000000000000000UL : 0UL;
        return z_fmt_round_mag(
            neg, unb_e, sig64, 52, 1023, -1022, 2046, 0x000fffffffffffffUL, true, true, true, false
        );
    }
    if (fmt == 14) {
        if (is_nan)
            return 0x7ff8000000000000UL;
        if (is_zero)
            return sat ? (uint64_t(1023 - 127) << 52) : 0x7ff8000000000000UL;
        if (neg)
            return 0x7ff8000000000000UL;
        if (is_inf)
            return sat ? (uint64_t(1023 + 127) << 52) : 0x7ff8000000000000UL;
        return z_fmt_e8m0_mag(false, unb_e, sig64, sat);
    }
    int mb = 52;
    int bias = 1023;
    int emin = -1022;
    int max_e = 2046;
    uint64_t max_m = 0x000fffffffffffffUL;
    bool has_inf = true;
    bool has_nan = true;
    bool has_sz = true;
    if (fmt == 2) {
        mb = 23; bias = 127; emin = -126; max_e = 254; max_m = 0x7fffffUL;
    } else if (fmt == 3) {
        mb = 10; bias = 127; emin = -126; max_e = 254; max_m = 0x3ffUL;
    } else if (fmt == 4) {
        mb = 10; bias = 15; emin = -14; max_e = 30; max_m = 0x3ffUL;
    } else if (fmt == 5) {
        mb = 7; bias = 127; emin = -126; max_e = 254; max_m = 0x7fUL;
    } else if (fmt == 6) {
        mb = 3; bias = 7; emin = -6; max_e = 14; max_m = 7UL;
    } else if (fmt == 7) {
        mb = 3; bias = 7; emin = -6; max_e = 15; max_m = 6UL; has_inf = false;
    } else if (fmt == 8) {
        mb = 3; bias = 8; emin = -7; max_e = 15; max_m = 7UL; has_inf = false; has_sz = false;
    } else if (fmt == 9) {
        mb = 2; bias = 15; emin = -14; max_e = 30; max_m = 3UL;
    } else if (fmt == 10) {
        mb = 2; bias = 16; emin = -15; max_e = 31; max_m = 3UL; has_inf = false; has_sz = false;
    } else if (fmt == 11) {
        mb = 3; bias = 1; emin = 0; max_e = 3; max_m = 7UL; has_inf = false; has_nan = false;
    } else if (fmt == 12) {
        mb = 2; bias = 3; emin = -2; max_e = 7; max_m = 3UL; has_inf = false; has_nan = false;
    } else if (fmt == 13) {
        mb = 1; bias = 1; emin = 0; max_e = 3; max_m = 1UL; has_inf = false; has_nan = false;
    }
    if (is_nan)
        return 0x7ff8000000000000UL;
    if (is_inf)
        return z_fmt_overflow_f64(neg, mb, bias, max_e, max_m, has_inf, has_nan, has_sz, sat);
    if (is_zero)
        return (neg && has_sz) ? 0x8000000000000000UL : 0UL;
    return z_fmt_round_mag(
        neg, unb_e, sig64, mb, bias, emin, max_e, max_m, has_inf, has_nan, has_sz, sat
    );
}

FN W z_cast_float_fmt(W a, W tag_w) {
    if (a.x == 4)
        return a;
    if (tag_w.x == 4)
        return tag_w;
    if (tag_w.x != 0 || tag_w.y < 0 || tag_w.y > 255)
        return word(4, INVALID);
    int raw_tag = int(tag_w.y);
    int fmt = raw_tag & 127;
    bool sat = (raw_tag & 128) != 0;
    if (fmt > 14)
        return word(4, INVALID);
    if (a.x == 0) {
        if (a.y == 0)
            return word(2, I(z_fmt_dispatch(fmt, sat, false, false, true, false, 0, 0UL)));
        bool neg = a.y < 0;
        uint64_t mag = neg ? (0UL - uint64_t(a.y)) : uint64_t(a.y);
        int unb_e = 63;
        while ((mag & 0x8000000000000000UL) == 0UL) {
            mag <<= 1;
            unb_e -= 1;
        }
        return word(2, I(z_fmt_dispatch(fmt, sat, false, false, false, neg, unb_e, mag)));
    }
    uint64_t bits64 = 0UL;
    if (a.x == 2) {
        bits64 = uint64_t(a.y);
    } else if (a.x == 3) {
        bits64 = uint64_t(B64(double(D32(a.y))));
    } else {
        return fault();
    }
    bool neg = (bits64 & 0x8000000000000000UL) != 0UL;
    int exp_raw = int((bits64 >> 52) & 0x7ffUL);
    uint64_t frac = bits64 & 0x000fffffffffffffUL;
    if (exp_raw == 0x7ff) {
        bool is_nan = frac != 0UL;
        return word(2, I(z_fmt_dispatch(fmt, sat, is_nan, !is_nan, false, neg, 0, 0UL)));
    }
    if (exp_raw == 0 && frac == 0UL)
        return word(2, I(z_fmt_dispatch(fmt, sat, false, false, true, neg, 0, 0UL)));
    int unb_e = 0;
    uint64_t sig64 = 0UL;
    if (exp_raw != 0) {
        unb_e = exp_raw - 1023;
        sig64 = (0x0010000000000000UL | frac) << 11;
    } else {
        unb_e = -1022;
        sig64 = frac << 11;
        while ((sig64 & 0x8000000000000000UL) == 0UL) {
            sig64 <<= 1;
            unb_e -= 1;
        }
    }
    return word(2, I(z_fmt_dispatch(fmt, sat, false, false, false, neg, unb_e, sig64)));
}
