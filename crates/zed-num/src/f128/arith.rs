//! Pure-Rust IEEE 754 binary128 (`f128`) zero-allocation software arithmetic
//! (`+`, `-`, `*`, `/`) with exact 3-bit GRS round-to-nearest-ties-to-even.

#![forbid(unsafe_code)]

use super::{
    ABS_MASK, CANON_F128_NAN_BITS, CanonF128, EMAX, EMIN, EXP_BIAS, FRAC_MASK, IMPLICIT_BIT,
    POS_INF_BITS, SIGN_BIT,
};

pub(super) fn add_f128(a: CanonF128, b: CanonF128) -> CanonF128 {
    if a.is_nan() || b.is_nan() {
        return CanonF128::NAN;
    }
    let (sa, sb) = (a.to_bits() & SIGN_BIT, b.to_bits() & SIGN_BIT);
    if a.is_infinite() || b.is_infinite() {
        return if a.is_infinite() && b.is_infinite() && sa != sb {
            CanonF128::NAN
        } else if a.is_infinite() {
            a
        } else {
            b
        };
    }
    let (ea, ma) = unpack_finite(a.to_bits());
    let (eb, mb) = unpack_finite(b.to_bits());
    if ma == 0 && mb == 0 {
        return CanonF128::from_bits(sa & sb);
    }
    if ma == 0 {
        return b;
    }
    if mb == 0 {
        return a;
    }
    add_nonzero(sa, ea, ma, sb, eb, mb)
}

pub(super) fn mul_f128(a: CanonF128, b: CanonF128) -> CanonF128 {
    if a.is_nan() || b.is_nan() {
        return CanonF128::NAN;
    }
    let sign = (a.to_bits() ^ b.to_bits()) & SIGN_BIT;
    let a_zero = (a.to_bits() & ABS_MASK) == 0;
    let b_zero = (b.to_bits() & ABS_MASK) == 0;
    if a.is_infinite() || b.is_infinite() {
        return if a_zero || b_zero {
            CanonF128::from_bits(CANON_F128_NAN_BITS)
        } else {
            CanonF128::from_bits(sign | POS_INF_BITS)
        };
    }
    if a_zero || b_zero {
        return CanonF128::from_bits(sign);
    }
    let (ea, ma) = unpack_finite(a.to_bits());
    let (eb, mb) = unpack_finite(b.to_bits());
    let (hi, lo) = mul_u128_wide(ma, mb);
    let mut exp = ea + eb;
    let (sig, sticky) = if (hi >> 97) != 0 {
        exp += 1;
        let top = (hi << 18) | (lo >> 110);
        let rem = lo & ((1u128 << 110) - 1);
        (top, rem != 0)
    } else {
        let top = (hi << 19) | (lo >> 109);
        let rem = lo & ((1u128 << 109) - 1);
        (top, rem != 0)
    };
    round_pack_f128(sign, exp, sig, sticky)
}

pub(super) fn div_f128(a: CanonF128, b: CanonF128) -> CanonF128 {
    if a.is_nan() || b.is_nan() {
        return CanonF128::NAN;
    }
    let sign = (a.to_bits() ^ b.to_bits()) & SIGN_BIT;
    let a_zero = (a.to_bits() & ABS_MASK) == 0;
    let b_zero = (b.to_bits() & ABS_MASK) == 0;
    if a.is_infinite() {
        return if b.is_infinite() {
            CanonF128::NAN
        } else {
            CanonF128::from_bits(sign | POS_INF_BITS)
        };
    }
    if b.is_infinite() {
        return CanonF128::from_bits(sign);
    }
    if b_zero {
        return if a_zero {
            CanonF128::NAN
        } else {
            CanonF128::from_bits(sign | POS_INF_BITS)
        };
    }
    if a_zero {
        return CanonF128::from_bits(sign);
    }
    let (ea, mut rem) = unpack_finite(a.to_bits());
    let (eb, denom) = unpack_finite(b.to_bits());
    let mut exp = ea - eb;
    if rem < denom {
        rem <<= 1;
        exp -= 1;
    }
    let mut q = 0u128;
    for _ in 0..116 {
        q <<= 1;
        if rem >= denom {
            rem -= denom;
            q |= 1;
        }
        rem <<= 1;
    }
    round_pack_f128(sign, exp, q, rem != 0)
}

fn unpack_finite(bits: u128) -> (i32, u128) {
    let exp_raw = ((bits >> 112) & 0x7fff) as i32;
    let frac = bits & FRAC_MASK;
    if exp_raw != 0 {
        return (exp_raw - EXP_BIAS, IMPLICIT_BIT | frac);
    }
    if frac == 0 {
        return (0, 0);
    }
    let shift = frac.leading_zeros() - 15;
    (EMIN - (shift as i32), frac << shift)
}

fn add_nonzero(sa: u128, ea: i32, ma: u128, sb: u128, eb: i32, mb: u128) -> CanonF128 {
    let (sign, exp, big, sml, same_sign, diff) = if ea > eb || (ea == eb && ma >= mb) {
        (sa, ea, ma, mb, sa == sb, (ea - eb) as u32)
    } else {
        (sb, eb, mb, ma, sa == sb, (eb - ea) as u32)
    };
    let big_s = big << 3;
    let (sml_s, sticky) = shift_right_sticky(sml << 3, diff);
    if same_sign {
        let sum = big_s + sml_s;
        if (sum >> 116) != 0 {
            let st = sticky || (sum & 1) != 0;
            round_pack_f128(sign, exp + 1, sum >> 1, st)
        } else {
            round_pack_f128(sign, exp, sum, sticky)
        }
    } else {
        let (mut res, st) = if sticky {
            (big_s - sml_s - 1, true)
        } else {
            (big_s - sml_s, false)
        };
        if res == 0 && !st {
            return CanonF128::POS_ZERO;
        }
        let mut adj_exp = exp;
        let lz = res.leading_zeros();
        if lz > 12 {
            let sh = lz - 12;
            res <<= sh;
            adj_exp -= sh as i32;
        }
        round_pack_f128(sign, adj_exp, res, st)
    }
}

fn shift_right_sticky(val: u128, shift: u32) -> (u128, bool) {
    if shift == 0 {
        (val, false)
    } else if shift >= 128 {
        (0, val != 0)
    } else {
        let mask = (1u128 << shift) - 1;
        (val >> shift, (val & mask) != 0)
    }
}

fn round_pack_f128(sign: u128, mut exp: i32, mut sig: u128, mut sticky: bool) -> CanonF128 {
    if exp < EMIN {
        let shift = (EMIN - exp) as u32;
        let (shifted, lost) = shift_right_sticky(sig, shift);
        sig = shifted;
        sticky |= lost;
        exp = EMIN - 1;
    }
    let guard = (sig >> 2) & 1;
    let round = (sig >> 1) & 1;
    let st = sticky || (sig & 1) != 0;
    let mut mant = sig >> 3;
    if guard != 0 && (round != 0 || st || (mant & 1) != 0) {
        mant += 1;
        if exp == EMIN - 1 {
            if (mant & IMPLICIT_BIT) != 0 {
                exp = EMIN;
            }
        } else if (mant >> 113) != 0 {
            mant >>= 1;
            exp += 1;
        }
    }
    if mant == 0 {
        return CanonF128::from_bits(sign);
    }
    if exp > EMAX {
        return CanonF128::from_bits(sign | POS_INF_BITS);
    }
    if exp < EMIN {
        return CanonF128::from_bits(sign | (mant & FRAC_MASK));
    }
    let biased = (exp + EXP_BIAS) as u128;
    CanonF128::from_bits(sign | (biased << 112) | (mant & FRAC_MASK))
}

fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = u128::from(u64::MAX);
    let (a0, a1) = (a & mask, a >> 64);
    let (b0, b1) = (b & mask, b >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 & mask) + (p10 & mask);
    let lo = (p00 & mask) | (mid << 64);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (hi, lo)
}
