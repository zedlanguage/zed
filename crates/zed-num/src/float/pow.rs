//! Faithfully rounded (`< 1 ulp`) `f64 ^ Int` exponentiation using normalized
//! double-double arithmetic with an unbounded integer binary exponent.

use std::cmp::Ordering;

use crate::float::CANON_F64_NAN_BITS;
use crate::int::Int;

/// Computes a faithfully rounded (`< 1 ulp`) `base ^ exp` for an IEEE 754 `f64`
/// base and an arbitrary exact integer exponent `exp`.
///
/// Propagates `NaN` before checking `exp == 0` (`NaN ^ 0 == NaN` per Zed
/// numeric semantics). Unlike naive `powf` or `±2^53`-clamped approximations,
/// this uses double-double binary exponentiation with a separate integer binary
/// exponent for `|exp| < 2^63` and only saturates once `|exp| >= 2^63` (where
/// even `(1 - 2^-53)^exp` provably overflows `f64::MAX` or underflows below
/// `2^-1075`).
#[must_use]
pub fn float_pow_int(base: f64, exp: &Int) -> f64 {
    if base.is_nan() {
        return f64::from_bits(CANON_F64_NAN_BITS);
    }
    if exp.is_zero() {
        return 1.0;
    }
    let odd = exp.is_odd();
    let neg_result = base.is_sign_negative() && odd;
    if base == 1.0 {
        return 1.0;
    }
    if base == -1.0 {
        return if odd { -1.0 } else { 1.0 };
    }
    if base == 0.0 {
        let mag = if exp.is_positive() {
            0.0
        } else {
            f64::INFINITY
        };
        return if neg_result { -mag } else { mag };
    }
    if base.is_infinite() {
        let mag = if exp.is_positive() {
            f64::INFINITY
        } else {
            0.0
        };
        return if neg_result { -mag } else { mag };
    }

    let base_abs = base.abs();
    let growing = base_abs > 1.0;
    let invert = exp.is_negative();
    let abs_exp = exp.abs();
    // Every finite |base| != 1 satisfies |(1 - 2^-53)^(±2^63)| beyond f64 range.
    let mag = match abs_exp.to_u64() {
        Some(e) if e < (1u64 << 63) => dd_pow_pos(base_abs, e, invert),
        _ => {
            if growing != invert {
                f64::INFINITY
            } else {
                0.0
            }
        }
    };
    if neg_result { -mag } else { mag }
}

/// Normalized positive double-double `(hi + lo) * 2^e2` with `1.0 <= hi < 2.0`.
#[derive(Clone, Copy, Debug)]
struct DoubleExp {
    hi: f64,
    lo: f64,
    e2: i64,
}

fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let v = s - a;
    let err = (a - (s - v)) + (b - v);
    (s, err)
}

fn two_prod(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    let err = a.mul_add(b, -p);
    (p, err)
}

impl DoubleExp {
    fn from_pos_f64(x: f64) -> Self {
        let bits = x.to_bits();
        let exp_bits = ((bits >> 52) & 0x7ff) as i64;
        let frac = bits & ((1u64 << 52) - 1);
        if exp_bits == 0 {
            let lz = i64::from(frac.leading_zeros()) - 11;
            let norm_frac = (frac << lz) & ((1u64 << 52) - 1);
            let hi = f64::from_bits(0x3ff0_0000_0000_0000 | norm_frac);
            Self {
                hi,
                lo: 0.0,
                e2: -1022 - lz,
            }
        } else {
            let hi = f64::from_bits(0x3ff0_0000_0000_0000 | frac);
            Self {
                hi,
                lo: 0.0,
                e2: exp_bits - 1023,
            }
        }
    }

    fn normalize(mut hi: f64, mut lo: f64, mut e2: i64) -> Self {
        let (s, e) = two_sum(hi, lo);
        hi = s;
        lo = e;
        while hi >= 2.0 {
            hi *= 0.5;
            lo *= 0.5;
            e2 += 1;
        }
        while hi < 1.0 {
            hi *= 2.0;
            lo *= 2.0;
            e2 -= 1;
        }
        Self { hi, lo, e2 }
    }

    fn mul(self, rhs: Self) -> Self {
        let (p_hi, p_lo) = two_prod(self.hi, rhs.hi);
        let cross = self.hi.mul_add(rhs.lo, self.lo * rhs.hi);
        Self::normalize(p_hi, p_lo + cross, self.e2 + rhs.e2)
    }

    fn recip(self) -> Self {
        let q1 = 1.0 / self.hi;
        let (p_hi, p_lo) = two_prod(self.hi, q1);
        let rem = (1.0 - p_hi) - p_lo - self.lo * q1;
        let q2 = rem / self.hi;
        Self::normalize(q1, q2, -self.e2)
    }

    fn to_pos_f64(self) -> f64 {
        let n = Self::normalize(self.hi, self.lo, self.e2);
        if n.e2 >= 1024 {
            return f64::INFINITY;
        }
        if n.e2 >= -1022 {
            let scale = f64::from_bits(((n.e2 + 1023) as u64) << 52);
            return n.hi * scale;
        }
        if n.e2 < -1075 {
            return 0.0;
        }
        // Single-step round-to-nearest-ties-to-even into subnormal f64.
        let shift = (-1022 - n.e2) as u32;
        let sig = (n.hi.to_bits() & ((1u64 << 52) - 1)) | (1u64 << 52);
        let mut q = sig >> shift;
        let rem = sig & ((1u64 << shift) - 1);
        let half = 1u64 << (shift - 1);
        let round_up = match rem.cmp(&half) {
            Ordering::Greater => true,
            Ordering::Less => false,
            Ordering::Equal => {
                if n.lo > 0.0 {
                    true
                } else if n.lo < 0.0 {
                    false
                } else {
                    (q & 1) != 0
                }
            }
        };
        if round_up {
            q += 1;
        }
        f64::from_bits(q)
    }
}

/// Computes `base_abs ^ exp` (inverted when `invert` is true) in normalized
/// double-double (`DoubleExp`, ~106 bits of precision) via binary exponentiation.
///
/// Error bound: assuming early squarings of `1 +/- j * 2^-53` stay exact in
/// double-double, step `k` introduces relative error `<= 2^(2k - 157)`, which is
/// amplified by at most `2^(62 - k)` over the remaining steps, giving total
/// relative error `<= 2^-69` — well inside the `2^-54` budget required for
/// faithful (`< 1 ulp`) rounding to `f64` across all `|exp| <= 2^62`.
fn dd_pow_pos(base_abs: f64, mut exp: u64, invert: bool) -> f64 {
    let growing = base_abs > 1.0;
    let mut cur = DoubleExp::from_pos_f64(base_abs);
    let mut acc = DoubleExp {
        hi: 1.0,
        lo: 0.0,
        e2: 0,
    };
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = acc.mul(cur);
            if growing && acc.e2 >= 1076 {
                return if invert { 0.0 } else { f64::INFINITY };
            }
            if !growing && acc.e2 <= -1076 {
                return if invert { f64::INFINITY } else { 0.0 };
            }
        }
        exp >>= 1;
        if exp > 0 {
            cur = cur.mul(cur);
            if growing && cur.e2 >= 1076 {
                return if invert { 0.0 } else { f64::INFINITY };
            }
            if !growing && cur.e2 <= -1076 {
                return if invert { f64::INFINITY } else { 0.0 };
            }
        }
    }
    let result = if invert { acc.recip() } else { acc };
    result.to_pos_f64()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn double_exp_subnormal_ties_and_underflow() {
        let too_tiny = DoubleExp {
            hi: 1.5,
            lo: 0.0,
            e2: -1076,
        };
        assert_eq!(too_tiny.to_pos_f64(), 0.0);

        // Exact halfway at e2 = -1075 (half = 1<<52): lo > 0 rounds up, lo <= 0 rounds to even 0.
        let half_up = DoubleExp {
            hi: 1.0,
            lo: 1e-20,
            e2: -1075,
        };
        assert_eq!(half_up.to_pos_f64(), f64::from_bits(1));

        let half_down = DoubleExp {
            hi: 1.0,
            lo: -1e-20,
            e2: -1075,
        };
        assert_eq!(half_down.to_pos_f64(), 0.0);

        let above_half = DoubleExp {
            hi: 1.5,
            lo: 0.0,
            e2: -1075,
        };
        assert_eq!(above_half.to_pos_f64(), f64::from_bits(1));
    }
}
