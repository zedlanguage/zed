//! Exact outward-rounded rational elementary function enclosures
//! (`sqrt`, `exp`, `log`, `sin`, `cos`) for [`super::interval::RatInterval`].
//!
//! Every enclosure uses proved truncation remainder bounds, dynamic power-of-two
//! normalization (`sqrt`, `log`), convergence guards (`sin`, `cos`), and outward
//! dyadic rounding so `lo <= f(x) <= hi` holds over the real numbers in `O(1)`.

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};

use super::interval::{RatInterval, round_down_if_wide, round_up_if_wide};
use super::{FpTaylorError, rat_inv_pow2, rat_pow2};

/// Maximum binary shift for dynamic `sqrt` normalization (`2^-2048 .. 2^2048`).
const MAX_SQRT_HALF_EXP: i64 = 1024;
/// Maximum binary shift for `log` normalization (`2^-16384 .. 2^16384`).
const MAX_LOG_EXP: i64 = 16_384;

/// Exact integer square root `floor(sqrt(n))` for `n >= 0` (iterative Newton).
fn int_isqrt(n: &Int) -> Int {
    if !n.is_positive() {
        return Int::zero();
    }
    let bits = n.bit_len();
    let half = u16::try_from(bits.div_ceil(2)).unwrap_or(u16::MAX);
    let mut x = Int::pow2(half);
    let two = Int::from(2);
    loop {
        let q = n.div_floor(&x).unwrap_or_default();
        let next = x.add(&q).div_floor(&two).unwrap_or_default();
        if next >= x {
            return x;
        }
        x = next;
    }
}

/// Normalizes `r > 0` as `r = r_norm * 2^(2*q)` with `r_norm in [1/2, 4)`.
fn normalize_sqrt_arg(r: &Rat) -> Option<(Rat, i64)> {
    let mag = (r.num_ref().bit_len() as i64) - (r.den_ref().bit_len() as i64);
    let q = mag.div_euclid(2);
    if q.abs() > MAX_SQRT_HALF_EXP {
        return None;
    }
    let shift2 = (q.unsigned_abs() * 2) as u16;
    let r_norm = if q >= 0 {
        r.mul(&rat_inv_pow2(shift2))
    } else {
        r.mul(&rat_pow2(shift2))
    };
    Some((r_norm, q))
}

fn rescale_pow2(v: &Rat, q: i64) -> Rat {
    let sh = q.unsigned_abs() as u16;
    if q >= 0 {
        v.mul(&rat_pow2(sh))
    } else {
        v.mul(&rat_inv_pow2(sh))
    }
}

/// Sound lower bound on `sqrt(r)` for `r >= 0` (`> 0` for all `r in [2^-2048, 2^2048]`).
pub(super) fn rat_sqrt_lo(r: &Rat, node: u32, iv: &RatInterval) -> Result<Rat, FpTaylorError> {
    if !r.is_positive() {
        return Ok(Rat::zero());
    }
    let Some((rn, q)) = normalize_sqrt_arg(r) else {
        return Err(FpTaylorError::DomainViolation {
            op: "sqrt",
            node,
            interval: iv.clone(),
        });
    };
    let k: u16 = 48;
    let scaled = rn.mul(&rat_pow2(k * 2)).floor();
    let s = int_isqrt(&scaled);
    let base = Rat::new(s, Int::pow2(k)).unwrap_or_default();
    Ok(rescale_pow2(&base, q))
}

/// Sound upper bound on `sqrt(r)` for `r >= 0`.
pub(super) fn rat_sqrt_hi(r: &Rat, node: u32, iv: &RatInterval) -> Result<Rat, FpTaylorError> {
    if !r.is_positive() {
        return Ok(Rat::zero());
    }
    let Some((rn, q)) = normalize_sqrt_arg(r) else {
        return Err(FpTaylorError::DomainViolation {
            op: "sqrt",
            node,
            interval: iv.clone(),
        });
    };
    let k: u16 = 48;
    let scaled = rn.mul(&rat_pow2(k * 2)).ceil();
    let mut s = int_isqrt(&scaled);
    if s.mul(&s) < scaled {
        s = s.add(&Int::one());
    }
    let base = Rat::new(s, Int::pow2(k)).unwrap_or_default();
    Ok(rescale_pow2(&base, q))
}

/// Proved rational enclosure of `exp(r)` via argument halving + degree-12 Taylor.
#[must_use]
pub(super) fn exp_point(r: &Rat) -> RatInterval {
    let mut t = r.clone();
    let mut halvings: u32 = 0;
    let half = rat_inv_pow2(1);
    while t.abs() > half {
        t = t.mul(&half);
        halvings += 1;
    }
    let mut sum = Rat::one();
    let mut term = Rat::one();
    for k in 1u64..=12 {
        let k_rat = Rat::from_int(Int::from(k));
        term = term.mul(&t).div(&k_rat).unwrap_or_default();
        sum = sum.add(&term);
    }
    // Since |t| <= 1/2, exp(t) < exp(1/2) < 2, so |R_13(t)| <= 2 * |t|^13 / 13!.
    let abs_t = t.abs();
    let next_term = term
        .abs()
        .mul(&abs_t)
        .div(&Rat::from_int(Int::from(13)))
        .unwrap_or_default();
    let rem = next_term.mul(&Rat::from_int(Int::from(2)));
    let mut iv = RatInterval {
        lo: round_down_if_wide(&sum.sub(&rem)),
        hi: round_up_if_wide(&sum.add(&rem)),
    };
    if iv.lo.is_negative() {
        iv.lo = Rat::zero();
    }
    for _ in 0..halvings {
        iv = iv.mul(&iv);
    }
    iv
}

/// Proved rational enclosure of `ln(u)` for `u > 0` via exact `u = 2^k * m`, `m in [3/4, 3/2]`.
pub(super) fn log_point(
    r: &Rat,
    node: u32,
    iv: &RatInterval,
) -> Result<RatInterval, FpTaylorError> {
    if !r.is_positive() {
        return Err(FpTaylorError::DomainViolation {
            op: "log",
            node,
            interval: iv.clone(),
        });
    }
    let raw_k: i64 = (r.num_ref().bit_len() as i64) - (r.den_ref().bit_len() as i64);
    if raw_k.abs() > MAX_LOG_EXP {
        return Err(FpTaylorError::DomainViolation {
            op: "log",
            node,
            interval: iv.clone(),
        });
    }
    let s = raw_k.unsigned_abs() as u16;
    let mut k = if raw_k >= 0 {
        i64::from(s)
    } else {
        -i64::from(s)
    };
    let mut m = if raw_k >= 0 {
        r.mul(&rat_inv_pow2(s))
    } else {
        r.mul(&rat_pow2(s))
    };
    let three_quarters = Rat::new(Int::from(3), Int::from(4)).unwrap_or_default();
    let three_halves = Rat::new(Int::from(3), Int::from(2)).unwrap_or_default();
    let two = Rat::from_int(Int::from(2));
    let half = rat_inv_pow2(1);
    while m > three_halves {
        m = m.mul(&half);
        k += 1;
    }
    while m < three_quarters {
        m = m.mul(&two);
        k -= 1;
    }
    let ln_m = log_near_one(&m);
    if k == 0 {
        return Ok(ln_m);
    }
    let ln2 = log_near_one(&two);
    let k_iv = RatInterval::from_i64(k);
    Ok(ln_m.add(&k_iv.mul(&ln2)))
}

/// Proved enclosure of `ln(u) = 2 * atanh((u - 1) / (u + 1))` for `u in [3/4, 2]`.
fn log_near_one(u: &Rat) -> RatInterval {
    let z = u
        .sub(&Rat::one())
        .div(&u.add(&Rat::one()))
        .unwrap_or_default();
    let z2 = z.mul(&z);
    let mut sum = Rat::zero();
    let mut pow = z;
    for j in 0u64..14 {
        let denom = Rat::from_int(Int::from(2 * j + 1));
        sum = sum.add(&pow.div(&denom).unwrap_or_default());
        pow = pow.mul(&z2);
    }
    // |z| <= 1/3 => 1 - z^2 >= 8/9; remainder <= 2 * |pow| / (29 * (1 - z^2)).
    let two = Rat::from_int(Int::from(2));
    let one_minus_z2 = Rat::one().sub(&z2);
    let rem = two
        .mul(&pow.abs())
        .div(&Rat::from_int(Int::from(29)).mul(&one_minus_z2))
        .unwrap_or_default();
    let center = two.mul(&sum);
    RatInterval {
        lo: round_down_if_wide(&center.sub(&rem)),
        hi: round_up_if_wide(&center.add(&rem)),
    }
}

/// Sound enclosure of `pi` via Machin's formula `16*atan(1/5) - 4*atan(1/239)`.
fn pi_interval() -> RatInterval {
    let a = atan_recip_int(5, 14);
    let b = atan_recip_int(239, 6);
    RatInterval::from_i64(16)
        .mul(&a)
        .sub(&RatInterval::from_i64(4).mul(&b))
}

fn atan_recip_int(d: i64, terms: u64) -> RatInterval {
    let inv_d = Rat::new(Int::one(), Int::from(d)).unwrap_or_default();
    let inv_d2 = inv_d.mul(&inv_d);
    let mut sum = Rat::zero();
    let mut pow = inv_d;
    for k in 0..terms {
        let term = pow
            .div(&Rat::from_int(Int::from(2 * k + 1)))
            .unwrap_or_default();
        sum = if k % 2 == 0 {
            sum.add(&term)
        } else {
            sum.sub(&term)
        };
        pow = pow.mul(&inv_d2);
    }
    let rem = pow
        .div(&Rat::from_int(Int::from(2 * terms + 1)))
        .unwrap_or_default();
    RatInterval {
        lo: round_down_if_wide(&sum.sub(&rem)),
        hi: round_up_if_wide(&sum.add(&rem)),
    }
}

/// Sound interval enclosure of `sin(iv)` (`is_sin == true`) or `cos(iv)`.
#[must_use]
pub(super) fn trig_interval(iv: &RatInterval, is_sin: bool) -> RatInterval {
    let unit = RatInterval {
        lo: Rat::from_int(Int::from(-1)),
        hi: Rat::one(),
    };
    let half_w = iv.hi.sub(&iv.lo).mul(&rat_inv_pow2(1));
    if half_w >= Rat::from_int(Int::from(2)) {
        return unit;
    }
    let mid = iv.midpoint();
    let two_pi = pi_interval().mul(&RatInterval::from_i64(2));
    let k = mid
        .div(&two_pi.midpoint())
        .unwrap_or_default()
        .add(&rat_inv_pow2(1))
        .floor();
    let red = RatInterval::point(mid).sub(&RatInterval::point(Rat::from_int(k)).mul(&two_pi));
    let red_mid = red.midpoint();
    let total_r = half_w.add(&red.hi.sub(&red.lo).mul(&rat_inv_pow2(1)));
    if total_r >= Rat::from_int(Int::from(2)) || red_mid.abs() > Rat::from_int(Int::from(4)) {
        return unit;
    }
    let (s_mid, c_mid) = sin_cos_small_point(&red_mid);
    let (val_mid, deriv_mid) = if is_sin {
        (s_mid, c_mid)
    } else {
        (c_mid, s_mid.neg())
    };
    let delta = RatInterval {
        lo: total_r.neg(),
        hi: total_r.clone(),
    };
    let quad_rem = total_r.mul(&total_r).mul(&rat_inv_pow2(1));
    val_mid
        .add(&deriv_mid.mul(&delta))
        .inflate(&quad_rem)
        .clamp_unit()
}

/// Alternating Taylor enclosure of `(sin(t), cos(t))` for `|t| <= 4`.
fn sin_cos_small_point(t: &Rat) -> (RatInterval, RatInterval) {
    let t2 = t.mul(t);
    let mut sin_sum = Rat::zero();
    let mut cos_sum = Rat::zero();
    let mut sin_term = t.clone();
    let mut cos_term = Rat::one();
    for k in 0u64..12 {
        if k % 2 == 0 {
            sin_sum = sin_sum.add(&sin_term);
            cos_sum = cos_sum.add(&cos_term);
        } else {
            sin_sum = sin_sum.sub(&sin_term);
            cos_sum = cos_sum.sub(&cos_term);
        }
        let s_den = Rat::from_int(Int::from((2 * k + 2) * (2 * k + 3)));
        let c_den = Rat::from_int(Int::from((2 * k + 1) * (2 * k + 2)));
        sin_term = sin_term.mul(&t2).div(&s_den).unwrap_or_default();
        cos_term = cos_term.mul(&t2).div(&c_den).unwrap_or_default();
    }
    let s_rem = sin_term.abs();
    let c_rem = cos_term.abs();
    let s_iv = RatInterval {
        lo: round_down_if_wide(&sin_sum.sub(&s_rem)),
        hi: round_up_if_wide(&sin_sum.add(&s_rem)),
    }
    .clamp_unit();
    let c_iv = RatInterval {
        lo: round_down_if_wide(&cos_sum.sub(&c_rem)),
        hi: round_up_if_wide(&cos_sum.add(&c_rem)),
    }
    .clamp_unit();
    (s_iv, c_iv)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn log_point_rejects_non_positive_and_reduces_sub_three_quarters() {
        let zero_iv = RatInterval::point(Rat::zero());
        assert!(matches!(
            log_point(&Rat::zero(), 7, &zero_iv),
            Err(FpTaylorError::DomainViolation {
                op: "log",
                node: 7,
                ..
            })
        ));
        let neg = Rat::from_int(Int::from(-1));
        assert!(matches!(
            log_point(&neg, 8, &RatInterval::point(neg.clone())),
            Err(FpTaylorError::DomainViolation {
                op: "log",
                node: 8,
                ..
            })
        ));
        let r = Rat::new(Int::from(5), Int::from(7)).unwrap_or_default();
        let ln_r = log_point(&r, 9, &RatInterval::point(r.clone())).unwrap();
        assert!(ln_r.hi.is_negative());
        assert_eq!(int_isqrt(&Int::zero()), Int::zero());
        assert!(matches!(
            rat_sqrt_hi(&rat_pow2(2_100), 10, &zero_iv),
            Err(FpTaylorError::DomainViolation { op: "sqrt", .. })
        ));
        assert!(matches!(
            log_point(&rat_pow2(16_400), 11, &zero_iv),
            Err(FpTaylorError::DomainViolation { op: "log", .. })
        ));
    }
}
