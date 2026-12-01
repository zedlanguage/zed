//! Exact outward-rounded IEEE 754 endpoint arithmetic (`+`, `*`, `/`) for
//! [`FloatInterval`], handling subnormal residuals and finite overflow without
//! inward rounding.

use std::cmp::Ordering;

use super::{CanonFloat, FloatInterval};

/// Decomposes a finite nonzero `f64` into `(mantissa, exp)` with
/// `|x| == mantissa * 2^exp` and `1 <= mantissa < 2^53`.
fn decompose_finite_nonzero(x: f64) -> (u64, i32) {
    let bits = x.to_bits();
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1_u64 << 52) - 1);
    if exp_bits == 0 {
        (frac, -1074)
    } else {
        ((1_u64 << 52) | frac, exp_bits - 1075)
    }
}

/// Compares the exact magnitude `|x * y|` against `|target|` for finite nonzero `f64`s.
fn cmp_abs_product(x: f64, y: f64, target: f64) -> Ordering {
    let (mx, ex) = decompose_finite_nonzero(x);
    let (my, ey) = decompose_finite_nonzero(y);
    let (mt, et) = decompose_finite_nonzero(target);
    let prod = u128::from(mx) * u128::from(my);
    let targ = u128::from(mt);
    let shift = et - (ex + ey);
    if shift >= 0 {
        let sh = u32::try_from(shift).unwrap_or(u32::MAX);
        targ.checked_shl(sh)
            .map_or(Ordering::Less, |t| prod.cmp(&t))
    } else {
        let sh = u32::try_from(-shift).unwrap_or(u32::MAX);
        prod.checked_shl(sh)
            .map_or(Ordering::Greater, |p| p.cmp(&targ))
    }
}

fn finite_overflow_f64(negative: bool) -> (f64, f64) {
    if negative {
        (f64::NEG_INFINITY, -f64::MAX)
    } else {
        (f64::MAX, f64::INFINITY)
    }
}

fn finite_underflow_f64(negative: bool) -> (f64, f64) {
    if negative {
        ((-0.0_f64).next_down(), -0.0_f64)
    } else {
        (0.0_f64, 0.0_f64.next_up())
    }
}

/// Dekker's overflow-free `FastTwoSum` rounding residual for finite `af`, `bf`,
/// and finite `s = af + bf`.
fn fast_two_sum_err(af: f64, bf: f64, s: f64) -> f64 {
    let (big, small) = if af.abs() >= bf.abs() {
        (af, bf)
    } else {
        (bf, af)
    };
    small - (s - big)
}

fn add_f64_down(af: f64, bf: f64) -> f64 {
    if af == f64::NEG_INFINITY || bf == f64::NEG_INFINITY {
        return f64::NEG_INFINITY;
    }
    if af == f64::INFINITY || bf == f64::INFINITY {
        return f64::INFINITY;
    }
    let s = af + bf;
    if !s.is_finite() {
        return finite_overflow_f64(s.is_sign_negative()).0;
    }
    if fast_two_sum_err(af, bf, s) < 0.0 {
        s.next_down()
    } else {
        s
    }
}

fn add_f64_up(af: f64, bf: f64) -> f64 {
    if af == f64::INFINITY || bf == f64::INFINITY {
        return f64::INFINITY;
    }
    if af == f64::NEG_INFINITY || bf == f64::NEG_INFINITY {
        return f64::NEG_INFINITY;
    }
    let s = af + bf;
    if !s.is_finite() {
        return finite_overflow_f64(s.is_sign_negative()).1;
    }
    if fast_two_sum_err(af, bf, s) > 0.0 {
        s.next_up()
    } else {
        s
    }
}

fn mul_f64_bounds(af: f64, bf: f64) -> Option<(f64, f64)> {
    let p = af * bf;
    if p.is_nan() {
        return None;
    }
    if !p.is_finite() {
        if af.is_infinite() || bf.is_infinite() {
            return Some((p, p));
        }
        return Some(finite_overflow_f64(p.is_sign_negative()));
    }
    if p == 0.0 {
        if af == 0.0 || bf == 0.0 {
            return Some((p, p));
        }
        return Some(finite_underflow_f64(p.is_sign_negative()));
    }
    Some(outward_from_mag_cmp(p, cmp_abs_product(af, bf, p)))
}

fn div_f64_bounds(af: f64, bf: f64) -> Option<(f64, f64)> {
    let q = af / bf;
    if q.is_nan() {
        return None;
    }
    if !q.is_finite() {
        if af.is_infinite() || bf == 0.0 {
            return Some((q, q));
        }
        return Some(finite_overflow_f64(q.is_sign_negative()));
    }
    if q == 0.0 {
        if af == 0.0 || bf.is_infinite() {
            return Some((q, q));
        }
        return Some(finite_underflow_f64(q.is_sign_negative()));
    }
    // |af / bf| vs |q| has the reverse ordering of |q * bf| vs |af|.
    Some(outward_from_mag_cmp(
        q,
        cmp_abs_product(q, bf, af).reverse(),
    ))
}

/// Given nearest-rounded finite nonzero `approx` and exact `|exact|.cmp(&|approx|)`,
/// returns `(down, up)` enclosing the exact real value.
fn outward_from_mag_cmp(approx: f64, exact_vs_approx_mag: Ordering) -> (f64, f64) {
    let neg = approx.is_sign_negative();
    match (exact_vs_approx_mag, neg) {
        (Ordering::Equal, _) => (approx, approx),
        (Ordering::Less, false) | (Ordering::Greater, true) => (approx.next_down(), approx),
        (Ordering::Greater, false) | (Ordering::Less, true) => (approx, approx.next_up()),
    }
}

pub(super) fn add_endpoint_down<F: CanonFloat>(a: F, b: F) -> F {
    F::from_f64_down(add_f64_down(a.to_f64(), b.to_f64()))
}

pub(super) fn add_endpoint_up<F: CanonFloat>(a: F, b: F) -> F {
    F::from_f64_up(add_f64_up(a.to_f64(), b.to_f64()))
}

pub(super) fn mul_endpoint_bounds<F: CanonFloat>(a: F, b: F) -> Option<(F, F)> {
    mul_f64_bounds(a.to_f64(), b.to_f64()).map(|(d, u)| (F::from_f64_down(d), F::from_f64_up(u)))
}

pub(super) fn div_endpoint_bounds<F: CanonFloat>(a: F, b: F) -> Option<(F, F)> {
    div_f64_bounds(a.to_f64(), b.to_f64()).map(|(d, u)| (F::from_f64_down(d), F::from_f64_up(u)))
}

pub(super) fn include_zero_products<F: CanonFloat>(
    zero_side: FloatInterval<F>,
    (ol, oh): (F, F),
    lo: &mut F,
    hi: &mut F,
) {
    let has_fin_neg = ol <= F::neg_zero() && oh > F::neg_inf();
    let has_fin_pos = oh >= F::pos_zero() && ol < F::pos_inf();
    let prod_neg_zero =
        (zero_side.may_pos_zero() && has_fin_neg) || (zero_side.may_neg_zero() && has_fin_pos);
    let prod_pos_zero =
        (zero_side.may_pos_zero() && has_fin_pos) || (zero_side.may_neg_zero() && has_fin_neg);
    if prod_neg_zero {
        *lo = (*lo).min(F::neg_zero());
        *hi = (*hi).max(F::neg_zero());
    }
    if prod_pos_zero {
        *lo = (*lo).min(F::pos_zero());
        *hi = (*hi).max(F::pos_zero());
    }
}

pub(super) fn div_interval<F: CanonFloat>(
    lhs: FloatInterval<F>,
    rhs: FloatInterval<F>,
) -> FloatInterval<F> {
    if lhs.is_empty() || rhs.is_empty() {
        return FloatInterval::empty();
    }
    let mut may_nan = lhs.may_nan() || rhs.may_nan();
    let (Some((l1, h1)), Some(_)) = (lhs.bounds(), rhs.bounds()) else {
        return FloatInterval::from_parts(None, may_nan);
    };
    let a_zero = lhs.may_neg_zero() || lhs.may_pos_zero();
    let b_zero = rhs.may_neg_zero() || rhs.may_pos_zero();
    let a_inf = lhs.may_neg_inf() || lhs.may_pos_inf();
    let b_inf = rhs.may_neg_inf() || rhs.may_pos_inf();
    if (a_zero && b_zero) || (a_inf && b_inf) {
        may_nan = true;
    }

    let neg_div = rhs.meet(FloatInterval::closed(F::neg_inf(), F::neg_zero(), false));
    let pos_div = rhs.meet(FloatInterval::closed(F::pos_zero(), F::pos_inf(), false));
    let mut lo = F::pos_inf();
    let mut hi = F::neg_inf();
    for piece in [neg_div, pos_div] {
        let Some((dl, dh)) = piece.bounds() else {
            continue;
        };
        for (a, b) in [(l1, dl), (l1, dh), (h1, dl), (h1, dh)] {
            if let Some((d, u)) = div_endpoint_bounds(a, b) {
                lo = lo.min(d);
                hi = hi.max(u);
            }
        }
    }
    include_inf_div_zeros((l1, h1), rhs, &mut lo, &mut hi);
    FloatInterval::from_parts((lo <= hi).then_some((lo, hi)), may_nan || lo > hi)
}

/// Ensures signed-zero quotients (`finite / ±Inf`) are included even when both
/// numerator endpoints are `±Inf` (so corner evaluation hits `Inf / Inf = NaN`).
fn include_inf_div_zeros<F: CanonFloat>(
    (l1, h1): (F, F),
    rhs: FloatInterval<F>,
    lo: &mut F,
    hi: &mut F,
) {
    let has_fin_neg = l1 <= F::neg_zero() && h1 > F::neg_inf();
    let has_fin_pos = h1 >= F::pos_zero() && l1 < F::pos_inf();
    let quot_neg_zero = (rhs.may_pos_inf() && has_fin_neg) || (rhs.may_neg_inf() && has_fin_pos);
    let quot_pos_zero = (rhs.may_pos_inf() && has_fin_pos) || (rhs.may_neg_inf() && has_fin_neg);
    if quot_neg_zero {
        *lo = (*lo).min(F::neg_zero());
        *hi = (*hi).max(F::neg_zero());
    }
    if quot_pos_zero {
        *lo = (*lo).min(F::pos_zero());
        *hi = (*hi).max(F::pos_zero());
    }
}
