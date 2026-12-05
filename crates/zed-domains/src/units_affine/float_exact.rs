//! Exact RNTE rational-to-float rounding (`§4.9`) and zero-allocation FMA
//! error-free exact cross-unit float comparisons (`§4.11`).

use std::cmp::Ordering;

use zed_num::{Int, Rat};

use crate::units::BaseExpansion;
use crate::units_affine::bigfloat::eval_expansion_bigfloat;

const F64_FMA_SAFE_MIN: f64 = 1.029_511_517_893_605_8e-289; // 2^-960 (>> 2^-969)
const F32_FMA_SAFE_MIN: f32 = 1.262_177_4e-29; // 2^-96 (>> 2^-102)

/// Exact IEEE 754 round-to-nearest-ties-to-even conversion of an arbitrary [`Rat`] to `f64`.
#[must_use]
pub fn rat_to_f64_exact(r: &Rat) -> f64 {
    if r.is_zero() {
        return 0.0;
    }
    let neg = r.is_negative();
    let num = r.num_ref().abs();
    let den = r.den_ref();
    let bits = pack_ieee_from_ratio(&num, den, 53, -1022, 1023, 1023);
    let sign = if neg { 1u64 << 63 } else { 0 };
    f64::from_bits(sign | bits)
}

/// Exact IEEE 754 round-to-nearest-ties-to-even conversion of an arbitrary [`Rat`] to `f32`.
#[must_use]
pub fn rat_to_f32_exact(r: &Rat) -> f32 {
    if r.is_zero() {
        return 0.0;
    }
    let neg = r.is_negative();
    let num = r.num_ref().abs();
    let den = r.den_ref();
    let bits = pack_ieee_from_ratio(&num, den, 24, -126, 127, 127) as u32;
    let sign = if neg { 1u32 << 31 } else { 0 };
    f32::from_bits(sign | bits)
}

/// Evaluates the symbolic composite factor of `ratio_exp` (`r * pi^k * prod(b_i^q_i)`)
/// at 160-bit precision and rounds ONCE to `f64` (`§4.9`).
#[must_use]
pub fn eval_expansion_factor_f64(ratio_exp: &BaseExpansion) -> f64 {
    if let Some(exact) = ratio_exp.rational_ratio_to(&BaseExpansion::one()) {
        return rat_to_f64_exact(&exact);
    }
    eval_expansion_bigfloat(ratio_exp).to_f64()
}

/// Evaluates the symbolic composite factor of `ratio_exp` (`r * pi^k * prod(b_i^q_i)`)
/// at 160-bit precision and rounds ONCE to `f32` (`§4.9`).
#[must_use]
pub fn eval_expansion_factor_f32(ratio_exp: &BaseExpansion) -> f32 {
    if let Some(exact) = ratio_exp.rational_ratio_to(&BaseExpansion::one()) {
        return rat_to_f32_exact(&exact);
    }
    eval_expansion_bigfloat(ratio_exp).to_f32()
}

/// Exact comparison of `x * p` vs `y * q` for IEEE `f64` operands and positive
/// exact integers `p, q` (`§4.11`), using the zero-allocation FMA error-free
/// fast path whenever `p, q` are exact in `f64` and neither overflows/underflows,
/// falling back to exact significand-and-exponent `Int` products. Propagates NaN.
#[must_use]
pub fn cmp_float_scaled_f64(x: f64, p: &Int, y: f64, q: &Int) -> Option<Ordering> {
    if x.is_nan() || y.is_nan() {
        return None;
    }
    if x.is_infinite()
        || y.is_infinite()
        || x == 0.0
        || y == 0.0
        || x.is_sign_negative() != y.is_sign_negative()
    {
        return x.partial_cmp(&y);
    }
    if let (Some(pf), Some(qf)) = (exact_f64_int(p), exact_f64_int(q)) {
        let hi_x = x * pf;
        let hi_y = y * qf;
        if hi_x.is_finite()
            && hi_y.is_finite()
            && hi_x.abs() >= F64_FMA_SAFE_MIN
            && hi_y.abs() >= F64_FMA_SAFE_MIN
        {
            if hi_x != hi_y {
                return hi_x.partial_cmp(&hi_y);
            }
            let lo_x = x.mul_add(pf, -hi_x);
            let lo_y = y.mul_add(qf, -hi_y);
            return lo_x.partial_cmp(&lo_y);
        }
    }
    let (mx, ex) = decompose_f64(x);
    let (my, ey) = decompose_f64(y);
    Some(cmp_exact_decomposed(mx, ex, p, my, ey, q))
}

/// Exact comparison of `x * p` vs `y * q` for IEEE `f32` operands and positive
/// exact integers `p, q` (`§4.11`), using zero-allocation FMA fast path with
/// exact `Int` fallback and IEEE NaN propagation.
#[must_use]
pub fn cmp_float_scaled_f32(x: f32, p: &Int, y: f32, q: &Int) -> Option<Ordering> {
    if x.is_nan() || y.is_nan() {
        return None;
    }
    if x.is_infinite()
        || y.is_infinite()
        || x == 0.0
        || y == 0.0
        || x.is_sign_negative() != y.is_sign_negative()
    {
        return x.partial_cmp(&y);
    }
    if let (Some(pf), Some(qf)) = (exact_f32_int(p), exact_f32_int(q)) {
        let hi_x = x * pf;
        let hi_y = y * qf;
        if hi_x.is_finite()
            && hi_y.is_finite()
            && hi_x.abs() >= F32_FMA_SAFE_MIN
            && hi_y.abs() >= F32_FMA_SAFE_MIN
        {
            if hi_x != hi_y {
                return hi_x.partial_cmp(&hi_y);
            }
            let lo_x = x.mul_add(pf, -hi_x);
            let lo_y = y.mul_add(qf, -hi_y);
            return lo_x.partial_cmp(&lo_y);
        }
    }
    let (mx, ex) = decompose_f32(x);
    let (my, ey) = decompose_f32(y);
    Some(cmp_exact_decomposed(mx, ex, p, my, ey, q))
}

/// Exact comparison of affine readings `x * s1 + o1` vs `y * s2 + o2` on `f64` (`§4.10`).
#[must_use]
pub fn cmp_float_affine_f64(
    x: f64,
    s1: &Rat,
    o1: &Rat,
    y: f64,
    s2: &Rat,
    o2: &Rat,
) -> Option<Ordering> {
    if x.is_nan() || y.is_nan() {
        return None;
    }
    if (s1 == s2 && o1 == o2) || x.is_infinite() || y.is_infinite() {
        return x.partial_cmp(&y);
    }
    let xr = f64_to_exact_rat(x);
    let yr = f64_to_exact_rat(y);
    Some(xr.mul(s1).add(o1).cmp(&yr.mul(s2).add(o2)))
}

/// Exact comparison of affine readings `x * s1 + o1` vs `y * s2 + o2` on `f32` (`§4.10`).
#[must_use]
pub fn cmp_float_affine_f32(
    x: f32,
    s1: &Rat,
    o1: &Rat,
    y: f32,
    s2: &Rat,
    o2: &Rat,
) -> Option<Ordering> {
    if x.is_nan() || y.is_nan() {
        return None;
    }
    if (s1 == s2 && o1 == o2) || x.is_infinite() || y.is_infinite() {
        return x.partial_cmp(&y);
    }
    let xr = f32_to_exact_rat(x);
    let yr = f32_to_exact_rat(y);
    Some(xr.mul(s1).add(o1).cmp(&yr.mul(s2).add(o2)))
}

fn pack_ieee_from_ratio(num: &Int, den: &Int, prec: i32, e_min: i32, e_max: i32, bias: i32) -> u64 {
    let diff = num.bit_len() as i64 - den.bit_len() as i64;
    if diff > i64::from(e_max) + 1 {
        return ((e_max + bias + 1) as u64) << (prec - 1);
    }
    if diff < i64::from(e_min - prec) {
        return 0;
    }
    let mut e = diff as i32;
    if cmp_shifted(num, den, e) == Ordering::Less {
        e -= 1;
    }
    if e > e_max {
        return ((e_max + bias + 1) as u64) << (prec - 1);
    }
    if e < e_min - prec {
        return 0;
    }
    let subnormal = e < e_min;
    let shift = if subnormal {
        e_min - (prec - 1)
    } else {
        e - (prec - 1)
    };
    let (q, rem, denom) = div_rem_shifted(num, den, shift);
    let two_rem = rem.add(&rem);
    let round_up = match two_rem.cmp(&denom) {
        Ordering::Greater => true,
        Ordering::Equal => q.is_odd(),
        Ordering::Less => false,
    };
    let mut sig = q.as_small().unwrap_or(0) as u64;
    if round_up {
        sig += 1;
    }
    let limit = 1u64 << prec;
    if subnormal {
        return if sig >= (limit >> 1) {
            1u64 << (prec - 1)
        } else {
            sig
        };
    }
    let mut exp = e;
    if sig >= limit {
        sig >>= 1;
        exp += 1;
        if exp > e_max {
            return ((e_max + bias + 1) as u64) << (prec - 1);
        }
    }
    let biased = (exp + bias) as u64;
    let mant_mask = (1u64 << (prec - 1)) - 1;
    (biased << (prec - 1)) | (sig & mant_mask)
}

fn cmp_shifted(num: &Int, den: &Int, e: i32) -> Ordering {
    if e >= 0 {
        num.cmp(&mul_pow2(den, e as u32))
    } else {
        mul_pow2(num, (-e) as u32).cmp(den)
    }
}

fn div_rem_shifted(num: &Int, den: &Int, shift: i32) -> (Int, Int, Int) {
    let (n, d) = if shift >= 0 {
        (num.clone(), mul_pow2(den, shift as u32))
    } else {
        (mul_pow2(num, (-shift) as u32), den.clone())
    };
    let q = n.div_euclid(&d).unwrap_or(Int::zero());
    let rem = n.sub(&q.mul(&d));
    (q, rem, d)
}

pub(crate) fn mul_pow2(x: &Int, mut shift: u32) -> Int {
    let mut out = x.clone();
    while shift > 0 {
        let step = shift.min(u32::from(u16::MAX)) as u16;
        out = out.mul(&Int::pow2(step));
        shift -= u32::from(step);
    }
    out
}

fn exact_f64_int(n: &Int) -> Option<f64> {
    let v = n.as_small()?;
    if v <= 0 {
        return None;
    }
    let u = v as u64;
    ((u >> u.trailing_zeros()) < (1u64 << 53)).then_some(u as f64)
}

fn exact_f32_int(n: &Int) -> Option<f32> {
    let v = n.as_small()?;
    if v <= 0 {
        return None;
    }
    let u = v as u64;
    ((u >> u.trailing_zeros()) < (1u64 << 24)).then_some(u as f32)
}

fn decompose_f64(v: f64) -> (i64, i32) {
    let bits = v.to_bits();
    let neg = (bits >> 63) != 0;
    let biased = ((bits >> 52) & 0x7FF) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (mag, exp) = if biased == 0 {
        (frac as i64, -1074)
    } else {
        (((1u64 << 52) | frac) as i64, biased - 1075)
    };
    (if neg { -mag } else { mag }, exp)
}

fn decompose_f32(v: f32) -> (i64, i32) {
    let bits = v.to_bits();
    let neg = (bits >> 31) != 0;
    let biased = ((bits >> 23) & 0xFF) as i32;
    let frac = bits & ((1u32 << 23) - 1);
    let (mag, exp) = if biased == 0 {
        (i64::from(frac), -149)
    } else {
        (i64::from((1u32 << 23) | frac), biased - 150)
    };
    (if neg { -mag } else { mag }, exp)
}

fn f64_to_exact_rat(v: f64) -> Rat {
    if v == 0.0 {
        return Rat::zero();
    }
    let (m, e) = decompose_f64(v);
    decomposed_to_rat(m, e)
}

fn f32_to_exact_rat(v: f32) -> Rat {
    if v == 0.0 {
        return Rat::zero();
    }
    let (m, e) = decompose_f32(v);
    decomposed_to_rat(m, e)
}

fn decomposed_to_rat(m: i64, e: i32) -> Rat {
    let mi = Int::from(m);
    if e >= 0 {
        Rat::from_int(mul_pow2(&mi, e as u32))
    } else {
        Rat::new(mi, mul_pow2(&Int::one(), (-e) as u32)).unwrap_or(Rat::zero())
    }
}

fn cmp_exact_decomposed(mx: i64, ex: i32, p: &Int, my: i64, ey: i32, q: &Int) -> Ordering {
    let lhs = Int::from(mx).mul(p);
    let rhs = Int::from(my).mul(q);
    let neg = lhs.is_negative();
    let l_top = lhs.abs().bit_len() as i64 + i64::from(ex);
    let r_top = rhs.abs().bit_len() as i64 + i64::from(ey);
    if l_top != r_top {
        let mag_ord = l_top.cmp(&r_top);
        return if neg { mag_ord.reverse() } else { mag_ord };
    }
    if ex >= ey {
        mul_pow2(&lhs, (ex - ey) as u32).cmp(&rhs)
    } else {
        lhs.cmp(&mul_pow2(&rhs, (ey - ex) as u32))
    }
}
