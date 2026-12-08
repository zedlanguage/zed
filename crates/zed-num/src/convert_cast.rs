//! Exact IEEE 754 numeric casts (`int <-> f64`, `int <-> f32`, `rat <-> f64/f32/int`)
//! and canonical floating-point string formatting shared across `zed-kernel`,
//! `zed-stage`, `zed-codegen`, and `zed-driver` (`R9-04c/A1`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};

use crate::int::Int;
use crate::rat::Rat;

/// Truncates any finite IEEE 754 `f64` toward zero into an exact unbounded [`Int`].
///
/// Returns `None` for `NaN`, `+Inf`, and `-Inf` (mapped to `#notFinite` by callers).
#[must_use]
pub fn f64_to_int_trunc(value: f64) -> Option<Int> {
    if !value.is_finite() {
        return None;
    }
    let bits = value.to_bits();
    let neg = (bits >> 63) != 0;
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    if exp < 0 {
        return Some(Int::zero());
    }
    let frac = bits & ((1u64 << 52) - 1);
    let sig = (1u64 << 52) | frac;
    if exp <= 52 {
        let mag = (sig >> (52 - exp)) as i64;
        return Some(Int::from(if neg { -mag } else { mag }));
    }
    let shift = (exp - 52) as usize;
    let abs = BigUint::from(sig) << shift;
    let sign = if neg { Sign::Minus } else { Sign::Plus };
    Some(Int::from_bigint(BigInt::from_biguint(sign, abs)))
}

/// Converts an exact unbounded [`Int`] to IEEE 754 `f64` using exact
/// round-to-nearest-ties-to-even (single rounding, overflowing to `±Inf`).
#[must_use]
pub fn int_to_f64_round(value: &Int) -> f64 {
    if let Some(small) = value.as_small() {
        return small as f64;
    }
    let big = value.to_bigint();
    let neg = big.sign() == Sign::Minus;
    f64::from_bits(biguint_to_ieee_bits(big.magnitude(), neg, 53, 1023, 1023))
}

/// Converts an exact unbounded [`Int`] to IEEE 754 `f32` using exact
/// round-to-nearest-ties-to-even (single rounding, avoiding `f64` double rounding).
#[must_use]
pub fn int_to_f32_round(value: &Int) -> f32 {
    if let Some(small) = value.as_small() {
        return small as f32;
    }
    let big = value.to_bigint();
    let neg = big.sign() == Sign::Minus;
    f32::from_bits(biguint_to_ieee_bits(big.magnitude(), neg, 24, 127, 127) as u32)
}

/// Truncates an exact canonical [`Rat`] toward zero into an [`Int`].
#[must_use]
pub fn rat_to_int_trunc(value: &Rat) -> Int {
    Int::from_bigint(value.num().as_bigint() / value.den().as_bigint())
}

/// Converts an exact canonical [`Rat`] to IEEE 754 `f64` with exact
/// round-to-nearest-ties-to-even (handling subnormals, ties, and overflow).
#[must_use]
pub fn rat_to_f64_round(value: &Rat) -> f64 {
    let num = value.num().as_bigint();
    let den = value.den().as_bigint();
    f64::from_bits(rat_to_ieee_bits(&num, &den, 53, 1023, 1023))
}

/// Converts an exact canonical [`Rat`] to IEEE 754 `f32` with exact
/// round-to-nearest-ties-to-even (single rounding).
#[must_use]
pub fn rat_to_f32_round(value: &Rat) -> f32 {
    let num = value.num().as_bigint();
    let den = value.den().as_bigint();
    f32::from_bits(rat_to_ieee_bits(&num, &den, 24, 127, 127) as u32)
}

/// Formats an IEEE 754 `f64` canonically for `Utf8String(x: f64)`.
#[must_use]
pub fn format_f64_canonical(value: f64) -> String {
    if value.is_nan() {
        "NaN".to_owned()
    } else if value == f64::INFINITY {
        "inf".to_owned()
    } else if value == f64::NEG_INFINITY {
        "-inf".to_owned()
    } else {
        format!("{value}")
    }
}

/// Formats an IEEE 754 `f32` canonically for `Utf8String(x: f32)`.
#[must_use]
pub fn format_f32_canonical(value: f32) -> String {
    if value.is_nan() {
        "NaN".to_owned()
    } else if value == f32::INFINITY {
        "inf".to_owned()
    } else if value == f32::NEG_INFINITY {
        "-inf".to_owned()
    } else {
        format!("{value}")
    }
}

fn pack_ieee_bits(neg: bool, biased_exp: u64, frac: u64, sig_bits: u32, exp_bits: u32) -> u64 {
    let frac_bits = sig_bits - 1;
    let sign_shift = frac_bits + exp_bits;
    (u64::from(neg) << sign_shift) | (biased_exp << frac_bits) | frac
}

fn biguint_to_ieee_bits(abs: &BigUint, neg: bool, sig_bits: u32, max_exp: i32, bias: i32) -> u64 {
    let exp_bits = if sig_bits == 53 { 11 } else { 8 };
    let inf_exp = (1u64 << exp_bits) - 1;
    let bits = abs.bits();
    let mut exp = bits - 1;
    if exp > max_exp as u64 {
        return pack_ieee_bits(neg, inf_exp, 0, sig_bits, exp_bits);
    }
    let shift = bits - u64::from(sig_bits);
    let mut mant = (abs >> shift).to_u64().unwrap_or(0);
    let guard = abs.bit(shift - 1);
    let sticky = abs.trailing_zeros().is_some_and(|tz| tz < shift - 1);
    if guard && (sticky || (mant & 1) == 1) {
        mant += 1;
        if mant == (1u64 << sig_bits) {
            mant >>= 1;
            exp += 1;
            if exp > max_exp as u64 {
                return pack_ieee_bits(neg, inf_exp, 0, sig_bits, exp_bits);
            }
        }
    }
    let frac_mask = (1u64 << (sig_bits - 1)) - 1;
    pack_ieee_bits(neg, exp + bias as u64, mant & frac_mask, sig_bits, exp_bits)
}

fn rat_to_ieee_bits(num: &BigInt, den: &BigInt, sig_bits: u32, max_exp: i32, bias: i32) -> u64 {
    let exp_bits = if sig_bits == 53 { 11 } else { 8 };
    let inf_exp = (1u64 << exp_bits) - 1;
    if num.is_zero() {
        return 0;
    }
    let neg = num.sign() == Sign::Minus;
    let abs_num = num.magnitude();
    let abs_den = den.magnitude();
    let mut exp = abs_num.bits() as i64 - abs_den.bits() as i64;
    let less_than_pow = if exp >= 0 {
        *abs_num < (abs_den << (exp as usize))
    } else {
        (abs_num << ((-exp) as usize)) < *abs_den
    };
    if less_than_pow {
        exp -= 1;
    }
    if exp > i64::from(max_exp) {
        return pack_ieee_bits(neg, inf_exp, 0, sig_bits, exp_bits);
    }
    let min_normal = 1 - i64::from(bias);
    let min_sub = min_normal - i64::from(sig_bits - 1);
    if exp < min_sub - 1 {
        return pack_ieee_bits(neg, 0, 0, sig_bits, exp_bits);
    }
    let is_subnormal = exp < min_normal;
    let shift = if is_subnormal {
        -min_sub
    } else {
        i64::from(sig_bits - 1) - exp
    };
    let (scaled_num, scaled_den) = if shift >= 0 {
        (abs_num << (shift as usize), abs_den.clone())
    } else {
        (abs_num.clone(), abs_den << ((-shift) as usize))
    };
    let (q, r) = scaled_num.div_rem(&scaled_den);
    let mut mant = q.to_u64().unwrap_or(0);
    let round_up = match (&r << 1usize).cmp(&scaled_den) {
        Ordering::Greater => true,
        Ordering::Equal => (mant & 1) == 1,
        Ordering::Less => false,
    };
    if round_up {
        mant += 1;
    }
    let frac_mask = (1u64 << (sig_bits - 1)) - 1;
    if is_subnormal {
        if mant == (1u64 << (sig_bits - 1)) {
            return pack_ieee_bits(neg, 1, 0, sig_bits, exp_bits);
        }
        return pack_ieee_bits(neg, 0, mant & frac_mask, sig_bits, exp_bits);
    }
    if mant == (1u64 << sig_bits) {
        mant >>= 1;
        exp += 1;
        if exp > i64::from(max_exp) {
            return pack_ieee_bits(neg, inf_exp, 0, sig_bits, exp_bits);
        }
    }
    pack_ieee_bits(
        neg,
        (exp + i64::from(bias)) as u64,
        mant & frac_mask,
        sig_bits,
        exp_bits,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn f64_to_int_trunc_covers_exact_large_subnormal_and_non_finite() {
        assert_eq!(f64_to_int_trunc(0.0), Some(Int::zero()));
        assert_eq!(f64_to_int_trunc(-0.0), Some(Int::zero()));
        assert_eq!(f64_to_int_trunc(0.999_999), Some(Int::zero()));
        assert_eq!(f64_to_int_trunc(-0.999_999), Some(Int::zero()));
        assert_eq!(f64_to_int_trunc(f64::MIN_POSITIVE), Some(Int::zero()));
        assert_eq!(f64_to_int_trunc(42.9), Some(Int::from(42)));
        assert_eq!(f64_to_int_trunc(-42.9), Some(Int::from(-42)));
        assert_eq!(f64_to_int_trunc(f64::NAN), None);
        assert_eq!(f64_to_int_trunc(f64::INFINITY), None);
        assert_eq!(f64_to_int_trunc(f64::NEG_INFINITY), None);
        // Exact 2^70 (BigInt territory).
        let pow70 = Int::from_bigint(BigInt::from(1u8) << 70usize);
        assert_eq!(f64_to_int_trunc(2.0_f64.powi(70)), Some(pow70.clone()));
        assert_eq!(f64_to_int_trunc(-2.0_f64.powi(70)), Some(pow70.neg()));
    }

    #[test]
    fn int_to_float_round_covers_small_bigint_ties_and_overflow() {
        assert_eq!(int_to_f64_round(&Int::from(-123)), -123.0);
        assert_eq!(int_to_f32_round(&Int::from(-123)), -123.0_f32);
        // Exact BigInt tie-to-even at 2^64 + 2^10 (halfway between 2^64 and 2^64 + 2^11).
        let base64 = BigInt::from(1u128 << 64);
        let half = BigInt::from(1u64 << 10);
        assert_eq!(
            int_to_f64_round(&Int::from_bigint(&base64 + &half)),
            (1u128 << 64) as f64
        );
        assert_eq!(
            int_to_f64_round(&Int::from_bigint(&base64 + &half + 1)),
            ((1u128 << 64) + (1u128 << 11)) as f64
        );
        // Carry into next exponent and overflow to +/-Inf.
        let near_max_f64 = BigInt::from((1u64 << 53) - 1) << (1023 - 52);
        assert_eq!(int_to_f64_round(&Int::from_bigint(near_max_f64)), f64::MAX);
        let overflow_f64 = (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8);
        assert_eq!(
            int_to_f64_round(&Int::from_bigint(overflow_f64.clone())),
            f64::INFINITY
        );
        assert_eq!(
            int_to_f64_round(&Int::from_bigint(-overflow_f64)),
            f64::NEG_INFINITY
        );
        let overflow_f32 = BigInt::from(1u8) << 130usize;
        assert_eq!(
            int_to_f32_round(&Int::from_bigint(overflow_f32)),
            f32::INFINITY
        );
        // BigInt exact single-rounded f32 (2^70 + 2^46 + 1 rounds up to 2^70 + 2^47).
        let b70 = (BigInt::from(1u8) << 70usize) + (BigInt::from(1u8) << 46usize) + 1u8;
        let expected_f32 = 2.0_f32.powi(70) + 2.0_f32.powi(47);
        assert_eq!(int_to_f32_round(&Int::from_bigint(b70)), expected_f32);
    }

    #[test]
    fn rat_casts_and_canonical_float_formatting() {
        if let Ok(r) = Rat::new(Int::from(-7), Int::from(2)) {
            assert_eq!(rat_to_int_trunc(&r), Int::from(-3));
            assert_eq!(rat_to_f64_round(&r), -3.5);
            assert_eq!(rat_to_f32_round(&r), -3.5_f32);
        }
        assert_eq!(rat_to_f64_round(&Rat::zero()), 0.0);
        // Subnormal, underflow, promotion to min-normal, and overflow.
        let tiny_den = Int::from_bigint(BigInt::from(1u8) << 1074usize);
        if let Ok(sub) = Rat::new(Int::one(), tiny_den) {
            assert_eq!(rat_to_f64_round(&sub), f64::from_bits(1));
        }
        let under_den = Int::from_bigint(BigInt::from(1u8) << 1080usize);
        if let Ok(u) = Rat::new(Int::one(), under_den) {
            assert_eq!(rat_to_f64_round(&u), 0.0);
        }
        let promo_num = Int::from_bigint((BigInt::from(1u64 << 53) - 1u8) << 1usize);
        let promo_den = Int::from_bigint(BigInt::from(1u8) << 1076usize);
        if let Ok(p) = Rat::new(promo_num, promo_den) {
            assert_eq!(rat_to_f64_round(&p), f64::MIN_POSITIVE);
        }
        let huge_num = Int::from_bigint(BigInt::from(1u8) << 1025usize);
        if let Ok(h) = Rat::new(huge_num, Int::one()) {
            assert_eq!(rat_to_f64_round(&h), f64::INFINITY);
        }
        // Carry into overflow exponent (`(2^54 - 1) / 2 * 2^(1023 - 52)`).
        let carry_num = Int::from_bigint((BigInt::from(1u64 << 54) - 1u8) << (1023 - 53));
        if let Ok(c) = Rat::new(carry_num, Int::one()) {
            assert_eq!(rat_to_f64_round(&c), f64::INFINITY);
        }
        // Negative-shift path (num much bigger than den, normal).
        let big_int_rat = Int::from_bigint(BigInt::from(1u8) << 80usize);
        if let Ok(br) = Rat::new(big_int_rat, Int::one()) {
            assert_eq!(rat_to_f64_round(&br), 2.0_f64.powi(80));
        }
        // Tie-to-even in rational rounding: (2^53 + 1) / 2 -> 2^52 (even) vs (2^53 + 3) / 2 -> 2^52 + 2.
        let t1 = Int::from((1i64 << 53) + 1);
        let t2 = Int::from((1i64 << 53) + 3);
        if let (Ok(r1), Ok(r2)) = (Rat::new(t1, Int::from(2)), Rat::new(t2, Int::from(2))) {
            assert_eq!(rat_to_f64_round(&r1), (1u64 << 52) as f64);
            assert_eq!(rat_to_f64_round(&r2), ((1u64 << 52) + 2) as f64);
        }
        assert_eq!(format_f64_canonical(f64::NAN), "NaN");
        assert_eq!(format_f64_canonical(f64::INFINITY), "inf");
        assert_eq!(format_f64_canonical(f64::NEG_INFINITY), "-inf");
        assert_eq!(format_f64_canonical(-0.0), "-0");
        assert_eq!(format_f64_canonical(3.5), "3.5");
        assert_eq!(format_f32_canonical(f32::NAN), "NaN");
        assert_eq!(format_f32_canonical(f32::INFINITY), "inf");
        assert_eq!(format_f32_canonical(f32::NEG_INFINITY), "-inf");
        assert_eq!(format_f32_canonical(0.1_f32), "0.1");
    }
}
