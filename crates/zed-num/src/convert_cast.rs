//! Exact IEEE 754 numeric casts (`int <-> f64`, `int <-> f32`, `rat <-> f64/f32/int`)
//! and canonical floating-point string formatting shared across `zed-kernel`,
//! `zed-stage`, `zed-codegen`, and `zed-driver` (`R9-04c/A1`).

#![forbid(unsafe_code)]

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{ToPrimitive, Zero};

use crate::int::Int;
use crate::rat::{Rat, pack_ieee_from_ratio};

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
/// round-to-nearest-ties-to-even (handling subnormals, ties, and overflow in
/// `O(bit_len)` time, with `O(1)` zero-shift exit for out-of-range exponents).
#[must_use]
pub fn rat_to_f64_round(value: &Rat) -> f64 {
    value.to_f64_rne()
}

/// Converts an exact canonical [`Rat`] to IEEE 754 `f32` with exact
/// round-to-nearest-ties-to-even (single rounding, `O(bit_len)` time).
#[must_use]
pub fn rat_to_f32_round(value: &Rat) -> f32 {
    value.to_f32_rne()
}

/// Parses a strict base-10 integer string for `int(s: Utf8String)`
/// (`design/06-04 §4.3(6)`): optional leading `+`/`-` followed by one or more
/// ASCII decimal digits (`int("007") == 7`, `int("0x1F") == None`, zero
/// whitespace or underscore tolerance).
#[must_use]
pub fn parse_int_str(raw: &str) -> Option<Int> {
    let bytes = raw.as_bytes();
    let (neg, digits) = match bytes.first() {
        Some(b'-') => (true, &bytes[1..]),
        Some(b'+') => (false, &bytes[1..]),
        _ => (false, bytes),
    };
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    if digits.len() <= 18 {
        let mut acc: i64 = 0;
        for &b in digits {
            acc = acc * 10 + i64::from(b - b'0');
        }
        return Some(Int::from(if neg { -acc } else { acc }));
    }
    let mag = BigUint::parse_bytes(digits, 10)?;
    let sign = if neg && !mag.is_zero() {
        Sign::Minus
    } else if mag.is_zero() {
        Sign::NoSign
    } else {
        Sign::Plus
    };
    Some(Int::from_bigint(BigInt::from_biguint(sign, mag)))
}

/// Parses a strict finite decimal IEEE-754 `f64` string for `f64(s: Utf8String)`
/// (`design/06-04 §4.3(6)`): rejects empty input, whitespace, `NaN`, and `inf`.
///
/// Rounds directly via exact `BigUint`/`rat_to_ieee_bits` so standalone AOT ELFs
/// do not link `core::num::dec2flt` tables.
#[must_use]
pub fn parse_f64_str(raw: &str) -> Option<f64> {
    let bytes = raw.as_bytes();
    let (neg, mut i) = match bytes.first()? {
        b'-' => (true, 1),
        b'+' => (false, 1),
        _ => (false, 0),
    };
    let mut digits = Vec::new();
    let mut exp_shift: i64 = 0;
    let mut sticky = false;
    let mut saw_digit = false;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        saw_digit = true;
        push_dec_digit(&mut digits, bytes[i], false, &mut exp_shift, &mut sticky);
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'.' {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            saw_digit = true;
            push_dec_digit(&mut digits, bytes[i], true, &mut exp_shift, &mut sticky);
            i += 1;
        }
    }
    if !saw_digit {
        return None;
    }
    let exp10 = parse_opt_dec_exp(bytes, &mut i)?;
    if i != bytes.len() {
        return None;
    }
    if digits.is_empty() {
        return Some(if neg { -0.0 } else { 0.0 });
    }
    if sticky {
        digits.push(b'1');
        exp_shift -= 1;
    }
    let mut net_exp = exp10.saturating_add(exp_shift);
    let sci_exp = net_exp.saturating_add(digits.len() as i64 - 1);
    if sci_exp > 309 {
        return None;
    }
    if sci_exp < -325 {
        return Some(if neg { -0.0 } else { 0.0 });
    }
    while digits.len() > 1 && digits.last() == Some(&b'0') {
        digits.pop();
        net_exp += 1;
    }
    let mag = BigUint::parse_bytes(&digits, 10)?;
    let (num, den) = if net_exp >= 0 {
        let p = BigUint::from(10u8).pow(net_exp as u32);
        (
            Int::from_bigint(BigInt::from_biguint(Sign::Plus, mag * p)),
            Int::one(),
        )
    } else {
        let p = BigUint::from(10u8).pow((-net_exp) as u32);
        (
            Int::from_bigint(BigInt::from_biguint(Sign::Plus, mag)),
            Int::from_bigint(BigInt::from_biguint(Sign::Plus, p)),
        )
    };
    let sign = if neg { 1u64 << 63 } else { 0 };
    let val = f64::from_bits(sign | pack_ieee_from_ratio(&num, &den, 53, -1022, 1023, 1023));
    val.is_finite().then_some(val)
}

fn push_dec_digit(
    digits: &mut Vec<u8>,
    b: u8,
    after_dot: bool,
    exp_shift: &mut i64,
    sticky: &mut bool,
) {
    if digits.is_empty() && b == b'0' {
        if after_dot {
            *exp_shift = exp_shift.saturating_sub(1);
        }
    } else if digits.len() < 770 {
        digits.push(b);
        if after_dot {
            *exp_shift = exp_shift.saturating_sub(1);
        }
    } else {
        if !after_dot {
            *exp_shift = exp_shift.saturating_add(1);
        }
        if b != b'0' {
            *sticky = true;
        }
    }
}

fn parse_opt_dec_exp(bytes: &[u8], i: &mut usize) -> Option<i64> {
    if *i >= bytes.len() || !matches!(bytes[*i], b'e' | b'E') {
        return Some(0);
    }
    *i += 1;
    let exp_neg = if *i < bytes.len() && matches!(bytes[*i], b'+' | b'-') {
        let is_neg = bytes[*i] == b'-';
        *i += 1;
        is_neg
    } else {
        false
    };
    let start = *i;
    let mut mag: i64 = 0;
    while *i < bytes.len() && bytes[*i].is_ascii_digit() {
        mag = (mag * 10 + i64::from(bytes[*i] - b'0')).min(1_000_000_000);
        *i += 1;
    }
    if *i == start {
        return None;
    }
    Some(if exp_neg { -mag } else { mag })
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

#[cfg(test)]
#[path = "convert_cast_tests.rs"]
mod tests;
