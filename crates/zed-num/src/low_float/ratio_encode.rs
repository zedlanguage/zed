//! Single-step exact RNE encoding of exact ratios (`Int` / `Rat`) directly into
//! any [`FloatFormat`] up to 64 bits (avoiding intermediate `f64` double rounding)
//! and full-spectrum signed `max_finite_bits_u128` saturation helpers.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::int::Int;
use crate::low_float::ocp_mx::{format_sign_bit, max_finite_fields};
use crate::low_float::spec::{CANON_E8M0_NAN_BITS, FloatFormat, OverflowMode};
use crate::rat::float_conv::{cmp_shifted, div_rem_shifted};

const fn format_sign_bit_u128(fmt: FloatFormat) -> u128 {
    match fmt {
        FloatFormat::F128 => 1u128 << 127,
        FloatFormat::F64 => 1u128 << 63,
        FloatFormat::F32 => 1u128 << 31,
        FloatFormat::F16 | FloatFormat::Bf16 => 1u128 << 15,
        _ => format_sign_bit(fmt) as u128,
    }
}

const fn max_finite_fields_u64(fmt: FloatFormat) -> (i32, u64) {
    match fmt {
        FloatFormat::F64 => (0x7fe, (1u64 << 52) - 1),
        FloatFormat::F32 => (0xfe, (1u64 << 23) - 1),
        FloatFormat::F16 => (0x1e, 0x3ff),
        FloatFormat::Bf16 => (0xfe, 0x7f),
        _ => {
            let (e, m) = max_finite_fields(fmt);
            (e, m as u64)
        }
    }
}

/// Returns the signed maximum finite canonical bit pattern (`+max` or `-max`)
/// for any [`FloatFormat`] (including `f128`..`f4e2m1` and `e8m0`).
pub(super) const fn max_finite_bits_u128(fmt: FloatFormat, neg: bool) -> u128 {
    let sign = if neg { format_sign_bit_u128(fmt) } else { 0 };
    match fmt {
        FloatFormat::F128 => sign | (0x7ffeu128 << 112) | ((1u128 << 112) - 1),
        FloatFormat::E8M0 => 0xfe,
        _ => {
            let (max_e, max_m) = max_finite_fields_u64(fmt);
            let m_bits = fmt.spec().mant_bits as u32;
            sign | ((max_e as u128) << m_bits) | (max_m as u128)
        }
    }
}

fn encode_inf_overflow_u128(fmt: FloatFormat, neg: bool, overflow: OverflowMode) -> u128 {
    let spec = fmt.spec();
    if overflow == OverflowMode::Saturate || (!spec.has_inf && !spec.has_nan) {
        return max_finite_bits_u128(fmt, neg);
    }
    if spec.has_inf {
        return if neg {
            spec.neg_inf_bits.unwrap_or(0)
        } else {
            spec.pos_inf_bits.unwrap_or(0)
        };
    }
    spec.canon_nan_bits
}

fn encode_e8m0_overflow(overflow: OverflowMode) -> u128 {
    match overflow {
        OverflowMode::Saturate => 0xfe,
        OverflowMode::NonSaturate => u128::from(CANON_E8M0_NAN_BITS),
    }
}

fn encode_ratio_to_e8m0(num: &Int, den: &Int, neg: bool, overflow: OverflowMode) -> u128 {
    if num.is_zero() {
        return match overflow {
            OverflowMode::Saturate => 0,
            OverflowMode::NonSaturate => u128::from(CANON_E8M0_NAN_BITS),
        };
    }
    if neg {
        return u128::from(CANON_E8M0_NAN_BITS);
    }
    let diff = num.bit_len() as i64 - den.bit_len() as i64;
    if diff < -128 {
        return 0;
    }
    if diff > 128 {
        return encode_e8m0_overflow(overflow);
    }
    let mut e = diff as i32;
    if cmp_shifted(num, den, e) == Ordering::Less {
        e -= 1;
    }
    let three_den = den.mul(&Int::from(3u8));
    match cmp_shifted(num, &three_den, e - 1) {
        Ordering::Greater => e += 1,
        Ordering::Equal if ((e + 127) & 1) != 0 => e += 1,
        _ => {}
    }
    if e < -127 {
        return 0;
    }
    if e > 127 {
        return encode_e8m0_overflow(overflow);
    }
    (e + 127) as u128
}

/// Exact single-step RNE encoding of `(-1)^neg * (num / den)` (`num >= 0`, `den > 0`)
/// directly into any [`FloatFormat`] up to 64 bits (including `f64`, `f32`, `f16`,
/// `bf16`, `tf32`, `f8*`, `f6*`, `f4*`, and `e8m0`) with zero intermediate double rounding.
#[must_use]
pub(super) fn encode_ratio_to_format(
    fmt: FloatFormat,
    num: &Int,
    den: &Int,
    neg: bool,
    overflow: OverflowMode,
) -> u128 {
    if matches!(fmt, FloatFormat::E8M0) {
        return encode_ratio_to_e8m0(num, den, neg, overflow);
    }
    let spec = fmt.spec();
    let sign_bit = if neg { format_sign_bit_u128(fmt) } else { 0 };
    let zero_out = if neg && spec.has_signed_zero {
        sign_bit
    } else {
        0
    };
    if num.is_zero() {
        return zero_out;
    }

    let m_bits = u32::from(spec.mant_bits);
    let prec = i32::from(spec.mant_bits) + 1;
    let diff = num.bit_len() as i64 - den.bit_len() as i64;
    if diff > i64::from(spec.emax) + 1 {
        return encode_inf_overflow_u128(fmt, neg, overflow);
    }
    if diff < i64::from(spec.emin - prec) {
        return zero_out;
    }
    let mut e = diff as i32;
    if cmp_shifted(num, den, e) == Ordering::Less {
        e -= 1;
    }
    if e > spec.emax {
        return encode_inf_overflow_u128(fmt, neg, overflow);
    }
    if e < spec.emin - prec {
        return zero_out;
    }
    let subnormal = e < spec.emin;
    let shift = if subnormal {
        spec.emin - (prec - 1)
    } else {
        e - (prec - 1)
    };
    let (q, rem, denom) = div_rem_shifted(num, den, shift);
    let two_rem = rem.add(&rem);
    let round_up = match two_rem.cmp(&denom) {
        Ordering::Greater => true,
        Ordering::Equal => (q & 1) == 1,
        Ordering::Less => false,
    };
    let mut sig = q + u64::from(round_up);
    let (biased_exp, mant) = if subnormal {
        if sig == 0 {
            return zero_out;
        }
        if sig >= (1u64 << m_bits) {
            (1, 0)
        } else {
            (0, sig)
        }
    } else {
        let mut be = e + spec.bias;
        if sig >= (1u64 << prec) {
            sig >>= 1;
            be += 1;
        }
        (be, sig & ((1u64 << m_bits) - 1))
    };
    let (max_e, max_m) = max_finite_fields_u64(fmt);
    if biased_exp > max_e || (biased_exp == max_e && mant > max_m) {
        return encode_inf_overflow_u128(fmt, neg, overflow);
    }
    sign_bit | ((biased_exp as u128) << m_bits) | u128::from(mant)
}
