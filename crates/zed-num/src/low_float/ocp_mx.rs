//! Single-step exact IEEE 754 / OCP MX v1.0 / AMD CDNA3 FNUZ / TensorFloat-32
//! bit-level software encode, decode, classification, and `totalOrder` codecs.

#![forbid(unsafe_code)]

use crate::float::{CANON_F64_NAN_BITS, FloatClass};
use crate::low_float::spec::{
    CANON_E8M0_NAN_BITS, CANON_F8E4M3_NAN_BITS, CANON_F8E4M3FN_NAN_BITS, CANON_F8E4M3FNUZ_NAN_BITS,
    CANON_F8E5M2_NAN_BITS, CANON_F8E5M2FNUZ_NAN_BITS, CANON_TF32_NAN_BITS, FloatFormat,
    OverflowMode,
};

/// Returns the bit mask covering all active bits of a low-precision format (`<= 32` bits).
#[inline]
pub(crate) const fn format_bit_mask(fmt: FloatFormat) -> u32 {
    match fmt {
        FloatFormat::Tf32 => 0x7_ffff,
        FloatFormat::F6E2M3 | FloatFormat::F6E3M2 => 0x3f,
        FloatFormat::F4E2M1 => 0x0f,
        _ => 0xff,
    }
}

/// Returns the sign bit mask for signed low-precision formats (`0` for `E8M0`).
#[inline]
pub(crate) const fn format_sign_bit(fmt: FloatFormat) -> u32 {
    match fmt {
        FloatFormat::Tf32 => 0x4_0000,
        FloatFormat::F6E2M3 | FloatFormat::F6E3M2 => 0x20,
        FloatFormat::F4E2M1 => 0x08,
        FloatFormat::E8M0 => 0,
        _ => 0x80,
    }
}

/// Returns `(max_biased_exp, max_mant_at_max_exp)` for finite values of signed low-bit formats.
#[inline]
pub(super) const fn max_finite_fields(fmt: FloatFormat) -> (i32, u32) {
    match fmt {
        FloatFormat::Tf32 => (254, 0x3ff),
        FloatFormat::F8E4M3 => (14, 7),
        FloatFormat::F8E4M3Fn => (15, 6),
        FloatFormat::F8E4M3Fnuz => (15, 7),
        FloatFormat::F8E5M2 => (30, 3),
        FloatFormat::F8E5M2Fnuz => (31, 3),
        FloatFormat::F6E2M3 => (3, 7),
        FloatFormat::F6E3M2 => (7, 3),
        FloatFormat::F4E2M1 => (3, 1),
        _ => (254, 0),
    }
}

/// Returns the signed maximum finite bit pattern (`+max` or `-max`) for a low-bit format.
#[inline]
pub(crate) const fn max_finite_bits(fmt: FloatFormat, neg: bool) -> u32 {
    if matches!(fmt, FloatFormat::E8M0) {
        return 0xfe;
    }
    let (max_e, max_m) = max_finite_fields(fmt);
    let m_bits = fmt.spec().mant_bits as u32;
    let mag = ((max_e as u32) << m_bits) | max_m;
    if neg { mag | format_sign_bit(fmt) } else { mag }
}

/// Canonicalizes raw bits for any low-bit / `tf32` / `e8m0` format (`<= 32` bits).
#[must_use]
pub(crate) const fn canonicalize_low_bits(fmt: FloatFormat, raw: u32) -> u32 {
    let b = raw & format_bit_mask(fmt);
    match fmt {
        FloatFormat::Tf32 => {
            if (b & 0x3_ffff) > 0x3_fc00 {
                CANON_TF32_NAN_BITS
            } else {
                b
            }
        }
        FloatFormat::F8E4M3 => {
            if (b & 0x7f) > 0x78 {
                CANON_F8E4M3_NAN_BITS as u32
            } else {
                b
            }
        }
        FloatFormat::F8E4M3Fn => {
            if (b & 0x7f) == 0x7f {
                CANON_F8E4M3FN_NAN_BITS as u32
            } else {
                b
            }
        }
        FloatFormat::F8E4M3Fnuz => {
            if b == 0x80 {
                CANON_F8E4M3FNUZ_NAN_BITS as u32
            } else {
                b
            }
        }
        FloatFormat::F8E5M2 => {
            if (b & 0x7f) > 0x7c {
                CANON_F8E5M2_NAN_BITS as u32
            } else {
                b
            }
        }
        FloatFormat::F8E5M2Fnuz => {
            if b == 0x80 {
                CANON_F8E5M2FNUZ_NAN_BITS as u32
            } else {
                b
            }
        }
        FloatFormat::E8M0 => {
            if b == 0xff {
                CANON_E8M0_NAN_BITS as u32
            } else {
                b
            }
        }
        _ => b,
    }
}

/// Returns `true` iff canonical bits represent NaN in `fmt`.
#[must_use]
pub(crate) const fn is_low_nan(fmt: FloatFormat, raw: u32) -> bool {
    let b = raw & format_bit_mask(fmt);
    match fmt {
        FloatFormat::Tf32 => (b & 0x3_ffff) > 0x3_fc00,
        FloatFormat::F8E4M3 => (b & 0x7f) > 0x78,
        FloatFormat::F8E4M3Fn => (b & 0x7f) == 0x7f,
        FloatFormat::F8E4M3Fnuz | FloatFormat::F8E5M2Fnuz => b == 0x80,
        FloatFormat::F8E5M2 => (b & 0x7f) > 0x7c,
        FloatFormat::E8M0 => b == 0xff,
        _ => false,
    }
}

/// Returns `true` iff canonical bits represent `+Inf` or `-Inf` in `fmt`.
#[must_use]
pub(crate) const fn is_low_inf(fmt: FloatFormat, raw: u32) -> bool {
    let b = raw & format_bit_mask(fmt);
    match fmt {
        FloatFormat::Tf32 => (b & 0x3_ffff) == 0x3_fc00,
        FloatFormat::F8E4M3 => (b & 0x7f) == 0x78,
        FloatFormat::F8E5M2 => (b & 0x7f) == 0x7c,
        _ => false,
    }
}

/// Classifies any low-bit / `tf32` / `e8m0` bit pattern.
#[must_use]
pub(crate) const fn classify_low_bits(fmt: FloatFormat, raw: u32) -> FloatClass {
    let b = canonicalize_low_bits(fmt, raw);
    if is_low_nan(fmt, b) {
        return FloatClass::Nan;
    }
    if matches!(fmt, FloatFormat::E8M0) {
        return FloatClass::Normal;
    }
    let sign_bit = format_sign_bit(fmt);
    let neg = (b & sign_bit) != 0;
    if is_low_inf(fmt, b) {
        return if neg {
            FloatClass::NegInf
        } else {
            FloatClass::PosInf
        };
    }
    let mag = b & !sign_bit;
    if mag == 0 {
        return if neg && fmt.spec().has_signed_zero {
            FloatClass::NegZero
        } else {
            FloatClass::PosZero
        };
    }
    let m_bits = fmt.spec().mant_bits as u32;
    if (mag >> m_bits) == 0 {
        FloatClass::Subnormal
    } else {
        FloatClass::Normal
    }
}

/// Exact widening decode of any low-bit / `tf32` / `e8m0` bit pattern to `f64`.
#[must_use]
pub(crate) fn decode_low_to_f64(fmt: FloatFormat, raw: u32) -> f64 {
    let b = canonicalize_low_bits(fmt, raw);
    if is_low_nan(fmt, b) {
        return f64::from_bits(CANON_F64_NAN_BITS);
    }
    if matches!(fmt, FloatFormat::E8M0) {
        let f64_exp = (u64::from(b) + 896) << 52;
        return f64::from_bits(f64_exp);
    }
    if matches!(fmt, FloatFormat::Tf32) {
        return f64::from(f32::from_bits(b << 13));
    }
    let spec = fmt.spec();
    let sign_bit = format_sign_bit(fmt);
    let neg = (b & sign_bit) != 0;
    if is_low_inf(fmt, b) {
        return if neg {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
    }
    let mag = b & !sign_bit;
    if mag == 0 {
        return if neg && spec.has_signed_zero {
            -0.0
        } else {
            0.0
        };
    }
    let m_bits = u32::from(spec.mant_bits);
    let exp_field = (mag >> m_bits) as i32;
    let mant_field = mag & ((1u32 << m_bits) - 1);
    let val = if exp_field == 0 {
        let scale_exp = (1023 + spec.emin - i32::from(spec.mant_bits)) as u64;
        f64::from(mant_field) * f64::from_bits(scale_exp << 52)
    } else {
        let sig = (1u32 << m_bits) | mant_field;
        let scale_exp = (1023 + (exp_field - spec.bias) - i32::from(spec.mant_bits)) as u64;
        f64::from(sig) * f64::from_bits(scale_exp << 52)
    };
    if neg { -val } else { val }
}

/// Exact single-step RNE encoding of `f64` into any low-bit / `tf32` / `e8m0` format.
///
/// Returns `None` only when `value` is `NaN` and the target format has no NaN encoding
/// (`f6e2m3`, `f6e3m2`, `f4e2m1`).
#[must_use]
pub(crate) fn try_encode_f64_to_low(
    fmt: FloatFormat,
    value: f64,
    overflow: OverflowMode,
) -> Option<u32> {
    if matches!(fmt, FloatFormat::E8M0) {
        return Some(encode_f64_to_e8m0(value, overflow));
    }
    let spec = fmt.spec();
    if value.is_nan() {
        return spec.has_nan.then_some(spec.canon_nan_bits as u32);
    }
    let bits = value.to_bits();
    let neg = (bits >> 63) != 0;
    let sign_out = if neg && spec.has_signed_zero {
        format_sign_bit(fmt)
    } else {
        0
    };
    if value.is_infinite() {
        return Some(encode_inf_overflow(fmt, neg, overflow));
    }
    if (bits & 0x7fff_ffff_ffff_ffff) == 0 {
        return Some(sign_out);
    }
    Some(encode_finite_nonzero_f64(fmt, bits, neg, overflow))
}

fn encode_inf_overflow(fmt: FloatFormat, neg: bool, overflow: OverflowMode) -> u32 {
    let spec = fmt.spec();
    if overflow == OverflowMode::Saturate || (!spec.has_inf && !spec.has_nan) {
        return max_finite_bits(fmt, neg);
    }
    if spec.has_inf {
        let inf = if neg {
            spec.neg_inf_bits.unwrap_or(0)
        } else {
            spec.pos_inf_bits.unwrap_or(0)
        };
        return inf as u32;
    }
    spec.canon_nan_bits as u32
}

fn encode_finite_nonzero_f64(
    fmt: FloatFormat,
    bits: u64,
    neg: bool,
    overflow: OverflowMode,
) -> u32 {
    let spec = fmt.spec();
    let sign_bit = if neg { format_sign_bit(fmt) } else { 0 };
    let zero_out = if neg && spec.has_signed_zero {
        sign_bit
    } else {
        0
    };
    let (unbiased_exp, sig53) = unpack_f64_nonzero(bits);
    let m_bits = u32::from(spec.mant_bits);
    let (biased_exp, mant) = if unbiased_exp >= spec.emin {
        let shift = 52 - m_bits;
        let mut q = (sig53 >> shift) as u32;
        let rem = sig53 & ((1u64 << shift) - 1);
        let half = 1u64 << (shift - 1);
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        let mut be = unbiased_exp + spec.bias;
        if q == (2u32 << m_bits) {
            q = 1u32 << m_bits;
            be += 1;
        }
        (be, q & ((1u32 << m_bits) - 1))
    } else {
        let shift_i = (52 - m_bits as i32) + (spec.emin - unbiased_exp);
        if shift_i >= 54 {
            return zero_out;
        }
        let shift = shift_i as u32;
        let mut q = (sig53 >> shift) as u32;
        let rem = sig53 & ((1u64 << shift) - 1);
        let half = 1u64 << (shift - 1);
        if rem > half || (rem == half && (q & 1) != 0) {
            q += 1;
        }
        if q == 0 {
            return zero_out;
        }
        if q == (1u32 << m_bits) {
            (1, 0)
        } else {
            (0, q)
        }
    };
    let (max_e, max_m) = max_finite_fields(fmt);
    if biased_exp > max_e || (biased_exp == max_e && mant > max_m) {
        return encode_inf_overflow(fmt, neg, overflow);
    }
    sign_bit | ((biased_exp as u32) << m_bits) | mant
}

fn unpack_f64_nonzero(bits: u64) -> (i32, u64) {
    let exp_raw = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    if exp_raw != 0 {
        return (exp_raw - 1023, (1u64 << 52) | frac);
    }
    let shift = frac.leading_zeros() - 11;
    (-1022 - (shift as i32), frac << shift)
}

fn encode_f64_to_e8m0(value: f64, overflow: OverflowMode) -> u32 {
    if value.is_nan() {
        return u32::from(CANON_E8M0_NAN_BITS);
    }
    if value == 0.0 {
        return match overflow {
            OverflowMode::Saturate => 0,
            OverflowMode::NonSaturate => u32::from(CANON_E8M0_NAN_BITS),
        };
    }
    if value < 0.0 {
        return u32::from(CANON_E8M0_NAN_BITS);
    }
    if value.is_infinite() {
        return match overflow {
            OverflowMode::Saturate => 0xfe,
            OverflowMode::NonSaturate => u32::from(CANON_E8M0_NAN_BITS),
        };
    }
    let (mut exp, sig53) = unpack_f64_nonzero(value.to_bits());
    let frac = sig53 & ((1u64 << 52) - 1);
    let half = 1u64 << 51;
    if frac > half || (frac == half && ((exp + 127) & 1) != 0) {
        exp += 1;
    }
    if exp < -127 {
        return 0;
    }
    if exp > 127 {
        return match overflow {
            OverflowMode::Saturate => 0xfe,
            OverflowMode::NonSaturate => u32::from(CANON_E8M0_NAN_BITS),
        };
    }
    (exp + 127) as u32
}

/// OCP MX v1.0 §6.3 shared `e8m0` block-scale exponent from block `max_abs` and
/// element format's largest power-of-two exponent `elem_max_exp`.
#[must_use]
pub(crate) fn e8m0_from_max_abs_ocp_mx(max_abs: f64, elem_max_exp: i32) -> u8 {
    if !max_abs.is_finite() {
        return CANON_E8M0_NAN_BITS;
    }
    if max_abs <= 0.0 {
        return 0;
    }
    let (exp, _) = unpack_f64_nonzero(max_abs.to_bits());
    let shared = (exp - elem_max_exp).clamp(-127, 127);
    (shared + 127) as u8
}
