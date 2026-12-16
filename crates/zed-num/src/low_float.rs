//! Unified full floating-point spectrum (`f128`..`f4e2m1` + `e8m0`) with
//! canonical bit-exact IEEE 754 / OCP MX v1.0 / AMD CDNA3 FNUZ wrapper types
//! and OCP Microscaling block quantization helpers.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt;

use crate::convert_cast::{int_to_f64_round, rat_to_f64_round};
use crate::f128::CanonF128;
use crate::float::{CANON_F64_NAN_BITS, CanonF32, CanonF64, FloatClass};
use crate::float16::{CanonBf16, CanonF16};
use crate::int::Int;
use crate::rat::Rat;

pub mod ocp_mx;
pub mod order;
mod ratio_encode;
pub mod spec;
mod spec_table;
pub mod tf32_mx;

pub use spec::{
    CANON_E8M0_NAN_BITS, CANON_F8E4M3_NAN_BITS, CANON_F8E4M3FN_NAN_BITS, CANON_F8E4M3FNUZ_NAN_BITS,
    CANON_F8E5M2_NAN_BITS, CANON_F8E5M2FNUZ_NAN_BITS, CANON_TF32_NAN_BITS, FloatFormat,
    FloatFormatSpec, NanPolicy, OverflowMode,
};
pub use tf32_mx::{
    CanonTf32, MxBlock, dequantize_mx_block, quantize_mx_block, try_quantize_mx_block,
};

use ocp_mx::{
    canonicalize_low_bits, classify_low_bits, decode_low_to_f64, e8m0_from_max_abs_ocp_mx,
    format_sign_bit, is_low_inf, is_low_nan, try_encode_f64_to_low,
};
use order::{
    low_key_to_bits, low_next_down, low_next_up, low_non_nan_key_bounds, low_total_order_key,
};
use ratio_encode::{encode_ratio_to_format, max_finite_bits_u128};

macro_rules! define_u8_float {
    ($(#[$meta:meta])* $name:ident, $fmt:expr) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub struct $name(u8);

        impl $name {
            /// Associated [`FloatFormat`] descriptor.
            pub const FORMAT: FloatFormat = $fmt;

            /// Constructs from raw bits, masking unused high bits and canonicalizing NaNs.
            #[must_use]
            pub const fn from_bits(bits: u8) -> Self {
                Self(canonicalize_low_bits($fmt, bits as u32) as u8)
            }

            /// Returns the canonical packed bit pattern.
            #[must_use]
            pub const fn to_bits(self) -> u8 {
                self.0
            }

            /// Encodes `f64` with explicit [`OverflowMode`] (single-step RNE).
            #[must_use]
            pub fn from_f64_with(value: f64, overflow: OverflowMode) -> Self {
                let raw = try_encode_f64_to_low($fmt, value, overflow).unwrap_or(0);
                Self(raw as u8)
            }

            /// Encodes `f64` using single-step RNE (default non-saturating IEEE/FN/FNUZ or
            /// clamping on finite-only FP6/FP4).
            #[must_use]
            pub fn from_f64(value: f64) -> Self {
                Self::from_f64_with(value, OverflowMode::NonSaturate)
            }

            /// Encodes `f64` using single-step RNE with OCP MX saturating overflow (`satfinite`).
            #[must_use]
            pub fn from_f64_sat(value: f64) -> Self {
                Self::from_f64_with(value, OverflowMode::Saturate)
            }

            /// Checked single-step RNE encoding returning `None` for `NaN` on no-NaN formats.
            #[must_use]
            pub fn try_from_f64(value: f64, overflow: OverflowMode) -> Option<Self> {
                try_encode_f64_to_low($fmt, value, overflow).map(|b| Self(b as u8))
            }

            /// Exact lossless widening decode to `f64`.
            #[must_use]
            pub fn to_f64(self) -> f64 {
                decode_low_to_f64($fmt, u32::from(self.0))
            }

            /// Exact lossless widening decode to `f32`.
            #[must_use]
            pub fn to_f32(self) -> f32 {
                self.to_f64() as f32
            }

            /// Returns the IEEE / OCP-MX classification of this value.
            #[must_use]
            pub const fn classify(self) -> FloatClass {
                classify_low_bits($fmt, self.0 as u32)
            }

            /// Returns `true` when this value is canonical NaN.
            #[must_use]
            pub const fn is_nan(self) -> bool {
                is_low_nan($fmt, self.0 as u32)
            }

            /// Returns `true` when this value is `+Inf` or `-Inf`.
            #[must_use]
            pub const fn is_infinite(self) -> bool {
                is_low_inf($fmt, self.0 as u32)
            }

            /// Returns `true` when this value is finite.
            #[must_use]
            pub const fn is_finite(self) -> bool {
                !self.is_nan() && !self.is_infinite()
            }

            /// Exact negation (preserving NaN and FNUZ unsigned zero).
            #[must_use]
            pub const fn neg(self) -> Self {
                if self.is_nan() || matches!($fmt, FloatFormat::E8M0) {
                    return self;
                }
                if $fmt.is_fnuz() && self.0 == 0 {
                    return self;
                }
                Self(self.0 ^ (format_sign_bit($fmt) as u8))
            }

            /// Exact absolute value.
            #[must_use]
            pub const fn abs(self) -> Self {
                if self.is_nan() || matches!($fmt, FloatFormat::E8M0) {
                    return self;
                }
                Self(self.0 & !(format_sign_bit($fmt) as u8))
            }

            /// Least representable value strictly greater than `self` (`nextUp`).
            #[must_use]
            pub const fn next_up(self) -> Self {
                Self(low_next_up($fmt, self.0 as u32) as u8)
            }

            /// Greatest representable value strictly less than `self` (`nextDown`).
            #[must_use]
            pub const fn next_down(self) -> Self {
                Self(low_next_down($fmt, self.0 as u32) as u8)
            }

            /// Monotonic `totalOrder` unsigned key.
            #[must_use]
            pub const fn total_order_key(self) -> u8 {
                low_total_order_key($fmt, self.0 as u32) as u8
            }

            /// Inverse of [`Self::total_order_key`].
            #[must_use]
            pub const fn from_total_order_key(key: u8) -> Self {
                Self(low_key_to_bits($fmt, key as u32) as u8)
            }
        }

        impl Ord for $name {
            fn cmp(&self, other: &Self) -> Ordering {
                self.total_order_key().cmp(&other.total_order_key())
            }
        }

        impl PartialOrd for $name {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}", self.to_f64())
            }
        }
    };
}

define_u8_float!(
    /// IEEE binary8 E4M3 with infinities (`f8e4m3`, 1-4-3, bias 7, max `±240`).
    CanonF8E4M3,
    FloatFormat::F8E4M3
);
define_u8_float!(
    /// OCP MX v1.0 / NVIDIA E4M3FN (`f8e4m3fn`, 1-4-3, bias 7, no Inf, max `±448`).
    CanonF8E4M3Fn,
    FloatFormat::F8E4M3Fn
);
define_u8_float!(
    /// AMD CDNA3 E4M3FNUZ (`f8e4m3fnuz`, 1-4-3, bias 8, `0x80`=NaN, unsigned zero, max `±240`).
    CanonF8E4M3Fnuz,
    FloatFormat::F8E4M3Fnuz
);
define_u8_float!(
    /// IEEE / OCP MX v1.0 E5M2 (`f8e5m2` / `bf8`, 1-5-2, bias 15, max `±57344`).
    CanonF8E5M2,
    FloatFormat::F8E5M2
);
define_u8_float!(
    /// AMD CDNA3 E5M2FNUZ (`f8e5m2fnuz`, 1-5-2, bias 16, `0x80`=NaN, unsigned zero, max `±57344`).
    CanonF8E5M2Fnuz,
    FloatFormat::F8E5M2Fnuz
);
define_u8_float!(
    /// OCP MX v1.0 FP6 E2M3 (`f6e2m3`, 1-2-3, bias 1, no Inf/NaN, max `±7.5`).
    CanonF6E2M3,
    FloatFormat::F6E2M3
);
define_u8_float!(
    /// OCP MX v1.0 FP6 E3M2 (`f6e3m2`, 1-3-2, bias 3, no Inf/NaN, max `±28`).
    CanonF6E3M2,
    FloatFormat::F6E3M2
);
define_u8_float!(
    /// OCP MX v1.0 / NVFP4 FP4 E2M1 (`f4e2m1`, 1-2-1, bias 1, no Inf/NaN, max `±6`).
    CanonF4E2M1,
    FloatFormat::F4E2M1
);
define_u8_float!(
    /// OCP MX v1.0 pure-exponent shared block scale (`e8m0`, 0-8-0, bias 127, `0xFF`=NaN).
    CanonE8M0,
    FloatFormat::E8M0
);

impl CanonE8M0 {
    /// Constructs an `e8m0` scale for exact power of two `2^exp` (`exp in -127..=127`).
    #[must_use]
    pub const fn from_exponent(exp: i16) -> Option<Self> {
        if exp < -127 || exp > 127 {
            None
        } else {
            Some(Self((exp + 127) as u8))
        }
    }

    /// Returns the signed unbiased exponent (`-127..=127`), or `None` for NaN (`0xFF`).
    #[must_use]
    pub const fn to_exponent(self) -> Option<i16> {
        if self.0 == CANON_E8M0_NAN_BITS {
            None
        } else {
            Some((self.0 as i16) - 127)
        }
    }

    /// Computes the OCP MX v1.0 §6.3 shared block scale from `max_abs` and element `emax`.
    #[must_use]
    pub fn from_max_abs_ocp_mx(max_abs: f64, elem_fmt: FloatFormat) -> Self {
        Self(e8m0_from_max_abs_ocp_mx(max_abs, elem_fmt.spec().emax))
    }
}

impl FloatFormat {
    /// Decodes a canonical or raw bit pattern of `self` to `f64` (narrowing `f128` via RNE).
    #[must_use]
    pub fn decode_bits_to_f64(self, bits: u128) -> f64 {
        match self {
            Self::F128 => CanonF128::from_bits(bits).to_f64(),
            Self::F64 => CanonF64::from_bits(bits as u64).get(),
            Self::F32 => f64::from(CanonF32::from_bits(bits as u32).get()),
            Self::F16 => CanonF16::from_bits(bits as u16).to_f64(),
            Self::Bf16 => CanonBf16::from_bits(bits as u16).to_f64(),
            _ => decode_low_to_f64(self, bits as u32),
        }
    }

    /// Encodes `value` to canonical bits of `self` in a single RNE step.
    #[must_use]
    pub fn encode_f64_bits(self, value: f64, overflow: OverflowMode) -> u128 {
        let neg = value.is_sign_negative();
        let (bits, is_inf) = match self {
            Self::F128 => {
                let c = CanonF128::from_f64(value);
                (c.to_bits(), c.is_infinite())
            }
            Self::F64 => {
                let c = CanonF64::new(value);
                (u128::from(c.to_bits()), c.is_infinite())
            }
            Self::F32 => {
                let c = CanonF32::new(value as f32);
                (u128::from(c.to_bits()), c.is_infinite())
            }
            Self::F16 => {
                let c = CanonF16::from_f64(value);
                (u128::from(c.to_bits()), c.is_infinite())
            }
            Self::Bf16 => {
                let c = CanonBf16::from_f64(value);
                (u128::from(c.to_bits()), c.is_infinite())
            }
            _ => return u128::from(try_encode_f64_to_low(self, value, overflow).unwrap_or(0)),
        };
        if overflow == OverflowMode::Saturate && is_inf {
            max_finite_bits_u128(self, neg)
        } else {
            bits
        }
    }

    /// Rounds an exact rational `r` directly into `self` in a single RNE step
    /// (avoiding double rounding through `f64`) and widens back to canonical `f64`.
    ///
    /// For `F128` (whose precision and range strictly exceed the `f64` return carrier),
    /// returns the single-step RNE-rounded `f64` directly (overflowing to `±Inf` above `f64::MAX`).
    #[must_use]
    pub fn round_rat(self, r: &Rat, overflow: OverflowMode) -> f64 {
        if self == Self::F128 {
            return rat_to_f64_round(r);
        }
        let mag = r.num_ref().abs();
        let bits = encode_ratio_to_format(self, &mag, r.den_ref(), r.is_negative(), overflow);
        self.decode_bits_to_f64(bits)
    }

    /// Rounds an exact integer `n` directly into `self` in a single RNE step
    /// (avoiding double rounding through `f64`) and widens back to canonical `f64`.
    ///
    /// For `F128` (whose precision and range strictly exceed the `f64` return carrier),
    /// returns the single-step RNE-rounded `f64` directly (overflowing to `±Inf` above `f64::MAX`).
    #[must_use]
    pub fn round_int(self, n: &Int, overflow: OverflowMode) -> f64 {
        if self == Self::F128 {
            return int_to_f64_round(n);
        }
        let mag = n.abs();
        let one = Int::one();
        let bits = encode_ratio_to_format(self, &mag, &one, n.is_negative(), overflow);
        self.decode_bits_to_f64(bits)
    }

    /// Rounds `value` into `self` and widens back to canonical `f64` (exact software
    /// emulation matching every CPU and GPU target bit-for-bit).
    #[must_use]
    pub fn round_f64(self, value: f64, overflow: OverflowMode) -> f64 {
        if value.is_nan() && !self.spec().has_nan {
            return f64::from_bits(CANON_F64_NAN_BITS);
        }
        let bits = self.encode_f64_bits(value, overflow);
        self.decode_bits_to_f64(bits)
    }

    /// Classifies raw bits in `self`.
    #[must_use]
    pub fn classify_bits(self, bits: u128) -> FloatClass {
        match self {
            Self::F128 => CanonF128::from_bits(bits).classify(),
            Self::F64 => CanonF64::from_bits(bits as u64).classify(),
            Self::F32 => CanonF32::from_bits(bits as u32).classify(),
            Self::F16 => CanonF16::from_bits(bits as u16).classify(),
            Self::Bf16 => CanonBf16::from_bits(bits as u16).classify(),
            _ => classify_low_bits(self, bits as u32),
        }
    }

    /// Maps raw bits of `self` to a monotonic `u128` key matching `totalOrder`.
    #[must_use]
    pub fn total_order_key(self, bits: u128) -> u128 {
        match self {
            Self::F128 => CanonF128::from_bits(bits).total_order_key(),
            Self::F64 => u128::from(CanonF64::from_bits(bits as u64).total_order_key()),
            Self::F32 => {
                let b = CanonF32::from_bits(bits as u32).to_bits();
                let sm = ((b as i32) >> 31) as u32;
                u128::from(b ^ (sm | (1u32 << 31)))
            }
            Self::F16 => {
                let b = CanonF16::from_bits(bits as u16).to_bits();
                let sm = ((b as i16) >> 15) as u16;
                u128::from(b ^ (sm | 0x8000))
            }
            Self::Bf16 => {
                let b = CanonBf16::from_bits(bits as u16).to_bits();
                let sm = ((b as i16) >> 15) as u16;
                u128::from(b ^ (sm | 0x8000))
            }
            _ => u128::from(low_total_order_key(self, bits as u32)),
        }
    }

    /// Returns `(min_non_nan_key, max_non_nan_key)` for `self`.
    #[must_use]
    pub fn non_nan_key_bounds(self) -> (u128, u128) {
        match self {
            Self::F128 => (
                CanonF128::NEG_INF.total_order_key(),
                CanonF128::POS_INF.total_order_key(),
            ),
            Self::F64 => (
                u128::from(CanonF64::new(f64::NEG_INFINITY).total_order_key()),
                u128::from(CanonF64::new(f64::INFINITY).total_order_key()),
            ),
            Self::F32 => (
                self.total_order_key(0xff80_0000),
                self.total_order_key(0x7f80_0000),
            ),
            Self::F16 => (self.total_order_key(0xfc00), self.total_order_key(0x7c00)),
            Self::Bf16 => (self.total_order_key(0xff80), self.total_order_key(0x7f80)),
            _ => {
                let (lo, hi) = low_non_nan_key_bounds(self);
                (u128::from(lo), u128::from(hi))
            }
        }
    }
}

/// Encodes `(fmt, overflow)` into a compact 8-bit ZIR/runtime format tag
/// (`bits 0..=6 = fmt.tag()`, `bit 7 = Saturate`).
#[inline]
#[must_use]
pub const fn encode_format_tag(fmt: FloatFormat, overflow: OverflowMode) -> u8 {
    fmt.tag()
        | match overflow {
            OverflowMode::NonSaturate => 0,
            OverflowMode::Saturate => 0x80,
        }
}

/// Decodes a compact 8-bit format tag back into `(FloatFormat, OverflowMode)`.
#[inline]
#[must_use]
pub const fn decode_format_tag(tag: u8) -> Option<(FloatFormat, OverflowMode)> {
    let overflow = if (tag & 0x80) != 0 {
        OverflowMode::Saturate
    } else {
        OverflowMode::NonSaturate
    };
    match FloatFormat::from_tag(tag & 0x7f) {
        Some(fmt) => Some((fmt, overflow)),
        None => None,
    }
}

/// Rounds an `f64` value according to a packed format tag (`0..=14` | optional `0x80`).
#[must_use]
pub fn round_f64_by_format_tag(value: f64, tag: u8) -> Option<f64> {
    let (fmt, overflow) = decode_format_tag(tag)?;
    Some(fmt.round_f64(value, overflow))
}

/// Rounds an exact [`Int`] according to a packed format tag in a single RNE step.
#[must_use]
pub fn round_int_by_format_tag(n: &Int, tag: u8) -> Option<f64> {
    let (fmt, overflow) = decode_format_tag(tag)?;
    Some(fmt.round_int(n, overflow))
}

/// Rounds an exact [`Rat`] according to a packed format tag in a single RNE step.
#[must_use]
pub fn round_rat_by_format_tag(r: &Rat, tag: u8) -> Option<f64> {
    let (fmt, overflow) = decode_format_tag(tag)?;
    Some(fmt.round_rat(r, overflow))
}
