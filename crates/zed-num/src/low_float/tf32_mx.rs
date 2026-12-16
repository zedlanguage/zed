//! Canonical [`CanonTf32`] wrapper and OCP MX v1.0 32-element block quantization.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt;

use crate::NumError;
use crate::float::{CANON_F64_NAN_BITS, FloatClass};
use crate::low_float::CanonE8M0;
use crate::low_float::ocp_mx::{
    canonicalize_low_bits, classify_low_bits, is_low_inf, is_low_nan, try_encode_f64_to_low,
};
use crate::low_float::order::{low_next_down, low_next_up, low_total_order_key};
use crate::low_float::spec::{CANON_E8M0_NAN_BITS, CANON_TF32_NAN_BITS, FloatFormat, OverflowMode};

/// Canonical NVIDIA TensorFloat-32 (`tf32`: 1-8-10, 19 active bits) with IEEE
/// NaN canonicalization ([`CANON_TF32_NAN_BITS`]) and `totalOrder`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonTf32(u32);

impl CanonTf32 {
    /// Constructs from raw 19-bit `tf32` bits, masking high bits and canonicalizing NaNs.
    #[must_use]
    pub const fn from_bits(bits: u32) -> Self {
        Self(canonicalize_low_bits(FloatFormat::Tf32, bits))
    }

    /// Returns the canonical 19-bit `tf32` bit pattern (`0..=0x7_FFFF`).
    #[must_use]
    pub const fn to_bits(self) -> u32 {
        self.0
    }

    /// Returns the IEEE `f32`-aligned 32-bit storage pattern (`self.to_bits() << 13`).
    #[must_use]
    pub const fn to_f32_bits(self) -> u32 {
        self.0 << 13
    }

    /// Converts an `f32` to `CanonTf32` using single-step round-to-nearest-ties-to-even.
    #[must_use]
    pub fn from_f32(value: f32) -> Self {
        Self::from_f64(f64::from(value))
    }

    /// Converts an `f64` directly to `CanonTf32` in a single RNE step (no double rounding).
    #[must_use]
    pub fn from_f64(value: f64) -> Self {
        let raw = try_encode_f64_to_low(FloatFormat::Tf32, value, OverflowMode::NonSaturate)
            .unwrap_or(CANON_TF32_NAN_BITS);
        Self(raw)
    }

    /// Exact lossless widening conversion to `f32`.
    #[must_use]
    pub fn to_f32(self) -> f32 {
        f32::from_bits(self.to_f32_bits())
    }

    /// Exact lossless widening conversion to `f64`.
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from(self.to_f32())
    }

    /// Returns the IEEE 754 classification of this value.
    #[must_use]
    pub const fn classify(self) -> FloatClass {
        classify_low_bits(FloatFormat::Tf32, self.0)
    }

    /// Returns `true` when this value is canonical NaN.
    #[must_use]
    pub const fn is_nan(self) -> bool {
        is_low_nan(FloatFormat::Tf32, self.0)
    }

    /// Returns `true` when this value is `+Inf` or `-Inf`.
    #[must_use]
    pub const fn is_infinite(self) -> bool {
        is_low_inf(FloatFormat::Tf32, self.0)
    }

    /// Returns `true` when this value is finite.
    #[must_use]
    pub const fn is_finite(self) -> bool {
        !self.is_nan() && !self.is_infinite()
    }

    /// Returns `true` when this value is `-0.0`.
    #[must_use]
    pub const fn is_neg_zero(self) -> bool {
        self.0 == 0x4_0000
    }

    /// Exact negation preserving signed zeros and infinities.
    #[must_use]
    pub const fn neg(self) -> Self {
        if self.is_nan() {
            self
        } else {
            Self(self.0 ^ 0x4_0000)
        }
    }

    /// Exact absolute value.
    #[must_use]
    pub const fn abs(self) -> Self {
        if self.is_nan() {
            self
        } else {
            Self(self.0 & 0x3_ffff)
        }
    }

    /// Least `CanonTf32` strictly greater than `self` (IEEE `nextUp`).
    #[must_use]
    pub const fn next_up(self) -> Self {
        Self(low_next_up(FloatFormat::Tf32, self.0))
    }

    /// Greatest `CanonTf32` strictly less than `self` (IEEE `nextDown`).
    #[must_use]
    pub const fn next_down(self) -> Self {
        Self(low_next_down(FloatFormat::Tf32, self.0))
    }

    /// Monotonic `totalOrder` unsigned key.
    #[must_use]
    pub const fn total_order_key(self) -> u32 {
        low_total_order_key(FloatFormat::Tf32, self.0)
    }
}

impl Ord for CanonTf32 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.total_order_key().cmp(&other.total_order_key())
    }
}

impl PartialOrd for CanonTf32 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for CanonTf32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_f32())
    }
}

/// OCP MX v1.0 32-element microscaling block (`E8M0` shared exponent + element codes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MxBlock {
    /// Element format (`F8E4M3Fn`, `F8E5M2`, `F6E2M3`, `F6E3M2`, or `F4E2M1`).
    pub elem_format: FloatFormat,
    /// Shared pure-exponent block scale (`e8m0`).
    pub scale: CanonE8M0,
    /// Unpacked per-element canonical codes (`u8`, masked to element bit width).
    pub codes: Vec<u8>,
}

const fn is_valid_mx_elem_format(fmt: FloatFormat) -> bool {
    fmt.spec().storage_bits <= 8 && !matches!(fmt, FloatFormat::E8M0)
}

/// Fallibly quantizes `values` into an OCP MX v1.0 block using a shared `e8m0` scale and
/// saturating ties-to-even rounding (`NaN`/`±Inf` in any element propagates to `scale = 0xFF`).
///
/// Rejects formats wider than 8 bits (`f16`, `bf16`, `tf32`, `f32`, `f64`, `f128`) and
/// scale-only `e8m0` with `Err(NumError::OutOfRange)` so codes are never silently truncated.
pub fn try_quantize_mx_block(
    elem_format: FloatFormat,
    values: &[f64],
) -> Result<MxBlock, NumError> {
    if !is_valid_mx_elem_format(elem_format) {
        return Err(NumError::OutOfRange);
    }
    let mut max_abs = 0.0_f64;
    let mut any_nonfinite = false;
    for &v in values {
        if !v.is_finite() {
            any_nonfinite = true;
            break;
        }
        let ax = v.abs();
        if ax > max_abs {
            max_abs = ax;
        }
    }
    if any_nonfinite {
        return Ok(MxBlock {
            elem_format,
            scale: CanonE8M0::from_bits(CANON_E8M0_NAN_BITS),
            codes: vec![0; values.len()],
        });
    }
    let scale = CanonE8M0::from_max_abs_ocp_mx(max_abs, elem_format);
    let inv_scale = 1.0 / scale.to_f64();
    let codes = values
        .iter()
        .map(|&v| elem_format.encode_f64_bits(v * inv_scale, OverflowMode::Saturate) as u8)
        .collect();
    Ok(MxBlock {
        elem_format,
        scale,
        codes,
    })
}

/// Quantizes `values` into an OCP MX v1.0 block using a shared `e8m0` scale and
/// saturating ties-to-even rounding (`NaN`/`±Inf` or unsupported `> 8`-bit / `e8m0`
/// element formats fail closed with `scale = 0xFF` NaN rather than silently truncating).
#[must_use]
pub fn quantize_mx_block(elem_format: FloatFormat, values: &[f64]) -> MxBlock {
    try_quantize_mx_block(elem_format, values).unwrap_or_else(|_| MxBlock {
        elem_format,
        scale: CanonE8M0::from_bits(CANON_E8M0_NAN_BITS),
        codes: vec![0; values.len()],
    })
}

/// Dequantizes an [`MxBlock`] back into exact `f64` values (`elem * 2^scale_exp`).
#[must_use]
pub fn dequantize_mx_block(block: &MxBlock) -> Vec<f64> {
    if block.scale.is_nan() {
        return vec![f64::from_bits(CANON_F64_NAN_BITS); block.codes.len()];
    }
    let s = block.scale.to_f64();
    block
        .codes
        .iter()
        .map(|&c| block.elem_format.decode_bits_to_f64(u128::from(c)) * s)
        .collect()
}
