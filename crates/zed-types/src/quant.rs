//! Canonical fixed-point (`Fixed(m, n)` / `UFixed(m, n)`) and quantization
//! (`Quant(elem, scale, rounding)`) type descriptors (`design/04-05 §5–§6`).
//!
//! Covers:
//! - Overflow-checked Q-format fixed-point specifications (`FixedSpec`),
//!   widening intermediate rules, and bit-exact unbiased ties-to-even shift
//!   rounding.
//! - Sub-byte, integer, OCP MX, NVFP4, IEEE FP8, and AMD CDNA3 unsigned-zero
//!   (`#fp8_e4m3fnuz`, `#fp8_e5m2fnuz`, `#fp8_e3m4`) quantization carriers with
//!   static `storageOnly` classification and strict non-aliasing.
//! - Deterministic seeded stochastic rounding (`#stochastic(seed:)`) and
//!   domain-separated BLAKE3 content addressing.

#![forbid(unsafe_code)]

mod elem;
mod fixed;
mod scale;
mod spec;

use thiserror::Error;

pub use self::elem::{NanEncoding, QuantElem, QuantElemInfo};
pub use self::fixed::{
    FixedSpec, FixedStorage, fixed_add_exact, fixed_mul_round_ties_to_even, fixed_sub_exact,
    quantize_rat_ties_to_even, shift_round_ties_to_even,
};
pub use self::scale::{QuantScale, ScaleCarrier, ZeroPointMode};
pub use self::spec::{QuantRounding, QuantSpec, StochasticSeed, stochastic_prng_u64};

/// Maximum total bit width (`int_bits + frac_bits`) supported for `Fixed`/`UFixed`.
pub const MAX_FIXED_TOTAL_BITS: u16 = 128;

/// Domain-separation tag byte for [`FixedSpec`] BLAKE3 hashes under `Domain::Type`.
pub(crate) const DOM_TAG_FIXED_SPEC: u8 = 0x71;
/// Domain-separation tag byte for [`QuantElem`] BLAKE3 hashes under `Domain::Type`.
pub(crate) const DOM_TAG_QUANT_ELEM: u8 = 0x72;
/// Domain-separation tag byte for [`QuantSpec`] BLAKE3 hashes under `Domain::Type`.
pub(crate) const DOM_TAG_QUANT_SPEC: u8 = 0x73;

/// Typed validation errors for fixed-point and quantized type descriptors.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum QuantTypeError {
    /// Signed `Fixed(m, n)` requires at least one sign/integer bit (`m >= 1`).
    #[error("signed `Fixed` requires `intBits >= 1`, got {int_bits}")]
    SignedMissingSignBit {
        /// Declared integer bits.
        int_bits: u16,
    },
    /// Total bit width `m + n` is zero or exceeds `MAX_FIXED_TOTAL_BITS` (128).
    #[error("fixed-point total width {total_bits} bits must be in 1..={MAX_FIXED_TOTAL_BITS}")]
    InvalidFixedWidth {
        /// Computed total width `m + n`.
        total_bits: u32,
    },
    /// Fixed-point integer value does not fit in the target `FixedSpec` range.
    #[error("fixed-point value {value} overflows {spec}")]
    FixedValueOverflow {
        /// Overflowing scaled integer value.
        value: String,
        /// Target fixed-point specification.
        spec: String,
    },
    /// Unknown quantization element atom name.
    #[error("unknown quantization element `#{name}`")]
    UnknownQuantElem {
        /// Unrecognized atom spelling (without leading `#`).
        name: String,
    },
    /// Informal floating-point alias (such as `"bf8"`) used where an explicit `(expBits, mantBits)` name is required.
    #[error("ambiguous format alias `#{alias}`; use explicit `#{canonical}` (`design/04-05 §6.2`)")]
    AmbiguousFormatAlias {
        /// Informal alias written.
        alias: String,
        /// Canonical explicit atom name.
        canonical: &'static str,
    },
    /// Group quantization requires a strictly positive block/group size.
    #[error("quantization group/block size must be >= 1, got {size}")]
    InvalidBlockSize {
        /// Provided group/block size.
        size: u32,
    },
    /// OCP MX v1.0 requires `block: 32`, `scaleType: #e8m0`, and an MX-compatible element format.
    #[error("invalid OCP MX specification: {detail}")]
    InvalidMxSpec {
        /// Specific violated MX constraint.
        detail: String,
    },
    /// NVFP4 requires `elem: #fp4_e2m1`, `block: 16`, `scaleType: #fp8_e4m3`, and `outer: f32`.
    #[error("invalid NVFP4 specification: {detail}")]
    InvalidNvFp4Spec {
        /// Specific violated NVFP4 constraint.
        detail: String,
    },
    /// Scale-only carrier (`#e8m0`) cannot carry an attached quantization scale descriptor.
    #[error("scale-only carrier `#e8m0` cannot carry a nested quantization scale")]
    ScaleOnlyElemNestedScale,
    /// Stochastic rounding `#stochastic(seed:)` requires an explicit deterministic seed (`§6.2`).
    #[error("stochastic rounding requires an explicit deterministic `seed:` (`design/04-05 §6.2`)")]
    MissingStochasticSeed,
}
