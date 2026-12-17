//! Exact unbounded integers, canonical exact rationals, canonical IEEE floats,
//! and refusal-safe exact integer number theory.
//!
//! Every numeric type in this crate has a single canonical mathematical
//! representation, total deterministic `Ord`/`Eq`/`Hash`, and explicit
//! `Result` error variants for partial or bounded operations.

#![forbid(unsafe_code)]

use thiserror::Error;

/// Exact integer arithmetic (`gcd`, `lcm`, `egcd`, `crt`, roots, floor/ceil division).
pub mod arith;
/// Exact IEEE 754 casts and canonical float formatting (`R9-04c/A1`).
pub mod convert_cast;
/// Exact IEEE 754 binary128 (`f128`) canonical type and software arithmetic.
pub mod f128;
/// Canonical IEEE 754 `f64`/`f32` wrappers and faithfully rounded (`< 1 ulp`) `f64 ^ Int` exponentiation.
pub mod float;
/// Canonical IEEE 754 binary16 (`f16`) and bfloat16 (`bf16`) types.
pub mod float16;
/// Exact unbounded integers with inline `i64` fast path.
pub mod int;
/// Complete GPU/CPU floating-point spectrum (`f128`..`f4e2m1` + `e8m0`) & OCP MX v1.0 codecs.
pub mod low_float;
/// Fixed-width (`i1`..`i128`, `u1`..`u128`), balanced ternary (`t1_58`), and packed-bit helpers.
pub mod packed_int;
mod radix;
/// Exact canonical rational numbers (`num / den`, `den > 0`, `gcd(|num|, den) == 1`).
pub mod rat;

pub use arith::{
    DEFAULT_CRT_MAX_BITS, ceil_div, crt, crt_many, egcd, floor_div, gcd, iroot, isqrt, lcm,
    lcm_checked,
};
pub use convert_cast::{
    f64_to_int_trunc, format_f32_canonical, format_f64_canonical, int_to_f32_round,
    int_to_f64_round, parse_f64_str, parse_int_str, rat_to_f32_round, rat_to_f64_round,
    rat_to_int_trunc,
};
pub use f128::{CANON_F128_NAN_BITS, CanonF128};
pub use float::{
    CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, CanonF32, CanonF64, FloatClass, float_pow_int,
};
pub use float16::{CANON_BF16_NAN_BITS, CANON_F16_NAN_BITS, CanonBf16, CanonF16};
pub use int::{DEFAULT_POW_MAX_BITS, Int};
pub use low_float::{
    CANON_E8M0_NAN_BITS, CANON_F8E4M3_NAN_BITS, CANON_F8E4M3FN_NAN_BITS, CANON_F8E4M3FNUZ_NAN_BITS,
    CANON_F8E5M2_NAN_BITS, CANON_F8E5M2FNUZ_NAN_BITS, CANON_TF32_NAN_BITS, CanonE8M0, CanonF4E2M1,
    CanonF6E2M3, CanonF6E3M2, CanonF8E4M3, CanonF8E4M3Fn, CanonF8E4M3Fnuz, CanonF8E5M2,
    CanonF8E5M2Fnuz, CanonTf32, FloatFormat, FloatFormatSpec, MxBlock, NanPolicy, OverflowMode,
    decode_format_tag, dequantize_mx_block, encode_format_tag, quantize_mx_block,
    round_f64_by_format_tag, round_int_by_format_tag, round_rat_by_format_tag,
    try_quantize_mx_block,
};
pub use packed_int::{
    IntLayoutMeta, IntSimdKind, IntWidth, TensorCoreMma, dot_t1_58_2bit, pack_fp4_slice,
    pack_fp6_slice, pack_i1_bipolar, pack_i4_slice, pack_sub_byte_signed, pack_sub_byte_unsigned,
    pack_t1_58_2bit, pack_t1_58_base3, unpack_fp4_slice, unpack_fp6_slice, unpack_i1_bipolar,
    unpack_i4_slice, unpack_sub_byte_signed, unpack_sub_byte_unsigned, unpack_t1_58_2bit,
    unpack_t1_58_base3, xnor_popcount_dot_i1,
};
pub use rat::{Rat, RoundMode};

/// Errors raised by partial or resource-bounded exact numeric operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum NumError {
    /// Division or modulus by zero (`#divByZero`).
    #[error("division by zero")]
    DivisionByZero,
    /// Modulus must be strictly positive (`m >= 1`).
    #[error("modulus must be positive")]
    NonPositiveModulus,
    /// Negative integer exponent where a non-negative integer is required.
    #[error("negative exponent")]
    NegativeExponent,
    /// Even-degree root of a negative integer.
    #[error("even root of negative integer")]
    NegativeRoot,
    /// Root degree must be at least 1.
    #[error("root degree must be positive")]
    NonPositiveDegree,
    /// Exact integer exponentiation would exceed the configured bit limit.
    #[error("exponentiation exceeds maximum bit width ({max_bits} bits)")]
    ExponentOverflow {
        /// Maximum allowed result bit width.
        max_bits: u64,
    },
    /// Combined modulus (`lcm`) would exceed the configured bit limit.
    #[error("modulus exceeds maximum bit width ({max_bits} bits)")]
    ModulusOverflow {
        /// Maximum allowed modulus bit width.
        max_bits: u64,
    },
    /// Non-finite IEEE float (`NaN` or `±Inf`) where a finite rational value is required.
    #[error("non-finite floating-point value")]
    InvalidFloat,
    /// Value outside the valid numeric domain or buffer length for a packed format.
    #[error("value or buffer out of valid numeric range")]
    OutOfRange,
    /// Sub-byte bit width outside `1..=8`.
    #[error("invalid sub-byte bit width ({bits}; expected 1..=8)")]
    InvalidBitWidth {
        /// Rejected bit width.
        bits: u8,
    },
}
