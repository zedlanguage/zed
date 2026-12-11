//! Exact unbounded integers, canonical exact rationals, canonical IEEE floats,
//! and refusal-safe exact integer number theory.
//!
//! Every numeric type in this crate has a single canonical mathematical
//! representation, total deterministic `Ord`/`Eq`/`Hash`, and explicit
//! `Result` error variants for partial or bounded operations.

use thiserror::Error;

/// Exact integer arithmetic (`gcd`, `lcm`, `egcd`, `crt`, roots, floor/ceil division).
pub mod arith;
/// Exact IEEE 754 casts and canonical float formatting (`R9-04c/A1`).
pub mod convert_cast;
/// Canonical IEEE 754 `f64`/`f32` wrappers and faithfully rounded (`< 1 ulp`) `f64 ^ Int` exponentiation.
pub mod float;
/// Canonical IEEE 754 binary16 (`f16`) and bfloat16 (`bf16`) types.
pub mod float16;
/// Exact unbounded integers with inline `i64` fast path.
pub mod int;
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
pub use float::{
    CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, CanonF32, CanonF64, FloatClass, float_pow_int,
};
pub use float16::{CANON_BF16_NAN_BITS, CANON_F16_NAN_BITS, CanonBf16, CanonF16};
pub use int::{DEFAULT_POW_MAX_BITS, Int};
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
}
