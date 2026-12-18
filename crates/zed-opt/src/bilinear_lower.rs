//! Checked-in `BilinearCert`-verified exact-ring bilinear lowering and
//! `@approx` + `FPTaylor`-checked floating-point Strassen lowering
//! (`R7-02b/approx-math`, `design/04-05 §4, §8.4`, `design/05-03 §6`).
//!
//! Enforces Zed's complexity-floor policy:
//! - Only finite checked-in `BilinearCert` schemes verified independently by
//!   `zed-verify::verify_bilinear_cert` are admitted (Gauss complex 3-mul,
//!   de Groote quaternion 8-mul, Karatsuba 2-limb, Toom–Cook 3-way, and
//!   Strassen–Winograd 2x2).
//! - Compile-time tensor-rank search, border-rank degenerations, and galactic
//!   crossovers exceeding `2^48` are statically rejected.
//! - Strict IEEE `f64`/`f32` `matmul` never rewrites to Strassen by default;
//!   float Strassen requires explicit `@approx(...)` with bounded domains
//!   verified by `zed-verify::fptaylor`.

#![forbid(unsafe_code)]

/// Zero-allocation in-register bilinear contraction executors (`f64`, `f32`, `f16`).
pub mod exec;
#[cfg(test)]
mod exec_tests;
/// Checked-in `BilinearCert` replay lowering and `FPTaylor` float Strassen verification.
pub mod lower;
mod strassen_rec;
/// Checked-in exact-integer `BilinearCert` scheme templates.
pub mod templates;
/// Carrier descriptors, lowering policies, decisions, and fail-closed errors.
pub mod types;

pub use exec::{
    bilinear_contract_schoolbook_f16_into, bilinear_contract_schoolbook_f64_into,
    bilinear_gemm_2x2_tiled_f16_into, bilinear_gemm_2x2_tiled_f64_into,
    strassen_winograd_2x2_f16_into, strassen_winograd_2x2_f32_into, strassen_winograd_2x2_f64_into,
};
pub use lower::{
    build_strassen_winograd_entry_dag, verify_and_lower_bilinear, verify_custom_bilinear_cert,
    verify_float_strassen_fptaylor, verify_float_strassen_fptaylor_for_size,
};
pub use templates::{
    checked_in_template_cert, de_groote_quat_8mul_cert, eval_bilinear_cert_exact,
    gauss_complex_cert, karatsuba_2limb_cert, strassen_winograd_2x2_cert, toom_cook_3way_cert,
};
pub use types::{
    AlgebraicCarrier, BILINEAR_LOWER_DOMAIN, BilinearLowerError, BilinearLoweringDecision,
    BilinearLoweringPolicy, BilinearSchemeKind, FLOAT_STRASSEN_DOMAIN, FloatStrassenCertBundle,
    FloatStrassenSpec, MAX_ZED_COLLECTION_LEN, SchoolbookReason,
};
