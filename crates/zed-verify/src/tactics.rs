//! Certificate-producing Omega/Presburger linear integer arithmetic tactics
//! and checked-in `BilinearCert` conformance catalog (`R6-03/tactics-audit`,
//! `design/04-06 §3–§5`).
//!
//! Strictly isolated in Layer 0/1 (`zed-hash`, `zed-intern`, `zed-num`,
//! `zed-span`, `zed-zir`): zero dependency on `zed-opt`, `zed-domains`,
//! `zed-check`, `zed-stage`, or `zed-codegen`.
//!
//! Soundness invariant: the Omega/Presburger tactic NEVER trusts itself.
//! - Every [`OmegaVerdict::Proved`] emits a compacted 3-opcode [`crate::FarkasCert`]
//!   independently verified by [`crate::verify_farkas`].
//! - Every [`OmegaVerdict::Counterexample`] emits an exact integer assignment
//!   independently verified against every premise and goal negation.
//! - Intractable or budget-exceeding instances fail closed as [`OmegaVerdict::Refused`].

#![forbid(unsafe_code)]

pub mod bilinear_catalog;
mod kernel_bridge;
mod omega;
mod omega_witness;
mod types;

pub use bilinear_catalog::{
    BILINEAR_CATALOG_PACKAGE, all_bilinear_catalog_certs, bilinear_catalog_cert,
    build_bilinear_catalog_proof_artifact, de_groote_quat_8mul_cert, eval_bilinear_cert_exact,
    gauss_complex_3mul_cert, karatsuba_2limb_cert, strassen_winograd_2x2_cert, toom_cook_3way_cert,
    verify_bilinear_catalog,
};
pub use kernel_bridge::prove_presburger_with_kernel;
pub use omega::{prove_omega_contradiction, prove_presburger_linear, verify_integer_assignment};
pub use types::{
    BilinearCatalogError, BilinearCatalogKind, KernelOmegaOutcome, OmegaRefusal, OmegaVerdict,
    OmegaWorkBudget,
};
