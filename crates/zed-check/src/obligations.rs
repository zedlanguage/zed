//! Surface obligation collection (`@ensure`, `@invariant`, `@exhaustive`,
//! `@law`, `@associative`/`@commutative`/`@idempotent`), diagnostic-only
//! `callLocation` enforcement (`design/04-06 §1.1(6)`), and `@deprecated(use:)`
//! `W_DEPRECATED` `BehaviorPreserving` repairs (`design/04-07 §1.1 & §4.3`).

#![forbid(unsafe_code)]

mod call_loc;
mod call_loc_hash;
mod call_loc_hash_ast;
mod call_loc_nested;
mod call_loc_walk;
mod check;
mod check_diag;
mod deprecated;
mod deprecated_repair;
mod model;
mod nested_walk;
pub(crate) mod surface_eval;
mod surface_poly;
mod surface_wf;
mod surface_wf_walk;

pub use call_loc_hash::semantic_ast_digest_erasing_call_location;
pub use check::check_unit_obligations;
pub use model::{
    AlgebraicClaimKind, CallLocationEscapeKind, CallLocationViolation, CheckBuildPolicy,
    CheckBuildTier, DeprecatedSite, ObligationsReport, SurfaceGrade, SurfaceObligationKind,
    SurfaceObligationRecord,
};

/// Permanent diagnostic code for an unproved soundness/safety obligation.
pub const E_OBLIGATION_UNPROVED: &str = "E_OBLIGATION_UNPROVED";
/// Permanent diagnostic code for a statically refuted obligation (overrides `@assume`).
pub const E_OBLIGATION_REFUTED: &str = "E_OBLIGATION_REFUTED";
/// Permanent diagnostic code for a law/contract body not having exact `bool` type (`§1.1(1)`).
pub const E_OBLIGATION_NON_BOOL: &str = "E_OBLIGATION_NON_BOOL";
/// Permanent diagnostic code for an unhandled failure atom in a law/contract body (`§1.1(1)`).
pub const E_OBLIGATION_UNHANDLED_ATOM: &str = "E_OBLIGATION_UNHANDLED_ATOM";
/// Permanent diagnostic code for residual `.refine(...)` inside `@ensure` (`§1.1(5)`).
pub const E_ENSURE_FORBIDS_REFINE: &str = "E_ENSURE_FORBIDS_REFINE";
/// Permanent diagnostic code for `callLocation` escaping into pure runtime semantics (`§1.1(6)`).
pub const E_CALL_LOCATION_ESCAPE: &str = "E_CALL_LOCATION_ESCAPE";
/// Permanent warning code for calling/referencing a `@deprecated` declaration (`design/04-07 §1.1`).
pub const W_DEPRECATED: &str = "W_DEPRECATED";
/// Permanent warning/rejection code for written trust (`@assume`) under default/strict/total tiers.
pub const W_OBLIGATION_WAIVER: &str = "W_OBLIGATION_WAIVER";
/// Permanent note code for an unneeded `@assume` waiver on an already proof-grade obligation.
pub const N_UNNEEDED_WAIVER: &str = "N_UNNEEDED_WAIVER";
