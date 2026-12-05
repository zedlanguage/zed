//! Well-typed `Facet(E, V)` and `Reduction(E, R, V)` checker, extension-stage
//! rules, finite-lattice law/soundness verifier, attachment forwarding, `without`
//! validation, and content-addressed reduction fixpoint engine
//! (`design/04-04 §2` & `§3`).

#![forbid(unsafe_code)]

mod attach;
mod laws;
mod laws_sound;
mod reduce;
mod stage;

pub use self::attach::{
    AttachmentResolution, AttachmentSite, ExportEntry, apply_type_change, apply_without_checked,
    attach_checked, attach_checked_with_validator, validate_and_resolve_attachment,
    validate_export_repeatable_set,
};
pub use self::laws::{
    FacetLawKind, FiniteFacetSpec, LawCounterexample, verify_facet_laws, verify_reduction_laws,
};
pub use self::reduce::{ReductionReport, apply_reductions, is_reduction_monotone};
pub use self::stage::{
    CheckerStageProfile, ProofGrade, check_extension_stage, evidence_licenses_rewrite,
};

/// Permanent diagnostic code for checker-stage violations in user facets/reductions (`design/04-04 §2.2`).
pub const E_FACET_CHECKER_STAGE: &str = "E_FACET_CHECKER_STAGE";
/// Permanent diagnostic code for violated `Lattice`, `Facet`, or `Reduction` laws (`design/04-04 §2.2`).
pub const E_FACET_LAW_VIOLATION: &str = "E_FACET_LAW_VIOLATION";
/// Permanent diagnostic code for attaching a fact to an unsupported target category (`design/04-04 §2.3.2`).
pub const E_FACET_INVALID_TARGET: &str = "E_FACET_INVALID_TARGET";
/// Permanent diagnostic code for contradictory duplicate, derived, or repeatable facts (`design/04-04 §2.3.3`).
pub const E_FACET_DUPLICATE_CONFLICT: &str = "E_FACET_DUPLICATE_CONFLICT";
/// Permanent diagnostic code for invalid `without` removal (`design/04-04 §2.3.5`).
pub const E_FACET_INVALID_WITHOUT: &str = "E_FACET_INVALID_WITHOUT";
/// Permanent diagnostic code for non-monotone or non-reductive `Reduction` execution (`design/04-04 §2.2`).
pub const E_FACET_REDUCTION_NON_MONOTONE: &str = "E_FACET_REDUCTION_NON_MONOTONE";
