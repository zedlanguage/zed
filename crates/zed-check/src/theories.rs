//! Algebraic `theory`/`model` registry, structural & proof-grade conformance
//! checking, operator notation elaboration, theory morphisms, `#chain`
//! equational/ordered derivation verification, and statement quality analysis
//! (`R7-03b/theories`, `design/04-01 §7–§8`, `design/04-06 §4`).
//!
//! All traversals, expression operations, diamond import expansions, and chain
//! verifications are strictly iterative (`O(V + E)`), allocation-order
//! independent, and zero-global-state. Downstream caller proof cache keys pin
//! strictly to the canonical BLAKE3 [`ExpandedTheory::interface_digest`],
//! remaining invariant when swapping verified provider model implementations.

#![forbid(unsafe_code)]

pub mod catalog;
pub mod chain;
mod chain_step;
mod conform;
pub mod error;
pub mod expr;
mod expr_rename;
mod expr_subst;
mod expr_traits;
mod hash;
mod law_shape;
pub mod model;
pub mod norm_sort;
pub mod ops_morph;
pub mod quality;
pub mod registry;

pub use self::catalog::{
    comm_ring_theory, field_theory, group_theory, monoid_theory, non_comm_ring_theory,
    ordered_set_theory, semigroup_theory,
};
pub use self::chain::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, LawHeadIndex, VerifiedChain,
    verify_chain_derivation,
};
pub use self::error::TheoryError;
pub use self::expr::{
    TheoryBinOp, TheoryExpr, TheoryPath, TheoryPathStep, TheoryRewriteDir, TheoryUnOp, TheoryVal,
    expr_node_count, leading_symbol,
};
pub use self::expr_subst::{collect_free_vars, expr_digest, rewrite_at_path, subst_expr};
pub use self::model::{
    ArrowRequirement, CallerProofBoundary, CarrierAxiomStatus, ConformanceReport, ExpandedTheory,
    ModelConformanceKey, ModelDecl, ModelLawProof, ModelOpImpl, TheoryDecl, TheoryEvidenceGrade,
    TheoryId, TheoryImport, TheoryLaw, TheoryLawKind, TheoryOpSpec, TheoryPredicateSpec,
};
pub use self::norm_sort::{cmp_theory_expr_total, normalize_comm_monoid_expr};
pub use self::ops_morph::{
    ElaboratedTheoryOp, TheoryMorphismSpec, TheoryParamBinding, TheorySurfaceOp, VerifiedMorphism,
    check_theory_morphism, elaborate_theory_op,
};
pub use self::quality::{StatementQualityReport, VacuousLawFinding, analyze_statement_quality};
pub use self::registry::TheoryRegistry;

/// Permanent diagnostic code: `interface` registered as a `theory` declares zero `law` members.
pub const E_THEORY_NO_LAWS: &str = "E_THEORY_NO_LAWS";
/// Permanent diagnostic code: cyclic `import BaseTheory(...)` across theories.
pub const E_THEORY_IMPORT_CYCLE: &str = "E_THEORY_IMPORT_CYCLE";
/// Permanent diagnostic code: imported base theory is not registered.
pub const E_THEORY_UNKNOWN_BASE: &str = "E_THEORY_UNKNOWN_BASE";
/// Permanent diagnostic code: duplicate or conflicting member in a theory declaration.
pub const E_THEORY_DUPLICATE_MEMBER: &str = "E_THEORY_DUPLICATE_MEMBER";
/// Permanent diagnostic code: partial theory operation references a later operation.
pub const E_THEORY_FORWARD_REF: &str = "E_THEORY_FORWARD_REF";
/// Permanent diagnostic code: concrete model omits a required operation or `@erased` predicate.
pub const E_MODEL_MISSING_MEMBER: &str = "E_MODEL_MISSING_MEMBER";
/// Permanent diagnostic code: model operation violates required signature or partial intersection.
pub const E_MODEL_TYPE_MISMATCH: &str = "E_MODEL_TYPE_MISMATCH";
/// Permanent diagnostic code: model fails to discharge a law at proof grade or carrier refutes axioms.
pub const E_MODEL_UNPROVED_LAW: &str = "E_MODEL_UNPROVED_LAW";
/// Permanent diagnostic code: `+` or `/` notation used without required commutativity law.
pub const E_THEORY_OP_REQUIRES_COMM: &str = "E_THEORY_OP_REQUIRES_COMM";
/// Permanent diagnostic code: ambiguous operator resolution across multiple theory parameters.
pub const E_THEORY_OP_AMBIGUOUS: &str = "E_THEORY_OP_AMBIGUOUS";
/// Permanent diagnostic code: theory with `inv` instantiated on carrier with refuted axioms.
pub const E_THEORY_OP_REFUTED_CARRIER: &str = "E_THEORY_OP_REFUTED_CARRIER";
/// Permanent diagnostic code: invalid theory morphism missing mapped ops or laws.
pub const E_THEORY_MORPHISM_INVALID: &str = "E_THEORY_MORPHISM_INVALID";
/// Permanent diagnostic code: invalid `#chain` derivation link, relation, or rewrite.
pub const E_CHAIN_INVALID_STEP: &str = "E_CHAIN_INVALID_STEP";

/// Framed `Domain::Type` BLAKE3 tag for interface-pinned theory signature digests.
pub const THEORY_INTERFACE_HASH_TAG: &str = "zed.check.theories.interface.v1";
/// Framed `Domain::Cert` BLAKE3 tag for canonical theory expression digests.
pub const THEORY_EXPR_HASH_TAG: &str = "zed.check.theories.expr.v1";
/// Framed `Domain::Cert` BLAKE3 tag for model conformance cache keys.
pub const MODEL_CONFORMANCE_KEY_TAG: &str = "zed.check.theories.model_cache_key.v1";
/// Framed `Domain::Cert` BLAKE3 tag for verified `#chain` derivation digests.
pub const CHAIN_DERIVATION_HASH_TAG: &str = "zed.check.theories.chain.v1";
