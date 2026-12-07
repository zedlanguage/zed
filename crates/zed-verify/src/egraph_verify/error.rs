#![forbid(unsafe_code)]

//! Verification report and fail-closed error types for [`super`] (`R7-02a/egraph-cert`).

use thiserror::Error;
use zed_hash::Digest;
use zed_zir::ValueId;

use crate::Grade;
use crate::cert_error::CertError;
use crate::trace_order::TraceOrderError;

use super::term::CertTermId;

/// Verification report returned by [`super::verify_egraph_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EGraphVerifyReport {
    /// Overall proof grade (`Grade::Proved`).
    pub grade: Grade,
    /// Verified canonical digest of the [`super::EGraphCert`].
    pub cert_digest: Digest,
    /// Canonical BLAKE3 digest of the initial term DAG rooted at `initial_root`.
    pub initial_term_digest: Digest,
    /// Canonical BLAKE3 digest of the final term DAG rooted at `final_root`.
    pub final_term_digest: Digest,
    /// Number of verified equational proof steps.
    pub verified_steps: usize,
    /// `true` iff `initial_root` or `final_root` carries `@cryptosafe` secret taint.
    pub root_is_secret: bool,
    /// `true` iff `initial_root` and `final_root` carry a `@cryptosafe` `Wipe` barrier.
    pub root_has_wipe: bool,
    /// `true` iff `initial_root` or `final_root` is IEEE float-tainted.
    pub root_is_float: bool,
}

/// Combined verification report returned by [`super::verify_egraph_cert_with_trace_order`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EGraphTraceVerifyReport {
    /// Overall proof grade (`Grade::Proved` or `Grade::Checked` when `@fuel` SCCs appear).
    pub grade: Grade,
    /// Verified e-graph equational certificate report.
    pub egraph: EGraphVerifyReport,
    /// Verified pre-rewrite `TraceOrderCert` digest.
    pub before_trace_digest: Digest,
    /// Verified post-rewrite `TraceOrderCert` digest.
    pub after_trace_digest: Digest,
    /// Number of exact `VersionRank` entries checked across `before_module -> after_module`.
    pub preserved_version_count: usize,
}

/// Fail-closed errors returned during `EGraphCert` decoding, replay, or trace checking.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EGraphVerifyError {
    /// Underlying binary codec failure.
    #[error("e-graph certificate codec error: {0}")]
    Codec(#[from] CertError),
    /// Decoded rational literal was unreduced or had non-positive denominator.
    #[error("non-canonical rational literal at byte offset {offset}")]
    NonCanonicalRat {
        /// Byte offset in the encoded stream.
        offset: usize,
    },
    /// Decoded IEEE float literal had a non-canonical bit pattern (e.g. non-canonical NaN).
    #[error("non-canonical float literal at byte offset {offset}")]
    NonCanonicalFloat {
        /// Byte offset in the encoded stream.
        offset: usize,
    },
    /// Encoded `cert_digest` did not match the recomputed canonical BLAKE3-256 digest.
    #[error("e-graph certificate digest mismatch")]
    DigestMismatch,
    /// Certificate exceeded an anti-OOM resource cap.
    #[error("e-graph certificate `{field}` count {count} exceeds cap {limit}")]
    LimitExceeded {
        /// Name of the bounded collection.
        field: &'static str,
        /// Observed length.
        count: usize,
        /// Hard cap.
        limit: usize,
    },
    /// Certificate requested law flags not authorized by [`super::VerifyPolicy::permitted_flags`].
    #[error("unauthorized law flags {requested:#x} (permitted: {permitted:#x})")]
    UnauthorizedLawFlags {
        /// Bitmask requested by the certificate.
        requested: u8,
        /// Bitmask permitted by the verification policy.
        permitted: u8,
    },
    /// Term arena was empty or a root/step term handle was out of bounds.
    #[error("out-of-bounds term handle {term} (arena len: {term_count})")]
    InvalidTermId {
        /// Invalid handle.
        term: CertTermId,
        /// Arena length.
        term_count: usize,
    },
    /// Term arena violated strict post-order acyclicity (`child >= parent`) or empty AC arity.
    #[error("cyclic or malformed term at {term}")]
    MalformedTermArena {
        /// Malformed term handle.
        term: CertTermId,
    },
    /// `secret_vars` or `secret_roots` was unsorted or contained duplicate entries.
    #[error("secret annotation table `{table}` is not strictly ascending and unique")]
    NonCanonicalSecretTable {
        /// Table name.
        table: &'static str,
    },
    /// `steps` was empty while `initial_root != final_root`, or final step did not match endpoints.
    #[error(
        "proof endpoints mismatch: expected ({expected_lhs}, {expected_rhs}), got ({got_lhs}, {got_rhs})"
    )]
    EndpointMismatch {
        /// Expected initial root.
        expected_lhs: CertTermId,
        /// Expected final root.
        expected_rhs: CertTermId,
        /// Proved left endpoint.
        got_lhs: CertTermId,
        /// Proved right endpoint.
        got_rhs: CertTermId,
    },
    /// Step referenced an unregistered or unauthorized rule ID.
    #[error("step {step}: unknown rewrite rule id {rule_id}")]
    UnknownRule {
        /// Failing step index.
        step: usize,
        /// Unregistered rule ID.
        rule_id: u32,
    },
    /// Step claimed a rule application that does not match `(lhs, rhs)`.
    #[error("step {step}: rewrite rule {rule_id} does not match terms ({lhs}, {rhs})")]
    RuleMismatch {
        /// Failing step index.
        step: usize,
        /// Rule ID.
        rule_id: u32,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step claimed an invalid reflexivity equality (`lhs != rhs`).
    #[error("step {step}: reflexivity requires identical terms, got ({lhs}, {rhs})")]
    InvalidReflexivity {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step claimed an invalid exact constant fold or AC annihilation.
    #[error("step {step}: invalid constant fold between ({lhs}, {rhs})")]
    InvalidConstantFold {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step claimed an invalid AC canonicalization / flattening / identity / idempotence step.
    #[error("step {step}: invalid AC canonicalization between ({lhs}, {rhs})")]
    InvalidAcCanonicalize {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step claimed an invalid congruence (head/arity mismatch or invalid child proof reference).
    #[error("step {step}: invalid congruence justification between ({lhs}, {rhs})")]
    InvalidCongruence {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step claimed a circular, out-of-bounds, too-short, or disconnected transitivity chain.
    #[error("step {step}: invalid transitivity chain between ({lhs}, {rhs})")]
    InvalidChain {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step violated `@cryptosafe` constant-time secret isolation.
    #[error("step {step}: @cryptosafe secret invariant violation on ({lhs}, {rhs})")]
    SecretViolation {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step or final rewrite elided a `@cryptosafe` `Wipe` barrier.
    #[error("step {step}: @cryptosafe Wipe barrier elision between ({lhs}, {rhs})")]
    WipeElisionViolation {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Step violated strict IEEE 754 float-taint isolation.
    #[error("step {step}: IEEE float-taint isolation violation between ({lhs}, {rhs})")]
    FloatTaintViolation {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// `TraceOrderCert` preservation was requested on a certificate without a witness.
    #[error("e-graph certificate does not carry a TraceOrderPreservationWitness")]
    MissingTraceWitness,
    /// Underlying `TraceOrderCert` verification failed on pre- or post-rewrite module.
    #[error("trace-order verification failed on {side} module: {source}")]
    TraceOrderFailed {
        /// `"before"` or `"after"`.
        side: &'static str,
        /// Underlying verification error.
        source: TraceOrderError,
    },
    /// Witness module digest or trace cert digest did not match the independently verified module/cert.
    #[error("trace preservation digest mismatch on {field}")]
    TraceDigestMismatch {
        /// Mismatched field name.
        field: &'static str,
    },
    /// `preserved_versions` was unsorted, had duplicate `after_value`, or omitted a post-rewrite version.
    #[error("non-canonical or incomplete preserved_versions table at value {value:?}")]
    InvalidPreservedVersions {
        /// Offending SSA value handle.
        value: ValueId,
    },
    /// Exact `VersionRank` did not match across `before_module -> after_module`.
    #[error("version rank mismatch for after={after_value:?} before={before_value:?}")]
    VersionRankMismatch {
        /// Post-rewrite value handle.
        after_value: ValueId,
        /// Pre-rewrite value handle.
        before_value: ValueId,
    },
    /// `var_sorts` table was unsorted or contained duplicate variable entries.
    #[error("var_sorts annotation table is not strictly ascending and unique")]
    NonCanonicalVarSortTable,
    /// Cross-carrier sort mismatch inside a term, rewrite step, or proof endpoint.
    #[error("step {step}: carrier sort mismatch between ({lhs}, {rhs})")]
    SortMismatch {
        /// Failing step index (or `0` during arena validation).
        step: usize,
        /// Left or offending term.
        lhs: CertTermId,
        /// Right or peer term.
        rhs: CertTermId,
    },
    /// Annihilating or operand-discarding rewrite attempted to erase a potentially faulting term.
    #[error("step {step}: non-total operand erasure violation between ({lhs}, {rhs})")]
    TotalityViolation {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// Float cancellation rewrite applied to a potentially NaN or infinite operand.
    #[error("step {step}: non-finite float cancellation violation between ({lhs}, {rhs})")]
    NonFiniteFloatViolation {
        /// Failing step index.
        step: usize,
        /// Left term.
        lhs: CertTermId,
        /// Right term.
        rhs: CertTermId,
    },
    /// `before_module` / `after_module` did not structurally match `cert.initial_root` / `cert.final_root`.
    #[error("e-graph certificate module binding mismatch: {reason}")]
    ModuleBindingMismatch {
        /// Human-readable cause.
        reason: &'static str,
    },
}
