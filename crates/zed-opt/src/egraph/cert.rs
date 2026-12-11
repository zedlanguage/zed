//! Compact union-explanation proof certificate emitter for [`super::EGraph`]
//! targeting `zed-verify`'s independent tiny-TCB replayer (`R7-02a/egraph-cert`,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md §7`).
//!
//! Builds a strictly iterative `O(V + E)` [`ProofTreeIndex`] over the e-graph's
//! spanning proof forest, extracts unique paths via `O(path_len)` LCA walks,
//! expands touched merge edges lazily with chronological well-foundedness
//! (`sub_edge < edge`), and emits compact DAG-shared
//! [`zed_verify::egraph_verify::EGraphCert`] payloads optionally bound to
//! `TraceOrderCert` exact-version preservation witnesses.

#![forbid(unsafe_code)]

pub mod convert;
pub mod emit;
mod emit_extracted;
mod emit_steps;
pub mod lca;
pub mod witness;
pub mod witness_ac;
pub mod witness_fold;

use thiserror::Error;
use zed_intern::Interner;
use zed_verify::egraph_verify::{
    CertLawFlags, CertSort, TraceOrderPreservationWitness, VerifiedCustomRule,
};
use zed_verify::trace_order::{TraceOrderCert, TraceOrderError};
use zed_zir::{ValueId, ZirModule};

use super::node::{EClassId, EGraphError};
use super::rules::{EGraphRewriteRule, ProofLawSet};

pub use convert::{build_trace_preservation_witness, flags_to_cert, rule_to_verified_custom};
pub use emit::{
    emit_egraph_cert_classes, emit_egraph_cert_for_extracted, emit_egraph_cert_nodes,
    emit_egraph_cert_with_trace_order,
};
pub use lca::ProofTreeIndex;

/// Configuration for [`zed_verify::egraph_verify::EGraphCert`] emission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertEmitConfig {
    /// Active proof-enablement law flags recorded in the emitted certificate.
    pub active_flags: CertLawFlags,
    /// Optional extra `@cryptosafe` secret `Var(u32)` indices to include.
    pub extra_secret_vars: Vec<u32>,
    /// Optional sorted `(var_id, CertSort)` declarations attached to emitted certificates.
    pub var_sorts: Vec<(u32, CertSort)>,
    /// Maximum proof steps permitted in one emitted certificate before failing closed.
    pub max_steps: usize,
    /// Maximum terms permitted in one emitted certificate before failing closed.
    pub max_terms: usize,
    /// Maximum child step references per emitted `Chain` step (clamped to `2..=MAX_CERT_CHAIN_LEN`).
    pub max_chain_len: usize,
}

impl Default for CertEmitConfig {
    fn default() -> Self {
        Self {
            active_flags: CertLawFlags::EXACT_DEFAULT,
            extra_secret_vars: Vec::new(),
            var_sorts: Vec::new(),
            max_steps: zed_verify::egraph_verify::MAX_CERT_STEPS,
            max_terms: zed_verify::egraph_verify::MAX_CERT_TERMS,
            max_chain_len: zed_verify::egraph_verify::MAX_CERT_CHAIN_LEN,
        }
    }
}

impl CertEmitConfig {
    /// Constructs a certificate emission config from `zed-opt`'s [`ProofLawSet`].
    #[must_use]
    pub fn from_law_set(laws: ProofLawSet) -> Self {
        Self {
            active_flags: flags_to_cert(laws),
            ..Self::default()
        }
    }
}

/// Pre-/post-rewrite ZIR modules and `TraceOrderCert` artifacts attached to an
/// emitted [`zed_verify::egraph_verify::EGraphCert`] for combined exact-version
/// & trace-acyclicity checking.
pub struct TraceOrderContext<'a> {
    /// Pre-rewrite ZIR module.
    pub before_module: &'a ZirModule,
    /// Pre-rewrite `TraceOrderCert`.
    pub before_trace: &'a TraceOrderCert,
    /// Post-rewrite ZIR module.
    pub after_module: &'a ZirModule,
    /// Post-rewrite `TraceOrderCert`.
    pub after_trace: &'a TraceOrderCert,
    /// Mapping `(after_value, before_value)` for every post-rewrite DDG-ranked value.
    pub value_provenance: &'a [(ValueId, ValueId)],
    /// Shared identifier interner used for α-invariant module hashing.
    pub interner: &'a Interner,
}

/// Structured fail-closed errors returned during
/// [`zed_verify::egraph_verify::EGraphCert`] emission.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CertEmitError {
    /// Underlying e-graph handle error.
    #[error("e-graph error: {0}")]
    EGraph(#[from] EGraphError),
    /// E-graph has pending un-rebuilt merges (`!eg.is_clean()`).
    #[error("e-graph must be clean (rebuild() called) before emitting certificates")]
    DirtyEGraph,
    /// Target nodes or classes are not equivalent in the e-graph.
    #[error("nodes or classes are not equivalent in the e-graph")]
    NotEquivalent,
    /// Extracted DAG failed acyclicity/post-order validation.
    #[error("extracted DAG is malformed or cyclic")]
    MalformedExtractedDag,
    /// Extracted node could not be located inside its recorded source e-class.
    #[error("extracted node at index {index} not found in source e-class {class}")]
    ExtractedNodeNotFound {
        /// Index inside `ExtractedDag::nodes`.
        index: usize,
        /// Recorded canonical source class.
        class: EClassId,
    },
    /// Proof edge referenced a rewrite rule ID absent from both built-ins and supplied `rules`.
    #[error("missing rewrite rule definition for rule_id {rule_id}")]
    UnknownRuleId {
        /// Unresolved rule ID.
        rule_id: u32,
    },
    /// Proof edge justification could not be reconstructed from strictly earlier `< edge_id` history.
    #[error("could not reconstruct witness for proof edge {edge_id}")]
    WitnessNotFound {
        /// Failing proof edge index.
        edge_id: u32,
    },
    /// Emitted certificate exceeded configured term or step cap.
    #[error("emitted certificate `{field}` count {count} exceeds cap {limit}")]
    LimitExceeded {
        /// Name of the exceeded table.
        field: &'static str,
        /// Observed count.
        count: usize,
        /// Configured limit.
        limit: usize,
    },
    /// Underlying `TraceOrderCert` failed verification while constructing a preservation witness.
    #[error("trace-order verification failed on {side} module: {source}")]
    TraceOrderFailed {
        /// `"before"` or `"after"`.
        side: &'static str,
        /// Underlying verification error.
        source: TraceOrderError,
    },
    /// Value provenance map was incomplete, out of bounds, or disagreed on exact `VersionRank`.
    #[error("invalid trace-order version preservation mapping for value {value:?}")]
    InvalidVersionProvenance {
        /// Offending SSA value handle.
        value: ValueId,
    },
}

/// Converts a slice of custom [`EGraphRewriteRule`]s into [`VerifiedCustomRule`]s
/// suitable for `zed_verify::egraph_verify::VerifyPolicy::with_custom_rules`.
#[must_use]
pub fn rules_to_verified_custom(rules: &[EGraphRewriteRule]) -> Vec<VerifiedCustomRule> {
    rules.iter().map(rule_to_verified_custom).collect()
}

/// Re-exported witness builder signature check alias.
pub type BuiltTraceWitness = Result<TraceOrderPreservationWitness, CertEmitError>;
