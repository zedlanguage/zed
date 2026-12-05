#![forbid(unsafe_code)]

//! Structured fail-closed error taxonomy for [`crate::trace_order::verify_trace_order_cert`].

use thiserror::Error;
use zed_hash::Digest;
use zed_zir::{FuncId, ValueId};

use crate::cert_error::CertError;
use crate::termination::TerminationVerifyError;

/// Structured fail-closed rejection reasons returned by [`crate::verify_trace_order_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TraceOrderError {
    /// Certificate digest does not match its canonical framed BLAKE3 hash.
    #[error("trace order certificate digest mismatch")]
    DigestMismatch,
    /// Target ZIR module α-hash disagrees with `cert.module_alpha_hash`.
    #[error("trace order certificate module alpha hash mismatch")]
    ModuleAlphaHashMismatch {
        /// Hash committed by the certificate.
        expected: Digest,
        /// Independently recomputed hash of the module.
        found: Digest,
    },
    /// Target ZIR module failed structural, dominance, or acyclicity validation.
    #[error("target ZIR module failed structural validation: {detail}")]
    InvalidZirModule {
        /// Underlying ZIR validation detail.
        detail: String,
    },
    /// Non-empty module supplied zero DDG rank annotations (vacuous certificate).
    #[error("module has {node_count} executable node(s) but zero DDG rank annotations")]
    EmptyDdgRanks {
        /// Number of nodes present in the module.
        node_count: usize,
    },
    /// DDG rank references an out-of-range SSA value handle.
    #[error("DDG rank references out-of-range value {value} (module has {count} values)")]
    OutOfBoundsValue {
        /// Offending SSA value handle.
        value: ValueId,
        /// Number of values in the module.
        count: usize,
    },
    /// Multiple DDG rank annotations target the same SSA value.
    #[error("duplicate DDG rank annotation for value {value}")]
    DuplicateValueRank {
        /// Duplicated SSA value handle.
        value: ValueId,
    },
    /// DDG rank source self-references its target value.
    #[error("DDG rank for value {value} self-references itself as source")]
    SelfReferentialRank {
        /// Self-referencing SSA value handle.
        value: ValueId,
    },
    /// DDG rank names a source value that carries no DDG rank entry.
    #[error("DDG rank for value {value} names unranked source value {source_value}")]
    UnrankedSource {
        /// Destination SSA value handle.
        value: ValueId,
        /// Unranked upstream source SSA value handle.
        source_value: ValueId,
    },
    /// Dependency edge violates strict lexicographic `VersionRank` precedence.
    #[error("DDG edge {upstream} -> {value} does not strictly advance VersionRank")]
    NonIncreasingVersionRank {
        /// Destination SSA value handle.
        value: ValueId,
        /// Upstream source SSA value handle.
        upstream: ValueId,
    },
    /// `Tier2BranchInduced` annotation is not grounded in a `Gamma` or `ElseHandle` structure.
    #[error("Tier2BranchInduced on value {value} is not grounded in Gamma/ElseHandle")]
    UngroundedBranchInduced {
        /// Offending SSA value handle.
        value: ValueId,
    },
    /// `Tier2VersionedRead` reads from a future/uncommitted snapshot epoch.
    #[error(
        "Tier2VersionedRead on value {value} reads future epoch {ver_epoch} > value epoch {value_epoch}"
    )]
    FutureVersionedRead {
        /// Offending SSA value handle.
        value: ValueId,
        /// Claimed read snapshot epoch.
        ver_epoch: u64,
        /// Destination value epoch.
        value_epoch: u64,
    },
    /// `Tier2VersionedRead` names no source, or a source without a rank entry.
    #[error("Tier2VersionedRead on value {value} has no ranked source value")]
    VersionedReadWithoutRankedSource {
        /// Offending SSA value handle.
        value: ValueId,
    },
    /// `Tier2VersionedRead` epoch disagrees with its ranked upstream source value epoch.
    #[error(
        "Tier2VersionedRead on value {value} claims epoch {ver_epoch} but source has epoch {source_epoch}"
    )]
    VersionedReadSourceEpochMismatch {
        /// Offending SSA value handle.
        value: ValueId,
        /// Claimed read snapshot epoch.
        ver_epoch: u64,
        /// Ranked source value epoch.
        source_epoch: u64,
    },
    /// Certificate contains duplicate `DisjointWriteWitness` identifiers.
    #[error("duplicate DisjointWriteWitness id {witness_id}")]
    DuplicateDisjointWitness {
        /// Duplicated witness identifier.
        witness_id: u32,
    },
    /// `DisjointWriteWitness` has invalid keys, target value, or region binding.
    #[error("invalid DisjointWriteWitness {witness_id}: {detail}")]
    InvalidDisjointWitness {
        /// Offending witness identifier.
        witness_id: u32,
        /// Defect description.
        detail: &'static str,
    },
    /// `Tier2DisjointWrite` references a witness absent from `cert.disjoint_witnesses`.
    #[error("Tier2DisjointWrite on value {value} references missing witness {witness_id}")]
    MissingDisjointWitness {
        /// Offending SSA value handle.
        value: ValueId,
        /// Missing witness identifier.
        witness_id: u32,
    },
    /// `Tier2DisjointWrite` is not bound to its witness target or a structured write node.
    #[error("Tier2DisjointWrite on value {value} (witness {witness_id}) is not grounded: {detail}")]
    UngroundedDisjointWrite {
        /// Offending SSA value handle.
        value: ValueId,
        /// Referenced witness identifier.
        witness_id: u32,
        /// Grounding failure detail.
        detail: &'static str,
    },
    /// Certificate contains duplicate `GenLagWitness` bindings for the same value or plan.
    #[error("duplicate GenLagWitness for value {value}")]
    DuplicateGenLagWitness {
        /// Offending SSA value handle.
        value: ValueId,
    },
    /// `Tier3GenLag` violates `1 <= min_lag <= max_window`.
    #[error(
        "Tier3GenLag on value {value} has invalid bounds min_lag={min_lag}, max_window={max_window}"
    )]
    InvalidGenLag {
        /// Offending SSA value handle.
        value: ValueId,
        /// Declared minimum lag.
        min_lag: u32,
        /// Declared maximum lookback window.
        max_window: u32,
    },
    /// `Tier3GenLag` is not grounded by a plan- and `Theta`-bound retention witness.
    #[error(
        "Tier3GenLag on value {value} (min_lag={min_lag}, max_window={max_window}) is not grounded by bound frame/theta retention"
    )]
    UngroundedGenLag {
        /// Offending SSA value handle.
        value: ValueId,
        /// Declared minimum lag.
        min_lag: u32,
        /// Declared maximum lookback window.
        max_window: u32,
    },
    /// Certificate contains duplicate `HyperplaneWitness` schedule identifiers.
    #[error("duplicate HyperplaneWitness schedule_id {schedule_id}")]
    DuplicateHyperplaneWitness {
        /// Duplicated schedule identifier.
        schedule_id: u32,
    },
    /// `HyperplaneWitness` has zero dimension, empty deps, dimension mismatch, bad binding, or `i128` overflow.
    #[error("invalid HyperplaneWitness {schedule_id}: {detail}")]
    InvalidHyperplaneWitness {
        /// Offending schedule identifier.
        schedule_id: u32,
        /// Defect description.
        detail: &'static str,
    },
    /// `HyperplaneWitness` has non-positive dot product `normal · dep <= 0`.
    #[error(
        "HyperplaneWitness {schedule_id} dependence vector {dep_index} has non-positive dot product"
    )]
    NonPositiveHyperplaneDot {
        /// Offending schedule identifier.
        schedule_id: u32,
        /// Zero-based offending dependence vector index.
        dep_index: usize,
    },
    /// `Tier3Hyperplane` references a schedule absent from `cert.hyperplane_witnesses`.
    #[error("Tier3Hyperplane on value {value} references missing schedule {schedule_id}")]
    MissingHyperplaneWitness {
        /// Offending SSA value handle.
        value: ValueId,
        /// Missing schedule identifier.
        schedule_id: u32,
    },
    /// `Tier3Hyperplane` is not bound to its witness target or an actual `Theta` loop structure.
    #[error("Tier3Hyperplane on value {value} (schedule {schedule_id}) is not grounded: {detail}")]
    UngroundedHyperplane {
        /// Offending SSA value handle.
        value: ValueId,
        /// Referenced schedule identifier.
        schedule_id: u32,
        /// Grounding failure detail.
        detail: &'static str,
    },
    /// Certificate contains duplicate `TerminationCert` entries for the same `scc_id`.
    #[error("duplicate TerminationCert for SCC {scc_id}")]
    DuplicateTerminationCert {
        /// Duplicated SCC identifier.
        scc_id: u32,
    },
    /// `Tier3RecCall` references an `scc_id` absent from `cert.termination_certs`.
    #[error("Tier3RecCall on value {value} references missing TerminationCert for SCC {scc_id}")]
    MissingTerminationCert {
        /// Offending SSA value handle.
        value: ValueId,
        /// Missing SCC identifier.
        scc_id: u32,
    },
    /// `Tier3RecCall` value is not a direct `Apply` targeting a verified member of `scc_id`.
    #[error(
        "Tier3RecCall on value {value} is not a direct call to a verified member of SCC {scc_id}"
    )]
    UngroundedRecCall {
        /// Offending SSA value handle.
        value: ValueId,
        /// Claimed SCC identifier.
        scc_id: u32,
    },
    /// Module call graph contains a recursive SCC lacking a covering verified `TerminationCert`.
    #[error("recursive function {func} belongs to an uncertified call-graph SCC")]
    UncertifiedRecursiveScc {
        /// Representative recursive function handle in the uncertified SCC.
        func: FuncId,
    },
    /// An embedded `TerminationCert` failed ZIR-bound termination verification.
    #[error("TerminationCert for SCC {scc_id} failed verification: {source}")]
    TerminationVerificationFailed {
        /// Failing SCC identifier.
        scc_id: u32,
        /// Underlying termination verification error.
        #[source]
        source: TerminationVerifyError,
    },
    /// Certificate contains duplicate `WaveDelayWitness` bindings for the same value.
    #[error("duplicate WaveDelayWitness for value {value}")]
    DuplicateWaveDelayWitness {
        /// Offending SSA value handle.
        value: ValueId,
    },
    /// `Tier3WaveDelay` specifies `min_delay == 0`.
    #[error(
        "Tier3WaveDelay on value {value} at scope {delta_scope} has invalid min_delay={min_delay}"
    )]
    InvalidWaveDelay {
        /// Offending SSA value handle.
        value: ValueId,
        /// Declared wave scope depth.
        delta_scope: u16,
        /// Declared minimum delay.
        min_delay: u32,
    },
    /// `Tier3WaveDelay` is not grounded by a plan- and stage-bound delay witness.
    #[error(
        "Tier3WaveDelay on value {value} (scope={delta_scope}, min_delay={min_delay}) is not grounded by bound stream stage"
    )]
    UngroundedWaveDelay {
        /// Offending SSA value handle.
        value: ValueId,
        /// Declared wave scope depth.
        delta_scope: u16,
        /// Declared minimum delay.
        min_delay: u32,
    },
    /// Attached `StreamPlan` violates `EnterScope`/`LeaveScope` nesting, bounds, or stage invariants.
    #[error("stream plan {plan_index} stage {stage} violates scope or stage invariant: {detail}")]
    InvalidStreamScope {
        /// Zero-based index into `module.stream_plans`.
        plan_index: usize,
        /// Offending stage identifier.
        stage: u32,
        /// Scope or stage violation detail.
        detail: &'static str,
    },
    /// Attached `StreamPlan` contains a directed cycle with zero net progress (`Δ(C) == 0`).
    #[error("stream plan {plan_index} contains zero-delay cycle through stage {stage}")]
    ZeroDelayStreamCycle {
        /// Zero-based index into `module.stream_plans`.
        plan_index: usize,
        /// Outermost-scope stage on the offending cycle.
        stage: u32,
    },
    /// Canonical binary codec error.
    #[error("trace order certificate codec error: {0}")]
    Codec(#[from] CertError),
}
