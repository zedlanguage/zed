#![forbid(unsafe_code)]

//! Unified tiny-TCB algebraic Data Dependency Graph (DDG) trace-order
//! certificate schema and verifier across DDG Tiers 1–3
//! (`design/01-01`, `design/03-01`, `design/03-04`, `design/03-05`,
//! `design/06-04`, `R5-03/ddg-trace-cert`).
//!
//! Independently verifies module-bound `TraceOrderCert` payloads directly
//! against untrusted [`zed_zir::ZirModule`] graphs in `O(V + E)` without
//! trusting any upstream checker or optimizer flags.

use thiserror::Error;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{ValueId, VersionRank, ZirModule};

use crate::Grade;
use crate::cert_error::CertError;
use crate::termination::{TerminationCert, TerminationVerifyError};
use crate::trace_order_verify::verify_trace_order_cert_impl;

pub use crate::trace_order_codec::{
    KIND_TRACE_ORDER_CERT, TRACE_ORDER_CERT_HASH_TAG, compute_trace_order_cert_digest,
    decode_trace_order_cert, encode_trace_order_cert,
};

/// Verified partition witness grounding [`zed_zir::DdgEdgeRank::Tier2DisjointWrite`].
///
/// Establishes that concurrent updates within one wave target strictly distinct
/// partition keys or regions (`partition_keys.len() >= 2`, strictly ascending).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DisjointWriteWitness {
    /// Identifier referenced by `DdgEdgeRank::Tier2DisjointWrite { witness_id }`.
    pub witness_id: u32,
    /// Strictly ascending, pairwise distinct partition keys (`len >= 2`).
    pub partition_keys: Vec<u64>,
}

/// Generalized `d`-D hyperplane wavefront schedule witness grounding
/// [`zed_zir::DdgEdgeRank::Tier3Hyperplane`].
///
/// Establishes exact overflow-checked `i128` dot product `normal · dep >= 1`
/// for every dependence vector `dep` in `deps` (with uniform dimension `d >= 1`
/// and non-empty `deps`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HyperplaneWitness {
    /// Schedule identifier referenced by `DdgEdgeRank::Tier3Hyperplane { schedule_id }`.
    pub schedule_id: u32,
    /// Wavefront normal vector `n` of dimension `d >= 1`.
    pub normal: Vec<i64>,
    /// Non-empty list of dependence vectors `d_k`, each of dimension `d`.
    pub deps: Vec<Vec<i64>>,
}

/// Self-contained, module-bound tiny-TCB certificate unifying algebraic DDG
/// trace-acyclicity and exact version-binding checks across Tiers 1, 2, and 3.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraceOrderCert {
    /// α-invariant BLAKE3-256 digest of the target [`ZirModule`] (`zed_zir::alpha_hash_module`).
    pub module_alpha_hash: Digest,
    /// Verified Tier-2 disjoint-write partition witnesses (unique `witness_id`).
    pub disjoint_witnesses: Vec<DisjointWriteWitness>,
    /// Verified Tier-3 hyperplane wavefront schedule witnesses (unique `schedule_id`).
    pub hyperplane_witnesses: Vec<HyperplaneWitness>,
    /// Verified Tier-3 recursive SCC termination certificates (unique `scc.scc_id`).
    pub termination_certs: Vec<TerminationCert>,
    /// Framed `Domain::Cert` BLAKE3-256 digest over the canonical encoding of all payload fields.
    pub cert_digest: Digest,
}

impl TraceOrderCert {
    /// Constructs a [`TraceOrderCert`] and stamps its canonical framed BLAKE3-256 digest.
    #[must_use]
    pub fn new(
        module_alpha_hash: Digest,
        disjoint_witnesses: Vec<DisjointWriteWitness>,
        hyperplane_witnesses: Vec<HyperplaneWitness>,
        termination_certs: Vec<TerminationCert>,
    ) -> Self {
        let mut cert = Self {
            module_alpha_hash,
            disjoint_witnesses,
            hyperplane_witnesses,
            termination_certs,
            cert_digest: Digest::ZERO,
        };
        cert.cert_digest = compute_trace_order_cert_digest(&cert);
        cert
    }

    /// Returns `true` iff [`Self::cert_digest`] matches the recomputed canonical digest.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.cert_digest == compute_trace_order_cert_digest(self)
    }
}

/// Independent verification outcome returned by [`verify_trace_order_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraceOrderReport {
    /// Overall proof grade (`Grade::Proved` when unconditional, `Grade::Checked` when any
    /// verified recursive SCC relies on `@fuel(n)`).
    pub grade: Grade,
    /// Independently recomputed α-invariant digest of the verified [`ZirModule`].
    pub module_alpha_hash: Digest,
    /// Verified canonical certificate digest.
    pub cert_digest: Digest,
    /// Number of verified Tier-1 static DDG rank annotations.
    pub tier1_count: usize,
    /// Number of verified Tier-2 dynamic DDG rank annotations.
    pub tier2_count: usize,
    /// Number of verified Tier-3 higher-order DDG rank annotations.
    pub tier3_count: usize,
    /// Number of attached `StreamPlan`s independently checked for balanced scopes and `Δ(C) > 0`.
    pub verified_stream_plans: usize,
}

/// Structured fail-closed rejection reasons returned by [`verify_trace_order_cert`].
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
    /// `DisjointWriteWitness` has fewer than 2 keys or non-strictly-ascending/duplicate keys.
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
    /// `Tier3GenLag` is not covered by any attached `FrameWindowPlan` or `ThetaLoopPlan` retention window.
    #[error(
        "Tier3GenLag on value {value} (min_lag={min_lag}, max_window={max_window}) is not grounded by module frame/theta retention"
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
    /// `HyperplaneWitness` has zero dimension, empty deps, dimension mismatch, or `i128` overflow.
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
    /// An embedded `TerminationCert` failed ZIR-bound termination verification.
    #[error("TerminationCert for SCC {scc_id} failed verification: {source}")]
    TerminationVerificationFailed {
        /// Failing SCC identifier.
        scc_id: u32,
        /// Underlying termination verification error.
        #[source]
        source: TerminationVerifyError,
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
    /// `Tier3WaveDelay` is not grounded by any verified delay/feedback stage at `delta_scope`.
    #[error(
        "Tier3WaveDelay on value {value} (scope={delta_scope}, min_delay={min_delay}) is not grounded by module stream plans"
    )]
    UngroundedWaveDelay {
        /// Offending SSA value handle.
        value: ValueId,
        /// Declared wave scope depth.
        delta_scope: u16,
        /// Declared minimum delay.
        min_delay: u32,
    },
    /// Attached `StreamPlan` violates `EnterScope`/`LeaveScope` nesting, bounds, or stage scope discipline.
    #[error("stream plan {plan_index} stage {stage} violates scope discipline: {detail}")]
    InvalidStreamScope {
        /// Zero-based index into `module.stream_plans`.
        plan_index: usize,
        /// Offending stage identifier.
        stage: u32,
        /// Scope violation detail.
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

/// `O(1)` zero-allocation lexicographic [`VersionRank`] strict precedence check.
///
/// Returns `true` iff `src` strictly precedes `dst` in `(epoch, step)` order.
#[inline]
#[must_use]
pub const fn check_version_rank_order(src: VersionRank, dst: VersionRank) -> bool {
    src.strictly_precedes(dst)
}

/// Independently verifies `cert` directly against `module` across DDG Tiers 1–3
/// in `O(V + E)` without trusting any upstream checker or optimizer flags.
///
/// # Errors
/// Returns the first [`TraceOrderError`] detected on any tampered digest,
/// module mismatch, invalid DDG rank, ungrounded witness, unbalanced stream
/// scope, zero-delay stream cycle, or failing recursive termination obligation.
pub fn verify_trace_order_cert(
    module: &ZirModule,
    cert: &TraceOrderCert,
    interner: &Interner,
) -> Result<TraceOrderReport, TraceOrderError> {
    verify_trace_order_cert_impl(module, cert, interner)
}
