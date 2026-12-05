#![forbid(unsafe_code)]

//! Unified tiny-TCB algebraic Data Dependency Graph (DDG) trace-order
//! certificate schema and verifier across DDG Tiers 1–3
//! (`design/01-01`, `design/03-01`, `design/03-04`, `design/03-05`,
//! `design/06-04`, `R5-03/ddg-trace-cert`).
//!
//! Independently verifies module-bound `TraceOrderCert` payloads directly
//! against untrusted [`zed_zir::ZirModule`] graphs in `O(V + E)` without
//! trusting any upstream checker or optimizer flags.

use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{NodeId, RegionId, ValueId, VersionRank, ZirModule};

use crate::Grade;
use crate::termination::TerminationCert;
use crate::trace_order_verify::verify_trace_order_cert_impl;

pub use crate::trace_order_codec::{
    KIND_TRACE_ORDER_CERT, TRACE_ORDER_CERT_HASH_TAG, compute_trace_order_cert_digest,
    decode_trace_order_cert, encode_trace_order_cert,
};
pub use crate::trace_order_error::TraceOrderError;

/// Verified value- and region-bound partition witness grounding
/// [`zed_zir::DdgEdgeRank::Tier2DisjointWrite`].
///
/// Establishes that concurrent updates on `target_value` inside `region` target
/// strictly distinct partition keys (`partition_keys.len() >= 2`, strictly ascending).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DisjointWriteWitness {
    /// Identifier referenced by `DdgEdgeRank::Tier2DisjointWrite { witness_id }`.
    pub witness_id: u32,
    /// Exact SSA value in `module.values` governed by this disjoint-write partition.
    pub target_value: ValueId,
    /// Enclosing RVSDG region owning `target_value`.
    pub region: RegionId,
    /// Strictly ascending, pairwise distinct partition keys (`len >= 2`).
    pub partition_keys: Vec<u64>,
}

/// Generalized `d`-D hyperplane wavefront schedule witness grounding
/// [`zed_zir::DdgEdgeRank::Tier3Hyperplane`].
///
/// Bound to a specific `target_value` and enclosing `region` structurally tied
/// to a `Theta` loop, establishing exact overflow-checked `i128` dot product
/// `normal · dep >= 1` for every dependence vector `dep` in `deps`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HyperplaneWitness {
    /// Schedule identifier referenced by `DdgEdgeRank::Tier3Hyperplane { schedule_id }`.
    pub schedule_id: u32,
    /// Exact SSA value in `module.values` governed by this hyperplane schedule.
    pub target_value: ValueId,
    /// Enclosing RVSDG region owning `target_value`.
    pub region: RegionId,
    /// Wavefront normal vector `n` of dimension `d >= 1`.
    pub normal: Vec<i64>,
    /// Non-empty list of dependence vectors `d_k`, each of dimension `d`.
    pub deps: Vec<Vec<i64>>,
}

/// Specific attached loop retention plan referenced by a [`GenLagWitness`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GenPlanRef {
    /// Zero-based index into `module.frame_plans`.
    FramePlan(u32),
    /// Zero-based index into `module.theta_plans`.
    ThetaPlan(u32),
}

/// Plan- and `Theta`-bound witness grounding [`zed_zir::DdgEdgeRank::Tier3GenLag`].
///
/// Eliminates module-wide retention pooling by binding `target_value` to its
/// owning `theta_node` (`NodeKind::Theta`) and specific attached `(plan, var_slot)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GenLagWitness {
    /// Exact SSA value in `module.values` carrying `Tier3GenLag`.
    pub target_value: ValueId,
    /// Owning `NodeKind::Theta` node in `module.nodes`.
    pub theta_node: NodeId,
    /// Specific attached `FrameWindowPlan` or `ThetaLoopPlan` bound injectively to `theta_node`.
    pub plan: GenPlanRef,
    /// Zero-based variable slot inside `plan`.
    pub var_slot: u32,
}

/// Plan- and stage-bound witness grounding [`zed_zir::DdgEdgeRank::Tier3WaveDelay`].
///
/// Eliminates module-wide stream delay pooling by binding `target_value` to a
/// specific verified `Delay` or `NestedFixFeedback` stage matching its region and scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WaveDelayWitness {
    /// Exact SSA value in `module.values` carrying `Tier3WaveDelay`.
    pub target_value: ValueId,
    /// Zero-based index into `module.stream_plans`.
    pub plan_index: u32,
    /// Zero-based `Delay` or `NestedFixFeedback` stage index in `plan.stages`.
    pub stage_id: u32,
}

/// Self-contained, module-bound tiny-TCB certificate unifying algebraic DDG
/// trace-acyclicity and exact version-binding checks across Tiers 1, 2, and 3.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraceOrderCert {
    /// α-invariant BLAKE3-256 digest of the target [`ZirModule`] (`zed_zir::alpha_hash_module`).
    pub module_alpha_hash: Digest,
    /// Verified Tier-2 value-bound disjoint-write partition witnesses (unique `witness_id`).
    pub disjoint_witnesses: Vec<DisjointWriteWitness>,
    /// Verified Tier-3 value- and region-bound hyperplane schedule witnesses (unique `schedule_id`).
    pub hyperplane_witnesses: Vec<HyperplaneWitness>,
    /// Verified Tier-3 `Theta`- and plan-bound generation-lag witnesses (unique `target_value`).
    pub gen_lag_witnesses: Vec<GenLagWitness>,
    /// Verified Tier-3 plan- and stage-bound wave-delay witnesses (unique `target_value`).
    pub wave_delay_witnesses: Vec<WaveDelayWitness>,
    /// Verified Tier-3 recursive SCC termination certificates (unique `scc.scc_id`).
    pub termination_certs: Vec<TerminationCert>,
    /// Framed `Domain::Cert` BLAKE3-256 digest over the canonical encoding of all payload fields.
    pub cert_digest: Digest,
}

impl TraceOrderCert {
    /// Constructs a [`TraceOrderCert`] with empty Tier-3 lag/delay witness tables
    /// and stamps its canonical framed BLAKE3-256 digest.
    #[must_use]
    pub fn new(
        module_alpha_hash: Digest,
        disjoint_witnesses: Vec<DisjointWriteWitness>,
        hyperplane_witnesses: Vec<HyperplaneWitness>,
        termination_certs: Vec<TerminationCert>,
    ) -> Self {
        Self::new_with_bindings(
            module_alpha_hash,
            disjoint_witnesses,
            hyperplane_witnesses,
            Vec::new(),
            Vec::new(),
            termination_certs,
        )
    }

    /// Constructs a [`TraceOrderCert`] with explicit Tier-3 generation-lag and
    /// wave-delay plan bindings, stamping its canonical framed BLAKE3-256 digest.
    #[must_use]
    pub fn new_with_bindings(
        module_alpha_hash: Digest,
        disjoint_witnesses: Vec<DisjointWriteWitness>,
        hyperplane_witnesses: Vec<HyperplaneWitness>,
        gen_lag_witnesses: Vec<GenLagWitness>,
        wave_delay_witnesses: Vec<WaveDelayWitness>,
        termination_certs: Vec<TerminationCert>,
    ) -> Self {
        let mut cert = Self {
            module_alpha_hash,
            disjoint_witnesses,
            hyperplane_witnesses,
            gen_lag_witnesses,
            wave_delay_witnesses,
            termination_certs,
            cert_digest: Digest::ZERO,
        };
        cert.cert_digest = compute_trace_order_cert_digest(&cert);
        cert
    }

    /// Attaches explicit Tier-3 `gen_lag_witnesses` and `wave_delay_witnesses` and
    /// recomputes [`Self::cert_digest`].
    #[must_use]
    pub fn with_tier3_bindings(
        mut self,
        gen_lag_witnesses: Vec<GenLagWitness>,
        wave_delay_witnesses: Vec<WaveDelayWitness>,
    ) -> Self {
        self.gen_lag_witnesses = gen_lag_witnesses;
        self.wave_delay_witnesses = wave_delay_witnesses;
        self.cert_digest = compute_trace_order_cert_digest(&self);
        self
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
/// scope, zero-delay stream cycle, or uncertified recursive call-graph SCC.
pub fn verify_trace_order_cert(
    module: &ZirModule,
    cert: &TraceOrderCert,
    interner: &Interner,
) -> Result<TraceOrderReport, TraceOrderError> {
    verify_trace_order_cert_impl(module, cert, interner)
}
