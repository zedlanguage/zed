//! Error and certified-unlock report types for the `O(V + E)` `DdgEdgeRank` /
//! `TraceOrderCert` unlock analyzer (`R7-00/zed-trivial-proofs`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::Digest;
use zed_zir::{NodeKind, RegionKind, ValueId, ValueOrigin, ZirModule};

/// Canonical BLAKE3 domain tag for [`DdgUnlockReport::report_digest`].
pub const DDG_UNLOCK_DIGEST_DOMAIN: &str = "zed.opt.ddg_unlock_report.v1";

/// Fail-closed error returned when DDG rank metadata or a supplied
/// [`zed_verify::TraceOrderCert`] violates acyclicity, uniqueness, source
/// ranking, version monotonicity, witness validity, module binding, or digest
/// integrity.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DdgUnlockError {
    /// Supplied `TraceOrderCert` failed canonical digest verification.
    #[error("TraceOrderCert digest verification failed")]
    InvalidTraceCertDigest,
    /// Target `ZirModule` failed α-invariant hashing / structural validation.
    #[error("invalid ZIR module for DDG unlock analysis: {0}")]
    InvalidZirModule(#[from] zed_zir::ZirError),
    /// Supplied `TraceOrderCert` is bound to a different module α-hash.
    #[error("TraceOrderCert module alpha hash mismatch (expected {expected}, got {actual})")]
    ModuleAlphaHashMismatch {
        /// Recomputed α-invariant BLAKE3 hash of `module`.
        expected: Digest,
        /// Hash carried inside `cert.module_alpha_hash`.
        actual: Digest,
    },
    /// `module.ddg_ranks` contained more than one entry for the same [`ValueId`].
    #[error("duplicate DDG rank entry for value {value}")]
    DuplicateDdgRankValue {
        /// Duplicated SSA value.
        value: ValueId,
    },
    /// A ranked edge referenced a `Some(source_val)` absent from `module.ddg_ranks`.
    #[error("DDG rank edge {source_val} -> {value} references unranked source value")]
    UnrankedDdgSource {
        /// Dependent value.
        value: ValueId,
        /// Missing upstream source value.
        source_val: ValueId,
    },
    /// Duplicate `schedule_id` in `module.ddg_ranks` or `cert.hyperplane_witnesses`.
    #[error("duplicate hyperplane schedule_id {schedule_id}")]
    DuplicateHyperplaneSchedule {
        /// Duplicated schedule identifier.
        schedule_id: u32,
    },
    /// Duplicate `witness_id` in `cert.disjoint_witnesses`.
    #[error("duplicate disjoint-write witness_id {witness_id}")]
    DuplicateDisjointWitness {
        /// Duplicated disjoint-write witness identifier.
        witness_id: u32,
    },
    /// `module.ddg_ranks` contained a cyclic dependency detected by `zed_ds::tarjan_scc`.
    #[error("cyclic DDG rank dependency detected (scc_len={scc_len}, value={sample_value})")]
    DdgRankCycleDetected {
        /// Cycle vertex count (`1` for self-loop, `>= 2` for multi-node SCC).
        scc_len: usize,
        /// Smallest [`ValueId`] participating in the cycle.
        sample_value: ValueId,
    },
    /// Ranked edge `(source -> value)` did not satisfy strict lexicographic `VersionRank` precedence.
    #[error("non-monotone VersionRank on edge {source_val} -> {value}")]
    NonMonotoneVersionRank {
        /// Dependent value.
        value: ValueId,
        /// Upstream source value.
        source_val: ValueId,
    },
    /// A [`zed_verify::HyperplaneWitness`] failed dimension, non-emptiness, region, or `n · d_k >= 1` checks.
    #[error("invalid hyperplane schedule {schedule_id}: {reason}")]
    InvalidHyperplaneSchedule {
        /// Offending hyperplane schedule identifier.
        schedule_id: u32,
        /// Exact rejection reason.
        reason: &'static str,
    },
    /// A [`zed_verify::DisjointWriteWitness`] failed partition-key, region, or `Theta` grounding checks.
    #[error("invalid disjoint-write witness {witness_id}: {reason}")]
    InvalidDisjointWriteWitness {
        /// Offending disjoint-write witness identifier.
        witness_id: u32,
        /// Exact rejection reason.
        reason: &'static str,
    },
    /// Supplied [`zed_verify::TraceOrderCert`] failed full `zed-verify` grounding verification.
    #[error("TraceOrderCert verification failed: {0}")]
    TraceOrderVerificationFailed(#[from] zed_verify::TraceOrderError),
}

/// Certified `d`-D hyperplane wavefront tiling unlock derived from a verified
/// [`zed_verify::HyperplaneWitness`] bound to an active `DdgEdgeRank::Tier3Hyperplane` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HyperplaneWavefrontUnlock {
    /// Verified hyperplane schedule identifier.
    pub schedule_id: u32,
    /// SSA value governed by this hyperplane schedule.
    pub target_value: ValueId,
    /// Spatial/iteration dimensionality `d >= 1`.
    pub dimensions: usize,
    /// Minimum verified dot product `min_k (n · d_k) >= 1`.
    pub min_wave_step: i128,
}

/// Certified zero-check bounded lookback unlock derived from a `StaticallyProved`
/// access site inside a bounded `FrameWindowPlan` ring buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BoundedLookbackUnlock {
    /// Zero-based index into `module.frame_plans`.
    pub plan_index: u32,
    /// Zero-based index into `plan.access_sites`.
    pub site_index: u32,
    /// Target generation-variable slot index.
    pub var_slot: u32,
    /// Bounded ring retention capacity `k`.
    pub ring_capacity: u32,
    /// Maximum lookback distance (`1 <= max_lookback <= ring_capacity`).
    pub max_lookback: u64,
    /// `true` iff runtime `#outOfBounds` check is statically elided.
    pub zero_check_elided: bool,
}

/// Complete `O(V + E)` proof-unlock analysis report emitted by
/// [`super::ddg_unlock::analyze_ddg_proof_unlocks`] and
/// [`super::ddg_unlock::analyze_ddg_proof_unlocks_bound`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DdgUnlockReport {
    /// Count of Tier-1 static DDG rank edges.
    pub tier1_count: usize,
    /// Count of Tier-2 dynamic DDG rank edges.
    pub tier2_count: usize,
    /// Count of Tier-3 higher-order DDG rank edges.
    pub tier3_count: usize,
    /// `true` iff at least one alias-free affine vectorization target was certified.
    pub alias_free_vectorize_eligible: bool,
    /// Certified alias-free, affine-safe vectorizable SSA values.
    pub vectorizable_values: Vec<ValueId>,
    /// Number of values blocked from linear vectorization by a non-affine swizzle (`is_affine == false`).
    pub non_affine_swizzle_guards: usize,
    /// Certified lock-free `d`-D hyperplane wavefront tiling unlocks.
    pub hyperplane_unlocks: Vec<HyperplaneWavefrontUnlock>,
    /// Certified zero-check bounded lookback unlocks.
    pub bounded_lookback_unlocks: Vec<BoundedLookbackUnlock>,
    /// Number of lookback sites remaining runtime-guarded (fail-closed).
    pub runtime_guarded_lookbacks: usize,
    /// Canonical framed BLAKE3 digest over all certified unlocks.
    pub report_digest: [u8; 32],
}

/// Returns `true` iff `value` is structurally grounded inside a structured
/// RVSDG branch region (`GammaBranch`, `ElseBody`, `ElseHandler`,
/// `ParBoolBranch`) or directly produced by a structured branch node
/// (`Gamma`, `ElseHandle`, `ParBool`).
pub(super) fn is_branch_grounded(module: &ZirModule, value: ValueId) -> bool {
    module.values.get(value).is_some_and(|def| {
        let in_branch_region = module.regions.get(def.region).is_some_and(|reg| {
            matches!(
                reg.kind,
                RegionKind::GammaBranch
                    | RegionKind::ElseBody
                    | RegionKind::ElseHandler
                    | RegionKind::ParBoolBranch
            )
        });
        let from_branch_node = matches!(
            def.origin,
            ValueOrigin::NodeOutput { node, .. }
                if module.nodes.get(node).is_some_and(|n| {
                    matches!(
                        n.kind,
                        NodeKind::Gamma { .. }
                            | NodeKind::ElseHandle { .. }
                            | NodeKind::ParBool { .. }
                    )
                })
        );
        in_branch_region || from_branch_node
    })
}

/// Returns `true` iff `value` is produced by a `Theta` node or an active
/// non-trivial node inside a `RegionKind::ThetaBody`.
pub(super) fn is_theta_grounded_value(module: &ZirModule, value: ValueId) -> bool {
    let Some(vdef) = module.values.get(value) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return false;
    };
    let Some(n) = module.nodes.get(node) else {
        return false;
    };
    if matches!(
        n.kind,
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return
    ) {
        return false;
    }
    if matches!(n.kind, NodeKind::Theta { .. }) {
        return true;
    }
    module
        .regions
        .get(vdef.region)
        .is_some_and(|reg| reg.kind == RegionKind::ThetaBody)
}

#[cfg(test)]
mod ddg_unlock_unit_tests {
    use super::*;
    use zed_zir::{NodeId, RegionId, ValueDef};

    #[test]
    fn is_theta_grounded_value_handles_missing_value_and_node_ids() {
        let mut module = ZirModule::new();
        assert!(!is_theta_grounded_value(&module, ValueId(99_999)));

        let vid = module.values.push(ValueDef {
            name: None,
            origin: ValueOrigin::NodeOutput {
                node: NodeId(99_999),
                index: 0,
            },
            region: RegionId(0),
        });
        assert!(!is_theta_grounded_value(&module, vid));
    }
}
