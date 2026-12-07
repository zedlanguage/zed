//! Strictly iterative `O(V + E)` `DdgEdgeRank` & `TraceOrderCert` unlock
//! analyzer (`R7-00/zed-trivial-proofs`, `design/05-03 §4.3, §6.4, §9.1`).
//!
//! Certifies three concrete proof-driven unlocks from a `ZirModule` and
//! optional `TraceOrderCert`:
//! 1. **Alias-free vectorization** (acyclic DDG + non-impure edges + grounded
//!    `DisjointWriteWitness` for `Tier2DisjointWrite` + `is_affine == true` guard),
//! 2. **Lock-free `d`-D hyperplane wavefront tiling** (exact `i128` dot product `n · d_k >= 1`),
//! 3. **Zero-check bounded lookback** (`StaticallyProved` `SliceLastK` / `DynamicLookback` /
//!    `RelativeLookback` within bounded ring capacity and verified committed/sentinel depth).

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_verify::{
    DisjointWriteWitness, HyperplaneWitness, TraceOrderCert, verify_trace_order_cert,
};
use zed_zir::{
    DdgEdgeRank, FrameAccessKind, FrameBoundsProof, NodeId, NodeKind, Purity, RegionKind, ValueId,
    ValueOrigin, ZirModule, alpha_hash_module, validate_module,
};

pub use super::ddg_unlock_types::{
    BoundedLookbackUnlock, DDG_UNLOCK_DIGEST_DOMAIN, DdgUnlockError, DdgUnlockReport,
    HyperplaneWavefrontUnlock,
};

fn is_theta_grounded_value(module: &ZirModule, value: ValueId) -> bool {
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

fn verify_hyperplane_witness(
    module: &ZirModule,
    w: &HyperplaneWitness,
) -> Result<i128, DdgUnlockError> {
    let Some(vdef) = module.values.get(w.target_value) else {
        return Err(DdgUnlockError::InvalidHyperplaneSchedule {
            schedule_id: w.schedule_id,
            reason: "target value out of bounds",
        });
    };
    if vdef.region != w.region {
        return Err(DdgUnlockError::InvalidHyperplaneSchedule {
            schedule_id: w.schedule_id,
            reason: "target value region mismatch",
        });
    }
    if !is_theta_grounded_value(module, w.target_value) {
        return Err(DdgUnlockError::InvalidHyperplaneSchedule {
            schedule_id: w.schedule_id,
            reason: "hyperplane target value is not produced by a Theta loop",
        });
    }
    let d = w.normal.len();
    if d == 0 {
        return Err(DdgUnlockError::InvalidHyperplaneSchedule {
            schedule_id: w.schedule_id,
            reason: "empty wavefront normal vector",
        });
    }
    if w.deps.is_empty() {
        return Err(DdgUnlockError::InvalidHyperplaneSchedule {
            schedule_id: w.schedule_id,
            reason: "empty dependence vector list",
        });
    }
    let mut min_dot = i128::MAX;
    for dep in &w.deps {
        if dep.len() != d {
            return Err(DdgUnlockError::InvalidHyperplaneSchedule {
                schedule_id: w.schedule_id,
                reason: "dependence vector dimension mismatch",
            });
        }
        let mut dot = 0i128;
        for (&n_i, &d_i) in w.normal.iter().zip(dep.iter()) {
            let prod = i128::from(n_i) * i128::from(d_i);
            dot = dot
                .checked_add(prod)
                .ok_or(DdgUnlockError::InvalidHyperplaneSchedule {
                    schedule_id: w.schedule_id,
                    reason: "hyperplane dot product overflow",
                })?;
        }
        if dot < 1 {
            return Err(DdgUnlockError::InvalidHyperplaneSchedule {
                schedule_id: w.schedule_id,
                reason: "normal dot dependence < 1 violates wavefront monotonicity",
            });
        }
        min_dot = min_dot.min(dot);
    }
    Ok(min_dot)
}

fn validate_disjoint_witness(
    module: &ZirModule,
    w: &DisjointWriteWitness,
) -> Result<(), DdgUnlockError> {
    let Some(vdef) = module.values.get(w.target_value) else {
        return Err(DdgUnlockError::InvalidDisjointWriteWitness {
            witness_id: w.witness_id,
            reason: "target value out of bounds",
        });
    };
    if vdef.region != w.region {
        return Err(DdgUnlockError::InvalidDisjointWriteWitness {
            witness_id: w.witness_id,
            reason: "target value region mismatch",
        });
    }
    if !is_theta_grounded_value(module, w.target_value) {
        return Err(DdgUnlockError::InvalidDisjointWriteWitness {
            witness_id: w.witness_id,
            reason: "disjoint write target value is not produced by a Theta loop",
        });
    }
    if w.partition_keys.len() < 2 {
        return Err(DdgUnlockError::InvalidDisjointWriteWitness {
            witness_id: w.witness_id,
            reason: "requires at least 2 partition keys",
        });
    }
    for pair in w.partition_keys.windows(2) {
        if pair[0] >= pair[1] {
            return Err(DdgUnlockError::InvalidDisjointWriteWitness {
                witness_id: w.witness_id,
                reason: "partition keys must be strictly ascending",
            });
        }
    }
    Ok(())
}

fn collect_grounded_disjoint_witnesses(
    module: &ZirModule,
    cert: Option<&TraceOrderCert>,
) -> Result<FastHashMap<u32, ValueId>, DdgUnlockError> {
    let mut grounded: FastHashMap<u32, ValueId> = FastHashMap::default();
    let Some(c) = cert else {
        return Ok(grounded);
    };
    grounded.reserve(c.disjoint_witnesses.len());
    for w in &c.disjoint_witnesses {
        validate_disjoint_witness(module, w)?;
        if grounded.insert(w.witness_id, w.target_value).is_some() {
            return Err(DdgUnlockError::DuplicateDisjointWitness {
                witness_id: w.witness_id,
            });
        }
    }
    Ok(grounded)
}

fn check_ddg_rank_dag(module: &ZirModule) -> Result<FastHashMap<u32, ValueId>, DdgUnlockError> {
    let n = module.ddg_ranks.len();
    let mut val_to_idx: FastHashMap<ValueId, usize> = FastHashMap::default();
    val_to_idx.reserve(n);
    let mut active_hyperplanes: FastHashMap<u32, ValueId> = FastHashMap::default();

    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        if val_to_idx.insert(r.value, idx).is_some() {
            return Err(DdgUnlockError::DuplicateDdgRankValue { value: r.value });
        }
        if let DdgEdgeRank::Tier3Hyperplane { schedule_id } = r.edge_rank
            && active_hyperplanes.insert(schedule_id, r.value).is_some()
        {
            return Err(DdgUnlockError::DuplicateHyperplaneSchedule { schedule_id });
        }
    }

    // 1. Structural acyclicity check via zed_ds::tarjan_scc BEFORE version checks.
    let mut gb = DiGraphBuilder::with_nodes(n);
    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        let Some(src) = r.source else {
            continue;
        };
        if src == r.value {
            return Err(DdgUnlockError::DdgRankCycleDetected {
                scc_len: 1,
                sample_value: r.value,
            });
        }
        let Some(&src_idx) = val_to_idx.get(&src) else {
            return Err(DdgUnlockError::UnrankedDdgSource {
                value: r.value,
                source_val: src,
            });
        };
        let src_u32 = u32::try_from(src_idx).unwrap_or(u32::MAX);
        let dst_u32 = u32::try_from(idx).unwrap_or(u32::MAX);
        gb.add_edge(DsNodeId(src_u32), DsNodeId(dst_u32));
    }
    let scc = tarjan_scc(&gb.build());
    for comp in &scc.components {
        if comp.len() > 1 {
            let sample = comp
                .iter()
                .map(|node| module.ddg_ranks[node.index()].value)
                .min()
                .unwrap_or(ValueId(0));
            return Err(DdgUnlockError::DdgRankCycleDetected {
                scc_len: comp.len(),
                sample_value: sample,
            });
        }
    }

    // 2. Lexicographic VersionRank strict precedence on every acyclic ranked edge.
    for r in &module.ddg_ranks {
        if let Some(src) = r.source
            && let Some(&src_idx) = val_to_idx.get(&src)
            && !module.ddg_ranks[src_idx]
                .version_rank
                .strictly_precedes(r.version_rank)
        {
            return Err(DdgUnlockError::NonMonotoneVersionRank {
                value: r.value,
                source_val: src,
            });
        }
    }
    Ok(active_hyperplanes)
}

struct RankScanSummary {
    tier1_count: usize,
    tier2_count: usize,
    tier3_count: usize,
    vectorizable_values: Vec<ValueId>,
    non_affine_swizzle_guards: usize,
}

fn classify_ddg_ranks(
    module: &ZirModule,
    grounded_disjoint: &FastHashMap<u32, ValueId>,
) -> RankScanSummary {
    let mut non_affine_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for r in &module.remaps {
        if r.cert.as_ref().is_some_and(|c| !c.is_affine()) {
            non_affine_nodes.insert(r.node);
        }
    }
    let mut out = RankScanSummary {
        tier1_count: 0,
        tier2_count: 0,
        tier3_count: 0,
        vectorizable_values: Vec::new(),
        non_affine_swizzle_guards: 0,
    };
    for r in &module.ddg_ranks {
        match r.edge_rank {
            DdgEdgeRank::Tier1Static => out.tier1_count += 1,
            DdgEdgeRank::Tier2BranchInduced
            | DdgEdgeRank::Tier2VersionedRead { .. }
            | DdgEdgeRank::Tier2DisjointWrite { .. } => out.tier2_count += 1,
            DdgEdgeRank::Tier3GenLag { .. }
            | DdgEdgeRank::Tier3Hyperplane { .. }
            | DdgEdgeRank::Tier3RecCall { .. }
            | DdgEdgeRank::Tier3WaveDelay { .. } => out.tier3_count += 1,
        }
        let is_non_affine_val = module.values.get(r.value).is_some_and(|vdef| {
            matches!(vdef.origin, ValueOrigin::NodeOutput { node, .. } if non_affine_nodes.contains(&node))
        });
        if is_non_affine_val {
            out.non_affine_swizzle_guards += 1;
            continue;
        }
        let pure_ok = module
            .edge_fact(r.value)
            .is_none_or(|f| f.purity != Purity::Impure);
        let rank_ok = match r.edge_rank {
            DdgEdgeRank::Tier1Static => true,
            DdgEdgeRank::Tier2DisjointWrite { witness_id } => grounded_disjoint
                .get(&witness_id)
                .is_some_and(|&v| v == r.value),
            _ => false,
        };
        if pure_ok && rank_ok {
            out.vectorizable_values.push(r.value);
        }
    }
    out
}

fn collect_bounded_lookbacks(module: &ZirModule) -> (Vec<BoundedLookbackUnlock>, usize) {
    let mut unlocks = Vec::new();
    let mut guarded = 0usize;
    for (plan_idx, plan) in module.frame_plans.iter().enumerate() {
        let guaranteed_min_steps = if plan.has_break_checkpoints {
            0
        } else {
            plan.step_count.min_steps()
        };
        for (site_idx, site) in plan.access_sites.iter().enumerate() {
            let Some(var_spec) = plan.vars.get(site.var_slot as usize) else {
                guarded += 1;
                continue;
            };
            let Some(cap) = var_spec.retention.retained_frames() else {
                guarded += 1;
                continue;
            };
            if plan.has_break_checkpoints
                || var_spec.may_carry_skipped_sentinel
                || var_spec.slot != site.var_slot
                || site.bounds != FrameBoundsProof::StaticallyProved
                || site.min_step_at_site > guaranteed_min_steps
                || cap == 0
            {
                guarded += 1;
                continue;
            }
            let avail = site
                .min_step_at_site
                .saturating_add(u64::from(var_spec.sentinel_depth));
            let max_lookback = match site.kind {
                FrameAccessKind::SliceLastK { k }
                    if k >= 1 && k <= cap && site.min_step_at_site >= u64::from(k) =>
                {
                    Some(u64::from(k))
                }
                FrameAccessKind::DynamicLookback { max_window }
                    if max_window >= 1 && max_window <= u64::from(cap) && avail >= max_window =>
                {
                    Some(max_window)
                }
                FrameAccessKind::RelativeLookback { dist }
                    if dist >= 1 && dist <= cap && avail >= u64::from(dist) =>
                {
                    Some(u64::from(dist))
                }
                _ => None,
            };
            if let Some(lb) = max_lookback {
                unlocks.push(BoundedLookbackUnlock {
                    plan_index: u32::try_from(plan_idx).unwrap_or(u32::MAX),
                    site_index: u32::try_from(site_idx).unwrap_or(u32::MAX),
                    var_slot: site.var_slot,
                    ring_capacity: cap,
                    max_lookback: lb,
                    zero_check_elided: true,
                });
            } else {
                guarded += 1;
            }
        }
    }
    (unlocks, guarded)
}

fn collect_hyperplane_unlocks(
    module: &ZirModule,
    cert: Option<&TraceOrderCert>,
    active_hyperplanes: &FastHashMap<u32, ValueId>,
) -> Result<Vec<HyperplaneWavefrontUnlock>, DdgUnlockError> {
    let mut unlocks = Vec::new();
    let Some(c) = cert else {
        return Ok(unlocks);
    };
    let mut seen_ids: FastHashSet<u32> = FastHashSet::default();
    seen_ids.reserve(c.hyperplane_witnesses.len());
    for hp in &c.hyperplane_witnesses {
        if !seen_ids.insert(hp.schedule_id) {
            return Err(DdgUnlockError::DuplicateHyperplaneSchedule {
                schedule_id: hp.schedule_id,
            });
        }
        let min_wave_step = verify_hyperplane_witness(module, hp)?;
        if active_hyperplanes
            .get(&hp.schedule_id)
            .is_some_and(|&v| v == hp.target_value)
        {
            unlocks.push(HyperplaneWavefrontUnlock {
                schedule_id: hp.schedule_id,
                target_value: hp.target_value,
                dimensions: hp.normal.len(),
                min_wave_step,
            });
        }
    }
    Ok(unlocks)
}

fn hash_ddg_report(rep: &DdgUnlockReport) -> [u8; 32] {
    let mut h = Hasher::with_domain(DDG_UNLOCK_DIGEST_DOMAIN);
    h.write_u64(rep.tier1_count as u64);
    h.write_u64(rep.tier2_count as u64);
    h.write_u64(rep.tier3_count as u64);
    h.write_bool(rep.alias_free_vectorize_eligible);
    h.write_u64(rep.non_affine_swizzle_guards as u64);
    h.write_u64(rep.vectorizable_values.len() as u64);
    for &v in &rep.vectorizable_values {
        h.write_u32(v.0);
    }
    h.write_u64(rep.hyperplane_unlocks.len() as u64);
    for hp in &rep.hyperplane_unlocks {
        h.write_u32(hp.schedule_id);
        h.write_u32(hp.target_value.0);
        h.write_u64(hp.dimensions as u64);
        h.write_bytes(&hp.min_wave_step.to_le_bytes());
    }
    h.write_u64(rep.bounded_lookback_unlocks.len() as u64);
    for lb in &rep.bounded_lookback_unlocks {
        h.write_u32(lb.plan_index);
        h.write_u32(lb.site_index);
        h.write_u32(lb.var_slot);
        h.write_u32(lb.ring_capacity);
        h.write_u64(lb.max_lookback);
        h.write_bool(lb.zero_check_elided);
    }
    h.write_u64(rep.runtime_guarded_lookbacks as u64);
    *h.finish().as_bytes()
}

/// Analyzes `module` and optional `cert` in strictly iterative `O(V + E)` time
/// to certify alias-free affine vectorization, lock-free `d`-D hyperplane
/// wavefront tiling, and zero-check bounded lookback unlocks.
pub fn analyze_ddg_proof_unlocks(
    module: &ZirModule,
    cert: Option<&TraceOrderCert>,
) -> Result<DdgUnlockReport, DdgUnlockError> {
    if let Some(c) = cert
        && !c.verify_digest()
    {
        return Err(DdgUnlockError::InvalidTraceCertDigest);
    }

    let active_hyperplanes = check_ddg_rank_dag(module)?;
    validate_module(module)?;
    let grounded_disjoint = collect_grounded_disjoint_witnesses(module, cert)?;
    let scan = classify_ddg_ranks(module, &grounded_disjoint);
    let hyperplane_unlocks = collect_hyperplane_unlocks(module, cert, &active_hyperplanes)?;
    let (bounded_lookback_unlocks, runtime_guarded_lookbacks) = collect_bounded_lookbacks(module);

    let mut report = DdgUnlockReport {
        tier1_count: scan.tier1_count,
        tier2_count: scan.tier2_count,
        tier3_count: scan.tier3_count,
        alias_free_vectorize_eligible: !scan.vectorizable_values.is_empty(),
        vectorizable_values: scan.vectorizable_values,
        non_affine_swizzle_guards: scan.non_affine_swizzle_guards,
        hyperplane_unlocks,
        bounded_lookback_unlocks,
        runtime_guarded_lookbacks,
        report_digest: [0u8; 32],
    };
    report.report_digest = hash_ddg_report(&report);
    Ok(report)
}

/// Module-bound variant of [`analyze_ddg_proof_unlocks`] that additionally
/// verifies `cert.module_alpha_hash == zed_zir::alpha_hash_module(module, interner)`
/// so cross-module `TraceOrderCert` replay fails closed with
/// [`DdgUnlockError::ModuleAlphaHashMismatch`].
pub fn analyze_ddg_proof_unlocks_bound(
    module: &ZirModule,
    cert: &TraceOrderCert,
    interner: &Interner,
) -> Result<DdgUnlockReport, DdgUnlockError> {
    if !cert.verify_digest() {
        return Err(DdgUnlockError::InvalidTraceCertDigest);
    }
    let expected = alpha_hash_module(module, interner)?;
    if cert.module_alpha_hash != expected {
        return Err(DdgUnlockError::ModuleAlphaHashMismatch {
            expected,
            actual: cert.module_alpha_hash,
        });
    }
    let _ = verify_trace_order_cert(module, cert, interner)?;
    analyze_ddg_proof_unlocks(module, Some(cert))
}
