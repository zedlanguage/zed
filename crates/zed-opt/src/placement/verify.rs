//! Independent `O(V + E)` fail-closed verifier for [`PlacementPlan`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, Purity, ValueId, ValueOrigin, ZirModule};

use super::metrics::{
    build_ddg_csr, compute_antichains_and_ranks, type_uses_f64, value_is_par_bool,
};
use super::model::{
    DeviceAssignment, NodePlacement, PlacementConfig, PlacementError, PlacementPlan,
    PlacementProfile, PlacementReason, hash_placement_plan,
};

struct ExpectedNodeFacts {
    level: u32,
    upward_rank: u64,
    work_us: u64,
    transfer_bytes: u64,
    is_secret: bool,
}

fn collect_non_affine_nodes(module: &ZirModule) -> FastHashSet<NodeId> {
    let mut non_affine = FastHashSet::default();
    for r in &module.remaps {
        if r.cert.as_ref().is_some_and(|c| !c.is_affine()) {
            non_affine.insert(r.node);
        }
    }
    non_affine
}

fn check_gpu_placement(
    module: &ZirModule,
    p: &NodePlacement,
    profile: &PlacementProfile,
    expected_work_us: u64,
    non_affine: &FastHashSet<NodeId>,
) -> Result<(), PlacementError> {
    if !profile.gpu_enabled {
        return Err(PlacementError::PlanInvariantViolation(
            "GPU placement emitted with gpu_enabled == false",
        ));
    }
    if expected_work_us < profile.tau_fork_us {
        return Err(PlacementError::PlanInvariantViolation(
            "GPU placement below calibrated tau_fork_us quantum",
        ));
    }
    if value_is_par_bool(module, p.value).is_some() {
        return Err(PlacementError::PlanInvariantViolation(
            "ParBool value cannot offload to GPU kernel",
        ));
    }
    let is_non_affine = module.values.get(p.value).is_some_and(|vdef| {
        matches!(vdef.origin, ValueOrigin::NodeOutput { node, .. } if non_affine.contains(&node))
    });
    if is_non_affine {
        return Err(PlacementError::PlanInvariantViolation(
            "non-affine swizzle value placed on GPU kernel",
        ));
    }
    if !profile.allow_f64_on_gpu
        && module
            .edge_fact(p.value)
            .is_some_and(|f| type_uses_f64(&f.ty))
    {
        return Err(PlacementError::PlanInvariantViolation(
            "f64 value placed on GPU with allow_f64_on_gpu == false",
        ));
    }
    Ok(())
}

fn check_single_placement(
    module: &ZirModule,
    p: &NodePlacement,
    profile: &PlacementProfile,
    expected: ExpectedNodeFacts,
    non_affine: &FastHashSet<NodeId>,
) -> Result<(), PlacementError> {
    if p.work_us != expected.work_us
        || p.transfer_bytes != expected.transfer_bytes
        || p.upward_rank != expected.upward_rank
        || p.level != expected.level
    {
        return Err(PlacementError::PlanInvariantViolation(
            "placement metrics or antichain level disagree with recomputed DDG metrics",
        ));
    }
    match p.device {
        DeviceAssignment::CpuSerial => {}
        DeviceAssignment::CpuWorker { lane } => {
            if lane >= profile.cpu_workers || !profile.target.allows_parallel() {
                return Err(PlacementError::PlanInvariantViolation(
                    "CPU worker lane out of profile bounds",
                ));
            }
            if expected.work_us < profile.tau_fork_us {
                return Err(PlacementError::PlanInvariantViolation(
                    "CPU parallel placement below calibrated tau_fork_us quantum",
                ));
            }
        }
        DeviceAssignment::GpuKernel { .. } => {
            check_gpu_placement(module, p, profile, expected.work_us, non_affine)?;
        }
    }
    if module
        .edge_fact(p.value)
        .is_some_and(|f| f.purity == Purity::Impure)
        && p.device != DeviceAssignment::CpuSerial
    {
        return Err(PlacementError::PlanInvariantViolation(
            "impure value placed off CpuSerial",
        ));
    }
    if expected.is_secret
        && profile.cryptosafe_lock_cpu
        && (p.device != DeviceAssignment::CpuSerial
            || p.reason != PlacementReason::CryptoSafePinnedCpu)
    {
        return Err(PlacementError::PlanInvariantViolation(
            "cryptosafe or secret value placed off CpuSerial",
        ));
    }
    Ok(())
}

fn verify_single_level(
    idx: usize,
    lvl: &super::model::AntichainLevel,
    by_val: &FastHashMap<ValueId, &NodePlacement>,
) -> Result<(usize, usize, usize), PlacementError> {
    if lvl.level as usize != idx || lvl.parallel_width != lvl.values.len() {
        return Err(PlacementError::PlanInvariantViolation(
            "antichain level metadata does not match level index or width",
        ));
    }
    let (mut lvl_work, mut lvl_max, mut lvl_gpu, mut lvl_cpu_par) = (0u64, 0u64, 0usize, 0usize);
    let mut prev_v: Option<ValueId> = None;
    for &v in &lvl.values {
        if prev_v.is_some_and(|pv| v <= pv) {
            return Err(PlacementError::PlanInvariantViolation(
                "antichain level values are not strictly sorted and unique",
            ));
        }
        prev_v = Some(v);
        let Some(&p) = by_val.get(&v) else {
            return Err(PlacementError::PlanInvariantViolation(
                "antichain level references value absent from placements",
            ));
        };
        if p.level != lvl.level {
            return Err(PlacementError::PlanInvariantViolation(
                "antichain level entry disagrees with placement level",
            ));
        }
        lvl_work = lvl_work.saturating_add(p.work_us);
        lvl_max = lvl_max.max(p.work_us);
        if matches!(p.device, DeviceAssignment::GpuKernel { .. }) {
            lvl_gpu += 1;
        } else if matches!(p.device, DeviceAssignment::CpuWorker { .. }) {
            lvl_cpu_par += 1;
        }
    }
    if lvl.total_work_us != lvl_work
        || lvl.max_work_us != lvl_max
        || lvl.gpu_offloaded != lvl_gpu
        || lvl.cpu_parallel != lvl_cpu_par
    {
        return Err(PlacementError::PlanInvariantViolation(
            "antichain level tallies disagree with placements",
        ));
    }
    Ok((lvl.values.len(), lvl_gpu, lvl_cpu_par))
}

fn verify_levels_and_counts(
    plan: &PlacementPlan,
    by_val: &FastHashMap<ValueId, &NodePlacement>,
    expected_secret_pinned: usize,
    expected_critical_path_us: u64,
) -> Result<(), PlacementError> {
    let (mut level_total, mut total_gpu, mut total_cpu_par) = (0usize, 0usize, 0usize);
    let (mut sum_work, mut max_width) = (0u64, 0usize);
    for (idx, lvl) in plan.levels.iter().enumerate() {
        let (cnt, gpu, cpu_par) = verify_single_level(idx, lvl, by_val)?;
        level_total += cnt;
        total_gpu += gpu;
        total_cpu_par += cpu_par;
        sum_work = sum_work.saturating_add(lvl.total_work_us);
        max_width = max_width.max(lvl.parallel_width);
    }
    if level_total != plan.placements.len() {
        return Err(PlacementError::PlanInvariantViolation(
            "antichain level coverage does not match placement count",
        ));
    }
    let expected_brent = sum_work
        .saturating_mul(100)
        .checked_div(plan.estimated_makespan_us)
        .unwrap_or(100);
    if plan.total_work_us != sum_work
        || plan.max_antichain_width != max_width
        || plan.critical_path_us != expected_critical_path_us
        || plan.brent_speedup_x100 != expected_brent
    {
        return Err(PlacementError::PlanInvariantViolation(
            "placement summary work, width, critical path, or speedup mismatch",
        ));
    }
    let secret_reason_cnt = plan
        .placements
        .iter()
        .filter(|p| p.reason == PlacementReason::CryptoSafePinnedCpu)
        .count();
    if total_gpu != plan.gpu_offloaded_count
        || total_cpu_par != plan.cpu_parallel_count
        || plan.cryptosafe_pinned_count != expected_secret_pinned
        || secret_reason_cnt != expected_secret_pinned
    {
        return Err(PlacementError::PlanInvariantViolation(
            "placement summary counts do not match device assignments",
        ));
    }
    Ok(())
}

/// Independently verifies every placement invariant on `plan` against `(module, config)`
/// in `O(V + E)` time: profile equality & validity, digest integrity, 1-to-1 coverage
/// of acyclic ranked values, recomputed work/transfer/upward-rank/level metrics, strict
/// antichain level precedence along all DDG edges, transitive `@cryptosafe`/impure CPU
/// pinning, `tau_fork_us` quantum guards on both `CpuWorker` and `GpuKernel`, GPU
/// `f64`/non-affine/`ParBool` guards, per-level tallies, and summary counts/metrics.
pub fn verify_placement_plan(
    module: &ZirModule,
    plan: &PlacementPlan,
    config: &PlacementConfig,
) -> Result<(), PlacementError> {
    plan.profile.validate()?;
    config.profile.validate()?;
    if plan.profile != config.profile {
        return Err(PlacementError::PlanInvariantViolation(
            "placement plan profile disagrees with caller config",
        ));
    }
    if hash_placement_plan(plan) != plan.plan_digest {
        return Err(PlacementError::PlanInvariantViolation(
            "placement plan digest mismatch",
        ));
    }
    if plan.placements.len() != module.ddg_ranks.len() {
        return Err(PlacementError::PlanInvariantViolation(
            "placement entry count does not match ddg_ranks",
        ));
    }
    let csr = build_ddg_csr(module);
    let metrics = compute_antichains_and_ranks(module, &csr, config);
    if metrics.topo_order.len() != module.ddg_ranks.len() {
        return Err(PlacementError::PlanInvariantViolation(
            "DDG rank graph contains a cycle",
        ));
    }
    let non_affine = collect_non_affine_nodes(module);
    let mut by_val: FastHashMap<ValueId, &NodePlacement> = FastHashMap::default();
    by_val.reserve(plan.placements.len());
    for p in &plan.placements {
        if by_val.insert(p.value, p).is_some() {
            return Err(PlacementError::PlanInvariantViolation(
                "duplicate placement entry for ValueId",
            ));
        }
    }
    let mut expected_secret_pinned = 0usize;
    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        let Some(&dst) = by_val.get(&r.value) else {
            return Err(PlacementError::PlanInvariantViolation(
                "ranked value missing from placement plan",
            ));
        };
        if let Some(src_val) = r.source {
            let Some(&src) = by_val.get(&src_val) else {
                return Err(PlacementError::PlanInvariantViolation(
                    "DDG edge source missing from placement plan",
                ));
            };
            if src.level >= dst.level {
                return Err(PlacementError::PlanInvariantViolation(
                    "antichain level does not strictly increase along DDG edge",
                ));
            }
        }
        let is_secret = metrics.secret[idx];
        if is_secret && config.profile.cryptosafe_lock_cpu {
            expected_secret_pinned += 1;
        }
        let facts = ExpectedNodeFacts {
            level: metrics.levels[idx],
            upward_rank: metrics.upward_rank[idx],
            work_us: metrics.work_us[idx],
            transfer_bytes: metrics.transfer_bytes[idx],
            is_secret,
        };
        check_single_placement(module, dst, &config.profile, facts, &non_affine)?;
    }
    verify_levels_and_counts(
        plan,
        &by_val,
        expected_secret_pinned,
        metrics.critical_path_us,
    )
}
