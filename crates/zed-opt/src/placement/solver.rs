//! Strictly iterative `O(V + E)` antichain HEFT/GPU placement scheduler and
//! independent fail-closed plan verifier.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_intern::Interner;
use zed_verify::TraceOrderCert;
use zed_zir::{DdgEdgeRank, Purity, ValueId, ValueOrigin, ZirModule};

use super::metrics::{
    NodeMetrics, UnlockSets, build_ddg_csr, collect_unlock_sets, compute_antichains_and_ranks,
    type_uses_f64, value_is_par_bool,
};
use super::model::{
    AntichainLevel, DeviceAssignment, ExecStrategy, NodePlacement, PlacementConfig, PlacementError,
    PlacementPlan, PlacementProfile, PlacementReason, hash_placement_plan,
};
use crate::proof_catalog::{
    DdgUnlockReport, analyze_ddg_proof_unlocks, analyze_ddg_proof_unlocks_bound,
};

enum GpuEval {
    Offload {
        wavefront_id: Option<u32>,
        gpu_time_us: u64,
    },
    StayCpu(Option<PlacementReason>),
}

fn evaluate_gpu_candidate(
    module: &ZirModule,
    val: ValueId,
    work_us: u64,
    transfer_bytes: u64,
    profile: &PlacementProfile,
    sets: &UnlockSets,
) -> GpuEval {
    if !profile.gpu_enabled {
        return GpuEval::StayCpu(None);
    }
    if value_is_par_bool(module, val).is_some() {
        return GpuEval::StayCpu(None);
    }
    let is_non_affine = module.values.get(val).is_some_and(|vdef| {
        matches!(vdef.origin, ValueOrigin::NodeOutput { node, .. } if sets.non_affine_nodes.contains(&node))
    });
    if is_non_affine {
        return GpuEval::StayCpu(Some(PlacementReason::NonAffineBlockedGpu));
    }
    let wavefront_id = sets.hyperplane_by_val.get(&val).copied();
    if wavefront_id.is_none() && !sets.vectorizable.contains(&val) {
        return GpuEval::StayCpu(None);
    }
    let uses_f64 = module
        .edge_fact(val)
        .is_some_and(|fact| type_uses_f64(&fact.ty));
    if uses_f64 && !profile.allow_f64_on_gpu {
        return GpuEval::StayCpu(Some(PlacementReason::Float64DisallowedOnGpu));
    }
    if work_us < profile.tau_fork_us {
        return GpuEval::StayCpu(Some(PlacementReason::BelowForkQuantumInline));
    }
    let transfer_us = transfer_bytes.div_ceil(profile.pcie_bandwidth_bytes_per_us);
    let compute_us = work_us.div_ceil(u64::from(profile.gpu_speedup_x));
    let gpu_total_us = profile
        .gpu_launch_overhead_us
        .saturating_add(transfer_us)
        .saturating_add(compute_us);
    if gpu_total_us < work_us {
        GpuEval::Offload {
            wavefront_id,
            gpu_time_us: gpu_total_us,
        }
    } else {
        GpuEval::StayCpu(Some(PlacementReason::GpuTransferExceedsGain))
    }
}

type FixedAssign = (DeviceAssignment, ExecStrategy, PlacementReason, u64);

fn classify_node_prelim(
    module: &ZirModule,
    idx: usize,
    metrics: &NodeMetrics,
    sets: &UnlockSets,
    profile: &PlacementProfile,
    gpu_stream: &mut u32,
) -> Option<FixedAssign> {
    let r = module.ddg_ranks[idx];
    let w = metrics.work_us[idx];
    let b = metrics.transfer_bytes[idx];
    if metrics.secret[idx] && profile.cryptosafe_lock_cpu {
        return Some((
            DeviceAssignment::CpuSerial,
            ExecStrategy::SerialInline,
            PlacementReason::CryptoSafePinnedCpu,
            w,
        ));
    }
    if module
        .edge_fact(r.value)
        .is_some_and(|f| f.purity == Purity::Impure)
    {
        return Some((
            DeviceAssignment::CpuSerial,
            ExecStrategy::SerialInline,
            PlacementReason::ImpurePortPinnedCpu,
            w,
        ));
    }
    match evaluate_gpu_candidate(module, r.value, w, b, profile, sets) {
        GpuEval::Offload {
            wavefront_id,
            gpu_time_us,
        } => {
            let stream = *gpu_stream % 4;
            *gpu_stream = gpu_stream.wrapping_add(1);
            let reason = if wavefront_id.is_some() {
                PlacementReason::GpuHyperplaneWavefront
            } else {
                PlacementReason::GpuCostCrossingMet
            };
            Some((
                DeviceAssignment::GpuKernel {
                    stream,
                    wavefront_schedule_id: wavefront_id,
                },
                ExecStrategy::GpuSegmentedFlattening,
                reason,
                gpu_time_us,
            ))
        }
        GpuEval::StayCpu(opt_reason) => {
            if w >= profile.tau_fork_us
                && profile.target.allows_parallel()
                && profile.cpu_workers > 1
            {
                return None;
            }
            let reason = opt_reason.unwrap_or_else(|| {
                if !profile.target.allows_parallel() || profile.cpu_workers <= 1 {
                    PlacementReason::TargetDisallowsParallel
                } else {
                    PlacementReason::BelowForkQuantumInline
                }
            });
            let strat = if sets.vectorizable.contains(&r.value)
                && !matches!(reason, PlacementReason::NonAffineBlockedGpu)
            {
                ExecStrategy::CanonicalTreeSimd
            } else {
                ExecStrategy::SerialInline
            };
            Some((DeviceAssignment::CpuSerial, strat, reason, w))
        }
    }
}

struct LevelScheduleOut {
    level_summary: AntichainLevel,
    placements: Vec<NodePlacement>,
    level_makespan_us: u64,
    gpu_count: usize,
    cpu_par_count: usize,
    secret_count: usize,
}

#[derive(Default)]
struct LevelTallies {
    serial_end: u64,
    par_end: u64,
    gpu_end: u64,
    total_work: u64,
    max_work: u64,
    gpu_count: usize,
    cpu_par_count: usize,
    secret_count: usize,
}

/// Checks whether forking `prelim`'s nontrivial CPU tasks across `lanes` beats
/// sequential execution after accounting for fork/join barrier overhead and
/// cross-worker payload transfer latency.
fn is_cpu_level_fork_profitable(
    prelim: &[(usize, Option<FixedAssign>)],
    metrics: &NodeMetrics,
    profile: &PlacementProfile,
    cpu_nontrivial: usize,
) -> bool {
    if cpu_nontrivial < 2 || profile.cpu_workers <= 1 {
        return false;
    }
    let lanes = profile
        .cpu_workers
        .min(u32::try_from(cpu_nontrivial).unwrap_or(u32::MAX));
    let mut sim: BinaryHeap<Reverse<(u64, u32)>> = BinaryHeap::with_capacity(lanes as usize);
    for lane in 0..lanes {
        sim.push(Reverse((0u64, lane)));
    }
    let mut serial_work = 0u64;
    let mut par_makespan = 0u64;
    for &(idx, ref fixed) in prelim {
        if fixed.is_some() {
            continue;
        }
        let w = metrics.work_us[idx];
        serial_work = serial_work.saturating_add(w);
        let Reverse((ready, lane)) = sim.pop().unwrap_or(Reverse((0, 0)));
        let comm = if lane == 0 {
            0
        } else {
            (metrics.transfer_bytes[idx] / 16_384).min(16)
        };
        let finish = ready.saturating_add(w).saturating_add(comm);
        sim.push(Reverse((finish, lane)));
        par_makespan = par_makespan.max(finish);
    }
    let fork_sync = profile.tau_fork_us / 2;
    par_makespan.saturating_add(fork_sync) < serial_work
}

struct NodeDispatch {
    edge_rank: DdgEdgeRank,
    work_us: u64,
    is_vectorizable: bool,
    demoted_overhead: bool,
    use_cpu_parallel: bool,
}

fn resolve_node_device(
    d: NodeDispatch,
    fixed: Option<FixedAssign>,
    heap: &mut BinaryHeap<Reverse<(u64, u32)>>,
    tallies: &mut LevelTallies,
) -> (DeviceAssignment, ExecStrategy, PlacementReason) {
    if let Some((dev, strat, rsn, time_us)) = fixed {
        if matches!(dev, DeviceAssignment::GpuKernel { .. }) {
            tallies.gpu_count += 1;
            tallies.gpu_end = tallies.gpu_end.max(time_us);
        } else {
            if rsn == PlacementReason::CryptoSafePinnedCpu {
                tallies.secret_count += 1;
            }
            tallies.serial_end = tallies.serial_end.saturating_add(time_us);
        }
        return (dev, strat, rsn);
    }
    if d.use_cpu_parallel {
        let Reverse((ready, lane)) = heap.pop().unwrap_or(Reverse((0, 0)));
        let finish = ready.saturating_add(d.work_us);
        heap.push(Reverse((finish, lane)));
        tallies.par_end = tallies.par_end.max(finish);
        tallies.cpu_par_count += 1;
        let strat = match d.edge_rank {
            DdgEdgeRank::Tier1Static => ExecStrategy::StaticHeftList,
            DdgEdgeRank::Tier2DisjointWrite { .. } => ExecStrategy::KeypathPartition,
            _ => ExecStrategy::HeartbeatWorkStealing,
        };
        return (
            DeviceAssignment::CpuWorker { lane },
            strat,
            PlacementReason::AntichainHeftParallel,
        );
    }
    tallies.serial_end = tallies.serial_end.saturating_add(d.work_us);
    let strat = if d.is_vectorizable {
        ExecStrategy::CanonicalTreeSimd
    } else {
        ExecStrategy::SerialInline
    };
    let reason = if d.demoted_overhead {
        PlacementReason::BelowForkQuantumInline
    } else {
        PlacementReason::SingleTaskLevelSerial
    };
    (DeviceAssignment::CpuSerial, strat, reason)
}

fn schedule_antichain_level(
    module: &ZirModule,
    level: u32,
    bucket: &mut [usize],
    metrics: &NodeMetrics,
    sets: &UnlockSets,
    profile: &PlacementProfile,
) -> LevelScheduleOut {
    bucket.sort_unstable_by(|&a, &b| {
        metrics.upward_rank[b]
            .cmp(&metrics.upward_rank[a])
            .then_with(|| metrics.work_us[b].cmp(&metrics.work_us[a]))
            .then_with(|| module.ddg_ranks[a].value.cmp(&module.ddg_ranks[b].value))
    });
    let mut gpu_stream = 0u32;
    let mut cpu_nontrivial = 0usize;
    let mut prelim: Vec<(usize, Option<FixedAssign>)> = Vec::with_capacity(bucket.len());
    for &idx in bucket.iter() {
        let fixed = classify_node_prelim(module, idx, metrics, sets, profile, &mut gpu_stream);
        if fixed.is_none() {
            cpu_nontrivial += 1;
        }
        prelim.push((idx, fixed));
    }
    let use_cpu_parallel = is_cpu_level_fork_profitable(&prelim, metrics, profile, cpu_nontrivial);
    let demoted_overhead = cpu_nontrivial >= 2 && !use_cpu_parallel;
    let mut heap: BinaryHeap<Reverse<(u64, u32)>> = BinaryHeap::new();
    if use_cpu_parallel {
        let lanes = profile
            .cpu_workers
            .min(u32::try_from(cpu_nontrivial).unwrap_or(u32::MAX));
        for lane in 0..lanes {
            heap.push(Reverse((0u64, lane)));
        }
    }
    let mut tallies = LevelTallies::default();
    let mut placements = Vec::with_capacity(prelim.len());
    for (idx, fixed) in prelim {
        let r = module.ddg_ranks[idx];
        let w = metrics.work_us[idx];
        tallies.total_work = tallies.total_work.saturating_add(w);
        tallies.max_work = tallies.max_work.max(w);
        let disp = NodeDispatch {
            edge_rank: r.edge_rank,
            work_us: w,
            is_vectorizable: sets.vectorizable.contains(&r.value),
            demoted_overhead,
            use_cpu_parallel,
        };
        let (device, strategy, reason) = resolve_node_device(disp, fixed, &mut heap, &mut tallies);
        placements.push(NodePlacement {
            value: r.value,
            level,
            upward_rank: metrics.upward_rank[idx],
            work_us: w,
            transfer_bytes: metrics.transfer_bytes[idx],
            device,
            strategy,
            reason,
        });
    }
    placements.sort_unstable_by_key(|p| p.value);
    let values: Vec<ValueId> = placements.iter().map(|p| p.value).collect();
    LevelScheduleOut {
        level_summary: AntichainLevel {
            level,
            values,
            total_work_us: tallies.total_work,
            max_work_us: tallies.max_work,
            parallel_width: placements.len(),
            gpu_offloaded: tallies.gpu_count,
            cpu_parallel: tallies.cpu_par_count,
        },
        placements,
        level_makespan_us: tallies.serial_end.max(tallies.par_end).max(tallies.gpu_end),
        gpu_count: tallies.gpu_count,
        cpu_par_count: tallies.cpu_par_count,
        secret_count: tallies.secret_count,
    }
}

fn empty_placement_plan(profile: PlacementProfile, unlock_digest: [u8; 32]) -> PlacementPlan {
    let mut plan = PlacementPlan {
        profile,
        unlock_digest,
        levels: Vec::new(),
        placements: Vec::new(),
        max_antichain_width: 0,
        total_work_us: 0,
        critical_path_us: 0,
        estimated_makespan_us: 0,
        brent_speedup_x100: 100,
        gpu_offloaded_count: 0,
        cpu_parallel_count: 0,
        cryptosafe_pinned_count: 0,
        plan_digest: [0u8; 32],
    };
    plan.plan_digest = hash_placement_plan(&plan);
    plan
}

fn solve_from_unlocks(
    module: &ZirModule,
    unlocks: &DdgUnlockReport,
    config: &PlacementConfig,
) -> Result<PlacementPlan, PlacementError> {
    config.profile.validate()?;
    for &sv in &config.secret_values {
        if module.values.get(sv).is_none() {
            return Err(PlacementError::UnknownSecretValue { value: sv });
        }
    }
    if module.ddg_ranks.is_empty() {
        return Ok(empty_placement_plan(config.profile, unlocks.report_digest));
    }
    let csr = build_ddg_csr(module);
    let metrics = compute_antichains_and_ranks(module, &csr, config);
    let sets = collect_unlock_sets(module, unlocks);
    let level_count = (metrics.max_level as usize) + 1;
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); level_count];
    for &idx in &metrics.topo_order {
        buckets[metrics.levels[idx] as usize].push(idx);
    }
    let mut levels = Vec::with_capacity(level_count);
    let mut placements = Vec::with_capacity(module.ddg_ranks.len());
    let (mut max_width, mut total_work, mut makespan) = (0usize, 0u64, 0u64);
    let (mut gpu_cnt, mut cpu_par_cnt, mut sec_cnt) = (0usize, 0usize, 0usize);
    for (lvl_idx, bucket) in buckets.iter_mut().enumerate() {
        let lvl_u32 = u32::try_from(lvl_idx).unwrap_or(u32::MAX);
        let out =
            schedule_antichain_level(module, lvl_u32, bucket, &metrics, &sets, &config.profile);
        max_width = max_width.max(out.level_summary.parallel_width);
        total_work = total_work.saturating_add(out.level_summary.total_work_us);
        makespan = makespan.saturating_add(out.level_makespan_us);
        gpu_cnt += out.gpu_count;
        cpu_par_cnt += out.cpu_par_count;
        sec_cnt += out.secret_count;
        levels.push(out.level_summary);
        placements.extend(out.placements);
    }
    let brent_speedup_x100 = total_work
        .saturating_mul(100)
        .checked_div(makespan)
        .unwrap_or(100);
    let mut plan = PlacementPlan {
        profile: config.profile,
        unlock_digest: unlocks.report_digest,
        levels,
        placements,
        max_antichain_width: max_width,
        total_work_us: total_work,
        critical_path_us: metrics.critical_path_us,
        estimated_makespan_us: makespan,
        brent_speedup_x100,
        gpu_offloaded_count: gpu_cnt,
        cpu_parallel_count: cpu_par_cnt,
        cryptosafe_pinned_count: sec_cnt,
        plan_digest: [0u8; 32],
    };
    plan.plan_digest = hash_placement_plan(&plan);
    Ok(plan)
}

/// Computes a deterministic `O(V + E)` antichain-guided multicore CPU / GPU
/// placement plan over `module` and optional `cert`.
pub fn plan_placement(
    module: &ZirModule,
    cert: Option<&TraceOrderCert>,
    config: &PlacementConfig,
) -> Result<PlacementPlan, PlacementError> {
    let unlocks = analyze_ddg_proof_unlocks(module, cert)?;
    solve_from_unlocks(module, &unlocks, config)
}

/// Module-bound variant of [`plan_placement`] that verifies
/// `cert.module_alpha_hash == alpha_hash_module(module, interner)` fail-closed.
pub fn plan_placement_bound(
    module: &ZirModule,
    cert: &TraceOrderCert,
    interner: &Interner,
    config: &PlacementConfig,
) -> Result<PlacementPlan, PlacementError> {
    let unlocks = analyze_ddg_proof_unlocks_bound(module, cert, interner)?;
    solve_from_unlocks(module, &unlocks, config)
}
