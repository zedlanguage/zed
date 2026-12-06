//! α-invariant BLAKE3 content-addressing helpers for [`NodeKind::ParFork`],
//! [`NodeKind::DagSchedule`], [`ParForkPlan`], and [`DagSchedulePlan`]
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};

use crate::error::ZirError;
use crate::ir::{IdSpan, NodeKind, RegionId, ValueId, ZirModule};
use crate::par_fork::{
    DagInputSource, DagSchedulePlan, ForkMode, JoinMode, ParForkPlan, WorkQuantum,
};

const TAG_PAR_FORK_NODE: u8 = 14;
const TAG_DAG_SCHEDULE_NODE: u8 = 15;
const TAG_PAR_FORK_PLAN: u8 = 0x5A;
const TAG_DAG_SCHEDULE_PLAN: u8 = 0x5B;
const TAG_PAR_FORK_PLANS_MOD: u8 = 0x16;

/// Dispatches α-invariant hashing for [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`].
pub(crate) fn hash_par_fork_or_dag_node(
    h: &mut Hasher,
    module: &ZirModule,
    region_digests: &DenseMap<RegionId, Digest>,
    kind: NodeKind,
) -> Result<(), ZirError> {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => hash_par_fork_node(
            h,
            module,
            region_digests,
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => hash_dag_schedule_node(h, module, region_digests, fork_mode, chunks, schedule_idx),
        _ => Ok(()),
    }
}

/// α-invariantly hashes [`NodeKind::ParFork`] under tag `14`.
pub(crate) fn hash_par_fork_node(
    h: &mut Hasher,
    module: &ZirModule,
    region_digests: &DenseMap<RegionId, Digest>,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    spec_arm_mask: u32,
    branches: IdSpan,
) -> Result<(), ZirError> {
    let slice = module
        .par_fork_branches(branches)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        })?;
    h.write_tag(TAG_PAR_FORK_NODE);
    h.write_tag(join_mode.to_tag());
    h.write_tag(fork_mode.to_tag());
    h.write_u32(spec_arm_mask);
    h.write_u64(slice.len() as u64);
    for &br in slice {
        let d = region_digests
            .get(br)
            .copied()
            .ok_or(ZirError::RegionOutOfBounds {
                region: br,
                count: module.regions.len(),
            })?;
        h.write_digest(d);
    }
    Ok(())
}

/// α-invariantly hashes [`NodeKind::DagSchedule`] under tag `15`.
pub(crate) fn hash_dag_schedule_node(
    h: &mut Hasher,
    module: &ZirModule,
    region_digests: &DenseMap<RegionId, Digest>,
    fork_mode: ForkMode,
    chunks: IdSpan,
    schedule_idx: u32,
) -> Result<(), ZirError> {
    let slice = module
        .dag_schedule_chunks(chunks)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: chunks.start,
            len: chunks.len,
            pool_len: module.region_pool.len(),
        })?;
    h.write_tag(TAG_DAG_SCHEDULE_NODE);
    h.write_tag(fork_mode.to_tag());
    h.write_u64(slice.len() as u64);
    for &ch in slice {
        let d = region_digests
            .get(ch)
            .copied()
            .ok_or(ZirError::RegionOutOfBounds {
                region: ch,
                count: module.regions.len(),
            })?;
        h.write_digest(d);
    }
    if let Some(plan) = module.dag_schedule_plan(schedule_idx) {
        h.write_digest(compute_dag_schedule_plan_digest(plan));
    }
    Ok(())
}

fn hash_quantum(h: &mut Hasher, q: WorkQuantum) {
    h.write_u32(q.work_lb_us);
    h.write_u32(q.work_ub_us);
    h.write_u32(q.depth_ub_us);
    h.write_u64(q.alloc_bytes_ub);
    h.write_bool(q.super_constant);
}

/// Computes an α-invariant BLAKE3 digest of a [`ParForkPlan`] (independent of raw arena IDs).
#[must_use]
pub fn compute_par_fork_plan_digest(
    plan: &ParForkPlan,
    value_digests: &DenseMap<ValueId, Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_PAR_FORK_PLAN);
    h.write_u64(plan.branch_quanta.len() as u64);
    for &q in &plan.branch_quanta {
        hash_quantum(&mut h, q);
    }
    let guard_d = plan.guard.and_then(|v| value_digests.get(v).copied());
    h.write_option(guard_d.as_ref(), |h, &d| h.write_digest(d));
    h.write_tag(plan.spec_mem_headroom_pct);
    h.write_bool(plan.cryptosafe);
    h.finish()
}

/// Computes an α-invariant BLAKE3 digest of a [`DagSchedulePlan`] (independent of raw arena IDs).
#[must_use]
pub fn compute_dag_schedule_plan_digest(plan: &DagSchedulePlan) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_DAG_SCHEDULE_PLAN);
    h.write_tag(plan.fork_mode.to_tag());
    h.write_u64(plan.chunks.len() as u64);
    for ch in &plan.chunks {
        hash_quantum(&mut h, ch.quantum);
        h.write_u64(ch.heft_rank);
        h.write_u64(ch.lpt_rank);
        h.write_u32(ch.heft_lane);
        h.write_u32(ch.result_count);
        h.write_u64(ch.input_sources.len() as u64);
        for &src in &ch.input_sources {
            match src {
                DagInputSource::OuterInput(slot) => {
                    h.write_tag(0);
                    h.write_u32(slot);
                }
                DagInputSource::ChunkOutput { chunk, result_idx } => {
                    h.write_tag(1);
                    h.write_u32(chunk);
                    h.write_u32(result_idx);
                }
            }
        }
    }
    let mut sorted_edges: Vec<(u32, u32)> = plan
        .edges
        .iter()
        .map(|e| (e.from_chunk, e.to_chunk))
        .collect();
    sorted_edges.sort_unstable();
    h.write_u64(sorted_edges.len() as u64);
    for (from, to) in sorted_edges {
        h.write_u32(from);
        h.write_u32(to);
    }
    h.write_u64(plan.output_sources.len() as u64);
    for &(c, r) in &plan.output_sources {
        h.write_u32(c);
        h.write_u32(r);
    }
    h.finish()
}

/// Mixes `par_fork_plans` and `dag_schedules` into module digest only when non-empty.
#[must_use]
pub(crate) fn mix_par_fork_plans_digest(
    base: Digest,
    module: &ZirModule,
    value_digests: &DenseMap<ValueId, Digest>,
) -> Digest {
    if module.par_fork_plans.is_empty() && module.dag_schedules.is_empty() {
        return base;
    }
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_PAR_FORK_PLANS_MOD);
    h.write_digest(base);
    let mut pf: Vec<Digest> = module
        .par_fork_plans
        .iter()
        .map(|p| compute_par_fork_plan_digest(p, value_digests))
        .collect();
    pf.sort_unstable();
    h.write_u64(pf.len() as u64);
    for d in pf {
        h.write_digest(d);
    }
    let mut ds: Vec<Digest> = module
        .dag_schedules
        .iter()
        .map(compute_dag_schedule_plan_digest)
        .collect();
    ds.sort_unstable();
    h.write_u64(ds.len() as u64);
    for d in ds {
        h.write_digest(d);
    }
    h.finish()
}
