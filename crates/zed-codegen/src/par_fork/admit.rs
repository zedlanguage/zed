//! Compile-time fork admission for `ParFork` / `DagSchedule` under the active
//! [`ParLowering`] policy (GitHub Issue #6 minimum parallel work quantum).
//!
//! A fork is lowered onto the scheduler only when the work that can leave the
//! critical lane — the summed per-lane work upper bounds minus the heaviest
//! lane — reaches the calibrated `min_fork_us` quantum. Proven-smaller forks
//! and every fork on `SchedulerModel::SerialCooperative` targets lower inline
//! with zero thunks, zero environment packing, and zero runtime calls.
//!
//! # Equal-output crossover proof
//!
//! Inline and scheduled lowering evaluate the same pure branch regions with the
//! same forwarded inputs: `JoinMode::All` materializes every lane result at its
//! fixed lane index, and the short-circuit / speculative join modes resolve to
//! the language-defined deterministic value. This is the same equivalence that
//! `ForkMode::Guarded` (runtime switch) and `@fuel` lowering (always inline)
//! already rely on, so admission never changes any result or diagnostic.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{ForkMode, NodeId, NodeKind, ParForkPlan, WorkQuantum, ZirModule};

use crate::strategy::{ParLowering, TargetSpec};

/// Returns `true` iff a fork whose lanes carry `quanta` should be lowered onto
/// the parallel scheduler under `policy`.
///
/// Forks without a calibrated plan (`quanta` empty) or with any super-constant
/// lane keep their declared mode, since no sub-quantum bound is proven.
#[must_use]
pub(crate) fn admits_parallel<'a>(
    policy: ParLowering,
    quanta: impl IntoIterator<Item = &'a WorkQuantum>,
) -> bool {
    let min_fork_us = match policy {
        ParLowering::SerialInline => return false,
        ParLowering::Scheduled { min_fork_us } => u64::from(min_fork_us),
    };
    let mut total = 0u64;
    let mut heaviest = 0u64;
    let mut lanes = 0usize;
    for q in quanta {
        if q.super_constant {
            return true;
        }
        let ub = u64::from(q.work_ub_us);
        total = total.saturating_add(ub);
        heaviest = heaviest.max(ub);
        lanes += 1;
    }
    lanes == 0 || total - heaviest >= min_fork_us
}

/// Returns `true` iff the `ParFork`/`DagSchedule` at `nid` lowers onto the
/// parallel scheduler under `policy` (declared `Always`/`Guarded` mode and a
/// non-sub-quantum calibrated plan).
pub(crate) fn admit_par_node(
    zir: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    policy: ParLowering,
    plans: &FastHashMap<NodeId, &ParForkPlan>,
) -> bool {
    match kind {
        NodeKind::ParFork {
            fork_mode: ForkMode::Always | ForkMode::Guarded,
            ..
        } => admits_parallel(
            policy,
            plans
                .get(&nid)
                .map_or(&[][..], |p| p.branch_quanta.as_slice()),
        ),
        NodeKind::DagSchedule {
            fork_mode: ForkMode::Always | ForkMode::Guarded,
            schedule_idx,
            ..
        } => admits_parallel(
            policy,
            zir.dag_schedule_plan(schedule_idx)
                .map_or(&[][..], |p| p.chunks.as_slice())
                .iter()
                .map(|c| &c.quantum),
        ),
        _ => false,
    }
}

/// Returns `(declared, admitted)` fork counts for `zir` under `spec`, exposing
/// the compile-time minimum-quantum admission decision for audits and tests.
#[must_use]
pub fn count_admitted_par_forks(zir: &ZirModule, spec: &TargetSpec) -> (usize, usize) {
    let policy = spec.par_lowering();
    let mut plans: FastHashMap<NodeId, &ParForkPlan> = FastHashMap::default();
    for p in &zir.par_fork_plans {
        plans.insert(p.node, p);
    }
    let mut declared = 0usize;
    let mut admitted = 0usize;
    for (nid, node) in zir.nodes.iter_enumerated() {
        if matches!(
            node.kind,
            NodeKind::ParFork {
                fork_mode: ForkMode::Always | ForkMode::Guarded,
                ..
            } | NodeKind::DagSchedule {
                fork_mode: ForkMode::Always | ForkMode::Guarded,
                ..
            }
        ) {
            declared += 1;
            admitted += usize::from(admit_par_node(zir, nid, node.kind, policy, &plans));
        }
    }
    (declared, admitted)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SCHED: ParLowering = ParLowering::Scheduled { min_fork_us: 30 };

    #[test]
    fn quantum_admission_inlines_proven_small_forks_only() {
        let small = WorkQuantum::constant(1, 5, 0);
        let big = WorkQuantum::constant(40, 50, 0);
        assert!(!admits_parallel(SCHED, &[small, small]));
        assert!(!admits_parallel(SCHED, &[big, small]));
        assert!(admits_parallel(SCHED, &[big, big]));
        assert!(admits_parallel(SCHED, &[small; 7]));
        assert!(!admits_parallel(SCHED, &[small; 6]));
        assert!(admits_parallel(SCHED, &[]));
        let grows = WorkQuantum {
            super_constant: true,
            ..small
        };
        assert!(admits_parallel(SCHED, &[grows, small]));
        assert!(!admits_parallel(ParLowering::SerialInline, &[big, big]));
        assert!(!admits_parallel(ParLowering::SerialInline, &[]));
    }

    #[test]
    fn count_admitted_par_forks_counts_par_fork_and_dag_schedule() {
        use zed_zir::{DagChunkMeta, DagSchedulePlan, IdSpan, JoinMode, Node, RegionId};

        let mut zir = ZirModule::new();
        let pf_nid = zir.nodes.push(Node {
            kind: NodeKind::ParFork {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                branches: IdSpan::EMPTY,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
            region: RegionId(0),
        });
        zir.par_fork_plans.push(ParForkPlan {
            node: pf_nid,
            branch_quanta: vec![WorkQuantum::constant(40, 50, 0); 2],
            guard: None,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        });
        let ds_nid = zir.nodes.push(Node {
            kind: NodeKind::DagSchedule {
                fork_mode: ForkMode::Guarded,
                schedule_idx: 0,
                chunks: IdSpan::EMPTY,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
            region: RegionId(0),
        });
        zir.dag_schedules.push(DagSchedulePlan {
            node: ds_nid,
            fork_mode: ForkMode::Guarded,
            chunks: vec![
                DagChunkMeta {
                    region: RegionId(0),
                    quantum: WorkQuantum::constant(40, 50, 0),
                    heft_rank: 0,
                    lpt_rank: 0,
                    heft_lane: 0,
                    input_sources: vec![],
                    result_count: 0,
                },
                DagChunkMeta {
                    region: RegionId(0),
                    quantum: WorkQuantum::constant(40, 50, 0),
                    heft_rank: 0,
                    lpt_rank: 0,
                    heft_lane: 1,
                    input_sources: vec![],
                    result_count: 0,
                },
            ],
            edges: vec![],
            output_sources: vec![],
        });
        let host = TargetSpec::default();
        assert_eq!(count_admitted_par_forks(&zir, &host), (2, 2));
        assert_eq!(count_admitted_par_forks(&zir, &host.single_core()), (2, 0));
    }
}
