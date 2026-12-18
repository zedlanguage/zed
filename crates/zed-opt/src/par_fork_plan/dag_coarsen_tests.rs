//! Unit tests covering DAG coarsening error paths, vertical chain merges, and HEFT fork modes.

#![forbid(unsafe_code)]

use zed_zir::{ForkMode, WorkQuantum};

use super::super::ForkPlanError;
use super::{DagTaskGraph, DagTaskNode, coarsen_and_schedule_dag};

fn mk_task(id: u32, lb: u32, ub: u32) -> DagTaskNode {
    DagTaskNode {
        id,
        quantum: WorkQuantum {
            work_lb_us: lb,
            work_ub_us: ub,
            depth_ub_us: ub,
            alloc_bytes_ub: 0,
            super_constant: false,
        },
        comm_cost_us: 1,
    }
}

#[test]
fn dag_coarsen_rejects_self_loop_and_oob_edge() {
    let self_loop = DagTaskGraph {
        tasks: vec![mk_task(0, 10, 10)],
        edges: vec![(0, 0)],
    };
    assert!(matches!(
        coarsen_and_schedule_dag(&self_loop, 16, 4, 64),
        Err(ForkPlanError::InvalidDagInput(_))
    ));
    let oob = DagTaskGraph {
        tasks: vec![mk_task(0, 10, 10)],
        edges: vec![(0, 5)],
    };
    assert!(matches!(
        coarsen_and_schedule_dag(&oob, 16, 4, 64),
        Err(ForkPlanError::InvalidDagInput(_))
    ));
}

#[test]
fn dag_coarsen_vertical_chain_merges_and_stays_inline() {
    let tiny_chain = DagTaskGraph {
        tasks: vec![mk_task(0, 2, 2), mk_task(1, 2, 2)],
        edges: vec![(0, 1)],
    };
    let sched = coarsen_and_schedule_dag(&tiny_chain, 16, 4, 64);
    assert!(matches!(
        sched,
        Ok(ref s) if s.chunks.len() == 1 && s.fork_mode == ForkMode::Inline
    ));
}

#[test]
fn dag_coarsen_heavy_serial_chain_stays_inline_single_lane() {
    let heavy_chain = DagTaskGraph {
        tasks: vec![mk_task(0, 200, 200), mk_task(1, 200, 200)],
        edges: vec![(0, 1)],
    };
    let sched = coarsen_and_schedule_dag(&heavy_chain, 16, 4, 64);
    assert!(matches!(
        sched,
        Ok(ref s) if s.chunks.len() == 2 && s.fork_mode == ForkMode::Inline
    ));
}

#[test]
fn dag_coarsen_uncertain_parallel_branches_select_guarded() {
    let parallel_guarded = DagTaskGraph {
        tasks: vec![mk_task(0, 1, 200), mk_task(1, 1, 200)],
        edges: vec![],
    };
    let sched = coarsen_and_schedule_dag(&parallel_guarded, 16, 4, 64);
    assert!(matches!(
        sched,
        Ok(ref s) if s.fork_mode == ForkMode::Guarded
    ));
}

#[test]
fn dag_coarsen_single_worker_and_chunk_cap_compression() {
    let two_par = DagTaskGraph {
        tasks: vec![mk_task(0, 100, 100), mk_task(1, 100, 100)],
        edges: vec![],
    };
    let single_lane = coarsen_and_schedule_dag(&two_par, 16, 1, 64);
    assert!(matches!(
        single_lane,
        Ok(ref s) if s.chunks.len() == 2 && s.fork_mode == ForkMode::Inline
    ));

    let six_par = DagTaskGraph {
        tasks: (0..6).map(|i| mk_task(i, 40, 40)).collect(),
        edges: vec![],
    };
    let capped = coarsen_and_schedule_dag(&six_par, 16, 4, 2);
    assert!(matches!(
        capped,
        Ok(ref s) if s.chunks.len() == 2 && s.fork_mode == ForkMode::Always
    ));

    let two_tiny_siblings = DagTaskGraph {
        tasks: vec![mk_task(0, 3, 3), mk_task(1, 3, 3)],
        edges: vec![],
    };
    let merged = coarsen_and_schedule_dag(&two_tiny_siblings, 16, 4, 64);
    assert!(matches!(
        merged,
        Ok(ref s) if s.chunks.len() == 1 && s.fork_mode == ForkMode::Inline
    ));
}
