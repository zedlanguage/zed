//! Policy-guarded SSA lowering and multi-worker parity bridge for
//! [`NodeKind::ParFork`] (`All`, `CancelOnFalse`, `CancelOnTrue`,
//! `SpeculativeSelect`) and [`NodeKind::DagSchedule`] (`R7-02b/par-fork-plan`,
//! `design/05-05 §3.4–§3.5`).
//!
//! Enforces `@cryptosafe` isolation (fail-closed rejection of speculative
//! branches and parallel early-cancel inside `@cryptosafe` scopes) and bridges
//! `R7-00` [`crate::strategy::spec_policy`] directly into SSA emission so
//! disallowed `SpeculativeSelect` nodes cleanly downgrade to sequential
//! `ForkMode::Inline` execution.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicI64, Ordering};

use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecPlan, eval_par_fork_all, eval_par_fork_all_serial,
    eval_par_fork_cancel, eval_speculative_select, execute_dag_parallel, execute_dag_serial,
};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, ParBoolLaneResult, ParBoolOutcome, ParForkOutcome,
    RtParBoolOp, SpecBranchResult, SpecPolicyRuntime,
};
use zed_zir::{ForkMode, JoinMode, NodeId, NodeKind, ParForkPlan, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::SsaVal;
use crate::par_fork::{
    emit_par_fork_or_dag, validate_module_par_fork_policy, validate_speculative_select_for_target,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::strategy::{TargetKind, target_profile};

/// Per-module active `ParFork` lowering policy stored in `LowerExtState`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ParForkPolicyState {
    /// Active compilation target profile used for `SpeculationPolicy` checks.
    pub(crate) target: TargetKind,
    /// When `true` (`--no-speculate`), downgrades `SpeculativeSelect` to sequential inline.
    pub(crate) no_speculate: bool,
}

impl Default for ParForkPolicyState {
    fn default() -> Self {
        Self {
            target: TargetKind::X86_64Avx2,
            no_speculate: false,
        }
    }
}

/// Summary counters returned by [`audit_module_par_forks`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ParForkAuditSummary {
    /// Total `NodeKind::ParFork` nodes audited in the module.
    pub total_par_forks: usize,
    /// Total `NodeKind::DagSchedule` nodes audited in the module.
    pub total_dag_schedules: usize,
    /// `SpeculativeSelect` nodes admitted under `target_profile(target)`.
    pub spec_select_admitted: usize,
    /// `SpeculativeSelect` nodes downgraded to sequential `ForkMode::Inline`.
    pub spec_select_downgraded: usize,
    /// Total coarsened chunks across all `DagSchedule` plans in the module.
    pub dag_chunks_total: usize,
}

/// Verified bit-exact parity report across `worker_counts` (`1`-vs-`2`-vs-`4`)
/// executing real `ParFork` and `DagSchedule` workloads on [`HeartbeatScheduler`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParForkWorkerParityReport {
    /// Worker counts verified (e.g., `[1, 2, 4]`).
    pub worker_counts: Vec<usize>,
    /// Bit-identical sum across `ParFork(JoinMode::All)` lanes.
    pub par_all_values: Vec<i64>,
    /// Bit-identical outcome of `ParFork(JoinMode::CancelOnFalse)` (`&&&`).
    pub cancel_on_false: bool,
    /// Bit-identical outcome of `ParFork(JoinMode::CancelOnTrue)` (`|||`).
    pub cancel_on_true: bool,
    /// Bit-identical selected value from `ParFork(JoinMode::SpeculativeSelect)`.
    pub spec_selected_value: i64,
    /// Bit-identical sink output of coarsened `DagSchedule` diamond execution.
    pub dag_sink_value: i64,
}

fn find_par_fork_plan(zir: &ZirModule, nid: NodeId) -> Option<&ParForkPlan> {
    zir.par_fork_plans.iter().find(|p| p.node == nid)
}

/// Collects every [`RegionId`] reachable inside a `@cryptosafe` function body.
pub(crate) fn collect_cryptosafe_regions(zir: &ZirModule) -> FastHashSet<RegionId> {
    let mut cs_regions = FastHashSet::default();
    for &fid in &zir.cryptosafe_funcs {
        if let Some(fdef) = zir.funcs.get(fid) {
            let mut stack = vec![fdef.body];
            let mut tmp = Vec::new();
            while let Some(rid) = stack.pop() {
                if cs_regions.insert(rid)
                    && let Some(reg) = zir.regions.get(rid)
                {
                    for &nid in &reg.nodes {
                        if let Some(n) = zir.nodes.get(nid) {
                            tmp.clear();
                            crate::ssa_lower_frame::push_child_regions(zir, n.kind, &mut tmp);
                            stack.extend(tmp.iter().copied());
                        }
                    }
                }
            }
        }
    }
    cs_regions
}

fn check_cryptosafe_par_fork(
    nid: NodeId,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    spec_arm_mask: u32,
    in_cryptosafe: bool,
) -> Result<(), CodegenError> {
    if !in_cryptosafe {
        return Ok(());
    }
    match join_mode {
        JoinMode::SpeculativeSelect if fork_mode.is_parallel() || spec_arm_mask != 0 => {
            Err(CodegenError::Backend(format!(
                "@cryptosafe forbids speculative ParFork at node {nid}"
            )))
        }
        JoinMode::CancelOnFalse | JoinMode::CancelOnTrue if fork_mode.is_parallel() => {
            Err(CodegenError::Backend(format!(
                "@cryptosafe forbids parallel early-cancel ParFork at node {nid}"
            )))
        }
        JoinMode::All
        | JoinMode::CancelOnFalse
        | JoinMode::CancelOnTrue
        | JoinMode::SpeculativeSelect => Ok(()),
    }
}

/// Audits every [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] in `zir`
/// against `@cryptosafe` isolation and `R7-00` [`crate::strategy::spec_policy`]
/// in `O(V + E)` time, failing closed on any `@cryptosafe` violation.
pub fn audit_module_par_forks(
    zir: &ZirModule,
    target: TargetKind,
    no_speculate: bool,
) -> Result<ParForkAuditSummary, CodegenError> {
    let mut plan_by_node: FastHashMap<NodeId, &ParForkPlan> = FastHashMap::default();
    for p in &zir.par_fork_plans {
        plan_by_node.insert(p.node, p);
    }
    let cs_regions = collect_cryptosafe_regions(zir);

    let mut summary = ParForkAuditSummary::default();
    for (nid, node) in zir.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::ParFork {
                join_mode,
                fork_mode,
                spec_arm_mask,
                ..
            } => {
                summary.total_par_forks += 1;
                let plan_cs = plan_by_node.get(&nid).is_some_and(|p| p.cryptosafe);
                let in_cs = plan_cs || cs_regions.contains(&node.region);
                check_cryptosafe_par_fork(nid, join_mode, fork_mode, spec_arm_mask, in_cs)?;
            }
            NodeKind::DagSchedule { chunks, .. } => {
                summary.total_dag_schedules += 1;
                summary.dag_chunks_total += chunks.len();
            }
            _ => {}
        }
    }

    for (_, decision) in validate_module_par_fork_policy(zir, target, no_speculate) {
        if decision.downgrade_to_sequential {
            summary.spec_select_downgraded += 1;
        } else {
            summary.spec_select_admitted += 1;
        }
    }
    Ok(summary)
}

/// Policy-guarded SSA lowering wrapper invoked from `ssa_lower::lower_node_kind`
/// for [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`].
///
/// Enforces `@cryptosafe` isolation fail-closed and downgrades any
/// `JoinMode::SpeculativeSelect` rejected by `R7-00` `SpeculationPolicy` to
/// sequential `ForkMode::Inline` before delegating to [`emit_par_fork_or_dag`].
pub(crate) fn emit_guarded_par_fork_or_dag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let effective_kind = match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => {
            let caller_cs = fl
                .mctx
                .ext
                .active_func_id
                .is_some_and(|fid| fl.mctx.zir.is_cryptosafe_func(fid));
            let plan = find_par_fork_plan(fl.mctx.zir, nid);
            let in_cs = caller_cs || plan.is_some_and(|p| p.cryptosafe);
            check_cryptosafe_par_fork(nid, join_mode, fork_mode, spec_arm_mask, in_cs)?;
            if join_mode == JoinMode::SpeculativeSelect
                && fork_mode.is_parallel()
                && let Some(p) = plan
            {
                let policy = fl.mctx.ext.par_fork_policy;
                let profile = target_profile(policy.target);
                let arm_count = fl
                    .mctx
                    .zir
                    .par_fork_branches(branches)
                    .map_or(0, |b| b.len().saturating_sub(1));
                let dec = validate_speculative_select_for_target(
                    &profile,
                    p,
                    spec_arm_mask,
                    arm_count,
                    policy.no_speculate,
                );
                if dec.downgrade_to_sequential {
                    let eff_inputs = if matches!(fork_mode, ForkMode::Guarded) {
                        inputs.get(1..).unwrap_or(&[])
                    } else {
                        inputs
                    };
                    let downgraded = NodeKind::ParFork {
                        join_mode,
                        fork_mode: ForkMode::Inline,
                        spec_arm_mask: 0,
                        branches,
                    };
                    return emit_par_fork_or_dag(fl, nid, downgraded, eff_inputs, outputs);
                }
            }
            kind
        }
        other => other,
    };
    emit_par_fork_or_dag(fl, nid, effective_kind, inputs, outputs)
}

pub(crate) fn par_fork_rt_err(msg: String) -> CodegenError {
    CodegenError::Runtime(msg)
}

pub(crate) fn ensure_par_fork_parity(ok: bool, msg: String) -> Result<(), CodegenError> {
    if ok {
        Ok(())
    } else {
        Err(par_fork_rt_err(msg))
    }
}

fn build_diamond_dag_plan(n_chunks: usize) -> Result<DagExecPlan, CodegenError> {
    let n = n_chunks.max(4);
    let mut ranks = Vec::with_capacity(n);
    let mut edges = Vec::new();
    for i in 0..n {
        ranks.push(((n - i) as u64) * 10);
    }
    let sink = (n - 1) as u32;
    for mid in 1..(n - 1) {
        edges.push((0u32, mid as u32));
        edges.push((mid as u32, sink));
    }
    match DagExecPlan::new(n, ranks, &edges, vec![n - 1]) {
        Ok(plan) => Ok(plan),
        Err(err) => Err(par_fork_rt_err(err.to_string())),
    }
}

fn eval_dag_serial_ref(plan: &DagExecPlan) -> Result<i64, CodegenError> {
    let n = plan.chunk_count();
    let mut vals = vec![0i64; n];
    let res = execute_dag_serial(
        plan,
        |cid| {
            let pred_sum: i64 = plan.predecessors(cid).iter().map(|&p| vals[p]).sum();
            vals[cid] = pred_sum + ((cid as i64) + 1) * 11;
            DagChunkOutcome::<u32>::Ok
        },
        |_| {},
    );
    ensure_par_fork_parity(res.is_ok(), "serial dag failed".to_owned())?;
    Ok(vals[n - 1])
}

struct SpecAndDagOutcome {
    spec_out: ParForkOutcome<i64, u32>,
    sink: Vec<u32>,
    got_dag: i64,
}

#[derive(Clone, Copy)]
struct ExpectedWorkerParity<'a> {
    all: &'a [i64],
    and_res: bool,
    or_res: bool,
    spec: i64,
    dag: i64,
}

fn run_worker_spec_and_dag(
    sched: &HeartbeatScheduler,
    dag_plan: &DagExecPlan,
    exp_spec: i64,
    workers: usize,
) -> Result<SpecAndDagOutcome, CodegenError> {
    let mut sink = Vec::new();
    let pol = SpecPolicyRuntime {
        no_speculate: false,
        spec_mem_headroom_pct: 25,
        spec_arm_mask: 0b11,
        ..SpecPolicyRuntime::default()
    };
    let (spec_out, _) = eval_speculative_select(
        2,
        pol,
        sched,
        None,
        |_| SpecBranchResult::Ok(0usize),
        |arm, _, tx| {
            tx.record(arm as u32);
            if arm == 0 {
                SpecBranchResult::<i64, u32>::Ok(exp_spec)
            } else {
                SpecBranchResult::Err(99)
            }
        },
        &mut sink,
    );
    let n = dag_plan.chunk_count();
    let slots: Vec<AtomicI64> = (0..n).map(|_| AtomicI64::new(0)).collect();
    let dag_res = execute_dag_parallel(
        dag_plan,
        sched,
        None,
        |cid, _| {
            let pred_sum: i64 = dag_plan
                .predecessors(cid)
                .iter()
                .map(|&p| slots[p].load(Ordering::Acquire))
                .sum();
            slots[cid].store(pred_sum + ((cid as i64) + 1) * 11, Ordering::Release);
            DagChunkOutcome::<u32>::Ok
        },
        |_| {},
    );
    let got_dag = slots[n - 1].load(Ordering::Acquire);
    ensure_par_fork_parity(dag_res.is_ok(), format!("parallel dag ({workers}w) failed"))?;
    Ok(SpecAndDagOutcome {
        spec_out,
        sink,
        got_dag,
    })
}

fn run_worker_parity_round(
    workers: usize,
    branch_count: usize,
    cancel_idx: usize,
    expected: ExpectedWorkerParity<'_>,
    dag_plan: &DagExecPlan,
) -> Result<(), CodegenError> {
    if workers == 0 {
        return Err(CodegenError::Backend(
            "worker count must be >= 1".to_owned(),
        ));
    }
    let Ok(sched) = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1)) else {
        return Err(par_fork_rt_err(format!(
            "scheduler init failed ({workers}w)"
        )));
    };
    let got_all = eval_par_fork_all(branch_count, &sched, None, |i, _, _| {
        SpecBranchResult::<i64, u32>::Ok(((i as i64) + 1) * 17 + 3)
    });
    let got_and = eval_par_fork_cancel(RtParBoolOp::And, branch_count, Some(&sched), |i, _| {
        ParBoolLaneResult::<u32>::Bool(i != cancel_idx)
    });
    let got_or = eval_par_fork_cancel(RtParBoolOp::Or, branch_count, Some(&sched), |i, _| {
        ParBoolLaneResult::<u32>::Bool(i == cancel_idx)
    });
    let spec_dag = run_worker_spec_and_dag(&sched, dag_plan, expected.spec, workers);
    sched.shutdown();
    let SpecAndDagOutcome {
        spec_out,
        sink,
        got_dag,
    } = spec_dag?;
    ensure_par_fork_parity(
        got_all == ParForkOutcome::Values(expected.all.to_vec()),
        format!("ParFork::All diverged at {workers} workers"),
    )?;
    ensure_par_fork_parity(
        got_and == ParBoolOutcome::Bool(expected.and_res)
            && got_or == ParBoolOutcome::Bool(expected.or_res),
        format!("ParFork cancel diverged at {workers} workers"),
    )?;
    ensure_par_fork_parity(
        spec_out
            == (ParForkOutcome::Selected {
                arm_idx: 0,
                value: expected.spec,
            })
            && sink.as_slice() == [0u32],
        format!("SpeculativeSelect diverged at {workers} workers"),
    )?;
    ensure_par_fork_parity(
        got_dag == expected.dag,
        format!(
            "DagSchedule diverged at {workers} workers: {got_dag} != {}",
            expected.dag
        ),
    )?;
    Ok(())
}

/// Executes real `ParFork` (`All`, `CancelOnFalse`, `CancelOnTrue`,
/// `SpeculativeSelect`) and coarsened `DagSchedule` workloads across every
/// worker count in `worker_counts` via [`HeartbeatScheduler`] + `CancelGroup`,
/// asserting bit-exact parity against serial reference execution.
pub fn verify_par_fork_worker_parity(
    worker_counts: &[usize],
    branch_count: usize,
    cancel_idx: usize,
) -> Result<ParForkWorkerParityReport, CodegenError> {
    if worker_counts.is_empty() || branch_count < 2 {
        return Err(CodegenError::Backend(
            "worker parity check requires >= 1 worker count and >= 2 branches".to_owned(),
        ));
    }
    let ser_all = eval_par_fork_all_serial(branch_count, |i| {
        SpecBranchResult::<i64, u32>::Ok(((i as i64) + 1) * 17 + 3)
    });
    let expected_all = match ser_all {
        ParForkOutcome::Values(v) => v,
        other => {
            return Err(CodegenError::Runtime(format!(
                "unexpected serial ParFork::All outcome: {other:?}"
            )));
        }
    };
    let dag_plan = build_diamond_dag_plan(branch_count.max(4))?;
    let expected_dag = eval_dag_serial_ref(&dag_plan)?;
    let expected_and = cancel_idx >= branch_count;
    let expected_or = cancel_idx < branch_count;
    let expected_spec = 4242i64;
    let expected = ExpectedWorkerParity {
        all: expected_all.as_slice(),
        and_res: expected_and,
        or_res: expected_or,
        spec: expected_spec,
        dag: expected_dag,
    };
    for &workers in worker_counts {
        run_worker_parity_round(workers, branch_count, cancel_idx, expected, &dag_plan)?;
    }

    Ok(ParForkWorkerParityReport {
        worker_counts: worker_counts.to_vec(),
        par_all_values: expected_all,
        cancel_on_false: expected_and,
        cancel_on_true: expected_or,
        spec_selected_value: expected_spec,
        dag_sink_value: expected_dag,
    })
}

#[cfg(test)]
#[path = "ssa_par_fork_tests.rs"]
mod tests;
