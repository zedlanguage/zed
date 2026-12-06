//! Independent static certification verifier for [`NodeKind::ParFork`] and
//! [`NodeKind::DagSchedule`] (`R7-02b/par-fork-plan`, `design/05-05 §3.4–§3.5`).
//!
//! Independently certifies all five invariants over a `ZirModule` without
//! depending on `zed-opt`, `zed-codegen`, or `zed-rt`:
//! 1. Structural, arity, acyclicity, and transitive-reduction soundness (`validate_module`).
//! 2. `SharePlan` soundness (`ForkMode::Inline` keeps non-atomic `Local` RC unless
//!    shared externally; `Always`/`Guarded` enforces `MaybeShared` on crossings).
//! 3. Perceus RC balance (`plan_module_rc` + `verify_rc_balance`).
//! 4. `TraceOrderCert`-aligned acyclic `VersionRank` inter-chunk order preservation
//!    and HEFT rank monotonicity across every `DagSchedule` edge.
//! 5. `@cryptosafe` safety and speculative-arm effect/trap soundness.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, DagInputSource, DagSchedulePlan, ForkMode, FuncId, JoinMode, NodeId, NodeKind,
    ParForkPlan, PortOp, PrimOp, RcPlanError, RegionId, ShareError, ShareRoots, ValueId,
    VersionRank, ZirError, ZirModule, analyze_share, plan_module_rc,
    validate_dag_acyclic_and_transitive_reduced, validate_module, verify_rc_balance,
    verify_share_plan,
};

/// Typed failure returned by [`verify_par_fork_module`].
#[derive(Debug, Error)]
pub enum ParForkVerifyError {
    /// Structural, arity, or attached-plan validation failed in `zed-zir`.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] ZirError),
    /// Static `SharePlan` analysis or verification failed.
    #[error("share plan verification failed: {0}")]
    InvalidSharePlan(#[from] ShareError),
    /// Perceus RC planning or balance verification failed.
    #[error("RC balance verification failed: {0}")]
    InvalidRcPlan(#[from] RcPlanError),
    /// A `NodeKind::ParFork` node is missing a matching [`ParForkPlan`] or has duplicates.
    #[error("ParFork node {node:?} plan linkage invalid: {reason}")]
    PlanLinkage {
        /// Offending `ParFork` node.
        node: NodeId,
        /// Human-readable cause.
        reason: &'static str,
    },
    /// `@cryptosafe` invariant violated (speculation, secret guard, or early-cancel).
    #[error("cryptosafe violation at node {node:?}: {reason}")]
    CryptosafeViolation {
        /// Offending `ParFork` node.
        node: NodeId,
        /// Human-readable cause.
        reason: &'static str,
    },
    /// Speculative arm contains an unsafe effect, unbounded loop, or guard-dependent trap.
    #[error(
        "speculative arm violation at node {node:?} branch {branch:?} inner {inner:?}: {reason}"
    )]
    SpeculativeArmViolation {
        /// Enclosing `SpeculativeSelect` node.
        node: NodeId,
        /// Offending speculative arm region.
        branch: RegionId,
        /// Offending inner node.
        inner: NodeId,
        /// Human-readable cause.
        reason: &'static str,
    },
    /// `DagSchedule` violates acyclicity, transitive reduction, `VersionRank`, or HEFT order.
    #[error("DagSchedule {schedule_idx} order violation: {reason}")]
    DagOrderViolation {
        /// Index in `ZirModule::dag_schedules`.
        schedule_idx: usize,
        /// Human-readable cause.
        reason: &'static str,
    },
}

/// Summary metrics emitted when [`verify_par_fork_module`] certifies a module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParForkVerifyReport {
    /// Total `NodeKind::ParFork` nodes certified.
    pub par_fork_count: usize,
    /// Total `NodeKind::DagSchedule` nodes certified.
    pub dag_schedule_count: usize,
    /// `ParFork` + `DagSchedule` nodes executing strictly inline (`ForkMode::Inline`).
    pub inline_fork_count: usize,
    /// `ParFork` + `DagSchedule` nodes admitted for parallel execution (`Always`/`Guarded`).
    pub parallel_fork_count: usize,
    /// `SpeculativeSelect` nodes certified.
    pub speculative_select_count: usize,
    /// Total DAG chunks certified across all `DagSchedule` nodes.
    pub dag_chunks_verified: usize,
    /// Total transitive-reduced inter-chunk edges certified.
    pub dag_edges_verified: usize,
    /// Total `SharePromote` sites certified by `verify_share_plan`.
    pub share_promotions: usize,
    /// Total Perceus RC ops certified by `verify_rc_balance`.
    pub rc_ops_verified: usize,
}

/// Independently certifies all five `R7-02b` static invariants on `module`.
pub fn verify_par_fork_module(
    module: &ZirModule,
    share_roots: &ShareRoots,
) -> Result<ParForkVerifyReport, ParForkVerifyError> {
    let mut report = ParForkVerifyReport::default();
    let plan_by_node = index_par_fork_plans(module)?;
    let rank_by_val = build_rank_map(module);
    for (nid, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::ParFork {
                join_mode,
                fork_mode,
                spec_arm_mask,
                branches,
            } => {
                let Some(&plan) = plan_by_node.get(nid) else {
                    return Err(ParForkVerifyError::PlanLinkage {
                        node: nid,
                        reason: "ParFork node missing attached ParForkPlan",
                    });
                };
                verify_par_fork_node(
                    module,
                    nid,
                    (join_mode, fork_mode, spec_arm_mask, branches),
                    plan,
                    &mut report,
                )?;
            }
            NodeKind::DagSchedule {
                fork_mode,
                schedule_idx,
                ..
            } => {
                let s_idx = schedule_idx as usize;
                let Some(plan) = module.dag_schedule_plan(schedule_idx) else {
                    return Err(ParForkVerifyError::DagOrderViolation {
                        schedule_idx: s_idx,
                        reason: "schedule_idx out of bounds",
                    });
                };
                verify_dag_schedule_node(
                    module,
                    s_idx,
                    fork_mode,
                    plan,
                    &rank_by_val,
                    &mut report,
                )?;
            }
            _ => {}
        }
    }
    validate_module(module)?;
    let share_plan = analyze_share(module, share_roots)?;
    verify_share_plan(module, share_roots, &share_plan)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    report.share_promotions = share_plan.promote_to_atomic.len();
    report.rc_ops_verified = rc_plan
        .node_ops
        .iter()
        .map(|(_, ops)| ops.pre.len() + ops.post.len())
        .sum();
    Ok(report)
}

fn build_rank_map(module: &ZirModule) -> DenseMap<ValueId, VersionRank> {
    let mut map = DenseMap::with_capacity(module.ddg_ranks.len());
    for entry in &module.ddg_ranks {
        map.insert(entry.value, entry.version_rank);
    }
    map
}

fn verify_par_fork_node(
    module: &ZirModule,
    nid: NodeId,
    spec: (JoinMode, ForkMode, u32, zed_zir::IdSpan),
    plan: &ParForkPlan,
    report: &mut ParForkVerifyReport,
) -> Result<(), ParForkVerifyError> {
    let (join_mode, fork_mode, spec_arm_mask, branches) = spec;
    report.par_fork_count += 1;
    if matches!(fork_mode, ForkMode::Inline) {
        report.inline_fork_count += 1;
    } else {
        report.parallel_fork_count += 1;
    }
    if plan.cryptosafe {
        if matches!(join_mode, JoinMode::SpeculativeSelect) {
            return Err(ParForkVerifyError::CryptosafeViolation {
                node: nid,
                reason: "SpeculativeSelect forbidden inside @cryptosafe",
            });
        }
        if matches!(fork_mode, ForkMode::Guarded) || plan.guard.is_some() {
            return Err(ParForkVerifyError::CryptosafeViolation {
                node: nid,
                reason: "dynamic ForkGuard forbidden inside @cryptosafe",
            });
        }
        if matches!(join_mode, JoinMode::CancelOnFalse | JoinMode::CancelOnTrue)
            && !matches!(fork_mode, ForkMode::Inline)
        {
            return Err(ParForkVerifyError::CryptosafeViolation {
                node: nid,
                reason: "parallel short-circuit cancellation forbidden inside @cryptosafe",
            });
        }
    }
    if matches!(join_mode, JoinMode::SpeculativeSelect) {
        report.speculative_select_count += 1;
        verify_speculative_arms(module, nid, spec_arm_mask, branches)?;
    }
    Ok(())
}

enum SpecFrame {
    Region(RegionId),
    EnterFunc(FuncId, NodeId),
    LeaveFunc(FuncId),
}

fn verify_speculative_arms(
    module: &ZirModule,
    nid: NodeId,
    spec_arm_mask: u32,
    branches: zed_zir::IdSpan,
) -> Result<(), ParForkVerifyError> {
    let br_ids = module.par_fork_branches(branches).unwrap_or(&[]);
    let mut stack: Vec<SpecFrame> = Vec::new();
    let mut colors: FastHashMap<FuncId, u8> = FastHashMap::default();
    for (arm_idx, &br_id) in br_ids.iter().skip(1).enumerate() {
        if arm_idx >= 32 || (spec_arm_mask & (1u32 << arm_idx)) == 0 {
            continue;
        }
        stack.clear();
        colors.clear();
        stack.push(SpecFrame::Region(br_id));
        while let Some(frame) = stack.pop() {
            match frame {
                SpecFrame::LeaveFunc(fid) => {
                    colors.insert(fid, 2);
                }
                SpecFrame::EnterFunc(fid, call_nid) => match colors.get(&fid).copied().unwrap_or(0)
                {
                    1 => {
                        return Err(spec_arm_err(
                            nid,
                            br_id,
                            call_nid,
                            "recursive call cycle forbidden in speculative arm",
                        ));
                    }
                    2 => {}
                    _ => {
                        let Some(f) = module.funcs.get(fid) else {
                            return Err(spec_arm_err(
                                nid,
                                br_id,
                                call_nid,
                                "missing direct callee in speculative arm",
                            ));
                        };
                        colors.insert(fid, 1);
                        stack.push(SpecFrame::LeaveFunc(fid));
                        stack.push(SpecFrame::Region(f.body));
                    }
                },
                SpecFrame::Region(rid) => {
                    let Some(reg) = module.regions.get(rid) else {
                        continue;
                    };
                    for &inner_id in &reg.nodes {
                        let Some(inner) = module.nodes.get(inner_id) else {
                            continue;
                        };
                        check_speculative_inner_node(
                            module, nid, br_id, inner_id, inner.kind, &mut stack,
                        )?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn index_par_fork_plans(
    module: &ZirModule,
) -> Result<DenseMap<NodeId, &ParForkPlan>, ParForkVerifyError> {
    let mut map: DenseMap<NodeId, &ParForkPlan> =
        DenseMap::with_capacity(module.par_fork_plans.len());
    for plan in &module.par_fork_plans {
        if map.get(plan.node).is_some() {
            return Err(ParForkVerifyError::PlanLinkage {
                node: plan.node,
                reason: "duplicate ParForkPlan for same NodeId",
            });
        }
        map.insert(plan.node, plan);
    }
    Ok(map)
}

fn spec_arm_err(
    node: NodeId,
    branch: RegionId,
    inner: NodeId,
    reason: &'static str,
) -> ParForkVerifyError {
    ParForkVerifyError::SpeculativeArmViolation {
        node,
        branch,
        inner,
        reason,
    }
}

fn check_speculative_inner_node(
    module: &ZirModule,
    fork_nid: NodeId,
    arm_br: RegionId,
    inner_id: NodeId,
    kind: NodeKind,
    stack: &mut Vec<SpecFrame>,
) -> Result<(), ParForkVerifyError> {
    let err = |reason| spec_arm_err(fork_nid, arm_br, inner_id, reason);
    match kind {
        NodeKind::PortCall { op, .. } => Err(err(if matches!(op, PortOp::Read) {
            "order-dependent port read forbidden in speculative arm"
        } else {
            "unbuffered observable port write forbidden in speculative arm"
        })),
        NodeKind::Theta { .. } => Err(err("unbounded Theta loop forbidden in speculative arm")),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => Err(err("indirect call forbidden in speculative arm")),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            stack.push(SpecFrame::EnterFunc(fid, inner_id));
            Ok(())
        }
        NodeKind::Prim(PrimOp::Div | PrimOp::Mod) => {
            let divisor_safe = module
                .node_inputs(inner_id)
                .and_then(|ins| ins.get(1).copied())
                .is_some_and(|d| crate::domain_fact::proved_nonzero_int_value(module, d).is_some());
            if !divisor_safe {
                return Err(err(
                    "partial div/mod requires guard-independent non-zero divisor proof",
                ));
            }
            Ok(())
        }
        NodeKind::Prim(PrimOp::ArrayGet) => Err(err(
            "unchecked ArrayGet requires guard-independent bounds proof",
        )),
        NodeKind::Gamma { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::ElseHandle { .. }
        | NodeKind::Lambda { .. } => {
            push_nested_spec_regions(module, kind, stack);
            Ok(())
        }
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } | NodeKind::Return => {
            Ok(())
        }
    }
}

fn push_nested_spec_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<SpecFrame>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push(SpecFrame::Region(br));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(SpecFrame::Region(body));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(SpecFrame::Region(arm.handler));
            }
            if let Some(def) = default_arm {
                stack.push(SpecFrame::Region(def));
            }
        }
        NodeKind::Lambda { body, .. } => stack.push(SpecFrame::Region(body)),
        _ => {}
    }
}

fn verify_dag_schedule_node(
    module: &ZirModule,
    schedule_idx: usize,
    fork_mode: ForkMode,
    plan: &DagSchedulePlan,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
    report: &mut ParForkVerifyReport,
) -> Result<(), ParForkVerifyError> {
    report.dag_schedule_count += 1;
    if matches!(fork_mode, ForkMode::Inline) {
        report.inline_fork_count += 1;
    } else {
        report.parallel_fork_count += 1;
    }
    let n = plan.chunks.len();
    let _reach = validate_dag_acyclic_and_transitive_reduced(schedule_idx, n, &plan.edges)?;
    for &edge in &plan.edges {
        let u = edge.from_chunk as usize;
        let v = edge.to_chunk as usize;
        if plan.chunks[u].heft_rank < plan.chunks[v].heft_rank {
            return Err(ParForkVerifyError::DagOrderViolation {
                schedule_idx,
                reason: "HEFT upward rank must be non-increasing along every directed edge",
            });
        }
    }
    if !rank_by_val.is_empty() {
        verify_dag_trace_order(module, schedule_idx, plan, rank_by_val)?;
    }
    report.dag_chunks_verified += n;
    report.dag_edges_verified += plan.edges.len();
    Ok(())
}

fn verify_dag_trace_order(
    module: &ZirModule,
    schedule_idx: usize,
    plan: &DagSchedulePlan,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ParForkVerifyError> {
    for meta in &plan.chunks {
        let Some(dst_reg) = module.regions.get(meta.region) else {
            continue;
        };
        for (&src, &dst_param) in meta.input_sources.iter().zip(&dst_reg.params) {
            if let DagInputSource::ChunkOutput { chunk, result_idx } = src
                && let Some(&dr) = rank_by_val.get(dst_param)
            {
                let Some(sr) = plan
                    .chunks
                    .get(chunk as usize)
                    .and_then(|c| module.regions.get(c.region))
                    .and_then(|r| r.results.get(result_idx as usize))
                    .and_then(|&v| rank_by_val.get(v))
                    .copied()
                else {
                    return Err(ParForkVerifyError::DagOrderViolation {
                        schedule_idx,
                        reason: "ranked chunk input missing ranked producer VersionRank",
                    });
                };
                if !sr.strictly_precedes(dr) {
                    return Err(ParForkVerifyError::DagOrderViolation {
                        schedule_idx,
                        reason: "inter-chunk edge violates acyclic VersionRank trace order",
                    });
                }
            }
        }
    }
    Ok(())
}
