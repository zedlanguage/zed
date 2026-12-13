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

mod crypto;
mod spec;

use thiserror::Error;
use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_zir::{
    DagInputSource, DagSchedulePlan, ForkMode, FuncId, JoinMode, NodeId, NodeKind, ParForkPlan,
    RcPlanError, RegionId, ShareError, ShareRoots, ValueId, VersionRank, ZirError, ZirModule,
    analyze_share, plan_module_rc, validate_dag_acyclic_and_transitive_reduced, validate_module,
    verify_rc_balance, verify_share_plan,
};

use self::crypto::DerivedCryptosafe;
use self::spec::{verify_cancellable_arms, verify_speculative_arms};

/// Independent caller-supplied `@cryptosafe` / `#secret` verification policy
/// enforced even when untrusted attached [`ParForkPlan::cryptosafe`] is `false`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParForkVerifyPolicy {
    /// Functions statically marked `@cryptosafe`.
    pub cryptosafe_funcs: FastHashSet<FuncId>,
    /// Regions statically inside `@cryptosafe` scope.
    pub cryptosafe_regions: FastHashSet<RegionId>,
    /// Values statically tainted `#secret`.
    pub secret_values: FastHashSet<ValueId>,
}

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
    verify_par_fork_module_with_policy(module, share_roots, &ParForkVerifyPolicy::default())
}

/// Independently certifies all five `R7-02b` static invariants on `module`
/// while additionally enforcing caller-supplied `@cryptosafe` / `#secret`
/// scopes independently of self-reported [`ParForkPlan::cryptosafe`] flags.
pub fn verify_par_fork_module_with_policy(
    module: &ZirModule,
    share_roots: &ShareRoots,
    policy: &ParForkVerifyPolicy,
) -> Result<ParForkVerifyReport, ParForkVerifyError> {
    let mut report = ParForkVerifyReport::default();
    let plan_by_node = index_par_fork_plans(module)?;
    let rank_by_val = build_rank_map(module)?;
    let derived_cs = DerivedCryptosafe::compute(module, policy);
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
                    &derived_cs,
                    &mut report,
                )?;
            }
            NodeKind::DagSchedule {
                fork_mode,
                chunks,
                schedule_idx,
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
                    nid,
                    s_idx,
                    fork_mode,
                    chunks,
                    plan,
                    &rank_by_val,
                    &derived_cs,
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

fn build_rank_map(module: &ZirModule) -> Result<DenseMap<ValueId, VersionRank>, ZirError> {
    let mut map = DenseMap::with_capacity(module.ddg_ranks.len());
    for entry in &module.ddg_ranks {
        if module.values.get(entry.value).is_none() {
            return Err(ZirError::ValueOutOfBounds {
                value: entry.value,
                count: module.values.len(),
            });
        }
        map.insert(entry.value, entry.version_rank);
    }
    Ok(map)
}

fn verify_par_fork_node(
    module: &ZirModule,
    nid: NodeId,
    spec: (JoinMode, ForkMode, u32, zed_zir::IdSpan),
    plan: &ParForkPlan,
    derived_cs: &DerivedCryptosafe,
    report: &mut ParForkVerifyReport,
) -> Result<(), ParForkVerifyError> {
    let (join_mode, fork_mode, spec_arm_mask, branches) = spec;
    report.par_fork_count += 1;
    if matches!(fork_mode, ForkMode::Inline) {
        report.inline_fork_count += 1;
    } else {
        report.parallel_fork_count += 1;
    }
    let br_ids = module.par_fork_branches(branches).unwrap_or(&[]);
    let is_cryptosafe = plan.cryptosafe || derived_cs.node_is_cryptosafe(module, nid, br_ids);
    if is_cryptosafe {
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
    } else if fork_mode != ForkMode::Inline {
        verify_cancellable_arms(module, nid, br_ids)?;
    }
    Ok(())
}

fn index_par_fork_plans(
    module: &ZirModule,
) -> Result<DenseMap<NodeId, &ParForkPlan>, ParForkVerifyError> {
    let mut map: DenseMap<NodeId, &ParForkPlan> =
        DenseMap::with_capacity(module.par_fork_plans.len());
    for plan in &module.par_fork_plans {
        if module.nodes.get(plan.node).is_none() {
            return Err(ParForkVerifyError::PlanLinkage {
                node: plan.node,
                reason: "ParForkPlan node out of range",
            });
        }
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

#[expect(
    clippy::too_many_arguments,
    reason = "DagSchedule verification threads module, node id, index, mode, chunks, plan, ranks, cryptosafe analysis, and report"
)]
fn verify_dag_schedule_node(
    module: &ZirModule,
    nid: NodeId,
    schedule_idx: usize,
    fork_mode: ForkMode,
    chunks: zed_zir::IdSpan,
    plan: &DagSchedulePlan,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
    derived_cs: &DerivedCryptosafe,
    report: &mut ParForkVerifyReport,
) -> Result<(), ParForkVerifyError> {
    report.dag_schedule_count += 1;
    if matches!(fork_mode, ForkMode::Inline) {
        report.inline_fork_count += 1;
    } else {
        report.parallel_fork_count += 1;
    }
    let ch_ids = module.dag_schedule_chunks(chunks).unwrap_or(&[]);
    if matches!(fork_mode, ForkMode::Guarded) && derived_cs.node_is_cryptosafe(module, nid, ch_ids)
    {
        return Err(ParForkVerifyError::CryptosafeViolation {
            node: nid,
            reason: "dynamic ForkGuard on DagSchedule forbidden inside @cryptosafe",
        });
    }
    if fork_mode != ForkMode::Inline {
        verify_cancellable_arms(module, nid, ch_ids)?;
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
        if let Some(dst_reg) = module.regions.get(meta.region) {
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
    }
    Ok(())
}
