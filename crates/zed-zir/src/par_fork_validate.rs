//! Fail-closed structural, arity, acyclicity, reachability, and transitive-reduction
//! validation for [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`]
//! (`R7-02b/par-fork-plan`, `design/05-05 §3.5`).

#![forbid(unsafe_code)]

use zed_ds::{BitSet, DenseMap, Id};

use crate::ddg_rank::VersionRank;
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::par_fork::{
    DagInputSource, DagSchedulePlan, ForkMode, JoinMode, ParForkPlan, WorkQuantum,
};
use crate::par_fork_io::{
    MAX_TRANSITIVE_REDUCE_CHUNKS, bitset_has, check_dag_version_rank_order, plan_err,
    validate_dag_acyclic_and_transitive_reduced,
};

/// Dispatches arity validation for [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`].
pub(crate) fn check_par_fork_or_dag_arity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => check_par_fork_arity(
            module,
            rid,
            nid,
            (join_mode, fork_mode, spec_arm_mask, branches),
            inputs,
            outputs,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => check_dag_schedule_arity(
            module,
            rid,
            nid,
            (fork_mode, chunks, schedule_idx),
            inputs,
            outputs,
        ),
        _ => Ok(()),
    }
}

/// Validates arities, guard presence, arm mask, and branch regions of [`NodeKind::ParFork`].
pub(crate) fn check_par_fork_arity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    spec: (JoinMode, ForkMode, u32, IdSpan),
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let (join_mode, fork_mode, spec_arm_mask, branches) = spec;
    let br_ids = module
        .par_fork_branches(branches)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        })?;
    let min_branches = match join_mode {
        JoinMode::SpeculativeSelect => 3,
        JoinMode::All | JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => 2,
    };
    if br_ids.len() < min_branches {
        return Err(ZirError::RegionArityMismatch {
            region: rid,
            role: "par-fork branches",
            expected: min_branches,
            got: br_ids.len(),
        });
    }
    let expected_outs = match join_mode {
        JoinMode::All => br_ids.len(),
        JoinMode::CancelOnFalse | JoinMode::CancelOnTrue | JoinMode::SpeculativeSelect => 1,
    };
    if outputs.len() != expected_outs {
        return Err(ZirError::OutputArityMismatch {
            region: rid,
            node: nid,
            expected: expected_outs,
            got: outputs.len(),
        });
    }
    let has_guard = matches!(fork_mode, ForkMode::Guarded);
    if has_guard && inputs.is_empty() {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected: 1,
            got: 0,
        });
    }
    if has_guard
        && !matches!(
            module.edge_facts[inputs[0].index()].ty,
            ZirType::Bool | ZirType::Unknown
        )
    {
        return Err(ZirError::InvalidEdgeFact {
            value: inputs[0],
            reason: "ParFork Guarded fork predicate must be Bool",
        });
    }
    check_spec_arm_mask(rid, join_mode, br_ids.len(), spec_arm_mask)?;
    check_par_fork_branches(module, br_ids, inputs.len() - usize::from(has_guard))
}

fn check_par_fork_branches(
    module: &ZirModule,
    br_ids: &[RegionId],
    fwd_len: usize,
) -> Result<(), ZirError> {
    for &br_id in br_ids {
        let br = module
            .regions
            .get(br_id)
            .ok_or(ZirError::RegionOutOfBounds {
                region: br_id,
                count: module.regions.len(),
            })?;
        if br.params.len() != fwd_len {
            return Err(ZirError::RegionArityMismatch {
                region: br_id,
                role: "par-fork branch params",
                expected: fwd_len,
                got: br.params.len(),
            });
        }
        if br.results.len() != 1 {
            return Err(ZirError::RegionArityMismatch {
                region: br_id,
                role: "par-fork branch results",
                expected: 1,
                got: br.results.len(),
            });
        }
    }
    Ok(())
}

fn check_spec_arm_mask(
    rid: RegionId,
    join_mode: JoinMode,
    branch_len: usize,
    spec_arm_mask: u32,
) -> Result<(), ZirError> {
    if !matches!(join_mode, JoinMode::SpeculativeSelect) {
        if spec_arm_mask != 0 {
            return Err(ZirError::RegionArityMismatch {
                region: rid,
                role: "non-speculative par-fork mask must be zero",
                expected: 0,
                got: spec_arm_mask as usize,
            });
        }
        return Ok(());
    }
    let arm_count = branch_len.saturating_sub(1);
    let allowed_mask = if arm_count >= 32 {
        u32::MAX
    } else {
        (1u32 << arm_count) - 1
    };
    if (spec_arm_mask & !allowed_mask) != 0 {
        return Err(ZirError::RegionArityMismatch {
            region: rid,
            role: "speculative arm mask bits exceed arm count",
            expected: arm_count,
            got: (32 - spec_arm_mask.leading_zeros()) as usize,
        });
    }
    Ok(())
}

/// Validates arities and chunk-plan linkage for one [`NodeKind::DagSchedule`] node.
pub(crate) fn check_dag_schedule_arity(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    spec: (ForkMode, IdSpan, u32),
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let (fork_mode, chunks, schedule_idx) = spec;
    let ch_ids = module
        .dag_schedule_chunks(chunks)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: chunks.start,
            len: chunks.len,
            pool_len: module.region_pool.len(),
        })?;
    if ch_ids.len() < 2 || ch_ids.len() > MAX_TRANSITIVE_REDUCE_CHUNKS {
        return Err(ZirError::RegionArityMismatch {
            region: rid,
            role: "dag-schedule chunks",
            expected: 2,
            got: ch_ids.len(),
        });
    }
    let has_guard = matches!(fork_mode, ForkMode::Guarded);
    if has_guard && inputs.is_empty() {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected: 1,
            got: 0,
        });
    }
    if has_guard
        && !matches!(
            module.edge_facts[inputs[0].index()].ty,
            ZirType::Bool | ZirType::Unknown
        )
    {
        return Err(ZirError::InvalidEdgeFact {
            value: inputs[0],
            reason: "DagSchedule Guarded fork predicate must be Bool",
        });
    }
    let plan =
        module
            .dag_schedule_plan(schedule_idx)
            .ok_or_else(|| ZirError::InvalidAttachedPlan {
                kind: "dag_schedule",
                index: schedule_idx as usize,
                detail: "schedule_idx out of bounds".to_owned(),
            })?;
    if plan.node != nid || plan.fork_mode != fork_mode || plan.chunks.len() != ch_ids.len() {
        return Err(ZirError::InvalidAttachedPlan {
            kind: "dag_schedule",
            index: schedule_idx as usize,
            detail: "DagSchedule node/mode/chunk count mismatch with plan".to_owned(),
        });
    }
    if plan.output_sources.len() != outputs.len() {
        return Err(ZirError::OutputArityMismatch {
            region: rid,
            node: nid,
            expected: plan.output_sources.len(),
            got: outputs.len(),
        });
    }
    let outer_len = inputs.len() - usize::from(has_guard);
    validate_dag_schedule_plan(module, schedule_idx as usize, plan, ch_ids, outer_len)
}

/// Validates all attached [`ParForkPlan`] and [`DagSchedulePlan`] entries in `module`,
/// enforcing 1-to-1 completeness between `NodeKind::ParFork` nodes and `par_fork_plans`.
pub(crate) fn check_par_fork_and_dag_plans(
    module: &ZirModule,
    rank_by_val: &DenseMap<ValueId, VersionRank>,
) -> Result<(), ZirError> {
    let mut plan_seen = BitSet::with_capacity(module.nodes.len());
    for (index, plan) in module.par_fork_plans.iter().enumerate() {
        validate_par_fork_plan(module, index, plan)?;
        if !plan_seen.insert(plan.node.index()) {
            return Err(plan_err(
                "par_fork_plan",
                index,
                "duplicate ParForkPlan for same ParFork node",
            ));
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::ParFork { .. }) && !plan_seen.contains(nid.index()) {
            return Err(plan_err(
                "par_fork_plan",
                nid.index(),
                "ParFork node missing attached ParForkPlan",
            ));
        }
    }
    for (index, plan) in module.dag_schedules.iter().enumerate() {
        let Some(node) = module.nodes.get(plan.node) else {
            return Err(plan_err("dag_schedule", index, "plan node out of bounds"));
        };
        if !matches!(
            node.kind,
            NodeKind::DagSchedule { schedule_idx, .. } if schedule_idx as usize == index
        ) {
            return Err(plan_err(
                "dag_schedule",
                index,
                "plan node is not matching DagSchedule",
            ));
        }
        check_dag_version_rank_order(module, plan, rank_by_val)?;
    }
    Ok(())
}

fn validate_quantum(kind: &'static str, index: usize, q: WorkQuantum) -> Result<(), ZirError> {
    if q.work_ub_us < q.work_lb_us {
        return Err(plan_err(kind, index, "work_ub_us < work_lb_us"));
    }
    Ok(())
}

fn validate_par_fork_plan(
    module: &ZirModule,
    index: usize,
    plan: &ParForkPlan,
) -> Result<(), ZirError> {
    let Some(node) = module.nodes.get(plan.node) else {
        return Err(plan_err("par_fork_plan", index, "plan node out of bounds"));
    };
    let NodeKind::ParFork {
        join_mode,
        fork_mode,
        spec_arm_mask,
        branches,
    } = node.kind
    else {
        return Err(plan_err(
            "par_fork_plan",
            index,
            "target node is not ParFork",
        ));
    };
    if plan.branch_quanta.len() != branches.len() {
        return Err(plan_err(
            "par_fork_plan",
            index,
            "branch_quanta length mismatch",
        ));
    }
    for &q in &plan.branch_quanta {
        validate_quantum("par_fork_plan", index, q)?;
    }
    let has_guard = matches!(fork_mode, ForkMode::Guarded);
    if has_guard != plan.guard.is_some() {
        return Err(plan_err(
            "par_fork_plan",
            index,
            "guard presence disagrees with ForkMode::Guarded",
        ));
    }
    if let Some(g) = plan.guard {
        if g.index() >= module.values.len() {
            return Err(ZirError::ValueOutOfBounds {
                value: g,
                count: module.values.len(),
            });
        }
        if module
            .node_inputs(plan.node)
            .and_then(|ins| ins.first().copied())
            != Some(g)
        {
            return Err(plan_err(
                "par_fork_plan",
                index,
                "ParFork guard does not match node input[0]",
            ));
        }
        if plan.cryptosafe {
            return Err(plan_err(
                "par_fork_plan",
                index,
                "cryptosafe ParFork forbids secret-dependent ForkGuard",
            ));
        }
    }
    if plan.cryptosafe
        && (matches!(join_mode, JoinMode::SpeculativeSelect)
            || (matches!(join_mode, JoinMode::CancelOnFalse | JoinMode::CancelOnTrue)
                && fork_mode.is_parallel()))
    {
        return Err(plan_err(
            "par_fork_plan",
            index,
            "cryptosafe forbids SpeculativeSelect and parallel early-cancel",
        ));
    }
    if matches!(join_mode, JoinMode::SpeculativeSelect)
        && spec_arm_mask != 0
        && (plan.spec_mem_headroom_pct == 0 || plan.spec_mem_headroom_pct > 50)
    {
        return Err(plan_err(
            "par_fork_plan",
            index,
            "spec_mem_headroom_pct must lie in 1..=50 for SpeculativeSelect",
        ));
    }
    Ok(())
}

fn validate_dag_schedule_plan(
    module: &ZirModule,
    index: usize,
    plan: &DagSchedulePlan,
    ch_ids: &[RegionId],
    outer_len: usize,
) -> Result<(), ZirError> {
    let n = plan.chunks.len();
    for (i, (meta, &rid)) in plan.chunks.iter().zip(ch_ids).enumerate() {
        if meta.region != rid {
            return Err(plan_err("dag_schedule", index, "chunk region mismatch"));
        }
        validate_quantum("dag_schedule", index, meta.quantum)?;
        let reg = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
            region: rid,
            count: module.regions.len(),
        })?;
        if reg.params.len() != meta.input_sources.len()
            || reg.results.len() != meta.result_count as usize
        {
            return Err(plan_err(
                "dag_schedule",
                index,
                "chunk region arity mismatch",
            ));
        }
        for &src in &meta.input_sources {
            match src {
                DagInputSource::OuterInput(slot) if (slot as usize) >= outer_len => {
                    return Err(plan_err("dag_schedule", index, "outer input out of bounds"));
                }
                DagInputSource::ChunkOutput { chunk, result_idx } => {
                    let c = chunk as usize;
                    if c >= n || c == i || result_idx >= plan.chunks[c].result_count {
                        return Err(plan_err(
                            "dag_schedule",
                            index,
                            "chunk input source out of bounds or self-loop",
                        ));
                    }
                }
                DagInputSource::OuterInput(_) => {}
            }
        }
    }
    for &(chunk, ridx) in &plan.output_sources {
        let c = chunk as usize;
        if c >= n || ridx >= plan.chunks[c].result_count {
            return Err(plan_err(
                "dag_schedule",
                index,
                "output_source out of bounds",
            ));
        }
    }
    let reach = validate_dag_acyclic_and_transitive_reduced(index, n, &plan.edges)?;
    for (i, meta) in plan.chunks.iter().enumerate() {
        for &src in &meta.input_sources {
            if let DagInputSource::ChunkOutput { chunk, .. } = src
                && !bitset_has(&reach[i], chunk as usize)
            {
                return Err(plan_err(
                    "dag_schedule",
                    index,
                    "chunk data dependency lacks directed path in schedule edges",
                ));
            }
        }
    }
    Ok(())
}

pub(crate) fn spec_select_target_out(
    module: &ZirModule,
    br_idx: usize,
    breg: &crate::ir::Region,
    outputs: &[ValueId],
) -> Option<ValueId> {
    let flows = br_idx >= 1
        || breg.results.first().is_some_and(|&rv| {
            matches!(
                module.edge_fact(rv).map(|f| &f.ty),
                Some(crate::facts::ZirType::Unknown | crate::facts::ZirType::Atom(_))
            )
        });
    flows.then(|| outputs.first().copied()).flatten()
}

pub(crate) fn dag_outer_inputs(module: &ZirModule, node: NodeId) -> &[ValueId] {
    let ins = module.node_inputs(node).unwrap_or(&[]);
    module.nodes.get(node).map_or(ins, |n| {
        crate::par_fork_io::par_node_fwd_inputs(n.kind, ins)
    })
}
