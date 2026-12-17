//! [`NodeKind::ParBool`], [`NodeKind::ParFork`], and [`NodeKind::DagSchedule`]
//! reconstruction helpers for [`super::rebuild`] preserving child regions,
//! attached plans (in `O(1)` via pre-indexed map), deterministic `1-core == N-core`
//! ordering, and `@cryptosafe` isolation.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode, IdSpan, JoinMode, NodeId, NodeKind,
    ParForkEmitSpec, RegionId, ValueId, ZirModule,
};

use super::rebuild::{AdBuilder, CopyJob};

pub(super) fn alloc_branch_regions(
    src: &ZirModule,
    b: &mut AdBuilder,
    brs: Option<&[RegionId]>,
    worklist: &mut Vec<CopyJob>,
) -> Vec<RegionId> {
    brs.unwrap_or(&[])
        .iter()
        .map(|&br| super::rebuild::alloc_child_region(src, b, br, worklist))
        .collect()
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches ParBool, ParFork, and DagSchedule reconstruction into AdBuilder"
)]
pub(super) fn emit_copied_par_or_dag(
    src: &ZirModule,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    orig_nid: NodeId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
    is_crypto: bool,
    par_fork_plan_idx: &FastHashMap<NodeId, usize>,
    worklist: &mut Vec<CopyJob>,
) -> Vec<ValueId> {
    match kind {
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => {
            let brs = alloc_branch_regions(src, b, src.par_bool_branches(branches), worklist);
            let first = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
            let res = b
                .inner
                .emit_par_bool(dst_rid, op, full_scan, mapped_in, &brs, first, span)
                .map(|(_, v)| v);
            vec![b.latch(res, ValueId(0))]
        }
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => emit_copied_par_fork(
            src,
            b,
            dst_rid,
            orig_nid,
            (join_mode, fork_mode, spec_arm_mask, branches),
            mapped_in,
            out_facts,
            span,
            is_crypto,
            par_fork_plan_idx,
            worklist,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => emit_copied_dag_schedule(
            src,
            b,
            dst_rid,
            (fork_mode, chunks, schedule_idx),
            mapped_in,
            out_facts,
            span,
            worklist,
        ),
        _ => Vec::new(),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rebuilds a ParFork node and its O(1)-indexed ParForkPlan into AdBuilder"
)]
fn emit_copied_par_fork(
    src: &ZirModule,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    orig_nid: NodeId,
    (join_mode, fork_mode, spec_arm_mask, branches): (JoinMode, ForkMode, u32, IdSpan),
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
    is_crypto: bool,
    par_fork_plan_idx: &FastHashMap<NodeId, usize>,
    worklist: &mut Vec<CopyJob>,
) -> Vec<ValueId> {
    let brs = alloc_branch_regions(src, b, src.par_fork_branches(branches), worklist);
    let (guard, forwarded_inputs) = if matches!(fork_mode, ForkMode::Guarded) {
        (
            mapped_in.first().copied(),
            mapped_in.get(1..).unwrap_or(&[]),
        )
    } else {
        (None, mapped_in)
    };
    let plan = par_fork_plan_idx
        .get(&orig_nid)
        .and_then(|&idx| src.par_fork_plans.get(idx));
    let branch_quanta = plan.map(|p| p.branch_quanta.clone()).unwrap_or_default();
    let spec = ParForkEmitSpec {
        join_mode,
        fork_mode,
        spec_arm_mask,
        guard,
        forwarded_inputs,
        branches: &brs,
        branch_quanta,
        out_facts,
        spec_mem_headroom_pct: plan.map_or(0, |p| p.spec_mem_headroom_pct),
        cryptosafe: is_crypto || plan.is_some_and(|p| p.cryptosafe),
    };
    let res = b.inner.emit_par_fork(dst_rid, spec, span).map(|(_, vs)| vs);
    b.latch(res, Vec::new())
}

#[expect(
    clippy::too_many_arguments,
    reason = "rebuilds a DagSchedule node and its attached DagSchedulePlan into AdBuilder"
)]
fn emit_copied_dag_schedule(
    src: &ZirModule,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    (fork_mode, chunks, schedule_idx): (ForkMode, IdSpan, u32),
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
    worklist: &mut Vec<CopyJob>,
) -> Vec<ValueId> {
    let dst_chunks = alloc_branch_regions(src, b, src.dag_schedule_chunks(chunks), worklist);
    let Some(plan) = src.dag_schedule_plan(schedule_idx) else {
        return Vec::new();
    };
    let (guard, outer_inputs) = if matches!(fork_mode, ForkMode::Guarded) {
        (
            mapped_in.first().copied(),
            mapped_in.get(1..).unwrap_or(&[]),
        )
    } else {
        (None, mapped_in)
    };
    let new_chunks = plan
        .chunks
        .iter()
        .zip(&dst_chunks)
        .map(|(c, &dst_r)| {
            let mut cloned = c.clone();
            cloned.region = dst_r;
            cloned
        })
        .collect();
    let spec = DagScheduleEmitSpec {
        fork_mode,
        guard,
        outer_inputs,
        chunks: new_chunks,
        edges: plan.edges.clone(),
        output_sources: plan.output_sources.clone(),
        out_facts,
    };
    let res = b
        .inner
        .emit_dag_schedule(dst_rid, spec, span)
        .map(|(_, vs)| vs);
    b.latch(res, Vec::new())
}

/// Pre-indexes `src.par_fork_plans` by `NodeId` once in `O(P)` for `O(1)` lookup.
pub(crate) fn build_par_fork_plan_index(src: &ZirModule) -> FastHashMap<NodeId, usize> {
    let mut map = FastHashMap::default();
    if !src.par_fork_plans.is_empty() {
        map.reserve(src.par_fork_plans.len());
        for (i, p) in src.par_fork_plans.iter().enumerate() {
            map.insert(p.node, i);
        }
    }
    map
}

#[expect(
    clippy::too_many_arguments,
    reason = "copies compound ZIR region node and schedules child regions"
)]
pub(super) fn emit_copied_compound(
    src: &ZirModule,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    first: EdgeFact,
    span: Span,
    worklist: &mut Vec<CopyJob>,
) -> Vec<ValueId> {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let dst_b = super::rebuild::alloc_child_region(src, b, body, worklist);
            vec![b.emit_lambda(
                dst_rid,
                dst_b,
                param_count,
                result_count,
                mapped_in,
                first,
                span,
            )]
        }
        NodeKind::Gamma { branches } => {
            let brs = alloc_branch_regions(src, b, src.gamma_branches(branches), worklist);
            b.emit_gamma(
                dst_rid,
                mapped_in[0],
                &mapped_in[1..],
                &brs,
                out_facts,
                span,
            )
        }
        NodeKind::Theta { body } => {
            let dst_b = super::rebuild::alloc_child_region(src, b, body, worklist);
            b.emit_theta(dst_rid, dst_b, mapped_in, out_facts, span)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let dst_body = super::rebuild::alloc_child_region(src, b, body, worklist);
            let dst_arms: Vec<ElseArm> = src
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|arm| ElseArm {
                    atom: arm.atom,
                    handler: super::rebuild::alloc_child_region(src, b, arm.handler, worklist),
                })
                .collect();
            let dst_def =
                default_arm.map(|d| super::rebuild::alloc_child_region(src, b, d, worklist));
            b.emit_else_handle(
                dst_rid, dst_body, &dst_arms, dst_def, mapped_in, out_facts, span,
            )
        }
        _ => Vec::new(),
    }
}
