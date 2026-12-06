//! [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] reconstruction helpers
//! for [`super::rebuild`] preserving child regions and attached plans verbatim.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    DagScheduleEmitSpec, EdgeFact, ForkMode, IdSpan, JoinMode, NodeId, NodeKind, ParForkEmitSpec,
    RegionId, ValueId, ZirModule,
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
    reason = "dispatches ParFork and DagSchedule reconstruction into AdBuilder"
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
    reason = "rebuilds a ParFork node and its attached ParForkPlan into AdBuilder"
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
    let plan = src.par_fork_plan_for(orig_nid);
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
        cryptosafe: plan.is_some_and(|p| p.cryptosafe),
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
