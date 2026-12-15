//! Structured parallel control-region rewriting (`ParBool`, `ParFork`,
//! `DagSchedule`) for [`crate::contify_rewrite::Rewriter`].

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::contify_rewrite::{FinishFrame, RegionFrame, Rewriter, WorkFrame};
use crate::facts::EdgeFact;
use crate::ir::{
    ForkMode, IdSpan, JoinMode, NodeId, NodeKind, ParBoolOp, RegionId, RegionKind, ValueId,
};
use crate::par_fork::{DagChunkMeta, DagScheduleEmitSpec, ParForkEmitSpec};

pub(crate) struct ParBoolFinish {
    pub(crate) old_node: NodeId,
    pub(crate) dst_region: RegionId,
    pub(crate) op: ParBoolOp,
    pub(crate) full_scan: bool,
    pub(crate) inputs: Vec<ValueId>,
    pub(crate) branches: Vec<RegionId>,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) struct ParForkFinish {
    pub(crate) old_node: NodeId,
    pub(crate) dst_region: RegionId,
    pub(crate) join_mode: JoinMode,
    pub(crate) fork_mode: ForkMode,
    pub(crate) spec_arm_mask: u32,
    pub(crate) guard: Option<ValueId>,
    pub(crate) forwarded: Vec<ValueId>,
    pub(crate) branches: Vec<RegionId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

pub(crate) struct DagScheduleFinish {
    pub(crate) old_node: NodeId,
    pub(crate) dst_region: RegionId,
    pub(crate) fork_mode: ForkMode,
    pub(crate) schedule_idx: u32,
    pub(crate) guard: Option<ValueId>,
    pub(crate) outer_inputs: Vec<ValueId>,
    pub(crate) chunks: Vec<RegionId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

impl Rewriter<'_> {
    pub(crate) fn step_parallel_node(
        &mut self,
        rf: RegionFrame,
        nid: NodeId,
        kind: NodeKind,
        span: Span,
    ) {
        match kind {
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => self.step_par_bool(rf, nid, op, full_scan, branches, span),
            NodeKind::ParFork {
                join_mode,
                fork_mode,
                spec_arm_mask,
                branches,
            } => self.step_par_fork(
                rf,
                nid,
                (join_mode, fork_mode, spec_arm_mask, branches),
                span,
            ),
            NodeKind::DagSchedule {
                fork_mode,
                chunks,
                schedule_idx,
            } => self.step_dag_schedule(rf, nid, fork_mode, chunks, schedule_idx, span),
            _ => {}
        }
    }

    fn step_par_bool(
        &mut self,
        rf: RegionFrame,
        nid: NodeId,
        op: ParBoolOp,
        full_scan: bool,
        branches: IdSpan,
        span: Span,
    ) {
        let dst = rf.dst_region;
        let (_, inputs) = self.map_guarded_inputs(nid, false, dst, span);
        let br_list = self.src.par_bool_branches(branches).unwrap_or(&[]).to_vec();
        let out_fact = self
            .remap_node_out_facts(nid, dst)
            .into_iter()
            .next()
            .unwrap_or_else(EdgeFact::unknown);
        self.schedule_parallel_children(rf, &br_list, RegionKind::ParBoolBranch, span, |brs| {
            FinishFrame::ParBool(Box::new(ParBoolFinish {
                old_node: nid,
                dst_region: dst,
                op,
                full_scan,
                inputs,
                branches: brs,
                out_fact,
                span,
            }))
        });
    }

    fn step_par_fork(
        &mut self,
        rf: RegionFrame,
        nid: NodeId,
        spec: (JoinMode, ForkMode, u32, IdSpan),
        span: Span,
    ) {
        let (join_mode, fork_mode, spec_arm_mask, branches) = spec;
        let dst = rf.dst_region;
        let has_guard = matches!(fork_mode, ForkMode::Guarded);
        let (guard, forwarded) = self.map_guarded_inputs(nid, has_guard, dst, span);
        let br_list = self.src.par_fork_branches(branches).unwrap_or(&[]).to_vec();
        let out_facts = self.remap_node_out_facts(nid, dst);
        self.schedule_parallel_children(rf, &br_list, RegionKind::ParForkBranch, span, |brs| {
            FinishFrame::ParFork(Box::new(ParForkFinish {
                old_node: nid,
                dst_region: dst,
                join_mode,
                fork_mode,
                spec_arm_mask,
                guard,
                forwarded,
                branches: brs,
                out_facts,
                span,
            }))
        });
    }

    fn step_dag_schedule(
        &mut self,
        rf: RegionFrame,
        nid: NodeId,
        fork_mode: ForkMode,
        chunks: IdSpan,
        schedule_idx: u32,
        span: Span,
    ) {
        let dst = rf.dst_region;
        let has_guard = matches!(fork_mode, ForkMode::Guarded);
        let (guard, outer_inputs) = self.map_guarded_inputs(nid, has_guard, dst, span);
        let ch_list = self.src.dag_schedule_chunks(chunks).unwrap_or(&[]).to_vec();
        let out_facts = self.remap_node_out_facts(nid, dst);
        self.schedule_parallel_children(rf, &ch_list, RegionKind::DagChunk, span, |chs| {
            FinishFrame::DagSchedule(Box::new(DagScheduleFinish {
                old_node: nid,
                dst_region: dst,
                fork_mode,
                schedule_idx,
                guard,
                outer_inputs,
                chunks: chs,
                out_facts,
                span,
            }))
        });
    }

    fn map_guarded_inputs(
        &mut self,
        nid: NodeId,
        has_guard: bool,
        dst_region: RegionId,
        span: Span,
    ) -> (Option<ValueId>, Vec<ValueId>) {
        let inputs = self.src.node_inputs(nid).unwrap_or(&[]);
        let (guard, rest) = if has_guard && let Some((&g, tail)) = inputs.split_first() {
            (Some(self.map_val(g)), tail)
        } else {
            (None, inputs)
        };
        let mut forwarded = Vec::with_capacity(rest.len());
        for &inp in rest {
            forwarded.push(self.map_or_unit(inp, dst_region, span));
        }
        (guard, forwarded)
    }

    fn schedule_parallel_children(
        &mut self,
        rf: RegionFrame,
        old_children: &[RegionId],
        kind: RegionKind,
        span: Span,
        make_finish: impl FnOnce(Vec<RegionId>) -> FinishFrame,
    ) {
        let dst = rf.dst_region;
        let in_cap = rf.in_capture;
        let mut new_children = Vec::with_capacity(old_children.len());
        for &old_ch in old_children {
            new_children.push(self.create_mapped_region(old_ch, kind, dst));
        }
        let finish = make_finish(new_children.clone());
        self.stack.push(WorkFrame::LowerRegion(rf));
        self.stack.push(WorkFrame::Finish(finish));
        for (&old_ch, &new_ch) in old_children.iter().zip(new_children.iter()).rev() {
            self.push_mapped_child(old_ch, new_ch, None, in_cap, span);
        }
    }

    pub(crate) fn finish_par_bool(&mut self, pb: ParBoolFinish) {
        let res = self.builder.emit_par_bool(
            pb.dst_region,
            pb.op,
            pb.full_scan,
            &pb.inputs,
            &pb.branches,
            pb.out_fact,
            pb.span,
        );
        let out = self.record(res, (NodeId(0), ValueId(0))).1;
        self.bind_old_outputs(pb.old_node, &[out]);
    }

    pub(crate) fn finish_par_fork(&mut self, pf: ParForkFinish) {
        let plan = self
            .meta
            .par_fork_index(pf.old_node)
            .and_then(|idx| self.src.par_fork_plans.get(idx));
        let branch_quanta = plan.map(|p| p.branch_quanta.clone()).unwrap_or_default();
        let spec_mem_headroom_pct = plan.map_or(0, |p| p.spec_mem_headroom_pct);
        let cryptosafe = plan.is_some_and(|p| p.cryptosafe);
        let res = self.builder.emit_par_fork(
            pf.dst_region,
            ParForkEmitSpec {
                join_mode: pf.join_mode,
                fork_mode: pf.fork_mode,
                spec_arm_mask: pf.spec_arm_mask,
                guard: pf.guard,
                forwarded_inputs: &pf.forwarded,
                branches: &pf.branches,
                branch_quanta,
                out_facts: &pf.out_facts,
                spec_mem_headroom_pct,
                cryptosafe,
            },
            pf.span,
        );
        let outs = self.record(res, (NodeId(0), Vec::new())).1;
        self.bind_old_outputs(pf.old_node, &outs);
    }

    pub(crate) fn finish_dag_schedule(&mut self, ds: DagScheduleFinish) {
        let plan = self.src.dag_schedule_plan(ds.schedule_idx);
        let chunks = plan
            .map(|p| {
                p.chunks
                    .iter()
                    .zip(&ds.chunks)
                    .map(|(c, &region)| DagChunkMeta {
                        region,
                        quantum: c.quantum,
                        heft_rank: c.heft_rank,
                        lpt_rank: c.lpt_rank,
                        heft_lane: c.heft_lane,
                        input_sources: c.input_sources.clone(),
                        result_count: c.result_count,
                    })
                    .collect()
            })
            .unwrap_or_default();
        let edges = plan.map(|p| p.edges.clone()).unwrap_or_default();
        let output_sources = plan.map(|p| p.output_sources.clone()).unwrap_or_default();
        let res = self.builder.emit_dag_schedule(
            ds.dst_region,
            DagScheduleEmitSpec {
                fork_mode: ds.fork_mode,
                guard: ds.guard,
                outer_inputs: &ds.outer_inputs,
                chunks,
                edges,
                output_sources,
                out_facts: &ds.out_facts,
            },
            ds.span,
        );
        let outs = self.record(res, (NodeId(0), Vec::new())).1;
        self.bind_old_outputs(ds.old_node, &outs);
    }
}
