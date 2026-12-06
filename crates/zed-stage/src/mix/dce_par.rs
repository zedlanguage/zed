//! [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] payload builders and
//! emitters for post-`mix` pure-leaf DCE compaction ([`super::dce`]).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    DagChunkEdge, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ForkMode, IdSpan, JoinMode, NodeId,
    NodeKind, ParBoolOp, ParForkEmitSpec, RegionId, RegionKind, ValueId, WorkQuantum,
};

use super::dce::Compactor;

pub(super) enum ParDcePayload {
    ParBool {
        op: ParBoolOp,
        full_scan: bool,
        fwd: Vec<ValueId>,
        branches: Vec<RegionId>,
    },
    ParFork {
        join_mode: JoinMode,
        fork_mode: ForkMode,
        spec_arm_mask: u32,
        guard: Option<ValueId>,
        fwd: Vec<ValueId>,
        branches: Vec<RegionId>,
        branch_quanta: Vec<WorkQuantum>,
        spec_mem_headroom_pct: u8,
        cryptosafe: bool,
    },
    DagSchedule {
        fork_mode: ForkMode,
        guard: Option<ValueId>,
        outer: Vec<ValueId>,
        chunks: Vec<DagChunkMeta>,
        edges: Vec<DagChunkEdge>,
        output_sources: Vec<(u32, u32)>,
    },
}

impl Compactor<'_> {
    pub(super) fn build_par_or_dag_payload(
        &mut self,
        orig_nid: NodeId,
        kind: NodeKind,
        ins: Vec<ValueId>,
        children: &mut Vec<(RegionId, RegionId)>,
    ) -> Option<ParDcePayload> {
        match kind {
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => {
                let old_brs = self.src.par_bool_branches(branches).unwrap_or(&[]);
                let new_brs = self.map_branch_regions(RegionKind::ParBoolBranch, old_brs, children);
                Some(ParDcePayload::ParBool {
                    op,
                    full_scan,
                    fwd: ins,
                    branches: new_brs,
                })
            }
            NodeKind::ParFork {
                join_mode,
                fork_mode,
                spec_arm_mask,
                branches,
            } => Some(self.build_par_fork_payload(
                orig_nid,
                (join_mode, fork_mode, spec_arm_mask, branches),
                ins,
                children,
            )),
            NodeKind::DagSchedule {
                fork_mode,
                chunks,
                schedule_idx,
            } => self.build_dag_schedule_payload((fork_mode, chunks, schedule_idx), ins, children),
            _ => None,
        }
    }

    fn build_par_fork_payload(
        &mut self,
        orig_nid: NodeId,
        (join_mode, fork_mode, spec_arm_mask, branches): (JoinMode, ForkMode, u32, IdSpan),
        ins: Vec<ValueId>,
        children: &mut Vec<(RegionId, RegionId)>,
    ) -> ParDcePayload {
        let old_brs = self.src.par_fork_branches(branches).unwrap_or(&[]);
        let new_brs = self.map_branch_regions(RegionKind::ParForkBranch, old_brs, children);
        let (guard, fwd) = if matches!(fork_mode, ForkMode::Guarded) {
            (ins.first().copied(), ins.get(1..).unwrap_or(&[]).to_vec())
        } else {
            (None, ins)
        };
        let plan = self.src.par_fork_plan_for(orig_nid);
        let branch_quanta = plan.map(|p| p.branch_quanta.clone()).unwrap_or_default();
        ParDcePayload::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            guard,
            fwd,
            branches: new_brs,
            branch_quanta,
            spec_mem_headroom_pct: plan.map_or(0, |p| p.spec_mem_headroom_pct),
            cryptosafe: plan.is_some_and(|p| p.cryptosafe),
        }
    }

    fn build_dag_schedule_payload(
        &mut self,
        (fork_mode, chunks, schedule_idx): (ForkMode, IdSpan, u32),
        ins: Vec<ValueId>,
        children: &mut Vec<(RegionId, RegionId)>,
    ) -> Option<ParDcePayload> {
        let old_chunks = self.src.dag_schedule_chunks(chunks).unwrap_or(&[]);
        let new_chunk_rids = self.map_branch_regions(RegionKind::DagChunk, old_chunks, children);
        let plan = self.src.dag_schedule_plan(schedule_idx)?;
        let (guard, outer) = if matches!(fork_mode, ForkMode::Guarded) {
            (ins.first().copied(), ins.get(1..).unwrap_or(&[]).to_vec())
        } else {
            (None, ins)
        };
        let new_chunks = plan
            .chunks
            .iter()
            .zip(&new_chunk_rids)
            .map(|(c, &nr)| {
                let mut cloned = c.clone();
                cloned.region = nr;
                cloned
            })
            .collect();
        Some(ParDcePayload::DagSchedule {
            fork_mode,
            guard,
            outer,
            chunks: new_chunks,
            edges: plan.edges.clone(),
            output_sources: plan.output_sources.clone(),
        })
    }

    pub(super) fn finish_par_payload(
        &mut self,
        dst: RegionId,
        payload: ParDcePayload,
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        match payload {
            ParDcePayload::ParBool {
                op,
                full_scan,
                fwd,
                branches,
            } => {
                let res = self.builder.emit_par_bool(
                    dst,
                    op,
                    full_scan,
                    &fwd,
                    &branches,
                    out_facts[0].clone(),
                    span,
                );
                vec![self.track(res, (NodeId(0), ValueId(0))).1]
            }
            ParDcePayload::ParFork {
                join_mode,
                fork_mode,
                spec_arm_mask,
                guard,
                fwd,
                branches,
                branch_quanta,
                spec_mem_headroom_pct,
                cryptosafe,
            } => {
                let spec = ParForkEmitSpec {
                    join_mode,
                    fork_mode,
                    spec_arm_mask,
                    guard,
                    forwarded_inputs: &fwd,
                    branches: &branches,
                    branch_quanta,
                    out_facts,
                    spec_mem_headroom_pct,
                    cryptosafe,
                };
                let res = self.builder.emit_par_fork(dst, spec, span);
                self.track(res, (NodeId(0), Vec::new())).1
            }
            ParDcePayload::DagSchedule {
                fork_mode,
                guard,
                outer,
                chunks,
                edges,
                output_sources,
            } => {
                let spec = DagScheduleEmitSpec {
                    fork_mode,
                    guard,
                    outer_inputs: &outer,
                    chunks,
                    edges,
                    output_sources,
                    out_facts,
                };
                let res = self.builder.emit_dag_schedule(dst, spec, span);
                self.track(res, (NodeId(0), Vec::new())).1
            }
        }
    }
}
