//! Structured parallel-region partial evaluation (`ParBool`, `ParFork`, and
//! `DagSchedule`) for [`MixEngine`], preserving execution plans, chunk graphs,
//! work quanta, and `ForkMode::Guarded` predicates across specialization.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ForkMode, FuncId, IdSpan,
    JoinMode, NodeId, NodeKind, ParBoolOp, ParForkEmitSpec, PrimOp, RegionId, RegionKind, ValueId,
    ValueOrigin, WorkQuantum, ZirModule, ZirType,
};

use crate::mix::engine::{MixEngine, MixRegionWork, MixWorkItem, NODE_ARENA_BYTES, ParBoolFinish};
use crate::mix::structured::StructuredFinish;

pub(crate) struct ParForkFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) join_mode: JoinMode,
    pub(crate) fork_mode: ForkMode,
    pub(crate) spec_arm_mask: u32,
    pub(crate) new_guard: Option<ValueId>,
    pub(crate) new_fwd: Vec<ValueId>,
    pub(crate) new_branches: Vec<RegionId>,
    pub(crate) branch_quanta: Vec<WorkQuantum>,
    pub(crate) spec_mem_headroom_pct: u8,
    pub(crate) cryptosafe: bool,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

pub(crate) struct DagScheduleFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) fork_mode: ForkMode,
    pub(crate) new_guard: Option<ValueId>,
    pub(crate) new_outer: Vec<ValueId>,
    pub(crate) chunks: Vec<DagChunkMeta>,
    pub(crate) edges: Vec<DagChunkEdge>,
    pub(crate) output_sources: Vec<(u32, u32)>,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

impl MixEngine<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "parallel node dispatch threads frame, node id, kind, operands, facts, and span"
    )]
    pub(crate) fn step_par_node(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        match kind {
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => {
                self.step_par_bool(
                    rw,
                    (op, full_scan, branches),
                    old_ins,
                    old_outs[0],
                    out_facts[0].clone(),
                    span,
                );
                true
            }
            NodeKind::ParFork {
                join_mode,
                fork_mode,
                spec_arm_mask,
                branches,
            } => {
                self.step_par_fork(
                    rw,
                    nid,
                    (join_mode, fork_mode, spec_arm_mask, branches),
                    old_ins,
                    old_outs,
                    out_facts,
                    span,
                );
                true
            }
            NodeKind::DagSchedule {
                fork_mode,
                chunks,
                schedule_idx,
            } => {
                self.step_dag_schedule(
                    rw,
                    (fork_mode, chunks, schedule_idx),
                    old_ins,
                    old_outs,
                    out_facts,
                    span,
                );
                true
            }
            _ => false,
        }
    }

    pub(crate) fn step_par_bool(
        &mut self,
        rw: &mut MixRegionWork,
        meta: (ParBoolOp, bool, IdSpan),
        old_fwd: &[ValueId],
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    ) {
        let (op, full_scan, branches) = meta;
        let (dst_region, func_id) = (rw.dst_region, rw.func_id);
        let new_fwd = self.materialize_vals(old_fwd, dst_region, span);
        let br_ids = self.src.par_bool_branches(branches).unwrap_or(&[]).to_vec();
        let (new_branches, frames) =
            self.map_branch_work(RegionKind::ParBoolBranch, &br_ids, old_fwd, func_id);
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::ParBool(
                ParBoolFinish {
                    dst_region,
                    op,
                    full_scan,
                    new_fwd,
                    new_branches,
                    old_out,
                    out_fact,
                    span,
                },
            )));
        for f in frames.into_iter().rev() {
            self.stack.push(f);
        }
    }

    pub(crate) fn finish_par_bool(&mut self, p: ParBoolFinish) {
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let res = self.builder.emit_par_bool(
            p.dst_region,
            p.op,
            p.full_scan,
            &p.new_fwd,
            &p.new_branches,
            p.out_fact,
            p.span,
        );
        let (_, out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        self.bind_entry(p.old_out, Some(out), None);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "par_fork rewrite threads frame, node id, join/fork/mask/branches metadata, operands, facts, and span"
    )]
    pub(crate) fn step_par_fork(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        meta: (JoinMode, ForkMode, u32, IdSpan),
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let (join_mode, fork_mode, spec_arm_mask, branches) = meta;
        let (dst_region, func_id) = (rw.dst_region, rw.func_id);
        let (old_guard, old_fwd) = if matches!(fork_mode, ForkMode::Guarded) {
            (old_ins.first().copied(), old_ins.get(1..).unwrap_or(&[]))
        } else {
            (None, old_ins)
        };
        let new_guard = old_guard.map(|g| self.materialize_val(g, dst_region, span));
        let new_fwd = self.materialize_vals(old_fwd, dst_region, span);
        let br_ids = self.src.par_fork_branches(branches).unwrap_or(&[]).to_vec();
        let (new_branches, frames) =
            self.map_branch_work(RegionKind::ParForkBranch, &br_ids, old_fwd, func_id);
        let plan = self.src.par_fork_plan_for(nid);
        let branch_quanta = plan.map(|p| p.branch_quanta.clone()).unwrap_or_default();
        let spec_mem_headroom_pct = plan.map_or(0, |p| p.spec_mem_headroom_pct);
        let cryptosafe = plan.is_some_and(|p| p.cryptosafe);
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::ParFork(
                ParForkFinish {
                    dst_region,
                    join_mode,
                    fork_mode,
                    spec_arm_mask,
                    new_guard,
                    new_fwd,
                    new_branches,
                    branch_quanta,
                    spec_mem_headroom_pct,
                    cryptosafe,
                    old_outs: old_outs.to_vec(),
                    out_facts: out_facts.to_vec(),
                    span,
                },
            )));
        for f in frames.into_iter().rev() {
            self.stack.push(f);
        }
    }

    pub(crate) fn finish_par_fork(&mut self, p: ParForkFinish) {
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let spec = ParForkEmitSpec {
            join_mode: p.join_mode,
            fork_mode: p.fork_mode,
            spec_arm_mask: p.spec_arm_mask,
            guard: p.new_guard,
            forwarded_inputs: &p.new_fwd,
            branches: &p.new_branches,
            branch_quanta: p.branch_quanta,
            out_facts: &p.out_facts,
            spec_mem_headroom_pct: p.spec_mem_headroom_pct,
            cryptosafe: p.cryptosafe,
        };
        let res = self.builder.emit_par_fork(p.dst_region, spec, p.span);
        let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
        self.bind_node_outs(&p.old_outs, &outs);
    }

    pub(crate) fn step_dag_schedule(
        &mut self,
        rw: &mut MixRegionWork,
        meta: (ForkMode, IdSpan, u32),
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let (fork_mode, chunks_span, schedule_idx) = meta;
        let (dst_region, func_id) = (rw.dst_region, rw.func_id);
        let Some(plan) = self.src.dag_schedule_plan(schedule_idx).cloned() else {
            return;
        };
        let (old_guard, old_outer) = if matches!(fork_mode, ForkMode::Guarded) {
            (old_ins.first().copied(), old_ins.get(1..).unwrap_or(&[]))
        } else {
            (None, old_ins)
        };
        let new_guard = old_guard.map(|g| self.materialize_val(g, dst_region, span));
        let new_outer = self.materialize_vals(old_outer, dst_region, span);
        let old_chunks = self
            .src
            .dag_schedule_chunks(chunks_span)
            .unwrap_or(&[])
            .to_vec();
        let mut new_chunk_metas = Vec::with_capacity(plan.chunks.len());
        let mut frames = Vec::with_capacity(old_chunks.len());
        for (cmeta, &old_rid) in plan.chunks.iter().zip(old_chunks.iter()) {
            let new_rid = self.create_mapped_region(RegionKind::DagChunk, old_rid, &[], false);
            let mut cloned = cmeta.clone();
            cloned.region = new_rid;
            new_chunk_metas.push(cloned);
            let nodes = self.topo_nodes(old_rid);
            frames.push(MixWorkItem::Region(MixRegionWork::normal(
                old_rid, new_rid, func_id, nodes,
            )));
        }
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::DagSchedule(
                DagScheduleFinish {
                    dst_region,
                    fork_mode,
                    new_guard,
                    new_outer,
                    chunks: new_chunk_metas,
                    edges: plan.edges,
                    output_sources: plan.output_sources,
                    old_outs: old_outs.to_vec(),
                    out_facts: out_facts.to_vec(),
                    span,
                },
            )));
        for f in frames.into_iter().rev() {
            self.stack.push(f);
        }
    }

    pub(crate) fn finish_dag_schedule(&mut self, d: DagScheduleFinish) {
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let spec = DagScheduleEmitSpec {
            fork_mode: d.fork_mode,
            guard: d.new_guard,
            outer_inputs: &d.new_outer,
            chunks: d.chunks,
            edges: d.edges,
            output_sources: d.output_sources,
            out_facts: &d.out_facts,
        };
        let res = self.builder.emit_dag_schedule(d.dst_region, spec, d.span);
        let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
        self.bind_node_outs(&d.old_outs, &outs);
    }

    /// Conservatively checks whether `root` is guaranteed to evaluate to a
    /// non-atom scalar without trapping (iterative, bounded at 64 SSA nodes).
    pub(crate) fn is_definitely_total_non_atom(&self, root: ValueId) -> bool {
        const MAX_CHECK_NODES: usize = 64;
        let mut stack = vec![root];
        let mut seen = FastHashSet::default();
        let mut visited = 0usize;
        while let Some(vid) = stack.pop() {
            if !seen.insert(vid) {
                continue;
            }
            visited += 1;
            if visited > MAX_CHECK_NODES {
                return false;
            }
            if let Some(cv) = self.get_const(vid) {
                if matches!(cv, ConstVal::Atom(_)) {
                    return false;
                }
                continue;
            }
            let Some(vdef) = self.src.values.get(vid) else {
                return false;
            };
            match vdef.origin {
                ValueOrigin::RegionParam { region, .. } => {
                    let is_fn = self
                        .src
                        .regions
                        .get(region)
                        .is_some_and(|r| r.kind == RegionKind::Function);
                    let scalar_ty = self
                        .src
                        .edge_fact(vid)
                        .is_some_and(|ef| matches!(ef.ty, ZirType::Int | ZirType::Bool));
                    if !is_fn || !scalar_ty || self.is_security_isolated(vid) {
                        return false;
                    }
                }
                ValueOrigin::NodeOutput { node, .. } => {
                    if !self.push_total_node_deps(node, &mut stack) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn push_total_node_deps(&self, nid: NodeId, stack: &mut Vec<ValueId>) -> bool {
        let Some(nd) = self.src.nodes.get(nid) else {
            return false;
        };
        match nd.kind {
            NodeKind::Const(cid) => !matches!(self.src.const_val(cid), Some(ConstVal::Atom(_))),
            NodeKind::LoadParam { index } => {
                let Some(&pvid) = self
                    .src
                    .regions
                    .get(nd.region)
                    .and_then(|r| r.params.get(index as usize))
                else {
                    return false;
                };
                stack.push(pvid);
                true
            }
            NodeKind::Prim(op) => {
                let Some(expected_in_ty) = total_scalar_prim_input_ty(op) else {
                    return false;
                };
                let Some(ins) = self.src.node_inputs(nid) else {
                    return false;
                };
                for &iv in ins {
                    if !self
                        .src
                        .edge_fact(iv)
                        .is_some_and(|ef| ef.ty == expected_in_ty)
                    {
                        return false;
                    }
                    stack.push(iv);
                }
                true
            }
            _ => false,
        }
    }
}

const fn total_scalar_prim_input_ty(op: PrimOp) -> Option<ZirType> {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Neg
        | PrimOp::Abs
        | PrimOp::BitAnd
        | PrimOp::BitOr
        | PrimOp::BitXor
        | PrimOp::BitNot
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge => Some(ZirType::Int),
        PrimOp::And | PrimOp::Or | PrimOp::Not | PrimOp::Xor => Some(ZirType::Bool),
        _ => None,
    }
}

/// Verifies that a deduplicated candidate specialization shares the exact
/// parameter/result `ZirType` and `Purity` signature of `emitted_body`.
#[must_use]
pub(crate) fn spec_signatures_compatible(
    module: &ZirModule,
    cand_fid: FuncId,
    emitted_body: RegionId,
) -> bool {
    let Some(cand_body) = module.funcs.get(cand_fid).map(|f| f.body) else {
        return false;
    };
    let (Some(cr), Some(er)) = (
        module.regions.get(cand_body),
        module.regions.get(emitted_body),
    ) else {
        return false;
    };
    let facts_eq = |xs: &[ValueId], ys: &[ValueId]| {
        xs.len() == ys.len()
            && xs.iter().zip(ys.iter()).all(|(&a, &b)| {
                module.edge_fact(a).map(|f| (&f.ty, f.purity))
                    == module.edge_fact(b).map(|f| (&f.ty, f.purity))
            })
    };
    facts_eq(&cr.params, &er.params) && facts_eq(&cr.results, &er.results)
}
