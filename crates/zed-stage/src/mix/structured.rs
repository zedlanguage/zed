//! Strictly iterative structured-region partial evaluation (`Gamma` splicing,
//! Hint Ceiling guard resolution, `ElseHandle`, and `Lambda`) for [`MixEngine`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, NodeId, NodeKind, ParBoolOp, RegionId, RegionKind,
    ValueId,
};

use crate::mix::MixError;
pub(crate) use crate::mix::engine::{
    ElseFinish, GammaFinish, LambdaFinish, ParBoolFinish, ThetaFinish,
};
use crate::mix::engine::{MixEngine, MixRegionWork, MixWorkItem, NODE_ARENA_BYTES};
use crate::mix::theta_unroll::ThetaUnrollState;
use crate::residual_topo::mark_dead_region_subtree_pruned;

pub(crate) enum StructuredFinish {
    Gamma(GammaFinish),
    Lambda(LambdaFinish),
    Theta(ThetaFinish),
    ThetaUnroll(ThetaUnrollState),
    Else(ElseFinish),
    ParBool(ParBoolFinish),
    FinishRegionOuts {
        dst_region: RegionId,
        old_outs: Vec<ValueId>,
        span: Span,
    },
}

impl MixEngine<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "structured node dispatch threads frame, node id, kind, operands, facts, and span"
    )]
    pub(crate) fn step_structured_node(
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
            NodeKind::Gamma { branches } => {
                self.step_gamma(rw, nid, branches, old_ins, old_outs, out_facts, span);
                true
            }
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => {
                self.step_lambda(
                    rw,
                    body,
                    (param_count, result_count),
                    old_ins,
                    old_outs[0],
                    out_facts[0].clone(),
                    span,
                );
                true
            }
            NodeKind::Theta { body } => {
                self.step_theta(rw, nid, body, old_ins, old_outs, out_facts, span);
                true
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.step_else_handle(
                    rw,
                    body,
                    arms,
                    default_arm,
                    old_ins,
                    old_outs,
                    out_facts,
                    span,
                );
                true
            }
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
            _ => false,
        }
    }

    pub(crate) fn finish_structured_item(&mut self, item: StructuredFinish) {
        match item {
            StructuredFinish::Gamma(g) => {
                let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
                let res = self.builder.emit_gamma(
                    g.dst_region,
                    g.new_pred,
                    &g.new_fwd,
                    &g.new_branches,
                    &g.out_facts,
                    g.span,
                );
                let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
                self.bind_node_outs(&g.old_outs, &outs);
            }
            StructuredFinish::Lambda(l) => {
                let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
                let res = self.builder.emit_lambda(
                    l.dst_region,
                    l.new_body,
                    l.param_count,
                    l.result_count,
                    &l.new_caps,
                    l.out_fact,
                    l.span,
                );
                let (_, out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
                self.bind_entry(l.old_out, Some(out), None);
            }
            StructuredFinish::Theta(t) => {
                let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
                let res = self.builder.emit_theta(
                    t.dst_region,
                    t.new_body,
                    &t.new_carried,
                    &t.out_facts,
                    t.span,
                );
                let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
                self.bind_node_outs(&t.old_outs, &outs);
            }
            StructuredFinish::ThetaUnroll(st) => self.finish_theta_unroll(st),
            StructuredFinish::Else(e) => {
                let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
                let res = self.builder.emit_else_handle(
                    e.dst_region,
                    e.new_body,
                    &e.new_arms,
                    e.new_default,
                    &e.new_fwd,
                    &e.out_facts,
                    e.span,
                );
                let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
                self.bind_node_outs(&e.old_outs, &outs);
            }
            StructuredFinish::ParBool(p) => self.finish_par_bool(p),
            StructuredFinish::FinishRegionOuts {
                dst_region,
                old_outs,
                span,
            } => {
                let mapped = self.materialize_vals(&old_outs, dst_region, span);
                let res = self.builder.set_region_results(dst_region, &mapped);
                self.latch_zir(res, ());
            }
        }
    }

    fn finish_par_bool(&mut self, p: ParBoolFinish) {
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
        reason = "gamma partial evaluation threads frame, node id, branches, operands, facts, and span"
    )]
    fn step_gamma(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        branches: IdSpan,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let br_ids = self.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
        let old_pred = old_ins[0];
        let old_fwd = &old_ins[1..];
        let isolated = self.is_node_security_isolated(nid, old_ins);

        if !isolated
            && let Some(sel) = self.get_const(old_pred).cloned()
            && let Some(taken_idx) = static_gamma_branch_index(&sel, br_ids.len())
        {
            if self.hint_guard_set.contains(&nid) {
                self.stats.resolved_hint_guards += 1;
            }
            self.splice_gamma_arm(rw, &br_ids, taken_idx, old_fwd, old_outs, span);
            return;
        }
        if self.hint_guard_set.contains(&nid) {
            self.latch_err(MixError::UnresolvedHintGuard {
                node: nid,
                func: rw.func_id,
            });
            return;
        }
        if !isolated
            && !self.budget.limit_hit
            && self.config.enable_jones_trick
            && let Some(trick) = self.bta.trick_for_consumer(nid).cloned()
            && self.get_const(trick.value).is_none()
        {
            self.start_gamma_trick(rw, nid, branches, old_ins, old_outs, out_facts, span, trick);
            return;
        }
        self.emit_residual_gamma(rw, &br_ids, old_pred, old_fwd, old_outs, out_facts, span);
    }

    pub(crate) fn splice_gamma_arm(
        &mut self,
        rw: &mut MixRegionWork,
        br_ids: &[RegionId],
        taken_idx: usize,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let taken_rid = br_ids[taken_idx];
        for (i, &br_rid) in br_ids.iter().enumerate() {
            if i != taken_idx {
                self.stats.pruned_branches += 1;
                mark_dead_region_subtree_pruned(self.src, br_rid, &mut self.side_table);
            }
        }
        let mut spliced_params = Vec::with_capacity(old_fwd.len());
        let taken_params = self
            .src
            .regions
            .get(taken_rid)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        for (idx, &of) in old_fwd.iter().enumerate() {
            let c = (!self.is_security_isolated(of))
                .then(|| self.get_const(of).cloned())
                .flatten();
            let v = if c.is_some() {
                None
            } else {
                Some(self.materialize_val(of, dst_region, span))
            };
            spliced_params.push(v);
            if let Some(&tp) = taken_params.get(idx) {
                self.bind_entry(tp, v, c);
            }
        }
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        let nodes = self.topo_nodes(taken_rid);
        self.stack.push(MixWorkItem::Region(MixRegionWork {
            src_region: taken_rid,
            dst_region,
            func_id,
            nodes,
            cursor: 0,
            spliced: true,
            spliced_params,
            splice_outputs: Some(old_outs.to_vec()),
            is_fn_root: false,
            param_remap: None,
            return_span: None,
            pure_cse: zed_hash::FastHashMap::default(),
        }));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "residual gamma creation threads frame, branch ids, predicate, forwarded args, outs, facts, and span"
    )]
    pub(crate) fn emit_residual_gamma(
        &mut self,
        rw: &mut MixRegionWork,
        br_ids: &[RegionId],
        old_pred: ValueId,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let new_pred = self.materialize_val(old_pred, dst_region, span);
        let new_fwd = self.materialize_vals(old_fwd, dst_region, span);
        let (new_branches, frames) =
            self.map_branch_work(RegionKind::GammaBranch, br_ids, old_fwd, func_id);
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::Gamma(GammaFinish {
                dst_region,
                new_pred,
                new_fwd,
                new_branches,
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        for f in frames.into_iter().rev() {
            self.stack.push(f);
        }
    }

    fn map_branch_work(
        &mut self,
        kind: RegionKind,
        br_ids: &[RegionId],
        old_fwd: &[ValueId],
        func_id: FuncId,
    ) -> (Vec<RegionId>, Vec<MixWorkItem>) {
        let mut new_branches = Vec::with_capacity(br_ids.len());
        let mut frames = Vec::with_capacity(br_ids.len());
        for &br_rid in br_ids {
            let new_br = self.create_mapped_region(kind, br_rid, old_fwd, true);
            new_branches.push(new_br);
            let nodes = self.topo_nodes(br_rid);
            frames.push(MixWorkItem::Region(MixRegionWork::normal(
                br_rid, new_br, func_id, nodes,
            )));
        }
        (new_branches, frames)
    }

    fn step_par_bool(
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

    #[expect(
        clippy::too_many_arguments,
        reason = "lambda rewrite threads frame, body, arities, captures, output, fact, and span"
    )]
    fn step_lambda(
        &mut self,
        rw: &mut MixRegionWork,
        body: RegionId,
        arities: (u32, u32),
        old_caps: &[ValueId],
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let new_caps = self.materialize_vals(old_caps, dst_region, span);
        let new_body = self.create_mapped_region(RegionKind::Lambda, body, &[], false);
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::Lambda(
                LambdaFinish {
                    dst_region,
                    new_body,
                    param_count: arities.0,
                    result_count: arities.1,
                    new_caps,
                    old_out,
                    out_fact,
                    span,
                },
            )));
        let nodes = self.topo_nodes(body);
        self.stack.push(MixWorkItem::Region(MixRegionWork::normal(
            body, new_body, func_id, nodes,
        )));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "else-handle rewrite threads frame, body, arms, default, inputs, outputs, facts, and span"
    )]
    fn step_else_handle(
        &mut self,
        rw: &mut MixRegionWork,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let new_fwd = self.materialize_vals(old_fwd, dst_region, span);
        let old_arms = self.src.else_arms(arms).unwrap_or(&[]).to_vec();
        let new_body = self.create_mapped_region(RegionKind::ElseBody, body, old_fwd, true);
        let mut child_frames = vec![(body, new_body)];
        let mut new_arms = Vec::with_capacity(old_arms.len());
        for arm in &old_arms {
            let new_arm_rid =
                self.create_mapped_region(RegionKind::ElseHandler, arm.handler, &[], false);
            new_arms.push(ElseArm {
                atom: arm.atom,
                handler: new_arm_rid,
            });
            child_frames.push((arm.handler, new_arm_rid));
        }
        let new_default = default_arm.map(|def_rid| {
            let nr = self.create_mapped_region(RegionKind::ElseHandler, def_rid, &[], false);
            child_frames.push((def_rid, nr));
            nr
        });
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::Else(ElseFinish {
                dst_region,
                new_body,
                new_arms,
                new_default,
                new_fwd,
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        for (src_r, dst_r) in child_frames.into_iter().rev() {
            let nodes = self.topo_nodes(src_r);
            self.stack.push(MixWorkItem::Region(MixRegionWork::normal(
                src_r, dst_r, func_id, nodes,
            )));
        }
    }
}

pub(crate) fn static_gamma_branch_index(sel: &ConstVal, count: usize) -> Option<usize> {
    match sel {
        ConstVal::Bool(b) if count == 2 => Some(usize::from(*b)),
        ConstVal::Int(n) => {
            let idx = n.to_i64().and_then(|v| usize::try_from(v).ok())?;
            (idx < count).then_some(idx)
        }
        _ => None,
    }
}
