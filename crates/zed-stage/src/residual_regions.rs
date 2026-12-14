//! Structured child-region (`Gamma`, `Lambda`, `Theta`, `ElseHandle`) rewrite
//! methods and completion payloads for [`ResidualRewriter`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, IdSpan, NodeId, ParBoolOp, RegionId, RegionKind, ValueId, ZirError,
};

use crate::residual_rewrite::{RegionWork, ResidualRewriter, WorkItem, empty_region_work};
use crate::residual_topo::{mark_dead_region_subtree_pruned, param_specs_for};

pub(crate) enum StructuredFinish {
    Gamma(GammaFinish),
    Lambda(LambdaFinish),
    Theta(ThetaFinish),
    Else(ElseFinish),
    ParBool(ParBoolFinish),
}

pub(crate) struct ParBoolFinish {
    old_nid: NodeId,
    dst_region: RegionId,
    op: ParBoolOp,
    full_scan: bool,
    new_fwd: Vec<ValueId>,
    new_branches: Vec<RegionId>,
    old_out: ValueId,
    out_fact: EdgeFact,
    span: Span,
}

pub(crate) struct GammaFinish {
    old_nid: NodeId,
    dst_region: RegionId,
    new_pred: ValueId,
    new_fwd: Vec<ValueId>,
    new_branches: Vec<RegionId>,
    old_outs: Vec<ValueId>,
    out_facts: Vec<EdgeFact>,
    span: Span,
}

pub(crate) struct LambdaFinish {
    old_nid: NodeId,
    dst_region: RegionId,
    new_body: RegionId,
    param_count: u32,
    result_count: u32,
    new_caps: Vec<ValueId>,
    old_out: ValueId,
    out_fact: EdgeFact,
    span: Span,
}

pub(crate) struct ThetaFinish {
    old_nid: NodeId,
    dst_region: RegionId,
    new_body: RegionId,
    new_carried: Vec<ValueId>,
    old_outs: Vec<ValueId>,
    out_facts: Vec<EdgeFact>,
    span: Span,
}

pub(crate) struct ElseFinish {
    old_nid: NodeId,
    dst_region: RegionId,
    new_body: RegionId,
    new_arms: Vec<ElseArm>,
    new_default: Option<RegionId>,
    new_fwd: Vec<ValueId>,
    old_outs: Vec<ValueId>,
    out_facts: Vec<EdgeFact>,
    span: Span,
}

impl RegionWork {
    pub(crate) fn normal(src_region: RegionId, dst_region: RegionId, nodes: Vec<NodeId>) -> Self {
        Self {
            src_region,
            dst_region,
            nodes,
            cursor: 0,
            spliced: false,
            spliced_params: Vec::new(),
            splice_outputs: None,
            return_span: None,
        }
    }
}

impl ResidualRewriter<'_> {
    pub(crate) fn scope_predicate(&mut self, value: ValueId, truth: Option<bool>) {
        if let Some(truth) = truth {
            self.branch_truth.insert(value, truth);
        } else {
            self.branch_truth.remove(&value);
        }
    }

    pub(crate) fn finish_structured_item(&mut self, item: StructuredFinish) {
        match item {
            StructuredFinish::Gamma(g) => {
                let res = self.builder.emit_gamma(
                    g.dst_region,
                    g.new_pred,
                    &g.new_fwd,
                    &g.new_branches,
                    &g.out_facts,
                    g.span,
                );
                let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
                self.record_node_outs(g.old_nid, new_nid, &g.old_outs, &outs);
            }
            StructuredFinish::Lambda(l) => {
                let res = self.builder.emit_lambda(
                    l.dst_region,
                    l.new_body,
                    l.param_count,
                    l.result_count,
                    &l.new_caps,
                    l.out_fact,
                    l.span,
                );
                let (new_nid, out) = self.latch(res, (NodeId(0), ValueId(0)));
                self.record_node_outs(l.old_nid, new_nid, &[l.old_out], &[out]);
            }
            StructuredFinish::Theta(t) => {
                let res = self.builder.emit_theta(
                    t.dst_region,
                    t.new_body,
                    &t.new_carried,
                    &t.out_facts,
                    t.span,
                );
                let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
                self.record_node_outs(t.old_nid, new_nid, &t.old_outs, &outs);
            }
            StructuredFinish::Else(e) => {
                let res = self.builder.emit_else_handle(
                    e.dst_region,
                    e.new_body,
                    &e.new_arms,
                    e.new_default,
                    &e.new_fwd,
                    &e.out_facts,
                    e.span,
                );
                let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
                self.record_node_outs(e.old_nid, new_nid, &e.old_outs, &outs);
            }
            StructuredFinish::ParBool(p) => {
                let res = self.builder.emit_par_bool(
                    p.dst_region,
                    p.op,
                    p.full_scan,
                    &p.new_fwd,
                    &p.new_branches,
                    p.out_fact,
                    p.span,
                );
                let (new_nid, out) = self.latch(res, (NodeId(0), ValueId(0)));
                self.record_node_outs(p.old_nid, new_nid, &[p.old_out], &[out]);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "gamma rewrite threads parent work frame, node, branches, inputs, outputs, facts, and span"
    )]
    pub(crate) fn step_gamma(
        &mut self,
        rw: &mut RegionWork,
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
        let new_fwd = self.map_vals(old_fwd);

        let binary = br_ids.len() == 2;
        let known = match self.val_const(old_pred) {
            Some(ConstVal::Bool(b)) => Some(*b),
            _ => self.branch_truth.get(&old_pred).copied(),
        };
        if binary
            && !self.cur_func_cryptosafe
            && let Some(b) = known
        {
            let taken_rid = br_ids[usize::from(b)];
            let dead_rid = br_ids[usize::from(!b)];
            self.splice_gamma_branch(rw, taken_rid, dead_rid, old_fwd, new_fwd, old_outs);
            return;
        }

        let dst_region = rw.dst_region;
        let new_pred = self.map_val(old_pred);
        let mut new_branches = Vec::with_capacity(br_ids.len());
        let mut branch_frames = Vec::with_capacity(br_ids.len());
        for (index, &br_rid) in br_ids.iter().enumerate() {
            let new_br = self.create_mapped_region(RegionKind::GammaBranch, br_rid, old_fwd, true);
            new_branches.push(new_br);
            let nodes = self.fold_cache.topo_vec(self.src, br_rid);
            // Both tests select an arm from the same immutable SSA value.
            // The equality holds for this arm and expires before its sibling.
            if binary {
                branch_frames.push(WorkItem::Predicate(old_pred, Some(index == 1)));
            }
            branch_frames.push(WorkItem::Region(RegionWork::normal(br_rid, new_br, nodes)));
            if binary {
                branch_frames.push(WorkItem::Predicate(old_pred, None));
            }
        }
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        self.stack
            .push(WorkItem::Finish(StructuredFinish::Gamma(GammaFinish {
                old_nid: nid,
                dst_region,
                new_pred,
                new_fwd,
                new_branches,
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        for bf in branch_frames.into_iter().rev() {
            self.stack.push(bf);
        }
    }

    fn splice_gamma_branch(
        &mut self,
        rw: &mut RegionWork,
        taken_rid: RegionId,
        dead_rid: RegionId,
        old_fwd: &[ValueId],
        new_fwd: Vec<ValueId>,
        old_outs: &[ValueId],
    ) {
        let dst_region = rw.dst_region;
        self.pruned_branches += 1;
        mark_dead_region_subtree_pruned(self.src, dead_rid, &mut self.side_table);
        if let Some(taken_reg) = self.src.regions.get(taken_rid) {
            for ((&tp, &nf), &of) in taken_reg
                .params
                .iter()
                .zip(new_fwd.iter())
                .zip(old_fwd.iter())
            {
                self.val_map[tp.index()] = Some(nf);
                if let Some(&cref) = self.val_consts.get(&of) {
                    self.val_consts.insert(tp, cref);
                }
            }
        }
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        let nodes = self.fold_cache.topo_vec(self.src, taken_rid);
        self.stack.push(WorkItem::Region(RegionWork {
            src_region: taken_rid,
            dst_region,
            nodes,
            cursor: 0,
            spliced: true,
            spliced_params: new_fwd,
            splice_outputs: Some(old_outs.to_vec()),
            return_span: None,
        }));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "lambda rewrite threads frame, node, body, arities, captures, output, fact, and span"
    )]
    pub(crate) fn step_lambda(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        body: RegionId,
        arities: (u32, u32),
        old_caps: &[ValueId],
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let new_caps = self.map_vals(old_caps);
        let new_body = self.create_mapped_region(RegionKind::Lambda, body, &[], false);
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        self.stack
            .push(WorkItem::Finish(StructuredFinish::Lambda(LambdaFinish {
                old_nid: nid,
                dst_region,
                new_body,
                param_count: arities.0,
                result_count: arities.1,
                new_caps,
                old_out,
                out_fact,
                span,
            })));
        let nodes = self.fold_cache.topo_vec(self.src, body);
        self.stack
            .push(WorkItem::Region(RegionWork::normal(body, new_body, nodes)));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "theta rewrite threads frame, node, body, carried values, outputs, facts, and span"
    )]
    pub(crate) fn step_theta(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        body: RegionId,
        old_carried: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let new_carried = self.map_vals(old_carried);
        let new_body = self.create_mapped_region(RegionKind::ThetaBody, body, &[], false);
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        self.stack
            .push(WorkItem::Finish(StructuredFinish::Theta(ThetaFinish {
                old_nid: nid,
                dst_region,
                new_body,
                new_carried,
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        let nodes = self.fold_cache.topo_vec(self.src, body);
        self.stack
            .push(WorkItem::Region(RegionWork::normal(body, new_body, nodes)));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "else-handle rewrite threads frame, node, body, arms, default, inputs, outputs, facts, and span"
    )]
    pub(crate) fn step_else_handle(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let new_fwd = self.map_vals(old_fwd);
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
        let new_default = if let Some(def_rid) = default_arm {
            let nr = self.create_mapped_region(RegionKind::ElseHandler, def_rid, &[], false);
            child_frames.push((def_rid, nr));
            Some(nr)
        } else {
            None
        };
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        self.stack
            .push(WorkItem::Finish(StructuredFinish::Else(ElseFinish {
                old_nid: nid,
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
            let nodes = self.fold_cache.topo_vec(self.src, src_r);
            self.stack
                .push(WorkItem::Region(RegionWork::normal(src_r, dst_r, nodes)));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "par-bool rewrite threads frame, node, metadata, inputs, outputs, facts, and span"
    )]
    pub(crate) fn step_par_bool(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        meta: (ParBoolOp, bool, IdSpan),
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let (op, full_scan, branches) = meta;
        let dst_region = rw.dst_region;
        let new_fwd = self.map_vals(old_fwd);
        let br_ids = self.src.par_bool_branches(branches).unwrap_or(&[]).to_vec();
        let mut new_branches = Vec::with_capacity(br_ids.len());
        let mut branch_frames = Vec::with_capacity(br_ids.len());
        for &br_rid in &br_ids {
            let new_br =
                self.create_mapped_region(RegionKind::ParBoolBranch, br_rid, old_fwd, true);
            new_branches.push(new_br);
            let nodes = self.fold_cache.topo_vec(self.src, br_rid);
            branch_frames.push(WorkItem::Region(RegionWork::normal(br_rid, new_br, nodes)));
        }
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        self.stack
            .push(WorkItem::Finish(StructuredFinish::ParBool(ParBoolFinish {
                old_nid: nid,
                dst_region,
                op,
                full_scan,
                new_fwd,
                new_branches,
                old_out: old_outs.first().copied().unwrap_or(ValueId(0)),
                out_fact: out_facts.first().cloned().unwrap_or_default(),
                span,
            })));
        for bf in branch_frames.into_iter().rev() {
            self.stack.push(bf);
        }
    }

    pub(crate) fn create_mapped_region(
        &mut self,
        kind: RegionKind,
        src_rid: RegionId,
        fwd_consts: &[ValueId],
        propagate_fwd_consts: bool,
    ) -> RegionId {
        let Some(old_reg) = self.src.regions.get(src_rid) else {
            let err = ZirError::RegionOutOfBounds {
                region: src_rid,
                count: self.src.regions.len(),
            };
            self.latch(Err::<(), _>(err), ());
            return RegionId(0);
        };
        let specs = param_specs_for(self.src, &old_reg.params);
        let res = self.builder.create_region(kind, &specs);
        let (new_rid, new_params) = self.latch(res, (RegionId(0), Vec::new()));
        for (idx, (&old_p, &new_p)) in old_reg.params.iter().zip(new_params.iter()).enumerate() {
            self.val_map[old_p.index()] = Some(new_p);
            if propagate_fwd_consts
                && let Some(&of) = fwd_consts.get(idx)
                && let Some(&cref) = self.val_consts.get(&of)
            {
                self.val_consts.insert(old_p, cref);
            }
        }
        new_rid
    }
}
