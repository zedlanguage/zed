//! Structured region (`Gamma`, `Lambda`, `Theta`) lowering and static branch
//! splicing for [`CandidateFolder`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, ParBoolOp, RegionId, RegionKind,
    ValueId, ZirError,
};

use crate::residual_topo::param_specs_for;
use crate::spec_dedup::fold::{CandidateFolder, RegionWork, WorkItem};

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
    pub(crate) old_nid: NodeId,
    pub(crate) dst_region: RegionId,
    pub(crate) new_body: RegionId,
    pub(crate) new_arms: Vec<ElseArm>,
    pub(crate) new_default: Option<RegionId>,
    pub(crate) new_fwd: Vec<ValueId>,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

impl CandidateFolder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "structured dispatch threads frame, node, kind, operands, facts, and span"
    )]
    pub(crate) fn step_structured_node(
        &mut self,
        rw: &mut RegionWork,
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
            }
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => {
                self.step_lambda(
                    rw,
                    nid,
                    body,
                    (param_count, result_count),
                    old_ins,
                    old_outs[0],
                    out_facts[0].clone(),
                    span,
                );
            }
            NodeKind::Theta { body } => {
                self.step_theta(rw, nid, body, old_ins, old_outs, out_facts, span);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.step_else_handle(
                    rw,
                    nid,
                    body,
                    arms,
                    default_arm,
                    old_ins,
                    old_outs,
                    out_facts,
                    span,
                );
            }
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => {
                self.step_par_bool(
                    rw,
                    nid,
                    (op, full_scan, branches),
                    old_ins,
                    old_outs[0],
                    out_facts[0].clone(),
                    span,
                );
            }
            _ => return false,
        }
        true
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
                let (new_nid, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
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
                let (new_nid, out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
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
                let (new_nid, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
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
                let (new_nid, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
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
                let (new_nid, out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
                self.record_node_outs(p.old_nid, new_nid, &[p.old_out], &[out]);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ParBool lowering threads frame, node, metadata, inputs, output, fact, and span"
    )]
    fn step_par_bool(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        meta: (ParBoolOp, bool, IdSpan),
        old_ins: &[ValueId],
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    ) {
        let (op, full_scan, branches) = meta;
        let br_ids = self.src.par_bool_branches(branches).unwrap_or(&[]).to_vec();
        let dst_region = rw.dst_region;
        let new_fwd = self.materialize_vals(old_ins);
        let mut new_branches = Vec::with_capacity(br_ids.len());
        let mut branch_frames = Vec::with_capacity(br_ids.len());
        for &br_rid in &br_ids {
            let new_br =
                self.create_mapped_region(RegionKind::ParBoolBranch, br_rid, old_ins, true);
            new_branches.push(new_br);
            let nodes = self.fold_cache.topo_vec(self.src, br_rid);
            self.record_touched_region_keypaths(br_rid);
            branch_frames.push(WorkItem::Region(RegionWork::normal(
                br_rid, new_br, nodes, false,
            )));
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
                old_out,
                out_fact,
                span,
            })));
        for bf in branch_frames.into_iter().rev() {
            self.stack.push(bf);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "gamma lowering threads frame, node, branches, inputs, outputs, facts, and span"
    )]
    fn step_gamma(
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
        if br_ids.len() == 2
            && !self.cur_func_cryptosafe
            && let Some(ConstVal::Bool(b)) = self.lookup_const(old_pred).cloned()
        {
            if self.any_const_from_param(&[old_pred]) {
                self.active_clone_simplified = true;
            }
            let taken_rid = br_ids[usize::from(b)];
            self.splice_region_with_fwd(rw, taken_rid, old_fwd, old_outs);
            return;
        }
        let dst_region = rw.dst_region;
        let new_pred = self.materialize_val(old_pred);
        let new_fwd = self.materialize_vals(old_fwd);
        let mut new_branches = Vec::with_capacity(br_ids.len());
        let mut branch_frames = Vec::with_capacity(br_ids.len());
        for &br_rid in &br_ids {
            let new_br = self.create_mapped_region(RegionKind::GammaBranch, br_rid, old_fwd, true);
            new_branches.push(new_br);
            let nodes = self.fold_cache.topo_vec(self.src, br_rid);
            self.record_touched_region_keypaths(br_rid);
            branch_frames.push(WorkItem::Region(RegionWork::normal(
                br_rid, new_br, nodes, false,
            )));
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

    fn splice_region_with_fwd(
        &mut self,
        rw: &mut RegionWork,
        taken_rid: RegionId,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
    ) {
        let dst_region = rw.dst_region;
        let mut spliced_params = Vec::with_capacity(old_fwd.len());
        if let Some(taken_reg) = self.src.regions.get(taken_rid) {
            let tparams = taken_reg.params.clone();
            for (&tp, &of) in tparams.iter().zip(old_fwd.iter()) {
                if let Some(lc) = self.lazy_consts.get(&of).cloned() {
                    self.record_lazy_const_tagged(tp, lc.val, dst_region, lc.span, lc.from_param);
                    spliced_params.push(ValueId(0));
                } else {
                    let nf = self.materialize_val(of);
                    self.set_val(tp, nf);
                    spliced_params.push(nf);
                }
            }
        }
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        let nodes = self.fold_cache.topo_vec(self.src, taken_rid);
        self.record_touched_region_keypaths(taken_rid);
        self.stack.push(WorkItem::Region(RegionWork {
            src_region: taken_rid,
            dst_region,
            nodes,
            cursor: 0,
            is_fn_root: false,
            spliced: true,
            spliced_params,
            splice_outputs: Some(old_outs.to_vec()),
            return_span: None,
        }));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "lambda lowering threads frame, node, body, arities, captures, output, fact, and span"
    )]
    fn step_lambda(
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
        let new_caps = self.materialize_vals(old_caps);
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
        self.record_touched_region_keypaths(body);
        self.stack.push(WorkItem::Region(RegionWork::normal(
            body, new_body, nodes, false,
        )));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "theta lowering threads frame, node, body, carried inputs, outputs, facts, and span"
    )]
    fn step_theta(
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
        let new_carried = self.materialize_vals(old_carried);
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
        self.record_touched_region_keypaths(body);
        self.stack.push(WorkItem::Region(RegionWork::normal(
            body, new_body, nodes, false,
        )));
    }

    pub(crate) fn create_mapped_region(
        &mut self,
        kind: RegionKind,
        src_rid: RegionId,
        fwd_consts: &[ValueId],
        propagate_fwd_consts: bool,
    ) -> RegionId {
        let Some(old_reg) = self.src.regions.get(src_rid) else {
            self.latch_zir(
                Err::<(), _>(ZirError::RegionOutOfBounds {
                    region: src_rid,
                    count: self.src.regions.len(),
                }),
                (),
            );
            return RegionId(0);
        };
        let old_params = old_reg.params.clone();
        let specs = param_specs_for(self.src, &old_params);
        let res = self.builder.create_region(kind, &specs);
        let (new_rid, new_params) = self.latch_zir(res, (RegionId(0), Vec::new()));
        for (idx, (&old_p, &new_p)) in old_params.iter().zip(new_params.iter()).enumerate() {
            self.set_val(old_p, new_p);
            if propagate_fwd_consts
                && let Some(&of) = fwd_consts.get(idx)
                && let Some(lc) = self.lazy_consts.get(&of).cloned()
            {
                self.record_lazy_const_tagged(old_p, lc.val, new_rid, lc.span, lc.from_param);
            }
        }
        new_rid
    }
}

pub(crate) fn empty_region_work() -> RegionWork {
    RegionWork::normal(RegionId(0), RegionId(0), Vec::new(), false)
}
