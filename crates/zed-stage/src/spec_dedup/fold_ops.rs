//! Work-stack loop and leaf node (`Const`, `LoadParam`, `Prim`, `Apply`,
//! `PortCall`, `Return`) lowering/folding methods for [`CandidateFolder`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirError,
};

use crate::eval_ops::eval_zir_prim_const;
use crate::residual_fold::fold_direct_pure_call;
use crate::spec::SpecId;
use crate::spec_dedup::fold::{CandidateFolder, RegionWork, WorkItem};
use crate::spec_dedup::fold_regions::empty_region_work;

impl CandidateFolder<'_> {
    pub(crate) fn drain_work_stack(&mut self) {
        while let Some(item) = self.stack.pop() {
            if self.first_err.is_some() {
                self.stack.clear();
                break;
            }
            match item {
                WorkItem::Region(mut rw) => {
                    if rw.cursor < rw.nodes.len() {
                        let nid = rw.nodes[rw.cursor];
                        rw.cursor += 1;
                        self.step_node(&mut rw, nid);
                    } else {
                        self.finish_region(rw);
                    }
                }
                WorkItem::Finish(fin) => self.finish_structured_item(fin),
            }
        }
    }

    fn finish_region(&mut self, rw: RegionWork) {
        let Some(old_reg) = self.src.regions.get(rw.src_region) else {
            return;
        };
        if rw.spliced {
            if let Some(outs) = rw.splice_outputs {
                for (&old_out, &taken_res) in outs.iter().zip(old_reg.results.iter()) {
                    if let Some(v) = self.get_val(taken_res) {
                        self.set_val(old_out, v);
                    } else if let Some(lc) = self.lazy_consts.get(&taken_res).cloned() {
                        self.record_lazy_const_tagged(
                            old_out,
                            lc.val,
                            rw.dst_region,
                            lc.span,
                            lc.from_param,
                        );
                    } else {
                        let mapped = self.materialize_val(taken_res);
                        self.set_val(old_out, mapped);
                    }
                }
            }
            return;
        }
        let mapped_results = self.materialize_vals(&old_reg.results);
        let set_res = self
            .builder
            .set_region_results(rw.dst_region, &mapped_results);
        self.latch_zir(set_res, ());
        if let Some(ret_span) = rw.return_span {
            let ret_res = self
                .builder
                .emit_return(rw.dst_region, &mapped_results, ret_span);
            let _ = self.latch_zir(ret_res, NodeId(0));
        }
    }

    fn step_node(&mut self, rw: &mut RegionWork, nid: NodeId) {
        if !self.charge_node(0) {
            return;
        }
        let Some(node) = self.src.nodes.get(nid) else {
            let err = ZirError::NodeOutOfBounds {
                node: nid,
                count: self.src.nodes.len(),
            };
            self.latch_zir(Err::<(), _>(err), ());
            return;
        };
        let kind = node.kind;
        let span = self.src.node_span(nid).unwrap_or_else(Span::synthetic);
        let old_ins = self.src.node_inputs(nid).unwrap_or(&[]).to_vec();
        let old_outs = self.src.node_outputs(nid).unwrap_or(&[]).to_vec();
        let out_facts: Vec<EdgeFact> = old_outs
            .iter()
            .map(|&v| self.src.edge_fact(v).cloned().unwrap_or_default())
            .collect();

        if self.step_structured_node(rw, nid, kind, &old_ins, &old_outs, &out_facts, span) {
            return;
        }
        self.step_leaf_node(rw, nid, kind, &old_ins, &old_outs, &out_facts, span);
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "leaf dispatch threads frame, node, kind, operands, facts, and span"
    )]
    fn step_leaf_node(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        match kind {
            NodeKind::Const(cid) => {
                if let Some(cval) = self.src.const_val(cid).cloned() {
                    if let Some(impure_fact) = out_facts
                        .first()
                        .filter(|f| f.purity == zed_zir::Purity::Impure)
                    {
                        let res =
                            self.builder
                                .emit_const(rw.dst_region, cval, impure_fact.clone(), span);
                        let (new_nid, new_out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
                        self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
                    } else {
                        self.record_lazy_const(old_outs[0], cval, rw.dst_region, span);
                    }
                } else {
                    self.latch_zir(
                        Err::<(), _>(ZirError::ConstOutOfBounds {
                            constant: cid,
                            count: self.src.consts.len(),
                        }),
                        (),
                    );
                }
            }
            NodeKind::LoadParam { index } => {
                self.step_load_param(rw, nid, index, old_outs, out_facts, span);
            }
            NodeKind::Return => {
                if !rw.spliced {
                    rw.return_span = Some(span);
                }
            }
            NodeKind::Prim(op) => {
                self.step_prim(rw.dst_region, nid, op, old_ins, old_outs, out_facts, span);
            }
            NodeKind::Apply { target } => {
                self.step_apply(
                    rw.dst_region,
                    nid,
                    target,
                    old_ins,
                    old_outs,
                    out_facts,
                    span,
                );
            }
            NodeKind::PortCall { port, op } => {
                let new_ins = self.materialize_vals(old_ins);
                let res =
                    self.builder
                        .emit_port_call(rw.dst_region, port, op, &new_ins, out_facts, span);
                let (new_nid, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
                self.record_node_outs(nid, new_nid, old_outs, &outs);
            }
            _ => {}
        }
    }

    fn step_load_param(
        &mut self,
        rw: &RegionWork,
        nid: NodeId,
        index: u32,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let src_pvid = self
            .src
            .regions
            .get(rw.src_region)
            .and_then(|r| r.params.get(index as usize))
            .copied();
        if rw.spliced {
            if let Some(pvid) = src_pvid
                && let Some(lc) = self.lazy_consts.get(&pvid).cloned()
            {
                self.record_lazy_const_tagged(
                    old_outs[0],
                    lc.val,
                    rw.dst_region,
                    lc.span,
                    lc.from_param,
                );
                return;
            }
            if let Some(&mapped) = rw.spliced_params.get(index as usize) {
                self.set_val(old_outs[0], mapped);
            }
            return;
        }
        let mapped_index = if rw.is_fn_root
            && let Some(remap) = self.active_param_remap.as_ref()
        {
            match remap.get(index as usize).copied().flatten() {
                Some(new_idx) => new_idx,
                None => {
                    if let Some(pvid) = src_pvid
                        && let Some(lc) = self.lazy_consts.get(&pvid).cloned()
                    {
                        self.record_lazy_const_tagged(
                            old_outs[0],
                            lc.val,
                            rw.dst_region,
                            lc.span,
                            lc.from_param,
                        );
                    }
                    return;
                }
            }
        } else {
            index
        };
        let res =
            self.builder
                .emit_load_param(rw.dst_region, mapped_index, out_facts[0].clone(), span);
        let (new_nid, new_out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
        if let Some(pvid) = src_pvid
            && let Some(&g) = self.closure_params.get(&pvid)
        {
            self.closure_params.insert(old_outs[0], g);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "prim rewrite threads region, node, op, inputs, outputs, facts, and span"
    )]
    fn step_prim(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        if !old_outs.is_empty()
            && old_ins.iter().all(|v| self.lazy_consts.contains_key(v))
            && self.budget.fold_budget.tick()
            && let Some(cval) = eval_zir_prim_const(
                op,
                old_ins,
                |v| self.lookup_const(v),
                self.budget.fold_budget.max_pow_bits(),
            )
            && self.budget.fold_budget.can_fit_val(&cval)
        {
            let from_p = self.any_const_from_param(old_ins);
            if from_p {
                self.active_clone_simplified = true;
            }
            self.record_lazy_const_tagged(old_outs[0], cval, dst_region, span, from_p);
            return;
        }
        let new_ins = self.materialize_vals(old_ins);
        if !self.charge_node(0) {
            return;
        }
        let res = self
            .builder
            .emit_prim(dst_region, op, &new_ins, out_facts[0].clone(), span);
        let (new_nid, new_out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "apply rewrite threads region, node, target, inputs, outputs, facts, and span"
    )]
    fn step_apply(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        target: ApplyTarget,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        match target {
            ApplyTarget::Direct(old_fid) => {
                self.step_direct_apply(
                    dst_region, nid, old_fid, old_ins, old_outs, out_facts, span,
                );
            }
            ApplyTarget::Indirect => {
                self.step_indirect_apply(dst_region, nid, old_ins, old_outs, out_facts, span);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "direct apply rewrite threads region, node, callee, inputs, outputs, facts, and span"
    )]
    fn step_direct_apply(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        old_fid: FuncId,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let key = (self.active_caller_spec, span, old_fid);
        if !self.suppress_callsite_rewrite
            && let Some(Some(SpecId::Clone(ti))) = self.callsite_index.get(&key).copied()
        {
            let t_idx = ti as usize;
            if let Some(cand_fid) = self.clone_cand_fids.get(t_idx).copied().flatten()
                && self.clone_base_arity.get(t_idx).copied() == Some(old_ins.len())
            {
                if let Some(SpecId::Clone(caller_ci)) = self.active_caller_spec
                    && let Some(edges) = self.clone_call_edges.get_mut(caller_ci as usize)
                    && caller_ci as usize != t_idx
                {
                    edges.push(t_idx);
                }
                let filtered: Vec<ValueId> = self.clone_surviving_params[t_idx]
                    .iter()
                    .map(|&p| old_ins[p])
                    .collect();
                let new_ins = self.materialize_vals(&filtered);
                self.emit_apply_node(
                    dst_region,
                    nid,
                    ApplyTarget::Direct(cand_fid),
                    &new_ins,
                    old_outs,
                    out_facts,
                    span,
                );
                return;
            }
        }
        if self.try_fold_pure_call(dst_region, old_fid, old_ins, old_outs, span) {
            return;
        }
        let new_ins = self.materialize_vals(old_ins);
        let mapped = self.base_cand_fids[old_fid.index()];
        self.emit_apply_node(
            dst_region,
            nid,
            ApplyTarget::Direct(mapped),
            &new_ins,
            old_outs,
            out_facts,
            span,
        );
    }

    fn step_indirect_apply(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        if let Some(&callee_val) = old_ins.first()
            && let Some(&callee_def) = self.closure_params.get(&callee_val)
            && let Some(&base_fid) = self.input.func_ids.get(callee_def)
            && let Some(callee_fn) = self.src.funcs.get(base_fid)
            && let Some(callee_reg) = self.src.regions.get(callee_fn.body)
            && callee_reg.params.len() == old_ins.len() - 1
            && callee_reg.results.len() == old_outs.len()
        {
            self.active_clone_simplified = true;
            self.step_direct_apply(
                dst_region,
                nid,
                base_fid,
                &old_ins[1..],
                old_outs,
                out_facts,
                span,
            );
            return;
        }
        let new_ins = self.materialize_vals(old_ins);
        self.emit_apply_node(
            dst_region,
            nid,
            ApplyTarget::Indirect,
            &new_ins,
            old_outs,
            out_facts,
            span,
        );
    }

    fn try_fold_pure_call(
        &mut self,
        dst_region: RegionId,
        old_fid: FuncId,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        span: Span,
    ) -> bool {
        if old_outs.len() != 1
            || !self
                .func_is_pure
                .get(old_fid.index())
                .copied()
                .unwrap_or(false)
        {
            return false;
        }
        let folded = if old_ins.is_empty()
            && let Some(cval_ref) = self.input.settled_fn_consts.get(&old_fid)
        {
            (self.budget.fold_budget.can_fit_val(cval_ref) && self.budget.fold_budget.tick())
                .then(|| cval_ref.clone())
        } else if old_ins.iter().all(|v| self.lazy_consts.contains_key(v)) {
            let lazy = &self.lazy_consts;
            fold_direct_pure_call(
                self.src,
                old_fid,
                old_ins,
                |v| lazy.get(&v).map(|lc| &lc.val),
                self.input.settled_fn_consts,
                &self.func_is_pure,
                self.interner,
                &mut self.fold_cache,
                &mut self.budget.fold_budget,
            )
        } else {
            None
        };
        if let Some(cval) = folded
            && self.budget.fold_budget.can_fit_val(&cval)
        {
            let from_p = self.any_const_from_param(old_ins);
            if from_p {
                self.active_clone_simplified = true;
            }
            self.record_lazy_const_tagged(old_outs[0], cval, dst_region, span, from_p);
            return true;
        }
        false
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "apply emission threads region, node, target, inputs, outputs, facts, and span"
    )]
    fn emit_apply_node(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        target: ApplyTarget,
        new_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        if !self.charge_node(0) {
            return;
        }
        let res = self
            .builder
            .emit_apply(dst_region, target, new_ins, out_facts, span);
        let (new_nid, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
        self.record_node_outs(nid, new_nid, old_outs, &outs);
    }
}
