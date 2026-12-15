//! Lambda, tail-`Apply`, `LoadParam`, `Return`, finish-frame, and leaf node
//! rewriting helpers for [`crate::contify_rewrite::Rewriter`].

use zed_ds::Id;
use zed_span::Span;

use crate::contify::{ContifyDecision, lookup_lambda, rid_idx};
use crate::contify_flow::ValFlow;
use crate::contify_lower::{remap_fact, vid_idx};
use crate::contify_region_ops::{make_param_specs, pair_params};
use crate::contify_rewrite::{
    DeliverTarget, ElseHandleFinish, FinishFrame, RegionFinish, RegionFrame, Rewriter,
    ThetaLoopFinish, WorkFrame,
};
use crate::facts::EdgeFact;
use crate::ir::{ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId};

impl Rewriter<'_> {
    pub(crate) fn emit_prim(
        &mut self,
        rid: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_prim(rid, op, ins, fact, span);
        self.record(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn finish_work_frame(&mut self, frame: FinishFrame) {
        match frame {
            FinishFrame::Lambda {
                old_node,
                dst_region,
                body_rid,
                param_count,
                result_count,
                captures,
                fact,
                span,
            } => {
                let res = self.builder.emit_lambda(
                    dst_region,
                    body_rid,
                    param_count,
                    result_count,
                    &captures,
                    fact,
                    span,
                );
                let out = self.record(res, (NodeId(0), ValueId(0))).1;
                self.bind_old_outputs(old_node, &[out]);
            }
            FinishFrame::Gamma {
                dst_region,
                pred,
                forwarded,
                branches,
                out_facts,
                span,
                deliver,
            } => {
                let res = self
                    .builder
                    .emit_gamma(dst_region, pred, &forwarded, &branches, &out_facts, span);
                let outs = self.record(res, (NodeId(0), Vec::new())).1;
                self.deliver_outputs(deliver, outs);
            }
            FinishFrame::Theta {
                old_node,
                dst_region,
                body_rid,
                carried,
                out_facts,
                span,
            } => {
                let res = self
                    .builder
                    .emit_theta(dst_region, body_rid, &carried, &out_facts, span);
                let outs = self.record(res, (NodeId(0), Vec::new())).1;
                self.bind_old_outputs(old_node, &outs);
            }
            FinishFrame::ElseHandle(eh) => self.finish_else_handle(*eh),
            FinishFrame::ThetaLoop(tl) => self.finish_theta_loop(*tl),
            FinishFrame::ParBool(pb) => self.finish_par_bool(*pb),
            FinishFrame::ParFork(pf) => self.finish_par_fork(*pf),
            FinishFrame::DagSchedule(ds) => self.finish_dag_schedule(*ds),
            FinishFrame::DeliverDirectBranch { dst_region, vals } => {
                self.set_region_results(dst_region, &vals);
            }
            FinishFrame::RestoreUndo(mark) => self.restore_to(mark),
        }
    }

    fn finish_else_handle(&mut self, eh: ElseHandleFinish) {
        let res = self.builder.emit_else_handle(
            eh.dst_region,
            eh.body_rid,
            &eh.arms,
            eh.default_arm,
            &eh.forwarded,
            &eh.out_facts,
            eh.span,
        );
        let outs = self.record(res, (NodeId(0), Vec::new())).1;
        if eh.is_tail_capture {
            self.deliver_to_parent_tail(outs);
        } else {
            self.bind_old_outputs(eh.old_node, &outs);
        }
    }

    fn finish_theta_loop(&mut self, tl: ThetaLoopFinish) {
        let res = self.builder.emit_theta(
            tl.dst_region,
            tl.theta_body,
            &tl.init_carried,
            &tl.carried_facts,
            tl.span,
        );
        let outs = self.record(res, (NodeId(0), Vec::new())).1;
        let offset = outs.len().saturating_sub(tl.outer_count);
        self.deliver_outputs(tl.deliver, outs[offset..].to_vec());
    }

    pub(crate) fn step_load_param(&mut self, rf: RegionFrame, nid: NodeId, index: u32, span: Span) {
        let old_param = self
            .src_region(rf.src_region)
            .and_then(|r| r.params.get(index as usize))
            .copied();
        if old_param.is_some_and(|p| self.is_contified_lambda_val(p)) {
            self.stack.push(WorkFrame::LowerRegion(rf));
            return;
        }
        if rf.inlined {
            if let Some(old_p) = old_param {
                let mapped = self.map_val(old_p);
                self.bind_old_outputs(nid, &[mapped]);
            }
        } else {
            let out_f = self
                .remap_node_out_facts(nid, rf.dst_region)
                .into_iter()
                .next()
                .unwrap_or_else(EdgeFact::unknown);
            let res = self
                .builder
                .emit_load_param(rf.dst_region, index, out_f, span);
            let out = self.record(res, (NodeId(0), ValueId(0))).1;
            self.bind_old_outputs(nid, &[out]);
        }
        self.stack.push(WorkFrame::LowerRegion(rf));
    }

    pub(crate) fn step_return(&mut self, rf: RegionFrame, nid: NodeId, span: Span) {
        if !rf.inlined && !rf.tail_handled && !rf.in_capture && self.exits.is_direct(rf.exit_id) {
            let ins = self.map_node_inputs(nid);
            let res = self.builder.emit_return(rf.dst_region, &ins, span);
            self.record(res, NodeId(0));
        }
        self.stack.push(WorkFrame::LowerRegion(rf));
    }

    pub(crate) fn step_lambda(
        &mut self,
        rf: RegionFrame,
        nid: NodeId,
        body: RegionId,
        param_count: u32,
        result_count: u32,
        span: Span,
    ) {
        if let Some(l_idx) = lookup_lambda(&self.planned.plan.by_node, nid)
            && self.planned.plan.entries[l_idx as usize].1.is_contified()
        {
            self.stack.push(WorkFrame::LowerRegion(rf));
            return;
        }

        let dst = rf.dst_region;
        let captures = self.map_node_inputs(nid);
        let old_body_params = self
            .src_region(body)
            .map_or(&[][..], |r| r.params.as_slice());
        let body_specs = make_param_specs(self.src, old_body_params, &self.region_map, dst);
        let (new_body, new_params) = self.create_region(RegionKind::Lambda, &body_specs);
        self.region_map[rid_idx(body)] = Some(new_body);
        let out_fact = self
            .remap_node_out_facts(nid, dst)
            .into_iter()
            .next()
            .unwrap_or_else(EdgeFact::unknown);

        self.stack.push(WorkFrame::LowerRegion(rf));
        self.stack.push(WorkFrame::Finish(FinishFrame::Lambda {
            old_node: nid,
            dst_region: dst,
            body_rid: new_body,
            param_count,
            result_count,
            captures,
            fact: out_fact,
            span,
        }));
        let bindings = pair_params(old_body_params, &new_params);
        let body_exit = self.direct_exit_for_region(body, new_body);
        self.push_region_frame(
            body,
            new_body,
            false,
            body_exit,
            bindings,
            RegionFinish::SetResults {
                dst_region: new_body,
            },
        );
    }

    pub(crate) fn step_tail_indirect_apply(&mut self, rf: RegionFrame, nid: NodeId, span: Span) {
        let inputs = self.src.node_inputs(nid).unwrap_or(&[]);
        let callee_target =
            inputs
                .first()
                .and_then(|&v| match self.planned.flow.val_flow[vid_idx(v)] {
                    ValFlow::Lambda(l)
                        if self.planned.plan.entries[l as usize].1.is_contified() =>
                    {
                        Some(l)
                    }
                    _ => None,
                });
        let Some(target) = callee_target else {
            self.emit_simple_node(
                nid,
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                },
                rf.dst_region,
                span,
            );
            self.stack.push(WorkFrame::LowerRegion(rf));
            return;
        };

        match self.planned.plan.entries[target as usize].1 {
            ContifyDecision::SingleCall { .. } => {
                self.inline_single_call_tail(rf, target, &inputs[1..]);
            }
            ContifyDecision::JoinPoint { .. }
            | ContifyDecision::LoopScc { .. }
            | ContifyDecision::Kept(_) => {
                self.lower_group_tail_call(rf, nid, target, &inputs[1..], span);
            }
        }
    }

    fn inline_single_call_tail(&mut self, mut rf: RegionFrame, target: u32, raw_args: &[ValueId]) {
        let lam = self.planned.flow.lambdas[target as usize];
        let call_args: Vec<Option<ValueId>> = raw_args
            .iter()
            .map(|&a| (!self.is_contified_lambda_val(a)).then(|| self.map_val(a)))
            .collect();
        let bindings = self.collect_lambda_param_bindings(target, &call_args);
        let dst = rf.dst_region;
        let exit_id = rf.exit_id;
        rf.tail_handled = true;
        self.stack.push(WorkFrame::LowerRegion(rf));
        self.push_region_frame(
            lam.body,
            dst,
            true,
            exit_id,
            bindings,
            RegionFinish::ReturnToParent,
        );
    }

    fn lower_group_tail_call(
        &mut self,
        mut rf: RegionFrame,
        nid: NodeId,
        target: u32,
        raw_args: &[ValueId],
        span: Span,
    ) {
        let Some((gid, state_idx)) = self.planned.member_group[target as usize] else {
            return;
        };
        let real_args = self.collect_real_args(target, raw_args);
        if self.planned.groups[gid as usize].single_entry == Some((nid, state_idx)) {
            let dst = rf.dst_region;
            let (peeled_exit, wrap_steps) = self.peel_exit_for_group(gid, rf.exit_id);
            let deliver = if wrap_steps.is_empty() {
                DeliverTarget::ParentTail
            } else {
                DeliverTarget::Finish(Box::new(RegionFinish::WrapExit {
                    dst_region: dst,
                    wrap_steps,
                    span,
                    next: Box::new(RegionFinish::ReturnToParent),
                }))
            };
            rf.tail_handled = true;
            self.stack.push(WorkFrame::LowerRegion(rf));
            self.push_theta_loop(
                gid,
                dst,
                None,
                state_idx,
                real_args,
                peeled_exit,
                span,
                deliver,
            );
            return;
        }
        let exit_vals = self.emit_exit_for_group_call(
            rf.dst_region,
            gid,
            state_idx,
            &real_args,
            rf.exit_id,
            span,
        );
        rf.tail_handled = true;
        rf.produced_exit = Some(exit_vals);
        self.stack.push(WorkFrame::LowerRegion(rf));
    }

    pub(crate) fn collect_lambda_param_bindings(
        &mut self,
        lam_idx: u32,
        call_args: &[Option<ValueId>],
    ) -> Vec<(ValueId, ValueId)> {
        let lam = self.planned.flow.lambdas[lam_idx as usize];
        let src = self.src;
        let params = src
            .regions
            .get(lam.body)
            .map_or(&[][..], |r| r.params.as_slice());
        let p_cnt = lam.param_count as usize;
        let mut out = Vec::with_capacity(params.len());
        for (k, &arg_opt) in call_args.iter().enumerate() {
            if let (Some(v), Some(&p_vid)) = (arg_opt, params.get(k)) {
                out.push((p_vid, v));
            }
        }
        self.append_capture_bindings(lam.node, params, p_cnt, &mut out);
        out
    }

    pub(crate) fn collect_lambda_real_bindings(
        &mut self,
        lam_idx: u32,
        slot_vals: &[ValueId],
    ) -> Vec<(ValueId, ValueId)> {
        let lam = self.planned.flow.lambdas[lam_idx as usize];
        let src = self.src;
        let params = src
            .regions
            .get(lam.body)
            .map_or(&[][..], |r| r.params.as_slice());
        let p_cnt = lam.param_count as usize;
        let mut out = Vec::with_capacity(params.len());
        for (slot_i, &orig_p) in self.planned.real_param_slots[lam_idx as usize]
            .iter()
            .enumerate()
        {
            if let (Some(&sv), Some(&p_vid)) = (slot_vals.get(slot_i), params.get(orig_p)) {
                out.push((p_vid, sv));
            }
        }
        self.append_capture_bindings(lam.node, params, p_cnt, &mut out);
        out
    }

    fn append_capture_bindings(
        &mut self,
        lam_node: NodeId,
        params: &[ValueId],
        p_cnt: usize,
        out: &mut Vec<(ValueId, ValueId)>,
    ) {
        let src = self.src;
        for (k, &cap) in src.node_inputs(lam_node).unwrap_or(&[]).iter().enumerate() {
            if !self.is_contified_lambda_val(cap)
                && let Some(&p_vid) = params.get(p_cnt + k)
            {
                let mapped = self.map_val(cap);
                out.push((p_vid, mapped));
            }
        }
    }

    fn collect_real_args(&mut self, lam_idx: u32, raw_args: &[ValueId]) -> Vec<ValueId> {
        let slots = &self.planned.real_param_slots[lam_idx as usize];
        let mut out = Vec::with_capacity(slots.len());
        for &k in slots {
            out.push(self.map_val(raw_args[k]));
        }
        out
    }

    pub(crate) fn emit_simple_node(
        &mut self,
        nid: NodeId,
        kind: NodeKind,
        dst_region: RegionId,
        span: Span,
    ) {
        let out_facts = self.remap_node_out_facts(nid, dst_region);
        let new_outs = match kind {
            NodeKind::Const(cid) => {
                let val = self.src.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
                let fact = out_facts
                    .into_iter()
                    .next()
                    .unwrap_or_else(EdgeFact::unknown);
                vec![self.emit_const(dst_region, val, fact, span)]
            }
            NodeKind::Prim(op) => {
                let ins = self.map_node_inputs(nid);
                let fact = out_facts
                    .into_iter()
                    .next()
                    .unwrap_or_else(EdgeFact::unknown);
                let res = self.builder.emit_prim(dst_region, op, &ins, fact, span);
                let (new_nid, out_v) = self.record(res, (NodeId(0), ValueId(0)));
                self.copy_remap_if_present(nid, new_nid);
                vec![out_v]
            }
            NodeKind::Apply { target } => {
                let ins = self.map_node_inputs(nid);
                let mapped_target = match target {
                    ApplyTarget::Direct(fid) => ApplyTarget::Direct(self.func_map[fid.index()]),
                    ApplyTarget::Indirect => ApplyTarget::Indirect,
                };
                let res =
                    self.builder
                        .emit_apply(dst_region, mapped_target, &ins, &out_facts, span);
                self.record(res, (NodeId(0), Vec::new())).1
            }
            NodeKind::PortCall { port, op } => {
                let ins = self.map_node_inputs(nid);
                let res = self
                    .builder
                    .emit_port_call(dst_region, port, op, &ins, &out_facts, span);
                self.record(res, (NodeId(0), Vec::new())).1
            }
            _ => Vec::new(),
        };
        self.bind_old_outputs(nid, &new_outs);
    }

    pub(crate) fn map_node_inputs(&mut self, nid: NodeId) -> Vec<ValueId> {
        let src = self.src;
        let ins = src.node_inputs(nid).unwrap_or(&[]);
        let mut out = Vec::with_capacity(ins.len());
        for &v in ins {
            out.push(self.map_val(v));
        }
        out
    }

    pub(crate) fn remap_node_out_facts(&self, nid: NodeId, dst_region: RegionId) -> Vec<EdgeFact> {
        self.src
            .node_outputs(nid)
            .unwrap_or(&[])
            .iter()
            .map(|&v| match self.src.edge_fact(v) {
                Some(f) => remap_fact(f, &self.region_map, dst_region),
                None => EdgeFact::unknown(),
            })
            .collect()
    }
}
