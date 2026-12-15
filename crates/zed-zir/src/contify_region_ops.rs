//! Structural control-region rewriting (`Gamma`, `ElseHandle`, `Theta`)
//! and branch-parameter specs for [`crate::contify_rewrite::Rewriter`].

use zed_span::Span;

use crate::builder::ParamSpec;
use crate::contify::rid_idx;
use crate::contify_lower::{ExitId, ExitSpec, remap_fact};
use crate::contify_rewrite::{
    DeliverTarget, ElseHandleFinish, FinishFrame, RegionFinish, RegionFrame, Rewriter, WorkFrame,
};
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ElseArm, IdSpan, NodeId, RegionId, RegionKind, ValueId, ZirModule};

impl Rewriter<'_> {
    pub(crate) fn direct_exit_for_region(
        &mut self,
        src_region: RegionId,
        fallback: RegionId,
    ) -> ExitId {
        let res_facts: Vec<EdgeFact> = self
            .src_region(src_region)
            .map_or(&[][..], |r| r.results.as_slice())
            .iter()
            .map(|&v| match self.src.edge_fact(v) {
                Some(f) => remap_fact(f, &self.region_map, fallback),
                None => EdgeFact::unknown(),
            })
            .collect();
        self.exits.push(ExitSpec::Direct {
            result_facts: res_facts,
        })
    }

    pub(crate) fn bind_old_outputs(&mut self, old_node: NodeId, new_outs: &[ValueId]) {
        for (&old_v, &new_v) in self
            .src
            .node_outputs(old_node)
            .unwrap_or(&[])
            .iter()
            .zip(new_outs.iter())
        {
            self.bind_val(old_v, new_v);
            self.queue_keypath_if_present(old_v, new_v);
        }
    }

    pub(crate) fn deliver_to_parent_tail(&mut self, vals: Vec<ValueId>) {
        for frame in self.stack.iter_mut().rev() {
            match frame {
                WorkFrame::Finish(FinishFrame::RestoreUndo(_)) => {}
                WorkFrame::LowerRegion(parent) => {
                    parent.produced_exit = Some(vals);
                    break;
                }
                WorkFrame::Finish(_) => break,
            }
        }
    }

    pub(crate) fn deliver_outputs(&mut self, deliver: DeliverTarget, vals: Vec<ValueId>) {
        match deliver {
            DeliverTarget::BindOldNode(nid) => self.bind_old_outputs(nid, &vals),
            DeliverTarget::ParentTail => self.deliver_to_parent_tail(vals),
            DeliverTarget::Finish(fin) => self.apply_region_finish(*fin, vals),
        }
    }

    pub(crate) fn step_gamma(
        &mut self,
        mut rf: RegionFrame,
        nid: NodeId,
        branches: IdSpan,
        is_tail: bool,
        span: Span,
    ) {
        let inputs = self.src.node_inputs(nid).unwrap_or(&[]);
        let pred = self.map_val(inputs[0]);
        let mut forwarded = Vec::with_capacity(inputs.len().saturating_sub(1));
        for &inp in &inputs[1..] {
            forwarded.push(self.map_or_unit(inp, rf.dst_region, span));
        }
        let br_list = self.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
        let is_capture = is_tail && !self.exits.is_direct(rf.exit_id);
        let out_facts = if is_capture {
            self.exits.exit_facts(rf.exit_id, &self.planned.groups)
        } else {
            self.remap_node_out_facts(nid, rf.dst_region)
        };
        let mut new_branches = Vec::with_capacity(br_list.len());
        for &old_br in &br_list {
            new_branches.push(self.create_mapped_region(
                old_br,
                RegionKind::GammaBranch,
                rf.dst_region,
            ));
        }
        let br_exit = is_capture.then_some(rf.exit_id);
        if is_capture {
            rf.tail_handled = true;
        }
        let dst = rf.dst_region;
        let in_cap = rf.in_capture;
        self.stack.push(WorkFrame::LowerRegion(rf));
        self.stack.push(WorkFrame::Finish(FinishFrame::Gamma {
            dst_region: dst,
            pred,
            forwarded,
            branches: new_branches.clone(),
            out_facts,
            span,
            deliver: if is_capture {
                DeliverTarget::ParentTail
            } else {
                DeliverTarget::BindOldNode(nid)
            },
        }));
        for (&old_br, &new_br) in br_list.iter().zip(new_branches.iter()).rev() {
            self.push_mapped_child(old_br, new_br, br_exit, in_cap, span);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle step requires region frame, node id, body, arms, default arm, tail flag, and span"
    )]
    pub(crate) fn step_else_handle(
        &mut self,
        mut rf: RegionFrame,
        nid: NodeId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        is_tail: bool,
        span: Span,
    ) {
        let inputs = self.src.node_inputs(nid).unwrap_or(&[]);
        let mut forwarded = Vec::with_capacity(inputs.len());
        for &inp in inputs {
            forwarded.push(self.map_or_unit(inp, rf.dst_region, span));
        }
        let is_capture = is_tail && !self.exits.is_direct(rf.exit_id);
        let out_facts = if is_capture {
            self.exits.exit_facts(rf.exit_id, &self.planned.groups)
        } else {
            self.remap_node_out_facts(nid, rf.dst_region)
        };
        let src_arms = self.src.else_arms(arms).unwrap_or(&[]).to_vec();
        let (new_body, new_arms, new_default) =
            self.create_else_regions(body, &src_arms, default_arm, rf.dst_region);

        let capture_exit = is_capture.then_some(rf.exit_id);
        if is_capture {
            rf.tail_handled = true;
        }
        let dst = rf.dst_region;
        let in_cap = rf.in_capture;
        self.stack.push(WorkFrame::LowerRegion(rf));
        self.stack
            .push(WorkFrame::Finish(FinishFrame::ElseHandle(Box::new(
                ElseHandleFinish {
                    old_node: nid,
                    dst_region: dst,
                    body_rid: new_body,
                    arms: new_arms.clone(),
                    default_arm: new_default,
                    forwarded,
                    out_facts,
                    span,
                    is_tail_capture: is_capture,
                },
            ))));
        self.push_else_children(
            body,
            new_body,
            &src_arms,
            &new_arms,
            default_arm,
            new_default,
            capture_exit,
            in_cap,
            span,
        );
    }

    fn create_else_regions(
        &mut self,
        body: RegionId,
        src_arms: &[ElseArm],
        default_arm: Option<RegionId>,
        dst_region: RegionId,
    ) -> (RegionId, Vec<ElseArm>, Option<RegionId>) {
        let new_body = self.create_mapped_region(body, RegionKind::ElseBody, dst_region);
        let mut new_arms = Vec::with_capacity(src_arms.len());
        for arm in src_arms {
            let nh = self.create_mapped_region(arm.handler, RegionKind::ElseHandler, dst_region);
            new_arms.push(ElseArm {
                atom: arm.atom,
                handler: nh,
            });
        }
        let new_default =
            default_arm.map(|d| self.create_mapped_region(d, RegionKind::ElseHandler, dst_region));
        (new_body, new_arms, new_default)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle child scheduling takes body, arms, default arm, capture exit, and span"
    )]
    fn push_else_children(
        &mut self,
        body: RegionId,
        new_body: RegionId,
        src_arms: &[ElseArm],
        new_arms: &[ElseArm],
        default_arm: Option<RegionId>,
        new_default: Option<RegionId>,
        capture_exit: Option<ExitId>,
        in_cap: bool,
        span: Span,
    ) {
        if let (Some(old_def), Some(nd)) = (default_arm, new_default) {
            self.push_mapped_child(old_def, nd, capture_exit, in_cap, span);
        }
        for (old_arm, new_arm) in src_arms.iter().zip(new_arms.iter()).rev() {
            self.push_mapped_child(old_arm.handler, new_arm.handler, capture_exit, in_cap, span);
        }
        let old_bp = self
            .src_region(body)
            .map_or(&[][..], |r| r.params.as_slice());
        let bindings = pair_params(old_bp, self.dst_region_params(new_body));
        let body_direct = self.direct_exit_for_region(body, new_body);
        let body_fin = match capture_exit {
            Some(wrap_exit) => RegionFinish::SetElseBodyResults {
                dst_region: new_body,
                wrap_exit,
                span,
            },
            None => RegionFinish::SetResults {
                dst_region: new_body,
            },
        };
        self.push_region_frame(body, new_body, false, body_direct, bindings, body_fin);
        if in_cap && let Some(WorkFrame::LowerRegion(top)) = self.stack.last_mut() {
            top.in_capture = true;
        }
    }

    pub(crate) fn step_theta(&mut self, rf: RegionFrame, nid: NodeId, body: RegionId, span: Span) {
        let inputs = self.src.node_inputs(nid).unwrap_or(&[]);
        let mut carried = Vec::with_capacity(inputs.len());
        for &inp in inputs {
            carried.push(self.map_or_unit(inp, rf.dst_region, span));
        }
        let out_facts = self.remap_node_out_facts(nid, rf.dst_region);
        let new_body = self.create_mapped_region(body, RegionKind::ThetaBody, rf.dst_region);
        let dst = rf.dst_region;
        let in_cap = rf.in_capture;
        self.stack.push(WorkFrame::LowerRegion(rf));
        self.stack.push(WorkFrame::Finish(FinishFrame::Theta {
            old_node: nid,
            dst_region: dst,
            body_rid: new_body,
            carried,
            out_facts,
            span,
        }));
        self.push_mapped_child(body, new_body, None, in_cap, span);
    }

    pub(crate) fn create_mapped_region(
        &mut self,
        old_rid: RegionId,
        kind: RegionKind,
        fallback: RegionId,
    ) -> RegionId {
        let old_ps = self
            .src_region(old_rid)
            .map_or(&[][..], |r| r.params.as_slice());
        let specs = self.make_forwarded_param_specs(old_ps, fallback);
        let (new_rid, _) = self.create_region(kind, &specs);
        self.region_map[rid_idx(old_rid)] = Some(new_rid);
        new_rid
    }

    pub(crate) fn push_mapped_child(
        &mut self,
        old_rid: RegionId,
        new_rid: RegionId,
        capture_exit: Option<ExitId>,
        in_cap: bool,
        span: Span,
    ) {
        let old_ps = self
            .src_region(old_rid)
            .map_or(&[][..], |r| r.params.as_slice());
        let bindings = pair_params(old_ps, self.dst_region_params(new_rid));
        let (exit_id, finish) = match capture_exit {
            Some(active) => {
                let (peeled, wrap_steps) = self.peel_exit_for_region(old_rid, active);
                let fin = RegionFinish::wrap_if_needed(
                    new_rid,
                    wrap_steps,
                    span,
                    RegionFinish::SetResults {
                        dst_region: new_rid,
                    },
                );
                (peeled, fin)
            }
            None => (
                self.direct_exit_for_region(old_rid, new_rid),
                RegionFinish::SetResults {
                    dst_region: new_rid,
                },
            ),
        };
        self.push_region_frame(old_rid, new_rid, false, exit_id, bindings, finish);
        if (in_cap || capture_exit.is_some())
            && let Some(WorkFrame::LowerRegion(top)) = self.stack.last_mut()
        {
            top.in_capture = true;
        }
    }

    fn make_forwarded_param_specs(
        &self,
        old_params: &[ValueId],
        fallback: RegionId,
    ) -> Vec<ParamSpec> {
        old_params
            .iter()
            .map(|&v| {
                let name = self.src.values.get(v).and_then(|d| d.name);
                let fact = if self.is_contified_lambda_val(v) {
                    EdgeFact::typed(ZirType::Unit)
                } else {
                    match self.src.edge_fact(v) {
                        Some(f) => remap_fact(f, &self.region_map, fallback),
                        None => EdgeFact::unknown(),
                    }
                };
                ParamSpec { name, fact }
            })
            .collect()
    }

    pub(crate) fn member_branch_specs(
        &self,
        lam_idx: u32,
        direct_facts: &[EdgeFact],
        slot_facts: &[EdgeFact],
        fallback: RegionId,
    ) -> Vec<ParamSpec> {
        let lam = self.planned.flow.lambdas[lam_idx as usize];
        let lam_params = self
            .src_region(lam.body)
            .map_or(&[][..], |r| r.params.as_slice());
        let real_slots = &self.planned.real_param_slots[lam_idx as usize];
        let mut specs: Vec<ParamSpec> = direct_facts.iter().cloned().map(ParamSpec::new).collect();
        for (slot_i, sf) in slot_facts.iter().enumerate() {
            if let Some(&orig_p) = real_slots.get(slot_i)
                && let Some(&p_vid) = lam_params.get(orig_p)
            {
                let name = self.src.values.get(p_vid).and_then(|d| d.name);
                let fact = match self.src.edge_fact(p_vid) {
                    Some(f) => remap_fact(f, &self.region_map, fallback),
                    None => sf.clone(),
                };
                specs.push(ParamSpec { name, fact });
            } else {
                specs.push(ParamSpec::new(sf.clone()));
            }
        }
        specs
    }
}

pub(crate) fn build_guarded_entry_inputs(
    direct_vals: &[ValueId],
    direct_facts: &[EdgeFact],
    tag_val: ValueId,
    multi_state: bool,
    slot_vals: &[ValueId],
    slot_facts: &[EdgeFact],
) -> (Vec<ValueId>, Vec<ParamSpec>) {
    let mut forwarded = Vec::with_capacity(direct_vals.len() + 1 + slot_vals.len());
    forwarded.extend_from_slice(direct_vals);
    if multi_state {
        forwarded.push(tag_val);
    }
    forwarded.extend_from_slice(slot_vals);

    let mut specs: Vec<ParamSpec> = direct_facts.iter().cloned().map(ParamSpec::new).collect();
    if multi_state {
        specs.push(ParamSpec::new(EdgeFact::typed(ZirType::Int)));
    }
    specs.extend(slot_facts.iter().cloned().map(ParamSpec::new));
    (forwarded, specs)
}

pub(crate) fn pair_params(old: &[ValueId], new_ps: &[ValueId]) -> Vec<(ValueId, ValueId)> {
    old.iter().copied().zip(new_ps.iter().copied()).collect()
}

pub(crate) fn make_param_specs(
    src: &ZirModule,
    params: &[ValueId],
    region_map: &[Option<RegionId>],
    fallback: RegionId,
) -> Vec<ParamSpec> {
    params
        .iter()
        .map(|&v| {
            let name = src.values.get(v).and_then(|d| d.name);
            let fact = match src.edge_fact(v) {
                Some(f) => remap_fact(f, region_map, fallback),
                None => EdgeFact::unknown(),
            };
            ParamSpec { name, fact }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builder::ModuleBuilder;
    use crate::contify_dom::plan_contification;
    use crate::contify_flow::analyze_flow;
    use crate::error::ZirError;
    use zed_intern::Interner;

    #[test]
    fn unbound_map_val_and_missing_group_exit_record_scope_violation() -> Result<(), ZirError> {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let syn = Span::synthetic();
        let (f, r, ps) = b.begin_function(
            int.intern("f"),
            &[ParamSpec::new(EdgeFact::unknown())],
            true,
            syn,
        )?;
        b.set_entry(f);
        b.set_region_results(r, &ps)?;
        let m = b.finish();
        let planned = plan_contification(&m, analyze_flow(&m)?)?;
        let mut rw = Rewriter::new(&m, &planned)?;
        let _ = rw.map_val(ps[0]);
        assert!(matches!(
            rw.first_err,
            Some(ZirError::ScopeViolation { .. })
        ));
        rw.first_err = None;
        let ex = rw.exits.push(ExitSpec::Direct {
            result_facts: Vec::new(),
        });
        assert!(
            rw.emit_exit_for_group_call(r, 99, 0, &[], ex, syn)
                .is_empty()
        );
        assert!(matches!(
            rw.first_err,
            Some(ZirError::ScopeViolation { .. })
        ));
        Ok(())
    }
}
