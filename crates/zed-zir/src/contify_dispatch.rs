//! Multi-call [`NodeKind::Gamma`] join dispatch and structured
//! [`NodeKind::Theta`] loop lowering helpers for [`crate::contify_rewrite::Rewriter`].

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::contify::HostGroupKind;
use crate::contify_lower::{ExitId, ExitSpec, enter_tag_fact};
use crate::contify_region_ops::build_guarded_entry_inputs;
use crate::contify_rewrite::{
    DeliverTarget, FinishFrame, RegionFinish, Rewriter, ThetaLoopFinish, WorkFrame,
};
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};

impl Rewriter<'_> {
    pub(crate) fn apply_region_finish(&mut self, finish: RegionFinish, vals: Vec<ValueId>) {
        match finish {
            RegionFinish::SetResults { dst_region } => self.set_region_results(dst_region, &vals),
            RegionFinish::SetElseBodyResults {
                dst_region,
                wrap_exit,
                span,
            } => {
                let wrapped = self.emit_exit_for_direct(dst_region, vals, wrap_exit, span);
                self.set_region_results(dst_region, &wrapped);
            }
            RegionFinish::WrapExit {
                dst_region,
                wrap_steps,
                span,
                next,
            } => {
                let wrapped = self.wrap_direct_chain(dst_region, vals, &wrap_steps, span);
                self.apply_region_finish(*next, wrapped);
            }
            RegionFinish::RotateThetaBodyResults {
                theta_body,
                outer_count,
            } => {
                let mut rotated = Vec::with_capacity(vals.len());
                rotated.extend_from_slice(&vals[outer_count..]);
                rotated.extend_from_slice(&vals[..outer_count]);
                self.set_region_results(theta_body, &rotated);
            }
            RegionFinish::ReturnToParent => self.deliver_to_parent_tail(vals),
            RegionFinish::DispatchHostGroup {
                group_id,
                dst_region,
                outer_exit,
                span,
                next,
            } => self.dispatch_host_group(group_id, dst_region, outer_exit, vals, span, *next),
        }
    }

    fn dispatch_host_group(
        &mut self,
        group_id: u32,
        dst_region: RegionId,
        outer_exit: ExitId,
        enter_vals: Vec<ValueId>,
        span: Span,
        next: RegionFinish,
    ) {
        let g = &self.planned.groups[group_id as usize];
        let has_direct = g.has_direct_exit;
        let outer_len = if has_direct {
            self.exits
                .widened_facts(outer_exit, &self.planned.groups)
                .len()
        } else {
            0
        };
        let has_tag = enter_tag_fact(g).is_some();
        let direct_vals = enter_vals[..outer_len].to_vec();
        let tag_val = has_tag.then(|| enter_vals[outer_len]);
        let slot_vals = enter_vals[outer_len + usize::from(has_tag)..].to_vec();
        let kind = g.kind;
        let members = g.members.clone();

        match kind {
            HostGroupKind::GammaJoin => {
                if !has_direct && members.len() == 1 {
                    let target = members[0];
                    let lam = self.planned.flow.lambdas[target as usize];
                    let bindings = self.collect_lambda_real_bindings(target, &slot_vals);
                    let (m_exit, wrap_steps) = self.peel_exit_for_region(lam.body, outer_exit);
                    let fin = RegionFinish::wrap_if_needed(dst_region, wrap_steps, span, next);
                    self.push_region_frame(lam.body, dst_region, true, m_exit, bindings, fin);
                    return;
                }
                self.emit_join_dispatch_gamma(
                    group_id,
                    dst_region,
                    outer_exit,
                    tag_val.unwrap_or(ValueId(0)),
                    direct_vals,
                    slot_vals,
                    span,
                    next,
                );
            }
            HostGroupKind::ThetaLoop if !has_direct => {
                let (p_exit, wrap_steps) = self.peel_exit_for_group(group_id, outer_exit);
                let fin = RegionFinish::wrap_if_needed(dst_region, wrap_steps, span, next);
                self.push_theta_loop(
                    group_id,
                    dst_region,
                    tag_val,
                    0,
                    slot_vals,
                    p_exit,
                    span,
                    DeliverTarget::Finish(Box::new(fin)),
                );
            }
            HostGroupKind::ThetaLoop => self.emit_guarded_loop_entry(
                group_id,
                dst_region,
                outer_exit,
                tag_val.unwrap_or(ValueId(0)),
                direct_vals,
                slot_vals,
                span,
                next,
            ),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "join dispatch gamma bundles group, region, exit, tag, direct values, slots, span, and continuation"
    )]
    fn emit_join_dispatch_gamma(
        &mut self,
        group_id: u32,
        dst_region: RegionId,
        outer_exit: ExitId,
        tag_val: ValueId,
        direct_vals: Vec<ValueId>,
        slot_vals: Vec<ValueId>,
        span: Span,
        next: RegionFinish,
    ) {
        let g = &self.planned.groups[group_id as usize];
        let has_direct = g.has_direct_exit;
        let members = g.members.clone();
        let slot_facts = g.slot_facts.clone();
        let direct_facts = if has_direct {
            self.exits.widened_facts(outer_exit, &self.planned.groups)
        } else {
            Vec::new()
        };
        let out_facts = self.exits.exit_facts(outer_exit, &self.planned.groups);
        let mut forwarded = Vec::with_capacity(direct_vals.len() + slot_vals.len());
        forwarded.extend_from_slice(&direct_vals);
        forwarded.extend_from_slice(&slot_vals);

        let mut branches = Vec::with_capacity(members.len() + usize::from(has_direct));
        let mut direct_br = None;
        if has_direct {
            let mut specs: Vec<ParamSpec> =
                direct_facts.iter().cloned().map(ParamSpec::new).collect();
            specs.extend(slot_facts.iter().cloned().map(ParamSpec::new));
            let (br0, p0) = self.create_region(RegionKind::GammaBranch, &specs);
            branches.push(br0);
            direct_br = Some((br0, p0[..direct_vals.len()].to_vec()));
        }

        let mut member_brs = Vec::with_capacity(members.len());
        for &m in &members {
            let specs = self.member_branch_specs(m, &direct_facts, &slot_facts, dst_region);
            let (br, ps) = self.create_region(RegionKind::GammaBranch, &specs);
            branches.push(br);
            member_brs.push((m, br, ps[direct_vals.len()..].to_vec()));
        }

        self.stack.push(WorkFrame::Finish(FinishFrame::Gamma {
            dst_region,
            pred: tag_val,
            forwarded,
            branches,
            out_facts,
            span,
            deliver: DeliverTarget::Finish(Box::new(next)),
        }));

        for (m, br, m_slots) in member_brs.into_iter().rev() {
            let lam = self.planned.flow.lambdas[m as usize];
            let bindings = self.collect_lambda_real_bindings(m, &m_slots);
            let (m_exit, wrap_steps) = self.peel_exit_for_region(lam.body, outer_exit);
            let fin = RegionFinish::wrap_if_needed(
                br,
                wrap_steps,
                span,
                RegionFinish::SetResults { dst_region: br },
            );
            self.push_region_frame(lam.body, br, true, m_exit, bindings, fin);
        }
        if let Some((br0, ret_vals)) = direct_br {
            self.stack
                .push(WorkFrame::Finish(FinishFrame::DeliverDirectBranch {
                    dst_region: br0,
                    vals: ret_vals,
                }));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "guarded loop entry builds a 2-way direct-vs-loop Gamma feeding a single Theta"
    )]
    fn emit_guarded_loop_entry(
        &mut self,
        group_id: u32,
        dst_region: RegionId,
        outer_exit: ExitId,
        tag_val: ValueId,
        direct_vals: Vec<ValueId>,
        slot_vals: Vec<ValueId>,
        span: Span,
        next: RegionFinish,
    ) {
        let g = &self.planned.groups[group_id as usize];
        let multi_state = g.members.len() > 1;
        let pred = self.emit_loop_entry_pred(dst_region, tag_val, multi_state, span);
        let direct_facts = self.exits.widened_facts(outer_exit, &self.planned.groups);
        let slot_facts = g.slot_facts.clone();
        let out_facts = self.exits.exit_facts(outer_exit, &self.planned.groups);
        let (forwarded, specs) = build_guarded_entry_inputs(
            &direct_vals,
            &direct_facts,
            tag_val,
            multi_state,
            &slot_vals,
            &slot_facts,
        );

        let (br_direct, p_direct) = self.create_region(RegionKind::GammaBranch, &specs);
        let (br_loop, p_loop) = self.create_region(RegionKind::GammaBranch, &specs);
        self.stack.push(WorkFrame::Finish(FinishFrame::Gamma {
            dst_region,
            pred,
            forwarded,
            branches: vec![br_direct, br_loop],
            out_facts,
            span,
            deliver: DeliverTarget::Finish(Box::new(next)),
        }));

        let loop_state_val = multi_state
            .then(|| self.emit_loop_state_sub1(br_loop, p_loop[direct_vals.len()], span));
        let slot_offset = direct_vals.len() + usize::from(multi_state);
        let (p_exit, wrap_steps) = self.peel_exit_for_group(group_id, outer_exit);
        let loop_fin = RegionFinish::wrap_if_needed(
            br_loop,
            wrap_steps,
            span,
            RegionFinish::SetResults {
                dst_region: br_loop,
            },
        );
        self.push_theta_loop(
            group_id,
            br_loop,
            loop_state_val,
            0,
            p_loop[slot_offset..].to_vec(),
            p_exit,
            span,
            DeliverTarget::Finish(Box::new(loop_fin)),
        );
        self.stack
            .push(WorkFrame::Finish(FinishFrame::DeliverDirectBranch {
                dst_region: br_direct,
                vals: p_direct[..direct_vals.len()].to_vec(),
            }));
    }

    fn emit_loop_state_sub1(&mut self, br_loop: RegionId, raw: ValueId, span: Span) -> ValueId {
        let one = self.emit_const(
            br_loop,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            span,
        );
        self.emit_prim(
            br_loop,
            PrimOp::Sub,
            &[raw, one],
            EdgeFact::typed(ZirType::Int),
            span,
        )
    }

    fn emit_loop_entry_pred(
        &mut self,
        dst_region: RegionId,
        tag_val: ValueId,
        multi_state: bool,
        span: Span,
    ) -> ValueId {
        if !multi_state {
            return tag_val;
        }
        let z = self.emit_const(
            dst_region,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            span,
        );
        self.emit_prim(
            dst_region,
            PrimOp::Ne,
            &[tag_val, z],
            EdgeFact::typed(ZirType::Bool),
            span,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Theta loop setup configures carried state, initial slots, exit spec, and delivery target"
    )]
    pub(crate) fn push_theta_loop(
        &mut self,
        group_id: u32,
        dst_region: RegionId,
        dynamic_state: Option<ValueId>,
        const_state: u32,
        init_slots: Vec<ValueId>,
        outer_exit: ExitId,
        span: Span,
        deliver: DeliverTarget,
    ) {
        let g = &self.planned.groups[group_id as usize];
        let members = g.members.clone();
        let slot_facts = g.slot_facts.clone();
        let has_state = members.len() > 1;
        let outer_facts = self.exits.widened_facts(outer_exit, &self.planned.groups);
        let outer_count = outer_facts.len();

        let (init_carried, carried_facts) = self.build_theta_init(
            dst_region,
            has_state,
            dynamic_state,
            const_state,
            &slot_facts,
            &init_slots,
            &outer_facts,
            span,
        );
        let body_specs: Vec<ParamSpec> =
            carried_facts.iter().cloned().map(ParamSpec::new).collect();
        let (theta_body, body_params) = self.create_region(RegionKind::ThetaBody, &body_specs);
        let loop_exit = self.exits.push(ExitSpec::LoopBody {
            group_id,
            outer_exit,
        });

        self.stack
            .push(WorkFrame::Finish(FinishFrame::ThetaLoop(Box::new(
                ThetaLoopFinish {
                    dst_region,
                    theta_body,
                    init_carried,
                    carried_facts,
                    outer_count,
                    span,
                    deliver,
                },
            ))));

        let rotate_fin = RegionFinish::RotateThetaBodyResults {
            theta_body,
            outer_count,
        };
        if !has_state {
            let target = members[0];
            let lam = self.planned.flow.lambdas[target as usize];
            let bindings =
                self.collect_lambda_real_bindings(target, &body_params[..slot_facts.len()]);
            self.push_region_frame(lam.body, theta_body, true, loop_exit, bindings, rotate_fin);
            return;
        }

        self.push_theta_state_dispatch(
            theta_body,
            &members,
            &slot_facts,
            body_params[0],
            body_params[1..1 + slot_facts.len()].to_vec(),
            loop_exit,
            span,
            rotate_fin,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Theta initial-carried builder bundles region, state, slot facts/values, outer facts, and span"
    )]
    fn build_theta_init(
        &mut self,
        dst_region: RegionId,
        has_state: bool,
        dynamic_state: Option<ValueId>,
        const_state: u32,
        slot_facts: &[EdgeFact],
        init_slots: &[ValueId],
        outer_facts: &[EdgeFact],
        span: Span,
    ) -> (Vec<ValueId>, Vec<EdgeFact>) {
        let mut init_carried = Vec::new();
        let mut carried_facts = Vec::new();
        if has_state {
            let st_v = match dynamic_state {
                Some(v) => v,
                None => self.emit_const(
                    dst_region,
                    ConstVal::Int(Int::from(i64::from(const_state))),
                    EdgeFact::typed(ZirType::Int),
                    span,
                ),
            };
            init_carried.push(st_v);
            carried_facts.push(EdgeFact::typed(ZirType::Int));
        }
        for (idx, sf) in slot_facts.iter().enumerate() {
            let v = match init_slots.get(idx) {
                Some(&sv) => sv,
                None => self.emit_sentinel_const(dst_region, sf, span),
            };
            init_carried.push(v);
            carried_facts.push(sf.clone());
        }
        for of in outer_facts {
            init_carried.push(self.emit_sentinel_const(dst_region, of, span));
            carried_facts.push(of.clone());
        }
        (init_carried, carried_facts)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "state-machine dispatch Gamma inside ThetaBody takes body, members, slots, pred, exit, span, and finish"
    )]
    fn push_theta_state_dispatch(
        &mut self,
        theta_body: RegionId,
        members: &[u32],
        slot_facts: &[EdgeFact],
        state_param: ValueId,
        p_slots: Vec<ValueId>,
        loop_exit: ExitId,
        span: Span,
        rotate_fin: RegionFinish,
    ) {
        let loop_out_facts = self.exits.exit_facts(loop_exit, &self.planned.groups);
        let mut branches = Vec::with_capacity(members.len());
        let mut member_brs = Vec::with_capacity(members.len());
        for &m in members {
            let specs = self.member_branch_specs(m, &[], slot_facts, theta_body);
            let (br, ps) = self.create_region(RegionKind::GammaBranch, &specs);
            branches.push(br);
            member_brs.push((m, br, ps));
        }
        self.stack.push(WorkFrame::Finish(FinishFrame::Gamma {
            dst_region: theta_body,
            pred: state_param,
            forwarded: p_slots,
            branches,
            out_facts: loop_out_facts,
            span,
            deliver: DeliverTarget::Finish(Box::new(rotate_fin)),
        }));
        for (m, br, m_slots) in member_brs.into_iter().rev() {
            let lam = self.planned.flow.lambdas[m as usize];
            let bindings = self.collect_lambda_real_bindings(m, &m_slots);
            self.push_region_frame(
                lam.body,
                br,
                true,
                loop_exit,
                bindings,
                RegionFinish::SetResults { dst_region: br },
            );
        }
    }
}
