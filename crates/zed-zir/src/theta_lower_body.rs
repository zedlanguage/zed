//! Structured RVSDG `ThetaBody` + iterative `U_1..U_k` checkpoint `Gamma`
//! barrier emitter (`O(G + L + K)` nodes and edges) backing [`crate::theta_lower`].

use zed_intern::SymId;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, PrimOp, RegionId, RegionKind, ValueId};
use crate::theta::ThetaLoopPlan;
use crate::theta_lower::{ZirAppender, pure_bool_fact, pure_int_fact};
pub(crate) use crate::theta_lower_ops::{build_key_only_fam_fn, pure_fact};
use crate::theta_lower_ops::{
    emit_assign_step_local, emit_break_pred, emit_filled_locals, emit_next_gen_state,
    emit_pre_while_pred, emit_step_continue_pred,
};

pub(crate) struct ThetaFacts {
    pub(crate) gen_state: EdgeFact,
    pub(crate) locals_buf: EdgeFact,
    pub(crate) result_tuple: EdgeFact,
    pub(crate) carried: [EdgeFact; 9],
    pub(crate) theta_results: [EdgeFact; 10],
}

impl ThetaFacts {
    pub(crate) fn from_plan(plan: &ThetaLoopPlan, skipped_atom: SymId, oob_atom: SymId) -> Self {
        let gen_ty = if plan.gen_vars.is_empty() {
            ZirType::Unit
        } else {
            let mut distinct = Vec::new();
            for g in &plan.gen_vars {
                if !distinct.contains(&g.ty) {
                    distinct.push(g.ty.clone());
                }
            }
            let elem = if distinct.len() == 1 {
                distinct.pop().unwrap_or(ZirType::Int)
            } else {
                ZirType::Union(distinct)
            };
            ZirType::Array(Box::new(elem))
        };
        let locals_ty = if plan.step_locals.is_empty() {
            ZirType::Unit
        } else {
            ZirType::Array(Box::new(ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(skipped_atom)),
                ZirType::Atom(Some(oob_atom)),
            ])))
        };
        let int_f = pure_int_fact();
        let gen_state = pure_fact(gen_ty.clone(), CostHint::Constant(1));
        let locals_buf = pure_fact(locals_ty.clone(), CostHint::Linear);
        let result_tuple = pure_fact(
            ZirType::Tuple(vec![ZirType::Int, gen_ty, locals_ty]),
            CostHint::Linear,
        );
        let carried = [
            int_f.clone(),
            int_f.clone(),
            gen_state.clone(),
            locals_buf.clone(),
            int_f.clone(),
            int_f.clone(),
            int_f.clone(),
            int_f.clone(),
            int_f,
        ];
        let theta_results = [
            pure_bool_fact(),
            carried[0].clone(),
            carried[1].clone(),
            carried[2].clone(),
            carried[3].clone(),
            carried[4].clone(),
            carried[5].clone(),
            carried[6].clone(),
            carried[7].clone(),
            carried[8].clone(),
        ];
        Self {
            gen_state,
            locals_buf,
            result_tuple,
            carried,
            theta_results,
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "driver body threads appender, region, plan, facts, 5 control params, init state, sentinel atoms, and span"
)]
pub(crate) fn build_driver_body(
    a: &mut ZirAppender<'_>,
    body: RegionId,
    plan: &ThetaLoopPlan,
    facts: &ThetaFacts,
    ctrl: [ValueId; 5],
    init_gen_state: ValueId,
    skipped_atom: SymId,
    oob_atom: SymId,
    span: Span,
) -> (NodeId, RegionId, ValueId) {
    let t0 = a.emit_int(body, 0, span);
    let steps0 = a.emit_int(body, 0, span);
    let oob_locals = emit_filled_locals(a, body, plan.step_locals.len(), oob_atom, facts, span);
    let theta_body = build_theta_body_region(a, plan, facts, skipped_atom, span);
    let carried = [
        t0,
        steps0,
        init_gen_state,
        oob_locals,
        ctrl[0],
        ctrl[1],
        ctrl[2],
        ctrl[3],
        ctrl[4],
    ];
    let out_facts = [
        pure_int_fact(),
        facts.gen_state.clone(),
        facts.locals_buf.clone(),
    ];

    let (theta_node, final_vals) = if plan.may_run_zero_steps() {
        let enter_pred = emit_pre_while_pred(a, body, t0, ctrl[0], ctrl[1], plan, span);
        let fwd_specs: Vec<ParamSpec> = facts.carried.iter().cloned().map(ParamSpec::new).collect();
        let (br_zero, pz) = a.create_region(RegionKind::GammaBranch, &fwd_specs);
        a.set_region_results(br_zero, &[pz[1], pz[2], pz[3]]);

        let (br_run, pr) = a.create_region(RegionKind::GammaBranch, &fwd_specs);
        let (tnid, touts) = a.emit_theta(br_run, theta_body, &pr, &facts.carried, span);
        a.set_region_results(br_run, &[touts[1], touts[2], touts[3]]);

        let res = a.emit_gamma(
            body,
            enter_pred,
            &carried,
            &[br_zero, br_run],
            &out_facts,
            span,
        );
        (tnid, res)
    } else {
        let (tnid, touts) = a.emit_theta(body, theta_body, &carried, &facts.carried, span);
        (tnid, vec![touts[1], touts[2], touts[3]])
    };

    let tuple = a.emit_prim(
        body,
        PrimOp::TupleMake,
        &final_vals,
        facts.result_tuple.clone(),
        span,
    );
    (theta_node, theta_body, tuple)
}

struct CheckpointGammaFrame {
    parent: RegionId,
    brk_fires: ValueId,
    fwd: Vec<ValueId>,
    cont_br: RegionId,
    brk_br: RegionId,
}

fn build_theta_body_region(
    a: &mut ZirAppender<'_>,
    plan: &ThetaLoopPlan,
    facts: &ThetaFacts,
    skipped_atom: SymId,
    span: Span,
) -> RegionId {
    let param_specs: Vec<ParamSpec> = facts.carried.iter().cloned().map(ParamSpec::new).collect();
    let (theta_body, p) = a.create_region(RegionKind::ThetaBody, &param_specs);
    let mut cur_reg = theta_body;
    let mut t = p[0];
    let mut gen_state = p[2];
    let mut locals_buf = emit_filled_locals(
        a,
        cur_reg,
        plan.step_locals.len(),
        skipped_atom,
        facts,
        span,
    );
    let mut ctrl = [p[4], p[5], p[6], p[7], p[8]];

    let gamma_fwd_specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(facts.gen_state.clone()),
        ParamSpec::new(facts.locals_buf.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];

    let mut gamma_stack: Vec<CheckpointGammaFrame> = Vec::with_capacity(plan.checkpoints.len());
    for cp in &plan.checkpoints {
        for &slot in &cp.new_step_locals {
            if let Some(sl) = plan.step_locals.get(slot as usize) {
                locals_buf = emit_assign_step_local(
                    a, cur_reg, plan, sl, t, gen_state, locals_buf, facts, span,
                );
            }
        }
        let brk_fires = emit_break_pred(a, cur_reg, t, ctrl[3], ctrl[4], cp.level, span);
        let fwd = vec![
            t, gen_state, locals_buf, ctrl[0], ctrl[1], ctrl[2], ctrl[3], ctrl[4],
        ];
        let (cont_br, pc) = a.create_region(RegionKind::GammaBranch, &gamma_fwd_specs);
        let (brk_br, pb) = a.create_region(RegionKind::GammaBranch, &gamma_fwd_specs);
        fill_break_branch(a, brk_br, &pb, span);
        gamma_stack.push(CheckpointGammaFrame {
            parent: cur_reg,
            brk_fires,
            fwd,
            cont_br,
            brk_br,
        });
        cur_reg = cont_br;
        t = pc[0];
        gen_state = pc[1];
        locals_buf = pc[2];
        ctrl = [pc[3], pc[4], pc[5], pc[6], pc[7]];
    }

    fill_normal_post_checkpoint(
        a, cur_reg, plan, facts, t, gen_state, locals_buf, ctrl, span,
    );

    while let Some(fr) = gamma_stack.pop() {
        let outs = a.emit_gamma(
            fr.parent,
            fr.brk_fires,
            &fr.fwd,
            &[fr.cont_br, fr.brk_br],
            &facts.theta_results,
            span,
        );
        a.set_region_results(fr.parent, &outs);
    }
    theta_body
}

fn fill_break_branch(a: &mut ZirAppender<'_>, br: RegionId, p: &[ValueId], span: Span) {
    let cont_false = a.emit_const(br, ConstVal::Bool(false), pure_bool_fact(), span);
    let one = a.emit_int(br, 1, span);
    let next_t = a.emit_prim(br, PrimOp::Add, &[p[0], one], pure_int_fact(), span);
    a.set_region_results(
        br,
        &[
            cont_false, next_t, next_t, p[1], p[2], p[3], p[4], p[5], p[6], p[7],
        ],
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "post-checkpoint step emitter threads region, plan, facts, loop state, control params, and span"
)]
fn fill_normal_post_checkpoint(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    plan: &ThetaLoopPlan,
    facts: &ThetaFacts,
    t: ValueId,
    gen_state: ValueId,
    mut locals_buf: ValueId,
    ctrl: [ValueId; 5],
    span: Span,
) {
    for sl in &plan.step_locals {
        if sl.checkpoint_level.is_none() {
            locals_buf =
                emit_assign_step_local(a, reg, plan, sl, t, gen_state, locals_buf, facts, span);
        }
    }
    let next_gen = emit_next_gen_state(a, reg, plan, facts, t, gen_state, span);
    let one = a.emit_int(reg, 1, span);
    let next_t = a.emit_prim(reg, PrimOp::Add, &[t, one], pure_int_fact(), span);
    let cont = emit_step_continue_pred(a, reg, plan, t, next_t, ctrl[0], ctrl[1], ctrl[2], span);
    a.set_region_results(
        reg,
        &[
            cont, next_t, next_t, next_gen, locals_buf, ctrl[0], ctrl[1], ctrl[2], ctrl[3], ctrl[4],
        ],
    );
}
