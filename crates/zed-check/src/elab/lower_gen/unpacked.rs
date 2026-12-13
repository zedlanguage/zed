//! Direct separate-`Theta`-parameter loop-carried state lowering (`W2`) and
//! bounded `[0, max_steps]` loop step-index `EdgeFact` synthesis (`W3`).
//!
//! When a `loop` has no break checkpoints, no `::frames` demand, and no
//! lookback history rings, each generation variable is threaded as its own
//! direct `Theta` parameter/result instead of packing all generation variables
//! into one heap `gen_state` `Array`. This eliminates per-step `ArrayMake` /
//! `ArrayGet` / `ArraySet` packing and keeps loop-carried collections at
//! `RC == 1` for Perceus in-place `.push` / `.set`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ParamSpec, PrimOp, RegionKind, ValueId, ZirType,
};

use crate::elab::block_elab::stdio_push::{
    collect_region_ports, ensure_and_collect_ports, seed_region_ports, store_region_ports,
};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::loop_guards::{CheckpointGammaOpen, emit_filled_locals_buf};
use crate::elab::lower_gen_body::LoopLowerState;
use crate::elab::lower_gen_parse::ParsedLoopBody;
use crate::env::TypedUnit;
use crate::gen_check::GenLoopPlan;
use crate::gen_check::bounds_prop::infer_loop_step_max_typed;

/// Loop-exit generation-variable values returned from `Theta` / outer `Gamma`.
pub(crate) enum LoopGenOutput {
    /// Legacy packed `gen_state` heap array (used when checkpoints/`::frames`/lookbacks exist).
    Packed(ValueId),
    /// Direct separate `Theta` outputs, one [`ValueId`] per generation variable (`W2`).
    Unpacked(Vec<ValueId>),
}

/// Complete post-`Theta` loop outputs shared by packed and unpacked lowering paths.
pub(crate) struct LoopThetaOutputs {
    pub(crate) steps: ValueId,
    pub(crate) gen_out: LoopGenOutput,
    pub(crate) locals_buf: ValueId,
    pub(crate) frames_map: ValueId,
    pub(crate) broke: ValueId,
    pub(crate) fail_atom: ValueId,
}

/// Returns `true` when `loop` can pass each generation variable as its own direct
/// `Theta` parameter/result (no break checkpoints, no `::frames`, no lookbacks).
#[must_use]
pub(crate) fn can_use_unpacked_gen_state(
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    track_frames: bool,
    has_barriers: bool,
    hist_state_fact: &EdgeFact,
) -> bool {
    !has_barriers
        && !track_frames
        && hist_state_fact.ty == ZirType::Unit
        && !parsed.unbounded_self_frames
        && parsed.neg_depths.iter().all(|&d| d == 0)
        && !plan.gen_vars.is_empty()
}

/// Builds an exact singleton integer `EdgeFact` (`int[v..=v]`) so constants like
/// `1` unbox to `ValRepr::UnboxedI64` in `proof_opts`.
#[must_use]
pub(crate) fn int_const_fact(v: i64) -> EdgeFact {
    let n = Int::from(v);
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        n.clone(),
        n,
    )))
}

/// Builds the `EdgeFact` for carried loop step index `t` / `next_t` (`W3`).
///
/// Propagates `[0, max(max_steps, 1)]` when Presburger or `while` bounds prove
/// a finite upper bound that fits in signed `i64` with `+1` headroom, avoiding
/// singleton constant-folding of the `Theta` induction variable when `max_steps == 0`.
#[must_use]
pub(crate) fn build_loop_step_t_fact(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    plan: &GenLoopPlan,
    while_conds: &[ExprId],
) -> EdgeFact {
    let Some(max_steps) = infer_loop_step_max_typed(ast, interner, typed, plan, while_conds) else {
        return EdgeFact::typed(ZirType::Int);
    };
    let max_safe = Int::from(i64::MAX - 2);
    if max_steps <= max_safe {
        let hi = if max_steps < Int::one() {
            Int::one()
        } else {
            max_steps
        };
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::zero(), hi),
        ))
    } else {
        EdgeFact::typed(ZirType::Int)
    }
}

/// Builds packed `carried_facts` (`[t, steps, gen_state, locals, frames, hist, broke, fail]`)
/// and `theta_res_facts` (`[cont, ..carried]`).
#[must_use]
pub(crate) fn build_loop_carried_facts_packed(
    step_t_fact: &EdgeFact,
    gen_state_fact: &EdgeFact,
    locals_state_fact: &EdgeFact,
    frames_state_fact: &EdgeFact,
    hist_state_fact: &EdgeFact,
    any_guard_fallible: bool,
) -> (Vec<EdgeFact>, Vec<EdgeFact>) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fail_f = if any_guard_fallible {
        EdgeFact::unknown()
    } else {
        EdgeFact::typed(ZirType::Unit)
    };
    let carried = vec![
        step_t_fact.clone(),
        step_t_fact.clone(),
        gen_state_fact.clone(),
        locals_state_fact.clone(),
        frames_state_fact.clone(),
        hist_state_fact.clone(),
        bool_f.clone(),
        fail_f,
    ];
    let mut theta_res = Vec::with_capacity(carried.len() + 1);
    theta_res.push(bool_f);
    theta_res.extend(carried.iter().cloned());
    (carried, theta_res)
}

/// Builds unpacked `carried_facts` (`[t, gv_0..gv_{G-1}, locals, fail]`) and
/// `theta_res_facts` (`[cont, ..carried]`) for direct separate-`Theta`-param state (`W2`).
#[must_use]
pub(crate) fn build_loop_carried_facts_unpacked(
    step_t_fact: &EdgeFact,
    gen_facts: &[EdgeFact],
    locals_state_fact: &EdgeFact,
    any_guard_fallible: bool,
) -> (Vec<EdgeFact>, Vec<EdgeFact>) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fail_f = if any_guard_fallible {
        EdgeFact::unknown()
    } else {
        EdgeFact::typed(ZirType::Unit)
    };
    let mut carried = Vec::with_capacity(3 + gen_facts.len());
    carried.push(step_t_fact.clone());
    carried.extend(gen_facts.iter().cloned());
    carried.push(locals_state_fact.clone());
    carried.push(fail_f);
    let mut theta_res = Vec::with_capacity(carried.len() + 1);
    theta_res.push(bool_f);
    theta_res.extend(carried.iter().cloned());
    (carried, theta_res)
}

/// Builds the pre-`while` outer `Gamma` (`br_zero` / `br_run`) for unpacked loops (`W2`).
pub(crate) fn open_unpacked_outer_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    enter_pred: ValueId,
    pre_fail_atom: ValueId,
) {
    let parent = st.parent;
    let g_len = st.gen_facts.len();
    let fail_f = st.carried_facts[2 + g_len].clone();
    let t0 = ctx.emit_const(
        parent,
        ConstVal::Int(Int::from(0)),
        st.step_t_fact.clone(),
        st.span,
    );
    let unit_atom = ctx.emit_const(parent, ConstVal::Unit, fail_f, st.span);
    let init_fail = if st.any_guard_fallible {
        pre_fail_atom
    } else {
        unit_atom
    };
    let mut fwd = Vec::with_capacity(3 + g_len + st.parsed.port_syms.len());
    fwd.push(t0);
    fwd.extend_from_slice(&st.init_gen_vals);
    fwd.push(st.oob_locals_state);
    fwd.push(init_fail);
    ensure_and_collect_ports(ctx, parent, &st.parsed.port_syms, st.span, &mut fwd);
    let fwd_specs: Vec<ParamSpec> = st
        .carried_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    ctx.set_region_results(br_zero, &pz);
    let (br_run, mut pr) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    pr[2 + g_len] = unit_atom;
    st.outer_gamma = Some(CheckpointGammaOpen {
        parent,
        pred: enter_pred,
        fwd,
        br_zero,
        br_run,
        run_params: pr,
    });
    ctx.cur_region = br_run;
}

/// Initializes the `ThetaBody` region parameters for unpacked loops (`W2`).
pub(crate) fn init_unpacked_theta_body(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) {
    let g_len = st.gen_facts.len();
    let specs: Vec<ParamSpec> = st
        .carried_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();
    let (theta_body, p) = ctx.create_region(RegionKind::ThetaBody, &specs);
    st.theta_body = theta_body;
    st.cur_reg = theta_body;
    st.cur_t = p[0];
    st.cur_gen_vals = p[1..1 + g_len].to_vec();
    seed_region_ports(ctx, theta_body, &st.parsed.port_syms, &p, 3 + g_len);
    ctx.cur_region = theta_body;
    st.theta_scope_mark = Some(ctx.mark_scope());
    st.cur_locals_buf = emit_filled_locals_buf(ctx, theta_body, st, st.skipped_atom);
    let fail_f = st.carried_facts[2 + g_len].clone();
    st.step_fail_atom = ctx.emit_const(theta_body, ConstVal::Unit, fail_f, st.span);
}

/// Sets `ThetaBody` exit results for unpacked loops (`[cont, next_t, next_gvs..., locals, fail, ports...]`).
pub(crate) fn set_unpacked_theta_results(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    cont: ValueId,
) {
    let g_len = st.gen_facts.len();
    let fail_v = if st.any_guard_fallible {
        st.step_fail_atom
    } else {
        ctx.emit_const(
            st.cur_reg,
            ConstVal::Unit,
            st.carried_facts[2 + g_len].clone(),
            st.span,
        )
    };
    let mut cres = Vec::with_capacity(4 + g_len + st.parsed.port_syms.len());
    cres.push(cont);
    cres.push(st.next_t);
    cres.extend_from_slice(&st.next_gen_vals);
    cres.push(st.cur_locals_buf);
    cres.push(fail_v);
    collect_region_ports(ctx, st.cur_reg, &st.parsed.port_syms, &mut cres);
    ctx.set_region_results(st.cur_reg, &cres);
}

/// Emits the `Theta` (and optional outer pre-`while` `Gamma`) for unpacked loops (`W2`).
pub(crate) fn emit_unpacked_theta_and_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> LoopThetaOutputs {
    let g_len = st.gen_facts.len();
    let outs = if let Some(outer) = st.outer_gamma.take() {
        let th_res = ctx.builder.emit_theta(
            outer.br_run,
            st.theta_body,
            &outer.run_params,
            &st.carried_facts,
            st.span,
        );
        let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
        ctx.set_region_results(outer.br_run, &touts);
        let g_res = ctx.builder.emit_gamma(
            outer.parent,
            outer.pred,
            &outer.fwd,
            &[outer.br_zero, outer.br_run],
            &st.carried_facts,
            st.span,
        );
        ctx.try_zir(g_res, (zed_zir::NodeId(0), Vec::new())).1
    } else {
        let t0 = ctx.emit_const(
            st.parent,
            ConstVal::Int(Int::from(0)),
            st.step_t_fact.clone(),
            st.span,
        );
        let u0 = ctx.emit_const(
            st.parent,
            ConstVal::Unit,
            st.carried_facts[2 + g_len].clone(),
            st.span,
        );
        let mut theta_in = Vec::with_capacity(3 + g_len + st.parsed.port_syms.len());
        theta_in.push(t0);
        theta_in.extend_from_slice(&st.init_gen_vals);
        theta_in.push(st.oob_locals_state);
        theta_in.push(u0);
        ensure_and_collect_ports(ctx, st.parent, &st.parsed.port_syms, st.span, &mut theta_in);
        let th_res = ctx.builder.emit_theta(
            st.parent,
            st.theta_body,
            &theta_in,
            &st.carried_facts,
            st.span,
        );
        ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1
    };
    store_region_ports(ctx, st.parent, &st.parsed.port_syms, &outs, 3 + g_len);
    let broke_false = ctx.emit_const(
        st.parent,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let frames_unit = ctx.emit_const(
        st.parent,
        ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        st.span,
    );
    LoopThetaOutputs {
        steps: outs[0],
        gen_out: LoopGenOutput::Unpacked(outs[1..1 + g_len].to_vec()),
        locals_buf: outs[1 + g_len],
        frames_map: frames_unit,
        broke: broke_false,
        fail_atom: outs[2 + g_len],
    }
}

/// Emits `ArrayGet` for a generation variable in packed mode or returns its direct
/// `ValueId` in unpacked mode (`W2`).
pub(crate) fn read_loop_gen_val(
    ctx: &mut ZirLowerer<'_>,
    reg: zed_zir::RegionId,
    gen_out: &LoopGenOutput,
    idx: usize,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    match gen_out {
        LoopGenOutput::Packed(buf) => {
            crate::elab::lower_gen_loop_ops::emit_array_get(ctx, reg, *buf, idx, fact, span)
        }
        LoopGenOutput::Unpacked(vals) => vals[idx],
    }
}

pub(crate) fn emit_final_loop_value(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    gen_out: &LoopGenOutput,
    locals_buf: ValueId,
    guard_fail_atom: ValueId,
) -> ValueId {
    if !st.any_guard_fallible {
        return build_frame_record(ctx, st.parent, st, gen_out, locals_buf, true);
    }
    let is_err = ctx.emit_prim(
        st.parent,
        PrimOp::IsAnyAtom,
        &[guard_fail_atom],
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let rec = build_frame_record(ctx, br_ok, st, gen_out, locals_buf, true);
    ctx.set_region_results(br_ok, &[rec]);
    let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_err, &[guard_fail_atom]);
    ctx.emit_gamma(
        st.parent,
        is_err,
        &[],
        &[br_ok, br_err],
        &st.out_fact,
        st.span,
    )
}

pub(crate) fn build_frame_record(
    ctx: &mut ZirLowerer<'_>,
    reg: zed_zir::RegionId,
    st: &LoopLowerState,
    gen_out: &LoopGenOutput,
    locals_buf: ValueId,
    is_outer_result: bool,
) -> ValueId {
    if let Some(v) = build_zir_loop_non_record_value(ctx, reg, st, locals_buf, is_outer_result) {
        return v;
    }
    let mut ops = Vec::with_capacity((st.plan.gen_vars.len() + st.plan.step_locals.len()) * 2);
    for (idx, gv) in st.plan.gen_vars.iter().enumerate() {
        if gv.local {
            continue;
        }
        let v = read_loop_gen_val(ctx, reg, gen_out, idx, &st.gen_facts[idx], st.span);
        if gv.expose_base {
            let tag = ctx.emit_const(
                reg,
                ConstVal::Atom(gv.name),
                EdgeFact::typed(ZirType::Atom(Some(gv.name))),
                st.span,
            );
            ops.push(tag);
            ops.push(v);
        }
        if let Some(psym) = gv.expose_primed {
            let tag = ctx.emit_const(
                reg,
                ConstVal::Atom(psym),
                EdgeFact::typed(ZirType::Atom(Some(psym))),
                st.span,
            );
            ops.push(tag);
            ops.push(v);
        }
    }
    for (idx, sl) in st.plan.step_locals.iter().enumerate() {
        if sl.local {
            continue;
        }
        let v = crate::elab::lower_gen_loop_ops::emit_array_get(
            ctx,
            reg,
            locals_buf,
            idx,
            &st.local_facts[idx],
            st.span,
        );
        let tag = ctx.emit_const(
            reg,
            ConstVal::Atom(sl.name),
            EdgeFact::typed(ZirType::Atom(Some(sl.name))),
            st.span,
        );
        ops.push(tag);
        ops.push(v);
    }
    let out_fact = if is_outer_result && !st.any_guard_fallible {
        st.out_fact.clone()
    } else {
        EdgeFact::unknown()
    };
    ctx.emit_prim(reg, PrimOp::RecordMake, &ops, out_fact, st.span)
}

fn build_zir_loop_non_record_value(
    ctx: &mut ZirLowerer<'_>,
    reg: zed_zir::RegionId,
    st: &LoopLowerState,
    locals_buf: ValueId,
    is_outer_result: bool,
) -> Option<ValueId> {
    use crate::elab::block_elab::LoopBodyMode;
    use crate::elab::lower_gen::finish_ops::BareEvalSite;
    match st.body_mode {
        LoopBodyMode::Record => None,
        LoopBodyMode::Empty => {
            Some(ctx.emit_const(reg, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), st.span))
        }
        LoopBodyMode::BareExpr {
            site: BareEvalSite::PostTheta,
            ..
        } => st.step_bare_val,
        LoopBodyMode::BareExpr {
            site: BareEvalSite::PerStepInStep | BareEvalSite::PerStepStateOnly,
            ..
        } => {
            let slot = st.bare_slot?;
            let fact = if is_outer_result && !st.any_guard_fallible {
                st.out_fact.clone()
            } else {
                st.bare_fact.clone()
            };
            Some(crate::elab::lower_gen_loop_ops::emit_array_get(
                ctx, reg, locals_buf, slot, &fact, st.span,
            ))
        }
    }
}
