//! Whole-frame self-lookback reconstruction (`walk::frames[idx]`) and
//! cross-function faceted loop call inlining backing [`super::lookback`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_record::emit_atom_bubble_pred;
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_break::unwrap_tail_loop_expr;
use crate::elab::match_call_args;

use super::lookback::{ActiveLoopCtx, emit_lookback_gv_in_region, emit_oob_const};

pub(crate) fn emit_self_lookback_frame(
    ctx: &mut ZirLowerer<'_>,
    loop_name: SymId,
    idx_val: ValueId,
    fact: EdgeFact,
    span: Span,
    active_loops: &[ActiveLoopCtx],
) -> ValueId {
    let Some(act) = active_loops
        .iter()
        .rev()
        .find(|a| a.loop_name == loop_name)
        .cloned()
    else {
        return ctx.emit_const(ctx.cur_region, ConstVal::Unit, fact, span);
    };
    let saved = ctx.cur_region;
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let is_atom = ctx.emit_prim(saved, PrimOp::IsAnyAtom, &[idx_val], bool_f.clone(), span);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_err, &[idx_val]);

    let min_t = emit_self_frame_min_t(ctx, br_ok, &act, span);
    let ge_lo = ctx.emit_prim(br_ok, PrimOp::Ge, &[idx_val, min_t], bool_f.clone(), span);
    let lt_hi = ctx.emit_prim(
        br_ok,
        PrimOp::Lt,
        &[idx_val, act.cur_t],
        bool_f.clone(),
        span,
    );
    let in_win = ctx.emit_prim(br_ok, PrimOp::And, &[ge_lo, lt_hi], bool_f, span);
    let (br_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let oob_v = emit_oob_const(ctx, br_miss, act.oob_atom, span);
    ctx.set_region_results(br_miss, &[oob_v]);
    let (br_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let rec = emit_reconstructed_self_frame(ctx, br_hit, &act, idx_val, span);
    ctx.set_region_results(br_hit, &[rec]);
    let g_fact = EdgeFact::unknown();
    let inner = ctx.emit_gamma(br_ok, in_win, &[], &[br_miss, br_hit], &g_fact, span);
    ctx.set_region_results(br_ok, &[inner]);
    ctx.cur_region = saved;
    ctx.emit_gamma(saved, is_atom, &[], &[br_ok, br_err], &g_fact, span)
}

fn emit_self_frame_min_t(
    ctx: &mut ZirLowerer<'_>,
    br_ok: RegionId,
    act: &ActiveLoopCtx,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let max_neg = act.neg_depths.iter().copied().max().unwrap_or(0);
    let neg_lo = ctx.emit_const(
        br_ok,
        ConstVal::Int(Int::from(-i64::from(max_neg))),
        int_f.clone(),
        span,
    );
    if act.unbounded_self_frames {
        return neg_lo;
    }
    let max_ring = act.ring_depths.iter().copied().max().unwrap_or(0);
    let r_c = ctx.emit_const(
        br_ok,
        ConstVal::Int(Int::from(i64::from(max_ring))),
        int_f.clone(),
        span,
    );
    let dyn_lo = ctx.emit_prim(br_ok, PrimOp::Sub, &[act.cur_t, r_c], int_f, span);
    let use_neg = ctx.emit_prim(br_ok, PrimOp::Lt, &[dyn_lo, neg_lo], bool_f, span);
    let (b0, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(b0, &[dyn_lo]);
    let (b1, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(b1, &[neg_lo]);
    ctx.emit_gamma(
        br_ok,
        use_neg,
        &[],
        &[b0, b1],
        &EdgeFact::typed(ZirType::Int),
        span,
    )
}

fn emit_reconstructed_self_frame(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    act: &ActiveLoopCtx,
    idx_val: ValueId,
    span: Span,
) -> ValueId {
    if act.track_frames {
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let zero = ctx.emit_const(reg, ConstVal::Int(Int::from(0)), int_f, span);
        let non_neg = ctx.emit_prim(reg, PrimOp::Ge, &[idx_val, zero], bool_f, span);
        let (br_neg, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let neg_rec = build_gv_only_lookback_rec(ctx, br_neg, act, idx_val, span);
        ctx.set_region_results(br_neg, &[neg_rec]);
        let (br_pos, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let pos_rec = ctx.emit_prim(
            br_pos,
            PrimOp::MapGet,
            &[act.cur_frames_map, idx_val],
            EdgeFact::unknown(),
            span,
        );
        ctx.set_region_results(br_pos, &[pos_rec]);
        return ctx.emit_gamma(
            reg,
            non_neg,
            &[],
            &[br_neg, br_pos],
            &EdgeFact::unknown(),
            span,
        );
    }
    build_gv_only_lookback_rec(ctx, reg, act, idx_val, span)
}

fn build_gv_only_lookback_rec(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    act: &ActiveLoopCtx,
    idx_val: ValueId,
    span: Span,
) -> ValueId {
    let mut ops = Vec::with_capacity(act.gen_names.len() * 2);
    for (gv_idx, &(name, is_local)) in act.gen_names.iter().enumerate() {
        if is_local {
            continue;
        }
        let f = &act.gen_facts[gv_idx];
        let v = emit_lookback_gv_in_region(ctx, reg, act, gv_idx, name, idx_val, f, span);
        let tag = ctx.emit_const(
            reg,
            ConstVal::Atom(name),
            EdgeFact::typed(ZirType::Atom(Some(name))),
            span,
        );
        ops.push(tag);
        ops.push(v);
    }
    ctx.emit_prim(reg, PrimOp::RecordMake, &ops, EdgeFact::unknown(), span)
}

pub(super) fn try_enter_inline_loop_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) -> bool {
    let (receiver, args) = match expr {
        Expr::Call { args, .. } => (None, args.as_slice()),
        Expr::MethodCall { receiver, args, .. } => (Some(*receiver), args.as_slice()),
        _ => return false,
    };
    let Some(callee_def) = ctx.typed.selected_call(call_id) else {
        return false;
    };
    let Some((ordered, body_expr)) = ctx.func_meta.get(&callee_def).and_then(|meta| {
        let _le = unwrap_tail_loop_expr(ctx.ast, meta.body_expr)?;
        Some((
            match_call_args(&meta.ast_params, meta.is_method, receiver, args),
            meta.body_expr,
        ))
    }) else {
        return false;
    };
    let resume_at = work.len();
    gen_state.frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::AfterInlineLoopCallArgs {
            call_id,
            callee_def,
            loop_eid: body_expr,
            arg_count: ordered.len(),
            ret_fact: Box::new(fact.clone()),
            span,
        },
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in ordered.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "inline faceted loop call binds callee params inside guarded regions before entering loop_eid"
)]
pub(crate) fn finish_inline_loop_call_args(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    callee_def: DefId,
    loop_eid: ExprId,
    arg_count: usize,
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    let arg_vals = drain_vals(vals, arg_count);
    let parent_reg = ctx.cur_region;
    let mut guard_frames = Vec::new();
    if let Some(policies) = ctx.typed.call_arg_bubbles(call_id) {
        for (&val, policy) in arg_vals.iter().zip(policies.iter()) {
            if policy.is_none() {
                continue;
            }
            let is_bad = emit_atom_bubble_pred(ctx, val, policy, span);
            let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            ctx.set_region_results(err_br, &[val]);
            guard_frames.push((ctx.cur_region, is_bad, ok_br, err_br));
            ctx.cur_region = ok_br;
        }
    }
    let ok_br = (!guard_frames.is_empty()).then_some(ctx.cur_region);
    let mark = ctx.mark_scope();
    let saved_this = ctx.this_val;
    if let Some((ast_params, is_method)) = ctx
        .func_meta
        .get(&callee_def)
        .map(|m| (m.ast_params.clone(), m.is_method))
    {
        let mut cursor = 0usize;
        if is_method && let Some(&tv) = arg_vals.first() {
            ctx.this_val = Some(tv);
            cursor = 1;
        }
        for (param, &aval) in ast_params.iter().zip(arg_vals.iter().skip(cursor)) {
            if let Some(&pdef) = ctx.binder_defs.get(&(param.name, param.span)) {
                ctx.bind_local(pdef, Some(param.name), aval);
            }
        }
    }
    let resume_at = work.len();
    gen_state.frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::FinishInlineLoopCall {
            parent_reg,
            ok_br,
            guard_frames,
            mark,
            saved_this,
            ret_fact: Box::new(ret_fact),
            span,
        },
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(loop_eid));
}

#[expect(
    clippy::too_many_arguments,
    reason = "restores caller scope and propagates facet_slots across optional call-argument atom-bubble Gamma"
)]
pub(crate) fn finish_inline_loop_call(
    ctx: &mut ZirLowerer<'_>,
    parent_reg: RegionId,
    ok_br: Option<RegionId>,
    mut guard_frames: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    mark: ScopeMark,
    saved_this: Option<ValueId>,
    ret_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
    facet_slots: &mut FastHashMap<ValueId, (ValueId, Option<ValueId>)>,
) {
    let mut inner = pop_val(vals);
    ctx.rollback_scope(mark);
    ctx.this_val = saved_this;
    if ok_br.is_none() {
        ctx.cur_region = parent_reg;
        vals.push(inner);
        return;
    }
    let _ = ret_fact;
    let inner_facets = facet_slots.get(&inner).copied();
    let map_f = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Unknown),
    ));
    let int_f = EdgeFact::typed(ZirType::Int);
    let mixed_f = EdgeFact::unknown();
    let zero_i = ConstVal::Int(Int::from(0));
    let (mut steps_v, mut opt_frames) = if let Some(pair) = inner_facets {
        pair
    } else {
        (
            ctx.emit_const(ctx.cur_region, zero_i.clone(), int_f.clone(), span),
            None,
        )
    };
    while let Some((owner, is_bad, ok_rid, err_rid)) = guard_frames.pop() {
        let err_v = ctx
            .builder
            .module()
            .regions
            .get(err_rid)
            .and_then(|r| r.results.first().copied())
            .unwrap_or(inner);
        let z_s = ctx.emit_const(err_rid, zero_i.clone(), int_f.clone(), span);
        ctx.cur_region = owner;
        let (mut ok_res, mut err_res, mut facts) = (
            vec![inner, steps_v],
            vec![err_v, z_s],
            vec![mixed_f.clone(), int_f.clone()],
        );
        if let Some(frames_v) = opt_frames {
            let z_m = ctx.emit_prim(err_rid, PrimOp::MapMake, &[], map_f.clone(), span);
            ok_res.push(frames_v);
            err_res.push(z_m);
            facts.push(map_f.clone());
        }
        ctx.set_region_results(ok_rid, &ok_res);
        ctx.set_region_results(err_rid, &err_res);
        let g = ctx
            .builder
            .emit_gamma(owner, is_bad, &[], &[ok_rid, err_rid], &facts, span);
        let outs = ctx.try_zir(g, (zed_zir::NodeId(0), Vec::new())).1;
        inner = outs.first().copied().unwrap_or(inner);
        steps_v = outs.get(1).copied().unwrap_or(steps_v);
        if opt_frames.is_some() {
            opt_frames = outs.get(2).copied().or(opt_frames);
        }
    }
    ctx.cur_region = parent_reg;
    facet_slots.insert(inner, (steps_v, opt_frames));
    vals.push(inner);
}
