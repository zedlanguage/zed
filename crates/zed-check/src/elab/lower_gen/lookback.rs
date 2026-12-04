//! Active self-lookback ring emitters (`walk::frames[idx].field`) and
//! `#outOfBounds` contiguous-interval `PMap` indexing backing [`super`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeId, TypeNode};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::coll_ops::CollectionOp;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_body::LoopLowerState;

use super::lookback_inline::try_enter_inline_loop_call;

#[derive(Clone)]
pub(crate) struct ActiveLoopCtx {
    pub(crate) loop_name: SymId,
    pub(crate) cur_t: ValueId,
    pub(crate) cur_frames_map: ValueId,
    pub(crate) cur_hist_state: ValueId,
    pub(crate) track_frames: bool,
    pub(crate) unbounded_self_frames: bool,
    pub(crate) gen_var_idx: FastHashMap<SymId, usize>,
    pub(crate) gen_names: Vec<(SymId, bool)>,
    pub(crate) gen_facts: Vec<EdgeFact>,
    pub(crate) neg_bounds_bufs: Vec<Option<ValueId>>,
    pub(crate) neg_depths: Vec<u32>,
    pub(crate) ring_depths: Vec<u32>,
    pub(crate) ring_offset_by_gv: Vec<Option<u32>>,
    pub(crate) oob_atom: SymId,
}

impl ActiveLoopCtx {
    pub(crate) fn from_loop_state(loop_name: SymId, st: &LoopLowerState) -> Self {
        let gen_names = st
            .plan
            .gen_vars
            .iter()
            .map(|gv| (gv.name, gv.local))
            .collect();
        Self {
            loop_name,
            cur_t: st.cur_t,
            cur_frames_map: st.init_frames_map,
            cur_hist_state: st.init_hist_state,
            track_frames: st.track_frames,
            unbounded_self_frames: st.parsed.unbounded_self_frames,
            gen_var_idx: st.gen_var_idx.clone(),
            gen_names,
            gen_facts: st.gen_facts.clone(),
            neg_bounds_bufs: st.neg_bounds_bufs.clone(),
            neg_depths: st.parsed.neg_depths.clone(),
            ring_depths: st.parsed.ring_depths.clone(),
            ring_offset_by_gv: st.ring_offset_by_gv.clone(),
            oob_atom: st.oob_atom,
        }
    }
}

pub(crate) fn try_enter_lookback_or_inline_call(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) -> bool {
    if gen_state.demand.inline_loop_calls.contains(&eid)
        && try_enter_inline_loop_call(ctx, eid, expr, fact, span, work, gen_state)
    {
        return true;
    }
    if let Expr::Field { receiver, field } | Expr::SafeField { receiver, field } = *expr
        && let Some((loop_sym, idx_expr)) = match_active_self_frames_index(ctx, receiver, gen_state)
        && let Some(gv_idx) = gen_state
            .active_loops
            .iter()
            .rev()
            .find(|a| a.loop_name == loop_sym)
            .and_then(|a| a.gen_var_idx.get(&field).copied())
    {
        let resume_at = work.len();
        gen_state.frames.push(GenLowerFrame {
            resume_at,
            kind: GenFrameKind::FinishSelfLookbackField {
                loop_name: loop_sym,
                gv_idx,
                field,
                fact: Box::new(fact.clone()),
                span,
            },
        });
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(idx_expr));
        return true;
    }
    if let Expr::Index { receiver, index } = *expr {
        if let Some((loop_sym, idx_expr)) = match_active_self_frames_index(ctx, eid, gen_state) {
            let resume_at = work.len();
            gen_state.frames.push(GenLowerFrame {
                resume_at,
                kind: GenFrameKind::FinishSelfLookbackFrame {
                    loop_name: loop_sym,
                    fact: Box::new(fact.clone()),
                    span,
                },
            });
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(idx_expr));
            return true;
        }
        if is_oob_map_get_expr(ctx, eid, receiver) {
            let resume_at = work.len();
            gen_state.frames.push(GenLowerFrame {
                resume_at,
                kind: GenFrameKind::FinishOobMapIndex {
                    fact: Box::new(fact.clone()),
                    span,
                },
            });
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(index));
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(receiver));
            return true;
        }
    }
    false
}

fn match_active_self_frames_index(
    ctx: &ZirLowerer<'_>,
    eid: ExprId,
    gen_state: &GenLowerState,
) -> Option<(SymId, ExprId)> {
    let Expr::Index { receiver, index } = ctx.ast.expr(eid)? else {
        return None;
    };
    let Expr::ReadFacet {
        receiver: rf_recv,
        facet,
    } = ctx.ast.expr(*receiver)?
    else {
        return None;
    };
    if ctx.interner.resolve(*facet) != Some("frames") {
        return None;
    }
    let Expr::Name(sym) = ctx.ast.expr(*rf_recv)? else {
        return None;
    };
    gen_state
        .active_loops
        .iter()
        .any(|a| a.loop_name == *sym)
        .then_some((*sym, *index))
}

fn is_oob_map_get_expr(ctx: &ZirLowerer<'_>, eid: ExprId, _receiver: ExprId) -> bool {
    if ctx.typed.coll_op(eid) != Some(CollectionOp::MapGet) {
        return false;
    }
    let Some(ty) = ctx.typed.expr_type(eid) else {
        return false;
    };
    let oob = ctx.interner.get("outOfBounds");
    let nf = ctx.interner.get("notFound");
    type_contains_atom(&ctx.typed.arena, ty, oob) && !type_contains_atom(&ctx.typed.arena, ty, nf)
}

fn type_contains_atom(arena: &zed_types::TypeArena, ty: TypeId, target: Option<SymId>) -> bool {
    let Some(sym) = target else {
        return false;
    };
    match arena.get(ty) {
        Some(TypeNode::Atom(a)) => *a == sym,
        Some(TypeNode::Union(arms)) => arms
            .iter()
            .any(|&m| matches!(arena.get(m), Some(TypeNode::Atom(a)) if *a == sym)),
        _ => false,
    }
}

pub(crate) fn emit_oob_map_index(
    ctx: &mut ZirLowerer<'_>,
    recv_val: ValueId,
    idx_val: ValueId,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let oob_sym = ctx.interner.get("outOfBounds").unwrap_or(SymId(0));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let saved = ctx.cur_region;
    let recv_atom = ctx.emit_prim(saved, PrimOp::IsAnyAtom, &[recv_val], bool_f.clone(), span);
    let (br_recv_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_recv_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_recv_err, &[recv_val]);

    let idx_atom = ctx.emit_prim(
        br_recv_ok,
        PrimOp::IsAnyAtom,
        &[idx_val],
        bool_f.clone(),
        span,
    );
    let (br_idx_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_idx_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_idx_err, &[idx_val]);

    let present = ctx.emit_prim(
        br_idx_ok,
        PrimOp::MapContains,
        &[recv_val, idx_val],
        bool_f,
        span,
    );
    let (br_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let oob_v = emit_oob_const(ctx, br_miss, oob_sym, span);
    ctx.set_region_results(br_miss, &[oob_v]);
    let (br_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let hit_v = ctx.emit_prim(
        br_hit,
        PrimOp::MapGet,
        &[recv_val, idx_val],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_hit, &[hit_v]);

    let inner = ctx.emit_gamma(br_idx_ok, present, &[], &[br_miss, br_hit], &fact, span);
    ctx.set_region_results(br_idx_ok, &[inner]);
    let mid = ctx.emit_gamma(
        br_recv_ok,
        idx_atom,
        &[],
        &[br_idx_ok, br_idx_err],
        &fact,
        span,
    );
    ctx.set_region_results(br_recv_ok, &[mid]);
    ctx.cur_region = saved;
    ctx.emit_gamma(
        saved,
        recv_atom,
        &[],
        &[br_recv_ok, br_recv_err],
        &fact,
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "self-lookback field emitter resolves negative sentinels, in-place ring slots, and #outOfBounds"
)]
pub(crate) fn emit_self_lookback_field(
    ctx: &mut ZirLowerer<'_>,
    loop_name: SymId,
    gv_idx: usize,
    field: SymId,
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
    let is_atom = ctx.emit_prim(saved, PrimOp::IsAnyAtom, &[idx_val], bool_f, span);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_err, &[idx_val]);
    let core = emit_lookback_gv_in_region(ctx, br_ok, &act, gv_idx, field, idx_val, &fact, span);
    ctx.set_region_results(br_ok, &[core]);
    ctx.cur_region = saved;
    ctx.emit_gamma(saved, is_atom, &[], &[br_ok, br_err], &fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-gv lookback branches between negative boundary array and positive ring/map"
)]
pub(super) fn emit_lookback_gv_in_region(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    act: &ActiveLoopCtx,
    gv_idx: usize,
    field: SymId,
    idx_val: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let zero = ctx.emit_const(reg, ConstVal::Int(Int::from(0)), int_f, span);
    let is_neg = ctx.emit_prim(reg, PrimOp::Lt, &[idx_val, zero], bool_f, span);
    let (br_pos, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let pos_v = emit_pos_gv_lookback(ctx, br_pos, act, gv_idx, field, idx_val, fact, span);
    ctx.set_region_results(br_pos, &[pos_v]);

    let (br_neg, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let neg_v = emit_neg_gv_lookback(ctx, br_neg, act, gv_idx, idx_val, fact, span);
    ctx.set_region_results(br_neg, &[neg_v]);
    ctx.emit_gamma(reg, is_neg, &[], &[br_pos, br_neg], fact, span)
}

fn emit_neg_gv_lookback(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    act: &ActiveLoopCtx,
    gv_idx: usize,
    idx_val: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let neg_d = act.neg_depths.get(gv_idx).copied().unwrap_or(0);
    let Some(neg_buf) = act.neg_bounds_bufs.get(gv_idx).copied().flatten() else {
        return emit_oob_const(ctx, reg, act.oob_atom, span);
    };
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let min_g = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(-i64::from(neg_d))),
        int_f.clone(),
        span,
    );
    let in_bounds = ctx.emit_prim(reg, PrimOp::Ge, &[idx_val, min_g], bool_f, span);
    let (br_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let oob_v = emit_oob_const(ctx, br_miss, act.oob_atom, span);
    ctx.set_region_results(br_miss, &[oob_v]);
    let (br_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let shift = ctx.emit_const(
        br_hit,
        ConstVal::Int(Int::from(i64::from(neg_d))),
        int_f.clone(),
        span,
    );
    let off = ctx.emit_prim(br_hit, PrimOp::Add, &[idx_val, shift], int_f, span);
    let got = ctx.emit_prim(
        br_hit,
        PrimOp::ArrayGet,
        &[neg_buf, off],
        fact.clone(),
        span,
    );
    ctx.set_region_results(br_hit, &[got]);
    ctx.emit_gamma(reg, in_bounds, &[], &[br_miss, br_hit], fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "non-negative lookback reads in-place ring slot or fallback frames_map within [cur_t - depth, cur_t)"
)]
fn emit_pos_gv_lookback(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    act: &ActiveLoopCtx,
    gv_idx: usize,
    field: SymId,
    idx_val: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let lt_t = ctx.emit_prim(reg, PrimOp::Lt, &[idx_val, act.cur_t], bool_f.clone(), span);
    if let Some(base_off) = act.ring_offset_by_gv.get(gv_idx).copied().flatten() {
        let depth = act.ring_depths[gv_idx];
        let d_val = ctx.emit_const(
            reg,
            ConstVal::Int(Int::from(i64::from(depth))),
            int_f.clone(),
            span,
        );
        let min_t = ctx.emit_prim(reg, PrimOp::Sub, &[act.cur_t, d_val], int_f.clone(), span);
        let ge_min = ctx.emit_prim(reg, PrimOp::Ge, &[idx_val, min_t], bool_f.clone(), span);
        let ok = ctx.emit_prim(reg, PrimOp::And, &[lt_t, ge_min], bool_f, span);
        let (br_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let oob_v = emit_oob_const(ctx, br_miss, act.oob_atom, span);
        ctx.set_region_results(br_miss, &[oob_v]);
        let (br_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let rem = ctx.emit_prim(br_hit, PrimOp::Mod, &[idx_val, d_val], int_f.clone(), span);
        let pos = if base_off == 0 {
            rem
        } else {
            let off_v = ctx.emit_const(
                br_hit,
                ConstVal::Int(Int::from(i64::from(base_off))),
                int_f.clone(),
                span,
            );
            ctx.emit_prim(br_hit, PrimOp::Add, &[off_v, rem], int_f, span)
        };
        let got = ctx.emit_prim(
            br_hit,
            PrimOp::ArrayGet,
            &[act.cur_hist_state, pos],
            fact.clone(),
            span,
        );
        ctx.set_region_results(br_hit, &[got]);
        return ctx.emit_gamma(reg, ok, &[], &[br_miss, br_hit], fact, span);
    }
    if act.track_frames {
        let present = ctx.emit_prim(
            reg,
            PrimOp::MapContains,
            &[act.cur_frames_map, idx_val],
            bool_f.clone(),
            span,
        );
        let ok = ctx.emit_prim(reg, PrimOp::And, &[lt_t, present], bool_f, span);
        let (br_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let oob_v = emit_oob_const(ctx, br_miss, act.oob_atom, span);
        ctx.set_region_results(br_miss, &[oob_v]);
        let (br_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let rec = ctx.emit_prim(
            br_hit,
            PrimOp::MapGet,
            &[act.cur_frames_map, idx_val],
            EdgeFact::unknown(),
            span,
        );
        let got = ctx.emit_prim(br_hit, PrimOp::RecordGet(field), &[rec], fact.clone(), span);
        ctx.set_region_results(br_hit, &[got]);
        return ctx.emit_gamma(reg, ok, &[], &[br_miss, br_hit], fact, span);
    }
    emit_oob_const(ctx, reg, act.oob_atom, span)
}

pub(super) fn emit_oob_const(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    oob: SymId,
    span: Span,
) -> ValueId {
    ctx.emit_const(
        reg,
        ConstVal::Atom(oob),
        EdgeFact::typed(ZirType::Atom(Some(oob))),
        span,
    )
}
