//! On-demand per-level materialization, `O(1)` checkpoint barrier `Gamma`
//! emission, `Theta` closing, bounded frame-window maintenance, and
//! `::len`/`::frames` facet bundle synthesis backing [`crate::elab::lower_gen_body`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_syntax::ast::ExprId;
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_body::{BarrierGammaFrame, LoopLowerState};
use crate::elab::lower_gen_break::{collect_expr_ident_syms, emit_slice_last_k};
use crate::elab::lower_gen_loop_ops::{emit_array_get, emit_array_pack_or_unit};
use crate::elab::lower_gen_parse::{
    BreakEntry, PrimedUpdateKind, bind_loop_scope_vars, facet_bundle_sym,
};

/// Materializes ONLY the `gen_vars` and earlier `step_locals` actually
/// referenced by checkpoint level `cp_idx` directly in `st.cur_reg` (`O(level_ast)`),
/// keeping `outer_live_in` across `K` nested `Gamma` barriers strictly zero.
pub(crate) fn materialize_level_refs(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    level_slots: &[usize],
    cp_idx: usize,
) {
    if let Some(t_sym) = st.plan.step_var
        && let Some(&def_id) = ctx.binder_defs.get(&(t_sym, st.span))
    {
        ctx.bind_local(def_id, Some(t_sym), st.cur_t);
    }
    let mut roots: Vec<ExprId> = Vec::with_capacity(level_slots.len() + 2);
    for &slot in level_slots {
        if let Some(pos) = st.parsed.step_local_by_slot.get(slot).copied().flatten() {
            roots.push(st.parsed.step_local_stmts[pos].value);
        }
    }
    if let Some(entries) = st.parsed.breaks_by_level.get(cp_idx) {
        for &entry in entries {
            if let BreakEntry::Expr(e) = entry {
                roots.push(e);
            }
        }
    }
    let mut syms = Vec::new();
    let mut seen = FastHashSet::default();
    collect_expr_ident_syms(ctx.ast, &roots, &mut syms, &mut seen);
    for sym in syms {
        if let Some(&gv_idx) = st.gen_var_idx.get(&sym)
            && let Some(span) = st.parsed.init_span_by_gv.get(gv_idx).copied().flatten()
            && let Some(&def_id) = ctx.binder_defs.get(&(sym, span))
        {
            let v = emit_array_get(
                ctx,
                st.cur_reg,
                st.cur_gen_state,
                gv_idx,
                &st.gen_facts[gv_idx],
                st.span,
            );
            ctx.bind_local(def_id, Some(sym), v);
        } else {
            load_computed_local_sym(ctx, st, sym);
        }
    }
}

fn load_computed_local_sym(ctx: &mut ZirLowerer<'_>, st: &LoopLowerState, sym: zed_intern::SymId) {
    if let Some(&slot) = st.step_local_idx.get(&sym)
        && st.computed_locals.get(slot).copied().unwrap_or(false)
        && let Some(pos) = st.parsed.step_local_by_slot.get(slot).copied().flatten()
    {
        let stmt = &st.parsed.step_local_stmts[pos];
        if let Some(&def_id) = ctx.binder_defs.get(&(stmt.name, stmt.span)) {
            let v = emit_array_get(
                ctx,
                st.cur_reg,
                st.cur_locals_buf,
                slot,
                &st.local_facts[slot],
                st.span,
            );
            ctx.bind_local(def_id, Some(stmt.name), v);
        }
    }
}

/// Unpacks all `G` `old_gen_vals` ONCE inside the innermost post-checkpoint
/// region and loads only the earlier `step_locals` referenced by post-locals,
/// primed updates, `until`, or `while` (`O(G + post_ast)`).
pub(crate) fn materialize_post_checkpoint(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) {
    let mut old_gen = Vec::with_capacity(st.gen_facts.len());
    for (idx, fact) in st.gen_facts.iter().enumerate() {
        old_gen.push(emit_array_get(
            ctx,
            st.cur_reg,
            st.cur_gen_state,
            idx,
            fact,
            st.span,
        ));
    }
    bind_loop_scope_vars(ctx, st, st.cur_t, &old_gen);
    st.old_gen_vals = old_gen;

    let mut roots: Vec<ExprId> = Vec::new();
    for stmt in &st.parsed.step_local_stmts {
        if st
            .plan
            .checkpoints
            .binding_min_level
            .get(stmt.slot)
            .copied()
            .flatten()
            .is_none()
        {
            roots.push(stmt.value);
        }
    }
    for upd in &st.parsed.primed_updates {
        match upd.kind {
            PrimedUpdateKind::Direct(e) | PrimedUpdateKind::CondTree(e) => roots.push(e),
        }
    }
    roots.extend(st.parsed.until_conds.iter().copied());
    roots.extend(st.parsed.while_conds.iter().copied());

    let mut syms = Vec::new();
    let mut seen = FastHashSet::default();
    collect_expr_ident_syms(ctx.ast, &roots, &mut syms, &mut seen);
    for sym in syms {
        load_computed_local_sym(ctx, st, sym);
    }
}

/// Emits an `O(1)` checkpoint `Gamma` barrier forwarding only the 4 scalar/buffer
/// handles `[t, gen_state, locals_buf, frames_buf]`.
pub(crate) fn open_checkpoint_barrier(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    brk_pred: ValueId,
) {
    let fwd = vec![
        st.cur_t,
        st.cur_gen_state,
        st.cur_locals_buf,
        st.cur_frames_buf,
    ];
    let fwd_specs = [
        ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ParamSpec::new(st.gen_state_fact.clone()),
        ParamSpec::new(st.locals_state_fact.clone()),
        ParamSpec::new(st.frames_state_fact.clone()),
    ];
    let (cont_br, pc) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    let (brk_br, pb) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);

    let bool_f = EdgeFact::typed(ZirType::Bool);
    let cont_false = ctx.emit_const(brk_br, ConstVal::Bool(false), bool_f.clone(), st.span);
    let broke_true = ctx.emit_const(brk_br, ConstVal::Bool(true), bool_f, st.span);
    let one = ctx.emit_const(
        brk_br,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        st.span,
    );
    let next_t = ctx.emit_prim(
        brk_br,
        PrimOp::Add,
        &[pb[0], one],
        EdgeFact::typed(ZirType::Int),
        st.span,
    );
    ctx.set_region_results(
        brk_br,
        &[cont_false, next_t, next_t, pb[1], pb[2], pb[3], broke_true],
    );

    st.barriers.push(BarrierGammaFrame {
        parent: st.cur_reg,
        brk_pred,
        fwd,
        cont_br,
        brk_br,
    });
    st.cur_reg = cont_br;
    ctx.cur_region = cont_br;
    st.cur_t = pc[0];
    st.cur_gen_state = pc[1];
    st.cur_locals_buf = pc[2];
    st.cur_frames_buf = pc[3];
}

/// Packs `next_gen_vals`, advances `next_t = cur_t + 1`, and appends the step's
/// frame record to `frames_buf` (applying any `frame_bound` sliding window) when
/// `track_frames` is enabled.
pub(crate) fn finish_all_primed_updates(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) {
    st.next_gen_state = emit_array_pack_or_unit(
        ctx,
        st.cur_reg,
        &st.next_gen_vals,
        &st.gen_state_fact,
        st.span,
    );
    let one = ctx.emit_const(
        st.cur_reg,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        st.span,
    );
    st.next_t = ctx.emit_prim(
        st.cur_reg,
        PrimOp::Add,
        &[st.cur_t, one],
        EdgeFact::typed(ZirType::Int),
        st.span,
    );
    st.next_frames_buf = if st.track_frames {
        let frame_rec = build_frame_record(
            ctx,
            st.cur_reg,
            st,
            st.next_gen_state,
            st.cur_locals_buf,
            None,
        );
        push_and_trim_frame(ctx, st.cur_reg, st, st.cur_frames_buf, frame_rec)
    } else {
        st.cur_frames_buf
    };
}

fn push_and_trim_frame(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    st: &LoopLowerState,
    frames_buf: ValueId,
    frame_rec: ValueId,
) -> ValueId {
    let pushed = ctx.emit_prim(
        reg,
        PrimOp::ArrayPush,
        &[frames_buf, frame_rec],
        st.frames_state_fact.clone(),
        st.span,
    );
    if let Some(bound) = st.frame_bound {
        let b_val = ctx.emit_const(
            reg,
            ConstVal::Int(Int::from(i64::try_from(bound).unwrap_or(0))),
            EdgeFact::typed(ZirType::Int),
            st.span,
        );
        emit_slice_last_k(ctx, reg, pushed, b_val, &st.frames_state_fact, st.span)
    } else {
        pushed
    }
}

pub(crate) fn finish_loop_theta(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    cont: ValueId,
    vals: &mut Vec<ValueId>,
    facet_slots: &mut FastHashMap<ValueId, (ValueId, ValueId)>,
) {
    let broke_false = ctx.emit_const(
        st.cur_reg,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    ctx.set_region_results(
        st.cur_reg,
        &[
            cont,
            st.next_t,
            st.next_t,
            st.next_gen_state,
            st.cur_locals_buf,
            st.next_frames_buf,
            broke_false,
        ],
    );
    while let Some(fr) = st.barriers.pop() {
        let res = ctx.builder.emit_gamma(
            fr.parent,
            fr.brk_pred,
            &fr.fwd,
            &[fr.cont_br, fr.brk_br],
            &st.theta_res_facts,
            st.span,
        );
        let outs = ctx.try_zir(res, (zed_zir::NodeId(0), Vec::new())).1;
        ctx.set_region_results(fr.parent, &outs);
    }
    if let Some(mark) = st.theta_scope_mark.take() {
        ctx.rollback_scope(mark);
    }
    let final_5 = emit_loop_theta_and_outer_gamma(ctx, &mut st);
    ctx.cur_region = st.parent;
    let frames_buf =
        maybe_append_broken_frame(ctx, &st, final_5[4], final_5[1], final_5[2], final_5[3]);
    let bundle_fact = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Int,
        st.frames_state_fact.ty.clone(),
    ]));
    let bundle = ctx.emit_prim(
        st.parent,
        PrimOp::TupleMake,
        &[final_5[0], frames_buf],
        bundle_fact,
        st.span,
    );
    let bundle_sym = facet_bundle_sym(ctx.interner);
    let collides = st
        .plan
        .gen_vars
        .iter()
        .any(|g| !g.local && g.name == bundle_sym)
        || st
            .plan
            .step_locals
            .iter()
            .any(|s| !s.local && s.name == bundle_sym);
    let opt_bundle = (!collides).then_some(bundle);
    let rec = build_frame_record(ctx, st.parent, &st, final_5[1], final_5[2], opt_bundle);
    if collides {
        facet_slots.insert(rec, (final_5[0], frames_buf));
    }
    vals.push(rec);
}

fn emit_loop_theta_and_outer_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> [ValueId; 5] {
    if let Some(outer) = st.outer_gamma.take() {
        let th_res = ctx.builder.emit_theta(
            outer.br_run,
            st.theta_body,
            &outer.run_params,
            &st.carried_facts,
            st.span,
        );
        let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
        ctx.set_region_results(
            outer.br_run,
            &[touts[1], touts[2], touts[3], touts[4], touts[5]],
        );
        let g_facts = [
            EdgeFact::typed(ZirType::Int),
            st.gen_state_fact.clone(),
            st.locals_state_fact.clone(),
            st.frames_state_fact.clone(),
            EdgeFact::typed(ZirType::Bool),
        ];
        let g_res = ctx.builder.emit_gamma(
            outer.parent,
            outer.pred,
            &outer.fwd,
            &[outer.br_zero, outer.br_run],
            &g_facts,
            st.span,
        );
        let outs = ctx.try_zir(g_res, (zed_zir::NodeId(0), Vec::new())).1;
        [outs[0], outs[1], outs[2], outs[3], outs[4]]
    } else {
        let int_f = EdgeFact::typed(ZirType::Int);
        let t0 = ctx.emit_const(
            st.parent,
            ConstVal::Int(Int::from(0)),
            int_f.clone(),
            st.span,
        );
        let s0 = ctx.emit_const(st.parent, ConstVal::Int(Int::from(0)), int_f, st.span);
        let b0 = ctx.emit_const(
            st.parent,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        let th_res = ctx.builder.emit_theta(
            st.parent,
            st.theta_body,
            &[
                t0,
                s0,
                st.init_gen_state,
                st.oob_locals_state,
                st.init_frames_buf,
                b0,
            ],
            &st.carried_facts,
            st.span,
        );
        let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
        [touts[1], touts[2], touts[3], touts[4], touts[5]]
    }
}

fn maybe_append_broken_frame(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    broke: ValueId,
    gen_buf: ValueId,
    locals_buf: ValueId,
    frames_buf: ValueId,
) -> ValueId {
    if !st.track_frames || !st.has_barriers {
        return frames_buf;
    }
    let specs = [
        ParamSpec::new(st.gen_state_fact.clone()),
        ParamSpec::new(st.locals_state_fact.clone()),
        ParamSpec::new(st.frames_state_fact.clone()),
    ];
    let (br_false, pf) = ctx.create_region(RegionKind::GammaBranch, &specs);
    ctx.set_region_results(br_false, &[pf[2]]);
    let (br_true, pt) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let f_rec = build_frame_record(ctx, br_true, st, pt[0], pt[1], None);
    let updated = push_and_trim_frame(ctx, br_true, st, pt[2], f_rec);
    ctx.set_region_results(br_true, &[updated]);
    ctx.emit_gamma(
        st.parent,
        broke,
        &[gen_buf, locals_buf, frames_buf],
        &[br_false, br_true],
        &st.frames_state_fact,
        st.span,
    )
}

fn build_frame_record(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    st: &LoopLowerState,
    gen_buf: ValueId,
    locals_buf: ValueId,
    facet_bundle: Option<ValueId>,
) -> ValueId {
    let mut ops = Vec::with_capacity((st.plan.gen_vars.len() + st.plan.step_locals.len() + 1) * 2);
    for (idx, gv) in st.plan.gen_vars.iter().enumerate() {
        if gv.local {
            continue;
        }
        let v = emit_array_get(ctx, reg, gen_buf, idx, &st.gen_facts[idx], st.span);
        let tag = ctx.emit_const(
            reg,
            ConstVal::Atom(gv.name),
            EdgeFact::typed(ZirType::Atom(Some(gv.name))),
            st.span,
        );
        ops.push(tag);
        ops.push(v);
    }
    for (idx, sl) in st.plan.step_locals.iter().enumerate() {
        if sl.local {
            continue;
        }
        let v = emit_array_get(ctx, reg, locals_buf, idx, &st.local_facts[idx], st.span);
        let tag = ctx.emit_const(
            reg,
            ConstVal::Atom(sl.name),
            EdgeFact::typed(ZirType::Atom(Some(sl.name))),
            st.span,
        );
        ops.push(tag);
        ops.push(v);
    }
    if let Some(bundle) = facet_bundle {
        let bundle_sym = facet_bundle_sym(ctx.interner);
        let tag = ctx.emit_const(
            reg,
            ConstVal::Atom(bundle_sym),
            EdgeFact::typed(ZirType::Atom(Some(bundle_sym))),
            st.span,
        );
        ops.push(tag);
        ops.push(bundle);
    }
    let out_fact = if facet_bundle.is_some() {
        st.out_fact.clone()
    } else {
        EdgeFact::unknown()
    };
    ctx.emit_prim(reg, PrimOp::RecordMake, &ops, out_fact, st.span)
}
