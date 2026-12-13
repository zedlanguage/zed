//! Checkpoint barrier `Gamma` emission, `Theta` closing, exact-key `PMap`
//! bounded frame-window maintenance, in-place Perceus ring updates, clean
//! `RecordMake` synthesis, and bare failure-atom guard short-circuiting.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::block_elab::LoopBodyMode;
use crate::elab::block_elab::stdio_push::{
    collect_region_ports, ensure_and_collect_ports, extend_port_facts, extend_port_specs,
    seed_region_ports, store_region_ports,
};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::lower_gen::GenLowerState;
pub(crate) use crate::elab::lower_gen::finish_ops::{
    BareEvalSite, materialize_level_refs, materialize_post_checkpoint,
    schedule_post_theta_bare_expr,
};
use crate::elab::lower_gen::loop_guards::insert_and_trim_frame_map_raw;
use crate::elab::lower_gen_body::{BarrierGammaFrame, LoopLowerState};
use crate::elab::lower_gen_loop_ops::emit_array_get;

/// Emits an `O(1)` checkpoint `Gamma` barrier forwarding only the 5 scalar/buffer
/// handles `[t, gen_state, locals_buf, frames_map, hist_state]`.
pub(crate) fn open_checkpoint_barrier(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    brk_pred: ValueId,
) {
    let mut fwd = vec![
        st.cur_t,
        st.cur_gen_state,
        st.cur_locals_buf,
        st.cur_frames_map,
        st.cur_hist_state,
    ];
    collect_region_ports(ctx, st.cur_reg, &st.parsed.port_syms, &mut fwd);
    let mut fwd_specs = vec![
        ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ParamSpec::new(st.gen_state_fact.clone()),
        ParamSpec::new(st.locals_state_fact.clone()),
        ParamSpec::new(st.frames_state_fact.clone()),
        ParamSpec::new(st.hist_state_fact.clone()),
    ];
    extend_port_specs(&mut fwd_specs, &st.parsed.port_syms);
    let (cont_br, pc) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    let (brk_br, pb) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);

    let bool_f = EdgeFact::typed(ZirType::Bool);
    let cont_false = ctx.emit_const(brk_br, ConstVal::Bool(false), bool_f.clone(), st.span);
    let broke_true = ctx.emit_const(brk_br, ConstVal::Bool(true), bool_f, st.span);
    let unit_atom = ctx.emit_const(brk_br, ConstVal::Unit, EdgeFact::unknown(), st.span);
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
    let mut bres = vec![
        cont_false, next_t, next_t, pb[1], pb[2], pb[3], pb[4], broke_true, unit_atom,
    ];
    bres.extend_from_slice(&pb[5..]);
    ctx.set_region_results(brk_br, &bres);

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
    st.cur_frames_map = pc[3];
    st.cur_hist_state = pc[4];
    seed_region_ports(ctx, cont_br, &st.parsed.port_syms, &pc, 5);
}

/// Packs `next_gen_vals`, updates per-variable lookback rings in place (`O(1)`
/// retained objects), advances `next_t = cur_t + 1`, and inserts step `cur_t`'s
/// frame record at exact absolute key `cur_t` when `track_frames` is enabled.
pub(crate) fn finish_all_primed_updates(ctx: &mut ZirLowerer<'_>, st: &mut LoopLowerState) {
    let any_updated = st
        .next_gen_vals
        .iter()
        .enumerate()
        .any(|(idx, &nv)| st.old_gen_vals.get(idx).copied() != Some(nv));
    // Pack updated gen vars into a fresh `ArrayMake` instead of chaining `ArraySet`
    // on `cur_gen_state` so `cur_gen_state` dies right after body unpack, dropping
    // loop-carried collection refcounts to 1 for Perceus in-place mutation.
    st.next_gen_state = if any_updated {
        ctx.emit_prim(
            st.cur_reg,
            PrimOp::ArrayMake,
            &st.next_gen_vals,
            st.gen_state_fact.clone(),
            st.span,
        )
    } else {
        st.cur_gen_state
    };
    st.next_hist_state = update_hist_rings(ctx, st);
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
    st.next_frames_map = if st.track_frames {
        let frame_rec = build_frame_record(
            ctx,
            st.cur_reg,
            st,
            st.next_gen_state,
            st.cur_locals_buf,
            false,
        );
        insert_and_trim_frame_map_raw(
            ctx,
            st.cur_reg,
            st.frame_bound,
            &st.frames_state_fact,
            st.span,
            st.cur_frames_map,
            st.cur_t,
            frame_rec,
        )
    } else {
        st.cur_frames_map
    };
}

fn update_hist_rings(ctx: &mut ZirLowerer<'_>, st: &LoopLowerState) -> ValueId {
    if st.hist_state_fact.ty == ZirType::Unit {
        return st.cur_hist_state;
    }
    let reg = st.cur_reg;
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut cur_hist = st.cur_hist_state;
    for (gv_idx, opt_off) in st.ring_offset_by_gv.iter().enumerate() {
        let Some(base_off) = *opt_off else {
            continue;
        };
        let depth = st.parsed.ring_depths[gv_idx];
        let d_val = ctx.emit_const(
            reg,
            ConstVal::Int(Int::from(i64::from(depth))),
            int_f.clone(),
            st.span,
        );
        let rem = ctx.emit_prim(reg, PrimOp::Mod, &[st.cur_t, d_val], int_f.clone(), st.span);
        let pos = if base_off == 0 {
            rem
        } else {
            let off_v = ctx.emit_const(
                reg,
                ConstVal::Int(Int::from(i64::from(base_off))),
                int_f.clone(),
                st.span,
            );
            ctx.emit_prim(reg, PrimOp::Add, &[off_v, rem], int_f.clone(), st.span)
        };
        cur_hist = ctx.emit_prim(
            reg,
            PrimOp::ArraySet,
            &[cur_hist, pos, st.next_gen_vals[gv_idx]],
            st.hist_state_fact.clone(),
            st.span,
        );
    }
    cur_hist
}

pub(crate) fn finish_loop_theta(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    cont: ValueId,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    let broke_false = ctx.emit_const(
        st.cur_reg,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let mut cres = vec![
        cont,
        st.next_t,
        st.next_t,
        st.next_gen_state,
        st.cur_locals_buf,
        st.next_frames_map,
        st.next_hist_state,
        broke_false,
        st.step_fail_atom,
    ];
    collect_region_ports(ctx, st.cur_reg, &st.parsed.port_syms, &mut cres);
    ctx.set_region_results(st.cur_reg, &cres);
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
    let final_6 = emit_loop_theta_and_outer_gamma(ctx, &mut st);
    ctx.cur_region = st.parent;
    if let LoopBodyMode::BareExpr {
        expr: bare_eid,
        site: BareEvalSite::PostTheta | BareEvalSite::PerStepStateOnly,
    } = st.body_mode
    {
        schedule_post_theta_bare_expr(ctx, st, final_6, bare_eid, work, gen_state);
        return;
    }
    let frames_map = maybe_append_broken_frame(
        ctx, &st, final_6[4], final_6[0], final_6[1], final_6[2], final_6[3],
    );
    let out_val = emit_final_loop_value(ctx, &st, final_6[1], final_6[2], final_6[5]);
    gen_state
        .facet_slots
        .insert(out_val, (final_6[0], st.track_frames.then_some(frames_map)));
    vals.push(out_val);
}

fn emit_final_loop_value(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    gen_buf: ValueId,
    locals_buf: ValueId,
    guard_fail_atom: ValueId,
) -> ValueId {
    if !st.any_guard_fallible {
        return build_frame_record(ctx, st.parent, st, gen_buf, locals_buf, true);
    }
    let is_err = ctx.emit_prim(
        st.parent,
        PrimOp::IsAnyAtom,
        &[guard_fail_atom],
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let rec = build_frame_record(ctx, br_ok, st, gen_buf, locals_buf, true);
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

fn emit_loop_theta_and_outer_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> [ValueId; 6] {
    if let Some(outer) = st.outer_gamma.take() {
        let th_res = ctx.builder.emit_theta(
            outer.br_run,
            st.theta_body,
            &outer.run_params,
            &st.carried_facts,
            st.span,
        );
        let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
        let mut rres = vec![touts[1], touts[2], touts[3], touts[4], touts[6], touts[7]];
        rres.extend_from_slice(&touts[8..]);
        ctx.set_region_results(outer.br_run, &rres);
        let mut g_facts = vec![
            EdgeFact::typed(ZirType::Int),
            st.gen_state_fact.clone(),
            st.locals_state_fact.clone(),
            st.frames_state_fact.clone(),
            EdgeFact::typed(ZirType::Bool),
            EdgeFact::unknown(),
        ];
        extend_port_facts(&mut g_facts, &st.parsed.port_syms);
        let g_res = ctx.builder.emit_gamma(
            outer.parent,
            outer.pred,
            &outer.fwd,
            &[outer.br_zero, outer.br_run],
            &g_facts,
            st.span,
        );
        let outs = ctx.try_zir(g_res, (zed_zir::NodeId(0), Vec::new())).1;
        store_region_ports(ctx, st.parent, &st.parsed.port_syms, &outs, 6);
        [outs[0], outs[1], outs[2], outs[3], outs[4], outs[5]]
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
        let u0 = ctx.emit_const(st.parent, ConstVal::Unit, EdgeFact::unknown(), st.span);
        let mut theta_in = vec![
            t0,
            s0,
            st.init_gen_state,
            st.oob_locals_state,
            st.init_frames_map,
            st.init_hist_state,
            b0,
            u0,
        ];
        ensure_and_collect_ports(ctx, st.parent, &st.parsed.port_syms, st.span, &mut theta_in);
        let th_res = ctx.builder.emit_theta(
            st.parent,
            st.theta_body,
            &theta_in,
            &st.carried_facts,
            st.span,
        );
        let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
        store_region_ports(ctx, st.parent, &st.parsed.port_syms, &touts, 8);
        [touts[1], touts[2], touts[3], touts[4], touts[6], touts[7]]
    }
}

fn maybe_append_broken_frame(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    broke: ValueId,
    steps: ValueId,
    gen_buf: ValueId,
    locals_buf: ValueId,
    frames_map: ValueId,
) -> ValueId {
    if !st.track_frames || !st.has_barriers {
        return frames_map;
    }
    let int_f = EdgeFact::typed(ZirType::Int);
    let specs = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(st.gen_state_fact.clone()),
        ParamSpec::new(st.locals_state_fact.clone()),
        ParamSpec::new(st.frames_state_fact.clone()),
    ];
    let (br_false, pf) = ctx.create_region(RegionKind::GammaBranch, &specs);
    ctx.set_region_results(br_false, &[pf[3]]);
    let (br_true, pt) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let one = ctx.emit_const(br_true, ConstVal::Int(Int::from(1)), int_f.clone(), st.span);
    let brk_key = ctx.emit_prim(br_true, PrimOp::Sub, &[pt[0], one], int_f, st.span);
    let f_rec = build_frame_record(ctx, br_true, st, pt[1], pt[2], false);
    let updated = insert_and_trim_frame_map_raw(
        ctx,
        br_true,
        st.frame_bound,
        &st.frames_state_fact,
        st.span,
        pt[3],
        brk_key,
        f_rec,
    );
    ctx.set_region_results(br_true, &[updated]);
    ctx.emit_gamma(
        st.parent,
        broke,
        &[steps, gen_buf, locals_buf, frames_map],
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
        let v = emit_array_get(ctx, reg, gen_buf, idx, &st.gen_facts[idx], st.span);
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
    let out_fact = if is_outer_result && !st.any_guard_fallible {
        st.out_fact.clone()
    } else {
        EdgeFact::unknown()
    };
    ctx.emit_prim(reg, PrimOp::RecordMake, &ops, out_fact, st.span)
}

fn build_zir_loop_non_record_value(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    st: &LoopLowerState,
    locals_buf: ValueId,
    is_outer_result: bool,
) -> Option<ValueId> {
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
            Some(emit_array_get(ctx, reg, locals_buf, slot, &fact, st.span))
        }
    }
}
