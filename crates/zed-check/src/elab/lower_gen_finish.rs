//! Checkpoint barrier `Gamma` emission, `Theta` closing, exact-key `PMap`
//! bounded frame-window maintenance, in-place Perceus ring updates, clean
//! `RecordMake` synthesis, and bare failure-atom guard short-circuiting.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionKind, ValueId, ZirType};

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
use crate::elab::lower_gen::unpacked::{
    LoopGenOutput, LoopThetaOutputs, build_frame_record, emit_final_loop_value,
    emit_unpacked_theta_and_gamma, int_const_fact, set_unpacked_theta_results,
};
use crate::elab::lower_gen_body::{BarrierGammaFrame, LoopLowerState};
use crate::elab::lower_gen_loop_ops::emit_array_set;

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
        ParamSpec::new(st.step_t_fact.clone()),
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
    let unit_atom = ctx.emit_const(brk_br, ConstVal::Unit, st.carried_facts[7].clone(), st.span);
    let one = ctx.emit_const(
        brk_br,
        ConstVal::Int(Int::from(1)),
        int_const_fact(1),
        st.span,
    );
    let next_t = ctx.emit_prim(
        brk_br,
        PrimOp::Add,
        &[pb[0], one],
        st.step_t_fact.clone(),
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
    if !st.unpacked_gen_state {
        let mut cur_gs = st.cur_gen_state;
        for (idx, &nv) in st.next_gen_vals.iter().enumerate() {
            if st.old_gen_vals.get(idx).copied() != Some(nv) {
                cur_gs = emit_array_set(
                    ctx,
                    st.cur_reg,
                    cur_gs,
                    idx,
                    nv,
                    &st.gen_state_fact,
                    st.span,
                );
            }
        }
        st.next_gen_state = cur_gs;
        st.next_hist_state = update_hist_rings(ctx, st);
    }
    let one = ctx.emit_const(
        st.cur_reg,
        ConstVal::Int(Int::from(1)),
        int_const_fact(1),
        st.span,
    );
    st.next_t = ctx.emit_prim(
        st.cur_reg,
        PrimOp::Add,
        &[st.cur_t, one],
        st.step_t_fact.clone(),
        st.span,
    );
    st.next_frames_map = if st.track_frames {
        let frame_rec = build_frame_record(
            ctx,
            st.cur_reg,
            st,
            &LoopGenOutput::Packed(st.next_gen_state),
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
    if st.unpacked_gen_state {
        set_unpacked_theta_results(ctx, &st, cont);
    } else {
        let broke_false = ctx.emit_const(
            st.cur_reg,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        let fail_v = if st.any_guard_fallible {
            st.step_fail_atom
        } else {
            ctx.emit_const(
                st.cur_reg,
                ConstVal::Unit,
                st.carried_facts[7].clone(),
                st.span,
            )
        };
        let mut cres = vec![
            cont,
            st.next_t,
            st.next_t,
            st.next_gen_state,
            st.cur_locals_buf,
            st.next_frames_map,
            st.next_hist_state,
            broke_false,
            fail_v,
        ];
        collect_region_ports(ctx, st.cur_reg, &st.parsed.port_syms, &mut cres);
        ctx.set_region_results(st.cur_reg, &cres);
    }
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
    let out = emit_loop_theta_and_outer_gamma(ctx, &mut st);
    ctx.cur_region = st.parent;
    if let LoopBodyMode::BareExpr {
        expr: bare_eid,
        site: BareEvalSite::PostTheta | BareEvalSite::PerStepStateOnly,
    } = st.body_mode
    {
        schedule_post_theta_bare_expr(ctx, st, out, bare_eid, work, gen_state);
        return;
    }
    let frames_map = if let LoopGenOutput::Packed(gbuf) = out.gen_out {
        maybe_append_broken_frame(
            ctx,
            &st,
            out.broke,
            out.steps,
            gbuf,
            out.locals_buf,
            out.frames_map,
        )
    } else {
        out.frames_map
    };
    let out_val = emit_final_loop_value(ctx, &st, &out.gen_out, out.locals_buf, out.fail_atom);
    gen_state
        .facet_slots
        .insert(out_val, (out.steps, st.track_frames.then_some(frames_map)));
    vals.push(out_val);
}

fn emit_loop_theta_and_outer_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> LoopThetaOutputs {
    if st.unpacked_gen_state {
        return emit_unpacked_theta_and_gamma(ctx, st);
    }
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
            st.step_t_fact.clone(),
            st.gen_state_fact.clone(),
            st.locals_state_fact.clone(),
            st.frames_state_fact.clone(),
            EdgeFact::typed(ZirType::Bool),
            st.carried_facts[7].clone(),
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
        LoopThetaOutputs {
            steps: outs[0],
            gen_out: LoopGenOutput::Packed(outs[1]),
            locals_buf: outs[2],
            frames_map: outs[3],
            broke: outs[4],
            fail_atom: outs[5],
        }
    } else {
        let t_f = st.step_t_fact.clone();
        let t0 = ctx.emit_const(st.parent, ConstVal::Int(Int::from(0)), t_f.clone(), st.span);
        let s0 = ctx.emit_const(st.parent, ConstVal::Int(Int::from(0)), t_f, st.span);
        let b0 = ctx.emit_const(
            st.parent,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        let u0 = ctx.emit_const(
            st.parent,
            ConstVal::Unit,
            st.carried_facts[7].clone(),
            st.span,
        );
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
        LoopThetaOutputs {
            steps: touts[1],
            gen_out: LoopGenOutput::Packed(touts[2]),
            locals_buf: touts[3],
            frames_map: touts[4],
            broke: touts[6],
            fail_atom: touts[7],
        }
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
    let f_rec = build_frame_record(
        ctx,
        br_true,
        st,
        &LoopGenOutput::Packed(pt[1]),
        pt[2],
        false,
    );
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
