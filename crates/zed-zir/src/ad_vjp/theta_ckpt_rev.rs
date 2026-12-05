//! Bounded-slot Revolve / Treeverse reverse segment recomputation for RVSDG
//! `Theta` loops under [`super::VjpTapePolicy::Checkpointed`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstVal, FuncId, NodeId, PrimOp, RegionId, RegionKind, ValueId};

use super::cotan::{
    CotanMap, CotanVal, cotan_type_for, materialize_cotan, pack_tuple_values, packed_tuple_type,
    unpack_tuple_values,
};
use super::ctrl::{RevCtx, VjpState};
use super::theta_revolve::{emit_select_int, ensure_revolve_helpers};

/// Bundles immutable type and callee metadata for checkpointed `Theta` reversal.
struct CkptRevTypes<'a> {
    nid: NodeId,
    max_slots: usize,
    state_ty: &'a ZirType,
    bar_ty: &'a ZirType,
    ckpt_ty: &'a ZirType,
    ckpts_ty: &'a ZirType,
    step_primal_fid: FuncId,
    step_vjp_fid: FuncId,
    delta_fn: FuncId,
}

/// Reverse pass for checkpointed `Theta`: unwinds `cur_t = T - 1` down to `0`
/// using at most `max_slots` simultaneous checkpoint snapshots.
#[expect(
    clippy::too_many_arguments,
    reason = "bounded-slot Revolve/Treeverse reverse Theta loop emitter"
)]
pub(crate) fn rev_theta_checkpointed(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    bundle: ValueId,
    max_slots: usize,
    state_ty: &ZirType,
    step_primal_fid: FuncId,
    step_vjp_fid: FuncId,
    cotans: &mut CotanMap,
    span: Span,
) {
    let nd = st.config.not_diff_atom();
    let state_ctys: Vec<ZirType> = inputs
        .iter()
        .map(|&v| cotan_type_for(&st.orig_ty(v), st.slice_has_kinks, nd))
        .collect();
    let bar_ty = packed_tuple_type(&state_ctys);
    let ckpt_ty = ZirType::Tuple(vec![ZirType::Int, state_ty.clone()]);
    let ckpts_ty = ZirType::Array(Box::new(ckpt_ty.clone()));
    let revolve = ensure_revolve_helpers(st, span);
    let ctx = CkptRevTypes {
        nid,
        max_slots,
        state_ty,
        bar_ty: &bar_ty,
        ckpt_ty: &ckpt_ty,
        ckpts_ty: &ckpts_ty,
        step_primal_fid,
        step_vjp_fid,
        delta_fn: revolve.delta_fn,
    };
    let final_bar = emit_ckpt_rev_loop(st, rcx, outputs, &state_ctys, bundle, &ctx, cotans, span);
    let unpacked = unpack_tuple_values(&mut st.builder, rcx.rev_rid, final_bar, &state_ctys, span);
    for ((&orig_in, &bv), cty) in inputs.iter().zip(unpacked.iter()).zip(state_ctys) {
        cotans.add_contrib(st, rcx.rev_rid, orig_in, CotanVal::Val(bv), cty, span);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "initializes and runs checkpointed reverse Theta"
)]
fn emit_ckpt_rev_loop(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    outputs: &[ValueId],
    state_ctys: &[ZirType],
    bundle: ValueId,
    ctx: &CkptRevTypes<'_>,
    cotans: &CotanMap,
    span: Span,
) -> ValueId {
    let mut init_bar_vals = Vec::with_capacity(outputs.len());
    for (&ov, cty) in outputs.iter().zip(state_ctys.iter()) {
        let (cv, _) = cotans.get(ov);
        init_bar_vals.push(materialize_cotan(
            &mut st.builder,
            rcx.rev_rid,
            cv,
            cty,
            span,
        ));
    }
    let (bar0, _) = pack_tuple_values(
        &mut st.builder,
        rcx.rev_rid,
        &init_bar_vals,
        state_ctys,
        span,
    );
    let trip_t = st.builder.emit_prim_ty(
        rcx.rev_rid,
        PrimOp::TupleGet(0),
        &[bundle],
        ZirType::Int,
        span,
    );
    let ckpts0 = st.builder.emit_prim_ty(
        rcx.rev_rid,
        PrimOp::TupleGet(1),
        &[bundle],
        ctx.ckpts_ty.clone(),
        span,
    );
    let one = st
        .builder
        .emit_const_ty(rcx.rev_rid, ConstVal::Int(Int::one()), ZirType::Int, span);
    let cur_t0 =
        st.builder
            .emit_prim_ty(rcx.rev_rid, PrimOp::Sub, &[trip_t, one], ZirType::Int, span);
    let rb = build_ckpt_rev_body(st, ctx, span);
    let rev_outs = st.builder.emit_theta(
        rcx.rev_rid,
        rb,
        &[cur_t0, bar0, ckpts0],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ctx.bar_ty.clone()),
            EdgeFact::typed(ctx.ckpts_ty.clone()),
        ],
        span,
    );
    rev_outs[1]
}

fn build_ckpt_rev_body(st: &mut VjpState<'_>, ctx: &CkptRevTypes<'_>, span: Span) -> RegionId {
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ctx.bar_ty.clone()),
        ParamSpec::typed(None, ctx.ckpts_ty.clone()),
    ];
    let (rb, rbp) = st.builder.create_region(RegionKind::ThetaBody, &specs);
    let (cur_t, bar, ckpts) = (rbp[0], rbp[1], rbp[2]);
    let one = st
        .builder
        .emit_const_ty(rb, ConstVal::Int(Int::one()), ZirType::Int, span);
    let len = st
        .builder
        .emit_prim_ty(rb, PrimOp::ArrayLen, &[ckpts], ZirType::Int, span);
    let top_idx = st
        .builder
        .emit_prim_ty(rb, PrimOp::Sub, &[len, one], ZirType::Int, span);
    let top = st.builder.emit_prim_ty(
        rb,
        PrimOp::ArrayGet,
        &[ckpts, top_idx],
        ctx.ckpt_ty.clone(),
        span,
    );
    let ck_t = st
        .builder
        .emit_prim_ty(rb, PrimOp::TupleGet(0), &[top], ZirType::Int, span);
    let ck_s = st
        .builder
        .emit_prim_ty(rb, PrimOp::TupleGet(1), &[top], ctx.state_ty.clone(), span);
    let is_hit = st
        .builder
        .emit_prim_ty(rb, PrimOp::Eq, &[ck_t, cur_t], ZirType::Bool, span);

    let g_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ctx.bar_ty.clone()),
        ParamSpec::typed(None, ctx.ckpts_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ctx.state_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let br_hit = build_ckpt_hit_branch(st, &g_specs, ctx, span);
    let (br_adv, ap) = st.builder.create_region(RegionKind::GammaBranch, &g_specs);
    let adv_res = emit_ckpt_advance_branch(st, br_adv, ctx, &ap, span);
    st.builder.set_region_results(br_adv, &adv_res);

    let out_facts = [
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ctx.bar_ty.clone()),
        EdgeFact::typed(ctx.ckpts_ty.clone()),
    ];
    let g_outs = st.builder.emit_gamma(
        rb,
        is_hit,
        &[cur_t, bar, ckpts, ck_t, ck_s, len],
        &[br_adv, br_hit],
        &out_facts,
        span,
    );
    let z0 = st
        .builder
        .emit_const_ty(rb, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let cont = st
        .builder
        .emit_prim_ty(rb, PrimOp::Ge, &[g_outs[0], z0], ZirType::Bool, span);
    st.builder
        .set_region_results(rb, &[cont, g_outs[0], g_outs[1], g_outs[2]]);
    rb
}

fn build_ckpt_hit_branch(
    st: &mut VjpState<'_>,
    g_specs: &[ParamSpec; 6],
    ctx: &CkptRevTypes<'_>,
    span: Span,
) -> RegionId {
    let (br_hit, hp) = st.builder.create_region(RegionKind::GammaBranch, g_specs);
    let hit_bar = apply_step_vjp(st, br_hit, ctx, hp[4], hp[1], span);
    let pop_ty = ZirType::Tuple(vec![ctx.ckpts_ty.clone(), ctx.ckpt_ty.clone()]);
    let popped = st
        .builder
        .emit_prim_ty(br_hit, PrimOp::ArrayPop, &[hp[2]], pop_ty, span);
    let ckpts_pop = st.builder.emit_prim_ty(
        br_hit,
        PrimOp::TupleGet(0),
        &[popped],
        ctx.ckpts_ty.clone(),
        span,
    );
    let h_one = st
        .builder
        .emit_const_ty(br_hit, ConstVal::Int(Int::one()), ZirType::Int, span);
    let h_next_t =
        st.builder
            .emit_prim_ty(br_hit, PrimOp::Sub, &[hp[0], h_one], ZirType::Int, span);
    st.builder
        .set_region_results(br_hit, &[h_next_t, hit_bar, ckpts_pop]);
    br_hit
}

fn emit_ckpt_advance_branch(
    st: &mut VjpState<'_>,
    br: RegionId,
    ctx: &CkptRevTypes<'_>,
    ap: &[ValueId],
    span: Span,
) -> Vec<ValueId> {
    let (cur_t, bar, ckpts, ck_t, ck_s, len) = (ap[0], ap[1], ap[2], ap[3], ap[4], ap[5]);
    let gap = st
        .builder
        .emit_prim_ty(br, PrimOp::Sub, &[cur_t, ck_t], ZirType::Int, span);
    let k2 = st
        .builder
        .emit_const_ty(br, ConstVal::Int(Int::from(2i64)), ZirType::Int, span);
    let cap = st.builder.emit_const_ty(
        br,
        ConstVal::Int(Int::from(ctx.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let has_slot = st
        .builder
        .emit_prim_ty(br, PrimOp::Lt, &[len, cap], ZirType::Bool, span);
    let gap_ge2 = st
        .builder
        .emit_prim_ty(br, PrimOp::Ge, &[gap, k2], ZirType::Bool, span);
    let do_split =
        st.builder
            .emit_prim_ty(br, PrimOp::And, &[has_slot, gap_ge2], ZirType::Bool, span);

    let target_t = emit_lazy_split_target(st, br, ctx, do_split, cur_t, ck_t, gap, cap, len, span);

    let s_target = emit_primal_advance_theta(st, br, ctx, ck_t, ck_s, target_t, span);
    emit_split_or_diff_gamma(
        st, br, ctx, do_split, cur_t, bar, ckpts, target_t, s_target, span,
    )
}

#[expect(clippy::too_many_arguments, reason = "lazy Gamma binomial split guard")]
fn emit_lazy_split_target(
    st: &mut VjpState<'_>,
    br: RegionId,
    ctx: &CkptRevTypes<'_>,
    do_split: ValueId,
    cur_t: ValueId,
    ck_t: ValueId,
    gap: ValueId,
    cap: ValueId,
    len: ValueId,
    span: Span,
) -> ValueId {
    let sp_i = ParamSpec::typed(None, ZirType::Int);
    let specs = [sp_i.clone(), sp_i.clone(), sp_i.clone(), sp_i.clone(), sp_i];
    let (br_no, np) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_no, &[np[0]]);
    let (br_yes, yp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let mid_t = emit_binomial_split_target(st, br_yes, ctx, yp[1], yp[2], yp[3], yp[4], span);
    st.builder.set_region_results(br_yes, &[mid_t]);
    st.builder.emit_gamma(
        br,
        do_split,
        &[cur_t, ck_t, gap, cap, len],
        &[br_no, br_yes],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0]
}

#[expect(clippy::too_many_arguments, reason = "binomial split offset helper")]
fn emit_binomial_split_target(
    st: &mut VjpState<'_>,
    br: RegionId,
    ctx: &CkptRevTypes<'_>,
    ck_t: ValueId,
    gap: ValueId,
    cap: ValueId,
    len: ValueId,
    span: Span,
) -> ValueId {
    let b = &mut st.builder;
    let k1 = b.emit_const_ty(br, ConstVal::Int(Int::one()), ZirType::Int, span);
    let free = b.emit_prim_ty(br, PrimOp::Sub, &[cap, len], ZirType::Int, span);
    let c_sub = b.emit_prim_ty(br, PrimOp::Add, &[free, k1], ZirType::Int, span);
    let n_sub = b.emit_prim_ty(br, PrimOp::Add, &[gap, k1], ZirType::Int, span);
    let raw_d = b.emit_apply(
        br,
        ApplyTarget::Direct(ctx.delta_fn),
        &[n_sub, c_sub],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let max_d = b.emit_prim_ty(br, PrimOp::Sub, &[gap, k1], ZirType::Int, span);
    let too_hi = b.emit_prim_ty(br, PrimOp::Gt, &[raw_d, max_d], ZirType::Bool, span);
    let d_hi = emit_select_int(st, br, too_hi, max_d, raw_d, span);
    let too_lo = st
        .builder
        .emit_prim_ty(br, PrimOp::Lt, &[d_hi, k1], ZirType::Bool, span);
    let delta = emit_select_int(st, br, too_lo, k1, d_hi, span);
    st.builder
        .emit_prim_ty(br, PrimOp::Add, &[ck_t, delta], ZirType::Int, span)
}

fn emit_primal_advance_theta(
    st: &mut VjpState<'_>,
    parent: RegionId,
    ctx: &CkptRevTypes<'_>,
    ck_t: ValueId,
    ck_s: ValueId,
    target_t: ValueId,
    span: Span,
) -> ValueId {
    let adv_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ctx.state_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (ab, abp) = st.builder.create_region(RegionKind::ThetaBody, &adv_specs);
    let step_ret_ty = ZirType::Tuple(vec![ZirType::Bool, ctx.state_ty.clone()]);
    let step_out = st.builder.emit_apply(
        ab,
        ApplyTarget::Direct(ctx.step_primal_fid),
        &[abp[1]],
        &[EdgeFact::typed(step_ret_ty)],
        span,
    )[0];
    let next_s = st.builder.emit_prim_ty(
        ab,
        PrimOp::TupleGet(1),
        &[step_out],
        ctx.state_ty.clone(),
        span,
    );
    let a1 = st
        .builder
        .emit_const_ty(ab, ConstVal::Int(Int::one()), ZirType::Int, span);
    let nt = st
        .builder
        .emit_prim_ty(ab, PrimOp::Add, &[abp[0], a1], ZirType::Int, span);
    let cont = st
        .builder
        .emit_prim_ty(ab, PrimOp::Lt, &[nt, abp[2]], ZirType::Bool, span);
    st.builder
        .set_region_results(ab, &[cont, nt, next_s, abp[2]]);

    let adv_outs = st.builder.emit_theta(
        parent,
        ab,
        &[ck_t, ck_s, target_t],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ctx.state_ty.clone()),
            EdgeFact::typed(ZirType::Int),
        ],
        span,
    );
    adv_outs[1]
}

#[expect(
    clippy::too_many_arguments,
    reason = "saves midpoint checkpoint or differentiates step at cur_t"
)]
fn emit_split_or_diff_gamma(
    st: &mut VjpState<'_>,
    br: RegionId,
    ctx: &CkptRevTypes<'_>,
    do_split: ValueId,
    cur_t: ValueId,
    bar: ValueId,
    ckpts: ValueId,
    target_t: ValueId,
    s_target: ValueId,
    span: Span,
) -> Vec<ValueId> {
    let f_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ctx.bar_ty.clone()),
        ParamSpec::typed(None, ctx.ckpts_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ctx.state_ty.clone()),
    ];
    let (b_diff, bp) = st.builder.create_region(RegionKind::GammaBranch, &f_specs);
    let next_bar = apply_step_vjp(st, b_diff, ctx, bp[4], bp[1], span);
    let d1 = st
        .builder
        .emit_const_ty(b_diff, ConstVal::Int(Int::one()), ZirType::Int, span);
    let next_ct = st
        .builder
        .emit_prim_ty(b_diff, PrimOp::Sub, &[bp[0], d1], ZirType::Int, span);
    st.builder
        .set_region_results(b_diff, &[next_ct, next_bar, bp[2]]);

    let (b_save, sp) = st.builder.create_region(RegionKind::GammaBranch, &f_specs);
    let entry = st.builder.emit_prim_ty(
        b_save,
        PrimOp::TupleMake,
        &[sp[3], sp[4]],
        ctx.ckpt_ty.clone(),
        span,
    );
    let pushed = st.builder.emit_prim_ty(
        b_save,
        PrimOp::ArrayPush,
        &[sp[2], entry],
        ctx.ckpts_ty.clone(),
        span,
    );
    st.builder
        .set_region_results(b_save, &[sp[0], sp[1], pushed]);

    st.builder.emit_gamma(
        br,
        do_split,
        &[cur_t, bar, ckpts, target_t, s_target],
        &[b_diff, b_save],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ctx.bar_ty.clone()),
            EdgeFact::typed(ctx.ckpts_ty.clone()),
        ],
        span,
    )
}

fn apply_step_vjp(
    st: &mut VjpState<'_>,
    reg: RegionId,
    ctx: &CkptRevTypes<'_>,
    s_val: ValueId,
    bar_val: ValueId,
    span: Span,
) -> ValueId {
    let outs = st.builder.emit_apply(
        reg,
        ApplyTarget::Direct(ctx.step_vjp_fid),
        &[s_val, bar_val],
        &[EdgeFact::typed(ctx.bar_ty.clone())],
        span,
    );
    let [res] = st
        .builder
        .expect_n(&outs, ctx.nid, "checkpointed step_vjp output");
    res
}
