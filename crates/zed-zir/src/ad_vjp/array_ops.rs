//! Reverse-mode persistent array adjoints (`ArrayMake`, `ArrayGet`, `ArraySet`),
//! zero-filled array synthesis, sparse-empty array guards, and dispatch to
//! [`super::array_ops_seq`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;

use crate::ad_jvp::carrier::{is_differentiable_zir_type, join_tangent_types};
use crate::ad_jvp::emit::JvpBuilder;
use crate::ad_jvp::zero::emit_zero_for_type;
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};

use super::VjpError;
use super::array_ops_seq::{
    emit_array_concat_vjp, emit_array_pop_vjp, emit_array_push_vjp, emit_array_slice_vjp,
};
use super::cotan::{CotanMap, CotanVal, cotan_type_for, materialize_cotan};
use super::ctrl::VjpState;
use super::struct_ops::PrimVjpCtx;

/// Handles reverse-mode cotangent propagation for persistent array primitives,
/// returning `Ok(false)` for non-array primitives.
pub(crate) fn try_emit_array_prim_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    op: PrimOp,
    cotans: &mut CotanMap,
) -> Result<bool, VjpError> {
    match op {
        PrimOp::ArrayMake => emit_array_make_vjp(st, ctx, cotans),
        PrimOp::ArrayGet => emit_array_get_vjp(st, ctx, cotans),
        PrimOp::ArraySet => emit_array_set_vjp(st, ctx, cotans),
        PrimOp::ArrayPush => emit_array_push_vjp(st, ctx, cotans),
        PrimOp::ArrayPop => emit_array_pop_vjp(st, ctx, cotans),
        PrimOp::ArrayConcat => emit_array_concat_vjp(st, ctx, cotans),
        PrimOp::ArraySlice => emit_array_slice_vjp(st, ctx, cotans),
        _ => return Ok(false),
    }
    Ok(true)
}

/// Emits `ArrayLen(arr) > 0` to guard against sparse empty-array zero identity `[]`.
pub(crate) fn emit_is_nonempty_arr(
    builder: &mut JvpBuilder,
    region: RegionId,
    arr: ValueId,
    span: Span,
) -> ValueId {
    let len_v = builder.emit_prim_ty(region, PrimOp::ArrayLen, &[arr], ZirType::Int, span);
    let z0 = builder.emit_const_ty(region, ConstVal::Int(Int::zero()), ZirType::Int, span);
    builder.emit_prim_ty(region, PrimOp::Gt, &[len_v, z0], ZirType::Bool, span)
}

/// Emits a zero-filled persistent array of dynamic length `len_v` with element type `elem_ty`.
pub(crate) fn emit_zero_array_by_len(
    builder: &mut JvpBuilder,
    region: RegionId,
    len_v: ValueId,
    elem_ty: &ZirType,
    span: Span,
) -> ValueId {
    let arr_ty = ZirType::Array(Box::new(elem_ty.clone()));
    let z0 = builder.emit_const_ty(region, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let is_pos = builder.emit_prim_ty(region, PrimOp::Gt, &[len_v, z0], ZirType::Bool, span);
    let g_specs = [ParamSpec::typed(None, ZirType::Int)];

    let (br_empty, _) = builder.create_region(RegionKind::GammaBranch, &g_specs);
    let empty_arr = builder.emit_prim_ty(br_empty, PrimOp::ArrayMake, &[], arr_ty.clone(), span);
    builder.set_region_results(br_empty, &[empty_arr]);

    let (br_pos, pos_p) = builder.create_region(RegionKind::GammaBranch, &g_specs);
    let tb_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, arr_ty.clone()),
        ParamSpec::typed(None, elem_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (tb, tbp) = builder.create_region(RegionKind::ThetaBody, &tb_specs);
    let one = builder.emit_const_ty(tb, ConstVal::Int(Int::one()), ZirType::Int, span);
    let next_i = builder.emit_prim_ty(tb, PrimOp::Add, &[tbp[0], one], ZirType::Int, span);
    let next_arr = builder.emit_prim_ty(
        tb,
        PrimOp::ArrayPush,
        &[tbp[1], tbp[2]],
        arr_ty.clone(),
        span,
    );
    let cont = builder.emit_prim_ty(tb, PrimOp::Lt, &[next_i, tbp[3]], ZirType::Bool, span);
    builder.set_region_results(tb, &[cont, next_i, next_arr, tbp[2], tbp[3]]);

    let init_i = builder.emit_const_ty(br_pos, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let init_arr = builder.emit_prim_ty(br_pos, PrimOp::ArrayMake, &[], arr_ty.clone(), span);
    let z_elem = emit_zero_for_type(builder, br_pos, elem_ty, span);
    let th_outs = builder.emit_theta(
        br_pos,
        tb,
        &[init_i, init_arr, z_elem, pos_p[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(arr_ty.clone()),
            EdgeFact::typed(elem_ty.clone()),
            EdgeFact::typed(ZirType::Int),
        ],
        span,
    );
    builder.set_region_results(br_pos, &[th_outs.get(1).copied().unwrap_or(init_arr)]);
    let outs = builder.emit_gamma(
        region,
        is_pos,
        &[len_v],
        &[br_empty, br_pos],
        &[EdgeFact::typed(arr_ty)],
        span,
    );
    outs.first().copied().unwrap_or(len_v)
}

pub(crate) fn elem_ty_of(arr_ty: &ZirType, fallback: &ZirType) -> ZirType {
    match arr_ty {
        ZirType::Array(e) => (**e).clone(),
        _ => fallback.clone(),
    }
}

fn emit_array_make_vjp(st: &mut VjpState<'_>, ctx: &PrimVjpCtx<'_>, cotans: &mut CotanMap) {
    let (u, arr_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let diff_elems: Vec<(usize, ValueId)> = ctx
        .orig_inputs
        .iter()
        .enumerate()
        .filter(|&(_, &inp)| is_differentiable_zir_type(&st.orig_ty(inp)))
        .map(|(i, &inp)| (i, inp))
        .collect();
    if diff_elems.is_empty() {
        return;
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &arr_cty, ctx.span);
    let el_cty = elem_ty_of(&arr_cty, &ZirType::Unit);
    let nonempty = emit_is_nonempty_arr(&mut st.builder, ctx.rcx.rev_rid, uv, ctx.span);
    let specs = [ParamSpec::typed(None, arr_cty)];

    let (br_zero, _) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let z_el = emit_zero_for_type(&mut st.builder, br_zero, &el_cty, ctx.span);
    let zero_res = vec![z_el; diff_elems.len()];
    st.builder.set_region_results(br_zero, &zero_res);

    let (br_live, lp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let mut live_res = Vec::with_capacity(diff_elems.len());
    for &(i, _) in &diff_elems {
        let idx = st.builder.emit_const_ty(
            br_live,
            ConstVal::Int(Int::from(i as i64)),
            ZirType::Int,
            ctx.span,
        );
        live_res.push(st.builder.emit_prim_ty(
            br_live,
            PrimOp::ArrayGet,
            &[lp[0], idx],
            el_cty.clone(),
            ctx.span,
        ));
    }
    st.builder.set_region_results(br_live, &live_res);

    let out_facts: Vec<EdgeFact> = vec![EdgeFact::typed(el_cty.clone()); diff_elems.len()];
    let outs = st.builder.emit_gamma(
        ctx.rcx.rev_rid,
        nonempty,
        &[uv],
        &[br_zero, br_live],
        &out_facts,
        ctx.span,
    );
    for ((_, inp), &dv) in diff_elems.iter().zip(outs.iter()) {
        cotans.add_contrib(
            st,
            ctx.rcx.rev_rid,
            *inp,
            CotanVal::Val(dv),
            el_cty.clone(),
            ctx.span,
        );
    }
}

fn emit_array_get_vjp(st: &mut VjpState<'_>, ctx: &PrimVjpCtx<'_>, cotans: &mut CotanMap) {
    let [orig_arr, orig_idx] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "ArrayGet expects 2 inputs");
    let (u, el_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let arr_orig_ty = st.orig_ty(orig_arr);
    let base_arr_cty = cotan_type_for(&arr_orig_ty, st.slice_has_kinks, st.config.not_diff_atom());
    let arr_cty = join_tangent_types(
        &base_arr_cty,
        &ZirType::Array(Box::new(el_cty.clone())),
        st.config.not_diff_atom(),
    );
    let final_el_ty = elem_ty_of(&arr_cty, &el_cty);
    let (p_arr, p_idx) = (ctx.rcx.primal(orig_arr), ctx.rcx.primal(orig_idx));
    let len_v = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::ArrayLen,
        &[p_arr],
        ZirType::Int,
        ctx.span,
    );
    let z_arr = emit_zero_array_by_len(
        &mut st.builder,
        ctx.rcx.rev_rid,
        len_v,
        &final_el_ty,
        ctx.span,
    );
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &final_el_ty, ctx.span);
    let darr = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::ArraySet,
        &[z_arr, p_idx, uv],
        arr_cty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_arr,
        CotanVal::Val(darr),
        arr_cty,
        ctx.span,
    );
}

fn emit_array_set_vjp(st: &mut VjpState<'_>, ctx: &PrimVjpCtx<'_>, cotans: &mut CotanMap) {
    let [orig_arr, orig_idx, orig_val] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "ArraySet expects 3 inputs");
    let (u, arr_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let el_cty = elem_ty_of(&arr_cty, &ZirType::Unit);
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &arr_cty, ctx.span);
    let p_idx = ctx.rcx.primal(orig_idx);
    let nonempty = emit_is_nonempty_arr(&mut st.builder, ctx.rcx.rev_rid, uv, ctx.span);
    let specs = [
        ParamSpec::typed(None, arr_cty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_zero, zp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let z_dv = emit_zero_for_type(&mut st.builder, br_zero, &el_cty, ctx.span);
    st.builder.set_region_results(br_zero, &[z_dv, zp[0]]);

    let (br_live, lp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let dv = st.builder.emit_prim_ty(
        br_live,
        PrimOp::ArrayGet,
        &[lp[0], lp[1]],
        el_cty.clone(),
        ctx.span,
    );
    let z_el = emit_zero_for_type(&mut st.builder, br_live, &el_cty, ctx.span);
    let darr = st.builder.emit_prim_ty(
        br_live,
        PrimOp::ArraySet,
        &[lp[0], lp[1], z_el],
        arr_cty.clone(),
        ctx.span,
    );
    st.builder.set_region_results(br_live, &[dv, darr]);

    let outs = st.builder.emit_gamma(
        ctx.rcx.rev_rid,
        nonempty,
        &[uv, p_idx],
        &[br_zero, br_live],
        &[
            EdgeFact::typed(el_cty.clone()),
            EdgeFact::typed(arr_cty.clone()),
        ],
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_val,
        CotanVal::Val(outs[0]),
        el_cty,
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_arr,
        CotanVal::Val(outs[1]),
        arr_cty,
        ctx.span,
    );
}
