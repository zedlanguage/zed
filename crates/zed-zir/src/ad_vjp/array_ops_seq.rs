//! Reverse-mode persistent array sequence adjoints (`ArrayPush`, `ArrayPop`,
//! `ArrayConcat`, `ArraySlice`) with sparse empty-array `[]` identity guards.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;

use crate::ad_jvp::carrier::join_tangent_types;
use crate::ad_jvp::zero::emit_zero_for_type;
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};

use super::array_ops::{elem_ty_of, emit_is_nonempty_arr, emit_zero_array_by_len};
use super::cotan::{CotanMap, CotanVal, materialize_cotan};
use super::ctrl::VjpState;
use super::struct_ops::PrimVjpCtx;

pub(crate) fn emit_array_push_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    cotans: &mut CotanMap,
) {
    let [orig_arr, orig_val] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "ArrayPush expects 2 inputs");
    let (u, arr_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let el_cty = elem_ty_of(&arr_cty, &ZirType::Unit);
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &arr_cty, ctx.span);
    let nonempty = emit_is_nonempty_arr(&mut st.builder, ctx.rcx.rev_rid, uv, ctx.span);
    let specs = [ParamSpec::typed(None, arr_cty.clone())];

    let (br_zero, zp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let z_el = emit_zero_for_type(&mut st.builder, br_zero, &el_cty, ctx.span);
    st.builder.set_region_results(br_zero, &[zp[0], z_el]);

    let (br_live, lp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let pop_ty = ZirType::Tuple(vec![arr_cty.clone(), el_cty.clone()]);
    let popped = st
        .builder
        .emit_prim_ty(br_live, PrimOp::ArrayPop, &[lp[0]], pop_ty, ctx.span);
    let darr = st.builder.emit_prim_ty(
        br_live,
        PrimOp::TupleGet(0),
        &[popped],
        arr_cty.clone(),
        ctx.span,
    );
    let dv = st.builder.emit_prim_ty(
        br_live,
        PrimOp::TupleGet(1),
        &[popped],
        el_cty.clone(),
        ctx.span,
    );
    st.builder.set_region_results(br_live, &[darr, dv]);

    let outs = st.builder.emit_gamma(
        ctx.rcx.rev_rid,
        nonempty,
        &[uv],
        &[br_zero, br_live],
        &[
            EdgeFact::typed(arr_cty.clone()),
            EdgeFact::typed(el_cty.clone()),
        ],
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_arr,
        CotanVal::Val(outs[0]),
        arr_cty,
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_val,
        CotanVal::Val(outs[1]),
        el_cty,
        ctx.span,
    );
}

pub(crate) fn emit_array_pop_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    cotans: &mut CotanMap,
) {
    let [orig_arr] = st
        .builder
        .expect_n(ctx.orig_inputs, ctx.orig_nid, "ArrayPop expects 1 input");
    let (u, tup_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &tup_cty, ctx.span);
    let (rest_ty, el_ty) = match &tup_cty {
        ZirType::Tuple(es) if es.len() == 2 => (es[0].clone(), es[1].clone()),
        _ => return,
    };
    let rest_b = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::TupleGet(0),
        &[uv],
        rest_ty.clone(),
        ctx.span,
    );
    let el_b = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::TupleGet(1),
        &[uv],
        el_ty.clone(),
        ctx.span,
    );
    let out_arr_ty = join_tangent_types(
        &rest_ty,
        &ZirType::Array(Box::new(el_ty.clone())),
        st.config.not_diff_atom(),
    );
    let final_el_ty = elem_ty_of(&out_arr_ty, &el_ty);
    let p_arr = ctx.rcx.primal(orig_arr);
    let fixed_rest =
        emit_zero_expand_pop_rest(st, ctx, p_arr, rest_b, rest_ty, &out_arr_ty, &final_el_ty);
    let darr = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::ArrayPush,
        &[fixed_rest, el_b],
        out_arr_ty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_arr,
        CotanVal::Val(darr),
        out_arr_ty,
        ctx.span,
    );
}

fn emit_zero_expand_pop_rest(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    p_arr: ValueId,
    rest_b: ValueId,
    rest_ty: ZirType,
    out_arr_ty: &ZirType,
    final_el_ty: &ZirType,
) -> ValueId {
    let len_orig = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::ArrayLen,
        &[p_arr],
        ZirType::Int,
        ctx.span,
    );
    let one = st.builder.emit_const_ty(
        ctx.rcx.rev_rid,
        ConstVal::Int(Int::one()),
        ZirType::Int,
        ctx.span,
    );
    let rest_len = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Sub,
        &[len_orig, one],
        ZirType::Int,
        ctx.span,
    );
    let rest_nonempty = emit_is_nonempty_arr(&mut st.builder, ctx.rcx.rev_rid, rest_b, ctx.span);
    let specs = [
        ParamSpec::typed(None, rest_ty),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_zero, zp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let z_rest = emit_zero_array_by_len(&mut st.builder, br_zero, zp[1], final_el_ty, ctx.span);
    st.builder.set_region_results(br_zero, &[z_rest]);
    let (br_live, lp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_live, &[lp[0]]);
    st.builder.emit_gamma(
        ctx.rcx.rev_rid,
        rest_nonempty,
        &[rest_b, rest_len],
        &[br_zero, br_live],
        &[EdgeFact::typed(out_arr_ty.clone())],
        ctx.span,
    )[0]
}

pub(crate) fn emit_array_concat_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    cotans: &mut CotanMap,
) {
    let [orig_l, orig_r] = st.builder.expect_n(
        ctx.orig_inputs,
        ctx.orig_nid,
        "ArrayConcat expects 2 inputs",
    );
    let (u, arr_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &arr_cty, ctx.span);
    let pl = ctx.rcx.primal(orig_l);
    let len_l = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::ArrayLen,
        &[pl],
        ZirType::Int,
        ctx.span,
    );
    let nonempty = emit_is_nonempty_arr(&mut st.builder, ctx.rcx.rev_rid, uv, ctx.span);
    let specs = [
        ParamSpec::typed(None, arr_cty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_zero, zp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_zero, &[zp[0], zp[0]]);
    let br_live = build_concat_live_branch(st, &specs, &arr_cty, ctx.span);

    let outs = st.builder.emit_gamma(
        ctx.rcx.rev_rid,
        nonempty,
        &[uv, len_l],
        &[br_zero, br_live],
        &[
            EdgeFact::typed(arr_cty.clone()),
            EdgeFact::typed(arr_cty.clone()),
        ],
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_l,
        CotanVal::Val(outs[0]),
        arr_cty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_r,
        CotanVal::Val(outs[1]),
        arr_cty,
        ctx.span,
    );
}

fn build_concat_live_branch(
    st: &mut VjpState<'_>,
    specs: &[ParamSpec; 2],
    arr_cty: &ZirType,
    span: Span,
) -> RegionId {
    let (br_live, lp) = st.builder.create_region(RegionKind::GammaBranch, specs);
    let z0 = st
        .builder
        .emit_const_ty(br_live, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let len_all = st
        .builder
        .emit_prim_ty(br_live, PrimOp::ArrayLen, &[lp[0]], ZirType::Int, span);
    let dl = st.builder.emit_prim_ty(
        br_live,
        PrimOp::ArraySlice,
        &[lp[0], z0, lp[1]],
        arr_cty.clone(),
        span,
    );
    let dr = st.builder.emit_prim_ty(
        br_live,
        PrimOp::ArraySlice,
        &[lp[0], lp[1], len_all],
        arr_cty.clone(),
        span,
    );
    st.builder.set_region_results(br_live, &[dl, dr]);
    br_live
}

pub(crate) fn emit_array_slice_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    cotans: &mut CotanMap,
) {
    let [orig_arr, orig_lo, orig_hi] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "ArraySlice expects 3 inputs");
    let (u, arr_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let el_cty = elem_ty_of(&arr_cty, &ZirType::Unit);
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &arr_cty, ctx.span);
    let (p_arr, p_lo, p_hi) = (
        ctx.rcx.primal(orig_arr),
        ctx.rcx.primal(orig_lo),
        ctx.rcx.primal(orig_hi),
    );
    let len_all = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::ArrayLen,
        &[p_arr],
        ZirType::Int,
        ctx.span,
    );
    let nonempty = emit_is_nonempty_arr(&mut st.builder, ctx.rcx.rev_rid, uv, ctx.span);
    let specs = [
        ParamSpec::typed(None, arr_cty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_zero, zp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_zero, &[zp[0]]);

    let (br_live, lp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let post_len = st.builder.emit_prim_ty(
        br_live,
        PrimOp::Sub,
        &[lp[3], lp[2]],
        ZirType::Int,
        ctx.span,
    );
    let pre_z = emit_zero_array_by_len(&mut st.builder, br_live, lp[1], &el_cty, ctx.span);
    let post_z = emit_zero_array_by_len(&mut st.builder, br_live, post_len, &el_cty, ctx.span);
    let left = st.builder.emit_prim_ty(
        br_live,
        PrimOp::ArrayConcat,
        &[pre_z, lp[0]],
        arr_cty.clone(),
        ctx.span,
    );
    let full = st.builder.emit_prim_ty(
        br_live,
        PrimOp::ArrayConcat,
        &[left, post_z],
        arr_cty.clone(),
        ctx.span,
    );
    st.builder.set_region_results(br_live, &[full]);

    let darr = st.builder.emit_gamma(
        ctx.rcx.rev_rid,
        nonempty,
        &[uv, p_lo, p_hi, len_all],
        &[br_zero, br_live],
        &[EdgeFact::typed(arr_cty.clone())],
        ctx.span,
    )[0];
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_arr,
        CotanVal::Val(darr),
        arr_cty,
        ctx.span,
    );
}
