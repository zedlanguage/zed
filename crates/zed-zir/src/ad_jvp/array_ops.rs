//! Persistent array primitive handlers (`ArrayMake`, `ArrayGet`, `ArraySet`,
//! `ArrayPush`, `ArrayPop`, `ArrayConcat`, `ArraySlice`) for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{NodeId, PrimOp, RegionId, ValueId};

use super::carrier::{
    TangentVal, attach_not_diff_atom, join_tangent_types, tangent_zir_type, type_has_atom_union,
};
use super::ctrl::JvpState;
use super::zero::materialize_tangent;

/// Handles differentiable array primitives, returning `None` for non-array ops.
pub(crate) fn try_emit_array_prim_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: PrimOp,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> Option<(ValueId, TangentVal, ZirType)> {
    let res = match op {
        PrimOp::ArrayMake => {
            emit_array_make_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::ArrayGet => {
            emit_array_get_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::ArraySet => {
            emit_array_set_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::ArrayPush => {
            emit_array_push_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::ArrayPop => {
            emit_array_pop_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::ArrayConcat => {
            emit_array_concat_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::ArraySlice => {
            emit_array_slice_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        _ => return None,
    };
    Some(res)
}

fn emit_array_make_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let mut p_args = Vec::with_capacity(orig_inputs.len());
    let mut t_args = Vec::with_capacity(orig_inputs.len());
    let mut elem_ty: Option<ZirType> = None;
    let nd_opt = st.config.not_diff_atom();
    for &inp in orig_inputs {
        let (p, t, tty) = st.lookup_dual(inp, orig_nid);
        p_args.push(p);
        let tv = materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span);
        t_args.push(tv);
        elem_ty = Some(match elem_ty {
            None => tty,
            Some(prev) => join_tangent_types(&prev, &tty, nd_opt),
        });
    }
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayMake,
        &p_args,
        orig_out_fact.ty.clone(),
        span,
    );
    let tan_ty = match (&orig_out_fact.ty, elem_ty) {
        (ZirType::Array(_), Some(et)) => ZirType::Array(Box::new(et)),
        _ => tangent_zir_type(&orig_out_fact.ty),
    };
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::ArrayMake, &t_args, tan_ty.clone(), span);
    (py, TangentVal::Val(dy), tan_ty)
}

fn emit_array_get_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_arr, orig_idx] =
        st.builder
            .expect_n(orig_inputs, orig_nid, "ArrayGet expects 2 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_arr, orig_nid);
    let (pi, _, _) = st.lookup_dual(orig_idx, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayGet,
        &[pa, pi],
        orig_out_fact.ty.clone(),
        span,
    );
    let elem_tan_ty = if let ZirType::Array(e) = &ta_ty {
        (**e).clone()
    } else {
        tangent_zir_type(&orig_out_fact.ty)
    };
    match ta {
        TangentVal::Zero => (py, TangentVal::Zero, elem_tan_ty),
        TangentVal::Unit => (py, TangentVal::Unit, ZirType::Unit),
        TangentVal::Val(tv) => {
            let dy = st.builder.emit_prim_ty(
                jvp_rid,
                PrimOp::ArrayGet,
                &[tv, pi],
                elem_tan_ty.clone(),
                span,
            );
            (py, TangentVal::Val(dy), elem_tan_ty)
        }
    }
}

fn emit_array_set_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_arr, orig_idx, orig_val] =
        st.builder
            .expect_n(orig_inputs, orig_nid, "ArraySet expects 3 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_arr, orig_nid);
    let (pi, _, _) = st.lookup_dual(orig_idx, orig_nid);
    let (pv, tv, tv_ty) = st.lookup_dual(orig_val, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArraySet,
        &[pa, pi, pv],
        orig_out_fact.ty.clone(),
        span,
    );
    let mat_ta = materialize_tangent(&mut st.builder, jvp_rid, ta, &ta_ty, span);
    let mat_tv = materialize_tangent(&mut st.builder, jvp_rid, tv, &tv_ty, span);
    let val_arr_ty = ZirType::Array(Box::new(tv_ty));
    let out_ty = join_tangent_types(&ta_ty, &val_arr_ty, st.config.not_diff_atom());
    let dy = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArraySet,
        &[mat_ta, pi, mat_tv],
        out_ty.clone(),
        span,
    );
    (py, TangentVal::Val(dy), out_ty)
}

fn emit_array_push_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_arr, orig_val] =
        st.builder
            .expect_n(orig_inputs, orig_nid, "ArrayPush expects 2 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_arr, orig_nid);
    let (pv, tv, tv_ty) = st.lookup_dual(orig_val, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayPush,
        &[pa, pv],
        orig_out_fact.ty.clone(),
        span,
    );
    let mat_ta = materialize_tangent(&mut st.builder, jvp_rid, ta, &ta_ty, span);
    let mat_tv = materialize_tangent(&mut st.builder, jvp_rid, tv, &tv_ty, span);
    let val_arr_ty = ZirType::Array(Box::new(tv_ty));
    let out_ty = join_tangent_types(&ta_ty, &val_arr_ty, st.config.not_diff_atom());
    let dy = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayPush,
        &[mat_ta, mat_tv],
        out_ty.clone(),
        span,
    );
    (py, TangentVal::Val(dy), out_ty)
}

fn emit_array_pop_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_arr] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "ArrayPop expects 1 input");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_arr, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayPop,
        &[pa],
        orig_out_fact.ty.clone(),
        span,
    );
    let mat_ta = materialize_tangent(&mut st.builder, jvp_rid, ta, &ta_ty, span);
    let mut out_tan_ty = tangent_zir_type(&orig_out_fact.ty);
    if type_has_atom_union(&ta_ty) {
        out_tan_ty = attach_not_diff_atom(out_tan_ty, st.config.not_diff_atom());
    }
    let dy = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayPop,
        &[mat_ta],
        out_tan_ty.clone(),
        span,
    );
    (py, TangentVal::Val(dy), out_tan_ty)
}

fn emit_array_concat_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_l, orig_r] =
        st.builder
            .expect_n(orig_inputs, orig_nid, "ArrayConcat expects 2 inputs");
    let (pl, tl, tl_ty) = st.lookup_dual(orig_l, orig_nid);
    let (pr, tr, tr_ty) = st.lookup_dual(orig_r, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayConcat,
        &[pl, pr],
        orig_out_fact.ty.clone(),
        span,
    );
    let mat_tl = materialize_tangent(&mut st.builder, jvp_rid, tl, &tl_ty, span);
    let mat_tr = materialize_tangent(&mut st.builder, jvp_rid, tr, &tr_ty, span);
    let out_ty = join_tangent_types(&tl_ty, &tr_ty, st.config.not_diff_atom());
    let dy = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArrayConcat,
        &[mat_tl, mat_tr],
        out_ty.clone(),
        span,
    );
    (py, TangentVal::Val(dy), out_ty)
}

fn emit_array_slice_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_arr, orig_lo, orig_hi] =
        st.builder
            .expect_n(orig_inputs, orig_nid, "ArraySlice expects 3 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_arr, orig_nid);
    let (plo, _, _) = st.lookup_dual(orig_lo, orig_nid);
    let (phi, _, _) = st.lookup_dual(orig_hi, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArraySlice,
        &[pa, plo, phi],
        orig_out_fact.ty.clone(),
        span,
    );
    let mat_ta = materialize_tangent(&mut st.builder, jvp_rid, ta, &ta_ty, span);
    let dy = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::ArraySlice,
        &[mat_ta, plo, phi],
        ta_ty.clone(),
        span,
    );
    (py, TangentVal::Val(dy), ta_ty)
}
