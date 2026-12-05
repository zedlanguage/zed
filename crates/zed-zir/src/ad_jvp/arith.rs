//! Dual-number linear/bilinear scalar arithmetic (`Add`, `Sub`, `Mul`, `Div`,
//! `Neg`) with strict IEEE-754 vs `#reals` zero-tangent folding.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::facts::ZirType;
use crate::ir::{NodeId, PrimOp, RegionId, ValueId};

use super::abs_pow::emit_abs_jvp;
use super::carrier::{ScalarCarrier, TangentVal, join_scalar_tangent_ty};
use super::ctrl::JvpState;
use super::pow::emit_pow_jvp;
use super::zero::{is_finite_scalar_const, is_positive_finite_const, materialize_tangent};
use super::{JvpError, JvpMode};

/// Emits dual-number primal + tangent for a differentiable scalar arithmetic op.
pub(crate) fn emit_scalar_arith_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: PrimOp,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    match op {
        PrimOp::Neg => emit_neg_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, span),
        PrimOp::Abs => emit_abs_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, span),
        PrimOp::Add => emit_add_sub_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, false, span),
        PrimOp::Sub => emit_add_sub_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, true, span),
        PrimOp::Mul => emit_mul_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, span),
        PrimOp::Div => emit_div_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, span),
        PrimOp::Pow => emit_pow_jvp(st, jvp_rid, orig_nid, carrier, orig_inputs, span),
        _ => Err(JvpError::UnsupportedPrimOp { node: orig_nid, op }),
    }
}

/// Rejects discrete `TangentVal::Unit` operands passed to continuous scalar arithmetic.
pub(crate) fn require_diff_tan(tan: TangentVal, node: NodeId) -> Result<(), JvpError> {
    if tan == TangentVal::Unit {
        return Err(JvpError::MalformedOperand {
            node,
            reason: "discrete non-differentiable operand used in continuous scalar arithmetic",
        });
    }
    Ok(())
}

pub(crate) fn can_elide_zero(st: &JvpState<'_>, carrier: ScalarCarrier) -> bool {
    !carrier.is_float() || st.config.mode == JvpMode::Reals
}

fn emit_neg_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [orig_x] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Neg expects 1 input");
    let (px, tx, tx_ty) = st.lookup_dual(orig_x, orig_nid);
    require_diff_tan(tx, orig_nid)?;
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Neg, &[px], carrier.to_zir_type(), span);
    if tx == TangentVal::Zero && can_elide_zero(st, carrier) {
        st.stats.zero_tangents_elided += 1;
        return Ok((py, TangentVal::Zero, carrier.to_zir_type()));
    }
    let dx = materialize_tangent(&mut st.builder, jvp_rid, tx, &tx_ty, span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(&tx_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Neg, &[dx], dy_ty.clone(), span);
    Ok((py, TangentVal::Val(dy), dy_ty))
}

fn emit_add_sub_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    is_sub: bool,
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [orig_a, orig_b] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Add/Sub expects 2 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_a, orig_nid);
    let (pb, tb, tb_ty) = st.lookup_dual(orig_b, orig_nid);
    require_diff_tan(ta, orig_nid)?;
    require_diff_tan(tb, orig_nid)?;
    let op = if is_sub { PrimOp::Sub } else { PrimOp::Add };
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, op, &[pa, pb], carrier.to_zir_type(), span);
    let (dy, dy_ty) = emit_tan_add_sub(st, jvp_rid, carrier, ta, &ta_ty, tb, &tb_ty, is_sub, span);
    Ok((py, dy, dy_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "tangent add/sub combines dual values, tangent types, op kind, and span"
)]
pub(crate) fn emit_tan_add_sub(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    ta: TangentVal,
    ta_ty: &ZirType,
    tb: TangentVal,
    tb_ty: &ZirType,
    is_sub: bool,
    span: Span,
) -> (TangentVal, ZirType) {
    let fold = can_elide_zero(st, carrier);
    let dy_ty =
        join_scalar_tangent_ty(carrier, Some(ta_ty), Some(tb_ty), st.config.not_diff_atom());
    match (ta, tb) {
        (TangentVal::Zero, TangentVal::Zero) => {
            st.stats.zero_tangents_elided += 1;
            (TangentVal::Zero, carrier.to_zir_type())
        }
        (TangentVal::Val(da), TangentVal::Zero) if fold => {
            st.stats.zero_tangents_elided += 1;
            (TangentVal::Val(da), ta_ty.clone())
        }
        (TangentVal::Zero, TangentVal::Val(db)) if fold => {
            st.stats.zero_tangents_elided += 1;
            if is_sub {
                let neg_db =
                    st.builder
                        .emit_prim_ty(jvp_rid, PrimOp::Neg, &[db], tb_ty.clone(), span);
                (TangentVal::Val(neg_db), tb_ty.clone())
            } else {
                (TangentVal::Val(db), tb_ty.clone())
            }
        }
        _ => {
            let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
            let db = materialize_tangent(&mut st.builder, jvp_rid, tb, tb_ty, span);
            let op = if is_sub { PrimOp::Sub } else { PrimOp::Add };
            let dy = st
                .builder
                .emit_prim_ty(jvp_rid, op, &[da, db], dy_ty.clone(), span);
            (TangentVal::Val(dy), dy_ty)
        }
    }
}

fn emit_mul_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [orig_a, orig_b] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Mul expects 2 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_a, orig_nid);
    let (pb, tb, tb_ty) = st.lookup_dual(orig_b, orig_nid);
    require_diff_tan(ta, orig_nid)?;
    require_diff_tan(tb, orig_nid)?;
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[pa, pb], carrier.to_zir_type(), span);
    let (t1, t1_ty) = emit_primal_times_tan(st, jvp_rid, carrier, orig_b, pb, ta, &ta_ty, span);
    let (t2, t2_ty) = emit_primal_times_tan(st, jvp_rid, carrier, orig_a, pa, tb, &tb_ty, span);
    let (dy, dy_ty) = emit_tan_add_sub(st, jvp_rid, carrier, t1, &t1_ty, t2, &t2_ty, false, span);
    Ok((py, dy, dy_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "product term helper needs state, region, carrier, primal orig/jvp ids, tangent, type, and span"
)]
pub(crate) fn emit_primal_times_tan(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    orig_primal: ValueId,
    primal: ValueId,
    tan: TangentVal,
    tan_ty: &ZirType,
    span: Span,
) -> (TangentVal, ZirType) {
    if tan == TangentVal::Zero
        && (can_elide_zero(st, carrier) || is_positive_finite_const(st.src, orig_primal))
    {
        st.stats.zero_tangents_elided += 1;
        return (TangentVal::Zero, carrier.to_zir_type());
    }
    let dt = materialize_tangent(&mut st.builder, jvp_rid, tan, tan_ty, span);
    let out_ty = join_scalar_tangent_ty(carrier, Some(tan_ty), None, st.config.not_diff_atom());
    let prod = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[primal, dt], out_ty.clone(), span);
    (TangentVal::Val(prod), out_ty)
}

fn emit_div_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [orig_a, orig_b] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Div expects 2 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_a, orig_nid);
    let (pb, tb, tb_ty) = st.lookup_dual(orig_b, orig_nid);
    require_diff_tan(ta, orig_nid)?;
    require_diff_tan(tb, orig_nid)?;
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Div, &[pa, pb], carrier.to_zir_type(), span);
    if tb == TangentVal::Zero
        && (can_elide_zero(st, carrier) || is_finite_scalar_const(st.src, orig_a))
    {
        return Ok(emit_div_const_denom_jvp(
            st, jvp_rid, carrier, orig_b, pb, ta, &ta_ty, py, span,
        ));
    }
    let (nl, nl_ty) = emit_primal_times_tan(st, jvp_rid, carrier, orig_b, pb, ta, &ta_ty, span);
    let (nr, nr_ty) = emit_primal_times_tan(st, jvp_rid, carrier, orig_a, pa, tb, &tb_ty, span);
    let (num, num_ty) = emit_tan_add_sub(st, jvp_rid, carrier, nl, &nl_ty, nr, &nr_ty, true, span);
    let num_v = materialize_tangent(&mut st.builder, jvp_rid, num, &num_ty, span);
    let b_sq =
        st.builder
            .emit_prim_ty(jvp_rid, PrimOp::Mul, &[pb, pb], carrier.to_zir_type(), span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(&num_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Div, &[num_v, b_sq], dy_ty.clone(), span);
    Ok((py, TangentVal::Val(dy), dy_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "constant-denominator division fast path helper"
)]
fn emit_div_const_denom_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    orig_b: ValueId,
    pb: ValueId,
    ta: TangentVal,
    ta_ty: &ZirType,
    py: ValueId,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    if ta == TangentVal::Zero
        && (can_elide_zero(st, carrier) || is_positive_finite_const(st.src, orig_b))
    {
        st.stats.zero_tangents_elided += 1;
        return (py, TangentVal::Zero, carrier.to_zir_type());
    }
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
    let out_ty = join_scalar_tangent_ty(carrier, Some(ta_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Div, &[da, pb], out_ty.clone(), span);
    st.stats.zero_tangents_elided += 1;
    (py, TangentVal::Val(dy), out_ty)
}
