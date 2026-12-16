//! Dual-number rules for `Pow` (constant integer, constant scalar, and general `a^b` via `log`).

#![forbid(unsafe_code)]

use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstVal, NodeId, PrimOp, RegionId, ValueId};

use super::arith::{can_elide_zero, emit_tan_add_sub, require_diff_tan};
use super::carrier::{ScalarCarrier, TangentVal, join_scalar_tangent_ty};
use super::ctrl::JvpState;
use super::zero::{lookup_const_val, materialize_tangent};
use super::{JvpError, JvpMathOp};

/// Emits dual-number `Pow(a, b)` covering constant integer, constant scalar, and general `a^b`.
pub(crate) fn emit_pow_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [orig_a, orig_b] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "Pow expects 2 inputs");
    let (pa, ta, ta_ty) = st.lookup_dual(orig_a, orig_nid);
    let (pb, tb, tb_ty) = st.lookup_dual(orig_b, orig_nid);
    require_diff_tan(ta, orig_nid)?;
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Pow, &[pa, pb], carrier.to_zir_type(), span);
    if let Some(ConstVal::Int(n)) = lookup_const_val(st.src, orig_b).cloned() {
        return emit_pow_const_int(st, jvp_rid, orig_nid, carrier, pa, ta, &ta_ty, py, &n, span);
    }
    if st
        .src
        .edge_fact(orig_b)
        .is_some_and(|f| f.ty == ZirType::Int)
    {
        return Err(JvpError::UnsupportedPrimOp {
            node: orig_nid,
            op: PrimOp::Pow,
        });
    }
    if matches!(tb, TangentVal::Zero | TangentVal::Unit)
        && let Some(cval) = lookup_const_val(st.src, orig_b).cloned()
    {
        if is_zero_const_exponent(&cval, carrier) {
            return Ok(emit_pow_zero_const(
                st, jvp_rid, carrier, ta, &ta_ty, py, span,
            ));
        }
        if let Some((c_m1, exp_ty)) = dec_const_exponent(&cval, carrier) {
            return Ok(emit_pow_const_scalar(
                st, jvp_rid, carrier, pa, pb, ta, &ta_ty, py, c_m1, exp_ty, span,
            ));
        }
    }
    emit_pow_general(
        st, jvp_rid, orig_nid, carrier, pa, ta, &ta_ty, pb, tb, &tb_ty, py, span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "general power rule emits b * a^(b-1) * da + y * log(a) * db"
)]
fn emit_pow_general(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    ta: TangentVal,
    ta_ty: &ZirType,
    pb: ValueId,
    tb: TangentVal,
    tb_ty: &ZirType,
    py: ValueId,
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let (term_a, t1_ty) = emit_pow_base_term(st, jvp_rid, carrier, pa, pb, ta, ta_ty, span);
    if tb == TangentVal::Unit || (tb == TangentVal::Zero && can_elide_zero(st, carrier)) {
        return Ok((py, TangentVal::Val(term_a), t1_ty));
    }
    let (term_b, t2_ty) =
        emit_pow_exp_term(st, jvp_rid, orig_nid, carrier, pa, py, tb, tb_ty, span)?;
    let (dy, dy_ty) = emit_tan_add_sub(
        st,
        jvp_rid,
        carrier,
        TangentVal::Val(term_a),
        &t1_ty,
        TangentVal::Val(term_b),
        &t2_ty,
        false,
        span,
    );
    Ok((py, dy, dy_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "base-term helper emits b * a^(b-1) * da for general power rule"
)]
fn emit_pow_base_term(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    pa: ValueId,
    pb: ValueId,
    ta: TangentVal,
    ta_ty: &ZirType,
    span: Span,
) -> (ValueId, ZirType) {
    let base_ty = carrier.to_zir_type();
    let one_v = st
        .builder
        .emit_const_ty(jvp_rid, carrier.one_const(), base_ty.clone(), span);
    let b_m1 = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Sub, &[pb, one_v], base_ty.clone(), span);
    let a_pow = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Pow, &[pa, b_m1], base_ty.clone(), span);
    let coef_a = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[pb, a_pow], base_ty, span);
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
    let t1_ty = join_scalar_tangent_ty(carrier, Some(ta_ty), None, st.config.not_diff_atom());
    let term_a = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[coef_a, da], t1_ty.clone(), span);
    (term_a, t1_ty)
}

#[expect(
    clippy::too_many_arguments,
    reason = "exponent-term helper emits y * log(a) * db for general power rule"
)]
fn emit_pow_exp_term(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    py: ValueId,
    tb: TangentVal,
    tb_ty: &ZirType,
    span: Span,
) -> Result<(ValueId, ZirType), JvpError> {
    let base_ty = carrier.to_zir_type();
    let log_fid =
        st.lookup_primal_math_func(JvpMathOp::Log)
            .ok_or(JvpError::MissingMathCallee {
                op: JvpMathOp::Log,
                node: orig_nid,
            })?;
    let log_outs = st.builder.emit_apply(
        jvp_rid,
        ApplyTarget::Direct(log_fid),
        &[pa],
        &[EdgeFact::typed(base_ty.clone())],
        span,
    );
    let [log_a] = st
        .builder
        .expect_n(&log_outs, orig_nid, "log callee output");
    let y_log_a = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[py, log_a], base_ty, span);
    let db = materialize_tangent(&mut st.builder, jvp_rid, tb, tb_ty, span);
    let t2_ty = join_scalar_tangent_ty(carrier, Some(tb_ty), None, st.config.not_diff_atom());
    let term_b = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[y_log_a, db], t2_ty.clone(), span);
    Ok((term_b, t2_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "constant-integer power derivative emitter needs primal/tangent/exponent context"
)]
fn emit_pow_const_int(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    ta: TangentVal,
    ta_ty: &ZirType,
    py: ValueId,
    n: &Int,
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    if n.is_zero() {
        return Ok(emit_pow_zero_exp(st, jvp_rid, carrier, ta, ta_ty, py, span));
    }
    if *n == Int::one() {
        return Ok((py, ta, ta_ty.clone()));
    }
    if ta == TangentVal::Zero && can_elide_zero(st, carrier) {
        st.stats.zero_tangents_elided += 1;
        return Ok((py, TangentVal::Zero, carrier.to_zir_type()));
    }
    let coef = emit_pow_int_coef(st, jvp_rid, orig_nid, carrier, pa, n, span)?;
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(ta_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[coef, da], dy_ty.clone(), span);
    Ok((py, TangentVal::Val(dy), dy_ty))
}

fn emit_pow_zero_exp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    ta: TangentVal,
    ta_ty: &ZirType,
    py: ValueId,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let base_ty = carrier.to_zir_type();
    if can_elide_zero(st, carrier) {
        st.stats.zero_tangents_elided += 1;
        return (py, TangentVal::Zero, base_ty);
    }
    let z = st
        .builder
        .emit_const_ty(jvp_rid, carrier.zero_const(), base_ty, span);
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(ta_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[z, da], dy_ty.clone(), span);
    (py, TangentVal::Val(dy), dy_ty)
}

fn emit_pow_int_coef(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    pa: ValueId,
    n: &Int,
    span: Span,
) -> Result<ValueId, JvpError> {
    let base_ty = carrier.to_zir_type();
    let n_scalar = carrier.int_const(n).ok_or(JvpError::MalformedOperand {
        node: orig_nid,
        reason: "integer power exponent does not fit target float carrier",
    })?;
    let n_val = st
        .builder
        .emit_const_ty(jvp_rid, n_scalar, base_ty.clone(), span);
    let n_m1 = n.sub(&Int::one());
    let pow_m1 = if n_m1 == Int::one() {
        pa
    } else {
        let exp_v = st
            .builder
            .emit_const_ty(jvp_rid, ConstVal::Int(n_m1), ZirType::Int, span);
        st.builder
            .emit_prim_ty(jvp_rid, PrimOp::Pow, &[pa, exp_v], base_ty.clone(), span)
    };
    Ok(st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[n_val, pow_m1], base_ty, span))
}

#[expect(
    clippy::too_many_arguments,
    reason = "constant-scalar power derivative helper takes primal/tangent/decremented exponent"
)]
fn emit_pow_const_scalar(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    pa: ValueId,
    pb: ValueId,
    ta: TangentVal,
    ta_ty: &ZirType,
    py: ValueId,
    c_m1: ConstVal,
    exp_ty: ZirType,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let base_ty = carrier.to_zir_type();
    if ta == TangentVal::Zero && can_elide_zero(st, carrier) {
        st.stats.zero_tangents_elided += 1;
        return (py, TangentVal::Zero, base_ty);
    }
    let exp_m1 = st.builder.emit_const_ty(jvp_rid, c_m1, exp_ty, span);
    let a_pow = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Pow, &[pa, exp_m1], base_ty.clone(), span);
    let coef = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[pb, a_pow], base_ty, span);
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(ta_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[coef, da], dy_ty.clone(), span);
    (py, TangentVal::Val(dy), dy_ty)
}

fn dec_const_exponent(cval: &ConstVal, carrier: ScalarCarrier) -> Option<(ConstVal, ZirType)> {
    match cval {
        ConstVal::F64(f) if carrier == ScalarCarrier::F64 => {
            Some((ConstVal::F64(CanonF64::new(f.get() - 1.0)), ZirType::F64))
        }
        ConstVal::F32(f) if carrier == ScalarCarrier::F32 => {
            Some((ConstVal::F32(CanonF32::new(f.get() - 1.0)), ZirType::F32))
        }
        ConstVal::Rat(r) if carrier == ScalarCarrier::Rat => {
            Some((ConstVal::Rat(r.sub(&Rat::one())), ZirType::Rat))
        }
        _ => None,
    }
}

fn is_zero_const_exponent(cval: &ConstVal, carrier: ScalarCarrier) -> bool {
    match cval {
        ConstVal::F64(f) if carrier == ScalarCarrier::F64 => f.get() == 0.0,
        ConstVal::F32(f) if carrier == ScalarCarrier::F32 => f.get() == 0.0,
        ConstVal::Rat(r) if carrier == ScalarCarrier::Rat => r.is_zero(),
        _ => false,
    }
}

fn emit_pow_zero_const(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    ta: TangentVal,
    ta_ty: &ZirType,
    py: ValueId,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let base_ty = carrier.to_zir_type();
    if can_elide_zero(st, carrier) {
        st.stats.zero_tangents_elided += 1;
        return (py, TangentVal::Zero, base_ty);
    }
    let zero = st
        .builder
        .emit_const_ty(jvp_rid, carrier.zero_const(), base_ty, span);
    let da = materialize_tangent(&mut st.builder, jvp_rid, ta, ta_ty, span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(ta_ty), None, st.config.not_diff_atom());
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[zero, da], dy_ty.clone(), span);
    (py, TangentVal::Val(dy), dy_ty)
}
