//! Analytic forward-mode chain rules for elementary mathematical operations
//! (`sin`, `cos`, `tan`, `exp`, `log`, `sqrt`, `fma`) registered in [`super::JvpMathCatalog`].

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, FuncId, NodeId, PrimOp, RegionId, ValueId};

use super::arith::emit_tan_add_sub;
use super::carrier::{ScalarCarrier, TangentVal, join_scalar_tangent_ty, scalar_carrier_of};
use super::ctrl::JvpState;
use super::minmax::emit_minmax_jvp;
use super::zero::materialize_tangent;
use super::{JvpError, JvpMathOp, JvpMode};

/// Emits dual-number primal + tangent for an `Apply(Direct(math_fid))` site.
pub(crate) fn emit_math_call_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    if orig_inputs.len() != op.arity() {
        return Err(JvpError::MalformedOperand {
            node: orig_nid,
            reason: "math op input count does not match operation arity",
        });
    }
    let mut primals = Vec::with_capacity(orig_inputs.len());
    let mut tangents = Vec::with_capacity(orig_inputs.len());
    let mut tan_tys = Vec::with_capacity(orig_inputs.len());
    for &inp in orig_inputs {
        let (p, t, ty) = st.lookup_dual(inp, orig_nid);
        primals.push(p);
        tangents.push(t);
        tan_tys.push(ty);
    }
    emit_math_op_jvp_raw(
        st, jvp_rid, orig_nid, op, carrier, &primals, &tangents, &tan_tys, span,
    )
}

/// Emits dual-number primal + tangent for `op` given already-resolved primal/tangent operands.
#[expect(
    clippy::too_many_arguments,
    reason = "shared math op emitter is reused by both call sites and top-level JVP wrappers"
)]
pub(crate) fn emit_math_op_jvp_raw(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    primals: &[ValueId],
    tangents: &[TangentVal],
    tan_tys: &[ZirType],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    match op {
        JvpMathOp::Sin
        | JvpMathOp::Cos
        | JvpMathOp::Tan
        | JvpMathOp::Exp
        | JvpMathOp::Log
        | JvpMathOp::Sqrt => emit_unary_math_jvp(
            st, jvp_rid, orig_nid, op, carrier, primals, tangents, tan_tys, span,
        ),
        JvpMathOp::Fma => emit_fma_jvp(
            st, jvp_rid, orig_nid, carrier, primals, tangents, tan_tys, span,
        ),
        JvpMathOp::Min => Ok(emit_minmax_jvp(
            st, jvp_rid, orig_nid, carrier, primals, tangents, tan_tys, false, span,
        )),
        JvpMathOp::Max => Ok(emit_minmax_jvp(
            st, jvp_rid, orig_nid, carrier, primals, tangents, tan_tys, true, span,
        )),
    }
}

fn call_primal_math(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    args: &[ValueId],
    base_ty: &ZirType,
    span: Span,
) -> Result<ValueId, JvpError> {
    let fid = st
        .lookup_primal_math_func(op)
        .ok_or(JvpError::MissingMathCallee { op, node: orig_nid })?;
    let outs = st.builder.emit_apply(
        jvp_rid,
        ApplyTarget::Direct(fid),
        args,
        &[EdgeFact::typed(base_ty.clone())],
        span,
    );
    let [v] = st.builder.expect_n(&outs, orig_nid, "math callee result");
    Ok(v)
}

#[expect(
    clippy::too_many_arguments,
    reason = "unary elementary math chain rule emitter takes op, carrier, primal/tangent args, and span"
)]
fn emit_unary_math_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    primals: &[ValueId],
    tangents: &[TangentVal],
    tan_tys: &[ZirType],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [px] = st
        .builder
        .expect_n(primals, orig_nid, "unary math op expects 1 operand");
    let tx = tangents.first().copied().unwrap_or(TangentVal::Zero);
    super::arith::require_diff_tan(tx, orig_nid)?;
    let tx_ty = tan_tys.first().cloned().unwrap_or(ZirType::Unit);
    let base_ty = carrier.to_zir_type();
    let py = call_primal_math(st, jvp_rid, orig_nid, op, &[px], &base_ty, span)?;
    if tx == TangentVal::Zero && (!carrier.is_float() || st.config.mode == JvpMode::Reals) {
        st.stats.zero_tangents_elided += 1;
        return Ok((py, TangentVal::Zero, base_ty));
    }
    let dx = materialize_tangent(&mut st.builder, jvp_rid, tx, &tx_ty, span);
    let dy_ty = join_scalar_tangent_ty(carrier, Some(&tx_ty), None, st.config.not_diff_atom());
    let dy = match op {
        JvpMathOp::Sin | JvpMathOp::Cos | JvpMathOp::Tan => {
            emit_trig_deriv(st, jvp_rid, orig_nid, op, carrier, px, py, dx, &dy_ty, span)?
        }
        _ => emit_exp_log_sqrt_deriv(st, jvp_rid, op, carrier, px, py, dx, &dy_ty, span),
    };
    Ok((py, TangentVal::Val(dy), dy_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "trigonometric analytic chain rule takes op, primal input/output, tangent, and type"
)]
fn emit_trig_deriv(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    px: ValueId,
    py: ValueId,
    dx: ValueId,
    dy_ty: &ZirType,
    span: Span,
) -> Result<ValueId, JvpError> {
    let base_ty = carrier.to_zir_type();
    match op {
        JvpMathOp::Sin => {
            let c = call_primal_math(st, jvp_rid, orig_nid, JvpMathOp::Cos, &[px], &base_ty, span)?;
            Ok(st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::Mul, &[c, dx], dy_ty.clone(), span))
        }
        JvpMathOp::Cos => {
            let s = call_primal_math(st, jvp_rid, orig_nid, JvpMathOp::Sin, &[px], &base_ty, span)?;
            let prod = st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::Mul, &[s, dx], dy_ty.clone(), span);
            Ok(st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::Neg, &[prod], dy_ty.clone(), span))
        }
        _ => {
            let one = st
                .builder
                .emit_const_ty(jvp_rid, carrier.one_const(), base_ty.clone(), span);
            let y_sq =
                st.builder
                    .emit_prim_ty(jvp_rid, PrimOp::Mul, &[py, py], base_ty.clone(), span);
            let sec2 = st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::Add, &[one, y_sq], base_ty, span);
            Ok(st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::Mul, &[sec2, dx], dy_ty.clone(), span))
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "exp/log/sqrt chain rule takes op, primal input/output, tangent, and type"
)]
fn emit_exp_log_sqrt_deriv(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    px: ValueId,
    py: ValueId,
    dx: ValueId,
    dy_ty: &ZirType,
    span: Span,
) -> ValueId {
    let base_ty = carrier.to_zir_type();
    match op {
        JvpMathOp::Exp => {
            st.builder
                .emit_prim_ty(jvp_rid, PrimOp::Mul, &[py, dx], dy_ty.clone(), span)
        }
        JvpMathOp::Log => {
            st.builder
                .emit_prim_ty(jvp_rid, PrimOp::Div, &[dx, px], dy_ty.clone(), span)
        }
        _ => {
            let two = st
                .builder
                .emit_const_ty(jvp_rid, carrier.two_const(), base_ty.clone(), span);
            let denom = st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::Mul, &[two, py], base_ty, span);
            st.builder
                .emit_prim_ty(jvp_rid, PrimOp::Div, &[dx, denom], dy_ty.clone(), span)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "fma dual emitter takes 3 primal/tangent triples and span"
)]
fn emit_fma_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    primals: &[ValueId],
    tangents: &[TangentVal],
    tan_tys: &[ZirType],
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    let [pa, pb, pc] = st
        .builder
        .expect_n(primals, orig_nid, "fma expects 3 operands");
    let ta = tangents.first().copied().unwrap_or(TangentVal::Zero);
    let tb = tangents.get(1).copied().unwrap_or(TangentVal::Zero);
    let tc = tangents.get(2).copied().unwrap_or(TangentVal::Zero);
    super::arith::require_diff_tan(ta, orig_nid)?;
    super::arith::require_diff_tan(tb, orig_nid)?;
    super::arith::require_diff_tan(tc, orig_nid)?;
    let ta_ty = tan_tys.first().cloned().unwrap_or(ZirType::Unit);
    let tb_ty = tan_tys.get(1).cloned().unwrap_or(ZirType::Unit);
    let tc_ty = tan_tys.get(2).cloned().unwrap_or(ZirType::Unit);
    let base_ty = carrier.to_zir_type();
    let py = call_primal_math(
        st,
        jvp_rid,
        orig_nid,
        JvpMathOp::Fma,
        &[pa, pb, pc],
        &base_ty,
        span,
    )?;
    let (t1, t1_ty) = emit_fma_term(st, jvp_rid, carrier, pa, tb, &tb_ty, span);
    let (t2, t2_ty) = emit_fma_term(st, jvp_rid, carrier, pb, ta, &ta_ty, span);
    let (sum12, sum12_ty) =
        emit_tan_add_sub(st, jvp_rid, carrier, t1, &t1_ty, t2, &t2_ty, false, span);
    let (dy, dy_ty) = emit_tan_add_sub(
        st, jvp_rid, carrier, sum12, &sum12_ty, tc, &tc_ty, false, span,
    );
    Ok((py, dy, dy_ty))
}

fn emit_fma_term(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    carrier: ScalarCarrier,
    primal: ValueId,
    tan: TangentVal,
    tan_ty: &ZirType,
    span: Span,
) -> (TangentVal, ZirType) {
    if tan == TangentVal::Zero && (!carrier.is_float() || st.config.mode == JvpMode::Reals) {
        st.stats.zero_tangents_elided += 1;
        return (TangentVal::Zero, carrier.to_zir_type());
    }
    let dt = materialize_tangent(&mut st.builder, jvp_rid, tan, tan_ty, span);
    let out_ty = join_scalar_tangent_ty(carrier, Some(tan_ty), None, st.config.not_diff_atom());
    let v = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::Mul, &[primal, dt], out_ty.clone(), span);
    (TangentVal::Val(v), out_ty)
}

/// Populates the JVP dual wrapper body for a function registered in [`super::JvpMathCatalog`].
pub(crate) fn populate_math_wrapper_func(
    st: &mut JvpState<'_>,
    orig_fid: FuncId,
    op: JvpMathOp,
    jvp_body: RegionId,
    jvp_params: &[ValueId],
    span: Span,
) -> Result<(), JvpError> {
    let Some(orig_body) = st
        .src
        .funcs
        .get(orig_fid)
        .and_then(|f| st.src.regions.get(f.body))
    else {
        st.builder.latch_err(JvpError::MalformedOperand {
            node: NodeId(0),
            reason: "math catalog function missing body region",
        });
        return Ok(());
    };
    let m = orig_body.params.len();
    if m != op.arity() {
        return Err(JvpError::MalformedOperand {
            node: NodeId(0),
            reason: "math catalog function parameter count does not match operation arity",
        });
    }
    let carrier = orig_body
        .results
        .first()
        .and_then(|&v| st.src.edge_fact(v))
        .and_then(|f| scalar_carrier_of(&f.ty))
        .or_else(|| {
            orig_body
                .params
                .first()
                .and_then(|&v| st.src.edge_fact(v))
                .and_then(|f| scalar_carrier_of(&f.ty))
        })
        .unwrap_or(ScalarCarrier::F64);
    let primals: Vec<ValueId> = jvp_params.get(..m).unwrap_or(&[]).to_vec();
    let tan_params = jvp_params.get(m..2 * m).unwrap_or(&[]);
    let tangents: Vec<TangentVal> = tan_params.iter().copied().map(TangentVal::Val).collect();
    let mut tan_tys = Vec::with_capacity(tan_params.len());
    for &pv in tan_params {
        let ty = match st.builder.module().edge_fact(pv) {
            Some(f) => f.ty.clone(),
            None => carrier.to_zir_type(),
        };
        tan_tys.push(ty);
    }
    let (py, ty_val, dy_ty) = emit_math_op_jvp_raw(
        st,
        jvp_body,
        NodeId(0),
        op,
        carrier,
        &primals,
        &tangents,
        &tan_tys,
        span,
    )?;
    let dy = materialize_tangent(&mut st.builder, jvp_body, ty_val, &dy_ty, span);
    let pair_ty = ZirType::Tuple(vec![carrier.to_zir_type(), dy_ty]);
    let pair = st
        .builder
        .emit_prim_ty(jvp_body, PrimOp::TupleMake, &[py, dy], pair_ty, span);
    st.builder.set_region_results(jvp_body, &[pair]);
    st.stats.regions_transformed += 1;
    Ok(())
}
