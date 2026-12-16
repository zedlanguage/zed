//! Reverse-mode analytic adjoints for all 9 [`JvpMathOp`] elementary operations
//! (`sin`, `cos`, `tan`, `exp`, `log`, `sqrt`, `fma`, `min`, `max`), forward
//! `min`/`max` emission, and top-level VJP/gradient math wrapper functions.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, join_scalar_tangent_ty, scalar_carrier_of};
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, FuncId, NodeId, PrimOp, RegionId, ValueId};

use super::arith::emit_mul_term;
use super::cotan::{
    CotanMap, CotanVal, can_elide_zero_cotan, materialize_cotan, pack_tuple_values,
};
use super::ctrl::{RevCtx, VjpState};
use super::kink::{emit_minmax_vjp_raw, emit_primal_minmax};
use super::{JvpMathOp, VjpError};

fn malformed_math(node: NodeId, reason: &'static str) -> VjpError {
    VjpError::MalformedOperand { node, reason }
}

/// Emits the primal call for `op` during the forward pass.
pub(crate) fn emit_math_primal_call(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    primals: &[ValueId],
    span: Span,
) -> Result<ValueId, VjpError> {
    if primals.len() != op.arity() {
        return Err(malformed_math(orig_nid, "math op arity mismatch"));
    }
    match op {
        JvpMathOp::Min | JvpMathOp::Max => {
            let [pa, pb] = st
                .builder
                .expect_n(primals, orig_nid, "min/max expects 2 inputs");
            Ok(emit_primal_minmax(
                st,
                dst_rid,
                orig_nid,
                carrier,
                pa,
                pb,
                op == JvpMathOp::Max,
                span,
            ))
        }
        _ => call_primal_math(
            st,
            dst_rid,
            orig_nid,
            op,
            primals,
            &carrier.to_zir_type(),
            span,
        ),
    }
}

/// Emits reverse-mode cotangent propagation for an `Apply(Direct(math_fid))` site.
#[expect(clippy::too_many_arguments, reason = "math reverse call dispatcher")]
pub(crate) fn emit_math_call_vjp(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    orig_out: ValueId,
    cotans: &mut CotanMap,
    span: Span,
) -> Result<(), VjpError> {
    let (u, u_ty) = cotans.get_with_ty(st, orig_out, &carrier.to_zir_type());
    let primals: Vec<ValueId> = orig_inputs.iter().map(|&v| rcx.primal(v)).collect();
    let py = rcx.primal(orig_out);
    match op {
        JvpMathOp::Fma => emit_fma_vjp(
            st,
            rcx.rev_rid,
            orig_nid,
            carrier,
            orig_inputs,
            &primals,
            u,
            u_ty,
            cotans,
            span,
        ),
        JvpMathOp::Min | JvpMathOp::Max => {
            if matches!(u, CotanVal::Unit)
                || (u == CotanVal::Zero && can_elide_zero_cotan(st, carrier))
            {
                st.stats.zero_cotangents_elided += 1;
                return Ok(());
            }
            let [a, b] = st
                .builder
                .expect_n(orig_inputs, orig_nid, "min/max expects 2 inputs");
            let uv = materialize_cotan(&mut st.builder, rcx.rev_rid, u, &u_ty, span);
            let (da, db, out_ty) = emit_minmax_vjp_raw(
                st,
                rcx.rev_rid,
                orig_nid,
                carrier,
                primals[0],
                primals[1],
                uv,
                &u_ty,
                op == JvpMathOp::Max,
                span,
            );
            cotans.add_contrib(st, rcx.rev_rid, a, CotanVal::Val(da), out_ty.clone(), span);
            cotans.add_contrib(st, rcx.rev_rid, b, CotanVal::Val(db), out_ty, span);
            Ok(())
        }
        _ => emit_unary_math_call_vjp(
            st,
            rcx,
            orig_nid,
            op,
            carrier,
            orig_inputs,
            primals[0],
            py,
            u,
            &u_ty,
            cotans,
            span,
        ),
    }
}

#[expect(clippy::too_many_arguments, reason = "fma reverse helper")]
fn emit_fma_vjp(
    st: &mut VjpState<'_>,
    rev_rid: RegionId,
    orig_nid: NodeId,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    primals: &[ValueId],
    u: CotanVal,
    u_ty: ZirType,
    cotans: &mut CotanMap,
    span: Span,
) -> Result<(), VjpError> {
    let [a, b, c] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "fma expects 3 inputs");
    emit_mul_term(
        st, rev_rid, carrier, a, b, primals[1], u, &u_ty, cotans, span,
    );
    emit_mul_term(
        st, rev_rid, carrier, b, a, primals[0], u, &u_ty, cotans, span,
    );
    cotans.add_contrib(st, rev_rid, c, u, u_ty, span);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "unary elementary math reverse helper"
)]
fn emit_unary_math_call_vjp(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    orig_inputs: &[ValueId],
    px: ValueId,
    py: ValueId,
    u: CotanVal,
    u_ty: &ZirType,
    cotans: &mut CotanMap,
    span: Span,
) -> Result<(), VjpError> {
    let [orig_x] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "unary math expects 1 input");
    if u == CotanVal::Zero && can_elide_zero_cotan(st, carrier) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let uv = materialize_cotan(&mut st.builder, rcx.rev_rid, u, u_ty, span);
    let out_ty = join_scalar_tangent_ty(carrier, Some(u_ty), None, st.config.not_diff_atom());
    let dx = emit_unary_deriv(
        st,
        rcx.rev_rid,
        orig_nid,
        op,
        carrier,
        px,
        py,
        uv,
        &out_ty,
        span,
    )?;
    cotans.add_contrib(st, rcx.rev_rid, orig_x, CotanVal::Val(dx), out_ty, span);
    Ok(())
}

/// Populates a top-level VJP or gradient wrapper for a registered [`JvpMathOp`] function.
pub(crate) fn populate_math_vjp_wrapper(
    st: &mut VjpState<'_>,
    orig_fid: FuncId,
    op: JvpMathOp,
    dst_body: RegionId,
    dst_params: &[ValueId],
    is_gradient: bool,
    span: Span,
) -> Result<(), VjpError> {
    let Some(orig_body) = st
        .src
        .funcs
        .get(orig_fid)
        .and_then(|f| st.src.regions.get(f.body))
    else {
        return Err(malformed_math(NodeId(0), "math catalog missing body"));
    };
    let m = orig_body.params.len();
    if m != op.arity() {
        return Err(malformed_math(NodeId(0), "math catalog arity mismatch"));
    }
    let carrier = orig_body
        .results
        .first()
        .and_then(|&v| st.src.edge_fact(v))
        .and_then(|f| scalar_carrier_of(&f.ty))
        .unwrap_or(ScalarCarrier::F64);
    let primals: Vec<ValueId> = dst_params.get(..m).unwrap_or(&[]).to_vec();
    let py = emit_math_primal_call(st, dst_body, NodeId(0), op, carrier, &primals, span)?;
    let (uv, u_ty) = if is_gradient {
        let base = carrier.to_zir_type();
        let one = st
            .builder
            .emit_const_ty(dst_body, carrier.one_const(), base.clone(), span);
        (one, base)
    } else {
        let u_vid = dst_params.get(m).copied().unwrap_or(ValueId(0));
        let fallback = carrier.to_zir_type();
        let ty = st
            .builder
            .module()
            .edge_fact(u_vid)
            .map_or(fallback, |f| f.ty.clone());
        (u_vid, ty)
    };
    let (dxs, dx_tys) =
        emit_wrapper_adjoints(st, dst_body, op, carrier, &primals, py, uv, &u_ty, span)?;
    let (dx_packed, dx_packed_ty) =
        pack_tuple_values(&mut st.builder, dst_body, &dxs, &dx_tys, span);
    if is_gradient {
        st.builder.set_region_results(dst_body, &[dx_packed]);
    } else {
        let pair_ty = ZirType::Tuple(vec![carrier.to_zir_type(), dx_packed_ty]);
        let pair =
            st.builder
                .emit_prim_ty(dst_body, PrimOp::TupleMake, &[py, dx_packed], pair_ty, span);
        st.builder.set_region_results(dst_body, &[pair]);
    }
    st.stats.regions_transformed += 1;
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes adjoint vector for standalone math wrapper"
)]
fn emit_wrapper_adjoints(
    st: &mut VjpState<'_>,
    body: RegionId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    primals: &[ValueId],
    py: ValueId,
    uv: ValueId,
    u_ty: &ZirType,
    span: Span,
) -> Result<(Vec<ValueId>, Vec<ZirType>), VjpError> {
    let out_ty = join_scalar_tangent_ty(carrier, Some(u_ty), None, st.config.not_diff_atom());
    match op {
        JvpMathOp::Sin
        | JvpMathOp::Cos
        | JvpMathOp::Tan
        | JvpMathOp::Exp
        | JvpMathOp::Log
        | JvpMathOp::Sqrt => {
            let dx = emit_unary_deriv(
                st,
                body,
                NodeId(0),
                op,
                carrier,
                primals[0],
                py,
                uv,
                &out_ty,
                span,
            )?;
            Ok((vec![dx], vec![out_ty]))
        }
        JvpMathOp::Fma => {
            let da =
                st.builder
                    .emit_prim_ty(body, PrimOp::Mul, &[uv, primals[1]], out_ty.clone(), span);
            let db =
                st.builder
                    .emit_prim_ty(body, PrimOp::Mul, &[uv, primals[0]], out_ty.clone(), span);
            Ok((vec![da, db, uv], vec![out_ty.clone(), out_ty, u_ty.clone()]))
        }
        JvpMathOp::Min | JvpMathOp::Max => {
            let (da, db, mm_ty) = emit_minmax_vjp_raw(
                st,
                body,
                NodeId(0),
                carrier,
                primals[0],
                primals[1],
                uv,
                u_ty,
                op == JvpMathOp::Max,
                span,
            );
            Ok((vec![da, db], vec![mm_ty.clone(), mm_ty]))
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "unary analytic math reverse derivative emitter"
)]
fn emit_unary_deriv(
    st: &mut VjpState<'_>,
    rev_rid: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    carrier: ScalarCarrier,
    px: ValueId,
    py: ValueId,
    uv: ValueId,
    out_ty: &ZirType,
    span: Span,
) -> Result<ValueId, VjpError> {
    let base_ty = carrier.to_zir_type();
    match op {
        JvpMathOp::Sin => {
            let cos_x =
                call_primal_math(st, rev_rid, orig_nid, JvpMathOp::Cos, &[px], &base_ty, span)?;
            Ok(st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Mul, &[cos_x, uv], out_ty.clone(), span))
        }
        JvpMathOp::Cos => {
            let sin_x =
                call_primal_math(st, rev_rid, orig_nid, JvpMathOp::Sin, &[px], &base_ty, span)?;
            let prod =
                st.builder
                    .emit_prim_ty(rev_rid, PrimOp::Mul, &[sin_x, uv], out_ty.clone(), span);
            Ok(st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Neg, &[prod], out_ty.clone(), span))
        }
        JvpMathOp::Tan => {
            let one = st
                .builder
                .emit_const_ty(rev_rid, carrier.one_const(), base_ty.clone(), span);
            let y2 =
                st.builder
                    .emit_prim_ty(rev_rid, PrimOp::Mul, &[py, py], base_ty.clone(), span);
            let sec2 = st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Add, &[one, y2], base_ty, span);
            Ok(st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Mul, &[sec2, uv], out_ty.clone(), span))
        }
        JvpMathOp::Exp => {
            Ok(st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Mul, &[py, uv], out_ty.clone(), span))
        }
        JvpMathOp::Log => {
            Ok(st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Div, &[uv, px], out_ty.clone(), span))
        }
        JvpMathOp::Sqrt => {
            let two = st
                .builder
                .emit_const_ty(rev_rid, carrier.two_const(), base_ty.clone(), span);
            let denom = st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Mul, &[two, py], base_ty, span);
            Ok(st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Div, &[uv, denom], out_ty.clone(), span))
        }
        _ => Err(malformed_math(orig_nid, "non-unary math derivative op")),
    }
}

fn call_primal_math(
    st: &mut VjpState<'_>,
    region: RegionId,
    orig_nid: NodeId,
    op: JvpMathOp,
    args: &[ValueId],
    base_ty: &ZirType,
    span: Span,
) -> Result<ValueId, VjpError> {
    let fid = st
        .lookup_primal_math_func(op)
        .ok_or(VjpError::MissingMathCallee { op, node: orig_nid })?;
    let outs = st.builder.emit_apply(
        region,
        ApplyTarget::Direct(fid),
        args,
        &[EdgeFact::typed(base_ty.clone())],
        span,
    );
    let [v] = st.builder.expect_n(&outs, orig_nid, "math callee result");
    Ok(v)
}
