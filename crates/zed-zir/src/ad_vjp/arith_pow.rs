//! Reverse-mode `Pow` adjoints (constant integer, constant scalar, general `a^b`
//! via `log`, and fail-closed rejection on runtime `Int` exponents).

#![forbid(unsafe_code)]

use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, is_differentiable_zir_type, join_scalar_tangent_ty};
use crate::ad_jvp::zero::lookup_const_val;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstVal, PrimOp, RegionId, ValueId};

use super::arith::{ScalarVjpCtx, require_diff_input, take_out_cotan};
use super::cotan::{CotanMap, CotanVal, can_elide_zero_cotan, materialize_cotan};
use super::ctrl::VjpState;
use super::{JvpMathOp, VjpError};

/// Emits reverse-mode cotangent propagation for `Pow(a, b)`.
pub(crate) fn emit_pow_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let [orig_a, orig_b] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "Pow expects 2 inputs");
    require_diff_input(st, orig_a, ctx.orig_nid)?;
    let (u, u_ty) = take_out_cotan(cotans, ctx.orig_out, ctx.carrier);
    let (pa, pb, py) = (
        ctx.rcx.primal(orig_a),
        ctx.rcx.primal(orig_b),
        ctx.rcx.primal(ctx.orig_out),
    );

    if let Some(ConstVal::Int(n)) = lookup_const_val(st.src, orig_b).cloned() {
        return emit_pow_const_int_vjp(st, ctx, orig_a, pa, u, &u_ty, &n, cotans);
    }
    if st
        .src
        .edge_fact(orig_b)
        .is_some_and(|f| f.ty == ZirType::Int)
    {
        return Err(VjpError::UnsupportedPrimOp {
            node: ctx.orig_nid,
            op: PrimOp::Pow,
        });
    }
    if u == CotanVal::Zero && can_elide_zero_cotan(st, ctx.carrier) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &u_ty, ctx.span);
    let out_ty = join_scalar_tangent_ty(ctx.carrier, Some(&u_ty), None, st.config.not_diff_atom());
    let coef_a = emit_pow_base_coef(st, ctx.rcx.rev_rid, ctx.carrier, orig_b, pa, pb, ctx.span);
    let da = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Mul,
        &[coef_a, uv],
        out_ty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_a,
        CotanVal::Val(da),
        out_ty.clone(),
        ctx.span,
    );

    let b_diff = st
        .src
        .edge_fact(orig_b)
        .is_some_and(|f| is_differentiable_zir_type(&f.ty))
        && lookup_const_val(st.src, orig_b).is_none();
    if b_diff {
        emit_pow_exp_vjp(st, ctx, orig_b, pa, py, uv, &out_ty, cotans)?;
    }
    Ok(())
}

fn emit_pow_base_coef(
    st: &mut VjpState<'_>,
    rev_rid: RegionId,
    carrier: ScalarCarrier,
    orig_b: ValueId,
    pa: ValueId,
    pb: ValueId,
    span: Span,
) -> ValueId {
    let base_ty = carrier.to_zir_type();
    if let Some(cval) = lookup_const_val(st.src, orig_b).cloned() {
        if is_zero_const_exp(&cval, carrier) {
            return st
                .builder
                .emit_const_ty(rev_rid, carrier.zero_const(), base_ty, span);
        }
        if let Some((c_m1, exp_ty)) = dec_const_exp(&cval, carrier) {
            let em1 = st.builder.emit_const_ty(rev_rid, c_m1, exp_ty, span);
            let ap =
                st.builder
                    .emit_prim_ty(rev_rid, PrimOp::Pow, &[pa, em1], base_ty.clone(), span);
            return st
                .builder
                .emit_prim_ty(rev_rid, PrimOp::Mul, &[pb, ap], base_ty, span);
        }
    }
    let one_v = st
        .builder
        .emit_const_ty(rev_rid, carrier.one_const(), base_ty.clone(), span);
    let bm1 = st
        .builder
        .emit_prim_ty(rev_rid, PrimOp::Sub, &[pb, one_v], base_ty.clone(), span);
    let ap = st
        .builder
        .emit_prim_ty(rev_rid, PrimOp::Pow, &[pa, bm1], base_ty.clone(), span);
    st.builder
        .emit_prim_ty(rev_rid, PrimOp::Mul, &[pb, ap], base_ty, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "const-int pow reverse rule helper"
)]
fn emit_pow_const_int_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    orig_a: ValueId,
    pa: ValueId,
    u: CotanVal,
    u_ty: &ZirType,
    n: &Int,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let rev_rid = ctx.rcx.rev_rid;
    let base_ty = ctx.carrier.to_zir_type();
    if n.is_zero() {
        if can_elide_zero_cotan(st, ctx.carrier) {
            st.stats.zero_cotangents_elided += 1;
            return Ok(());
        }
        let z = st
            .builder
            .emit_const_ty(rev_rid, ctx.carrier.zero_const(), base_ty, ctx.span);
        let uv = materialize_cotan(&mut st.builder, rev_rid, u, u_ty, ctx.span);
        let out_ty =
            join_scalar_tangent_ty(ctx.carrier, Some(u_ty), None, st.config.not_diff_atom());
        let da = st
            .builder
            .emit_prim_ty(rev_rid, PrimOp::Mul, &[z, uv], out_ty.clone(), ctx.span);
        cotans.add_contrib(st, rev_rid, orig_a, CotanVal::Val(da), out_ty, ctx.span);
        return Ok(());
    }
    if u == CotanVal::Zero && can_elide_zero_cotan(st, ctx.carrier) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    if *n == Int::one() {
        cotans.add_contrib(st, rev_rid, orig_a, u, u_ty.clone(), ctx.span);
        return Ok(());
    }
    let n_scalar = ctx.carrier.int_const(n).ok_or(VjpError::MalformedOperand {
        node: ctx.orig_nid,
        reason: "integer power exponent does not fit target float carrier",
    })?;
    let n_val = st
        .builder
        .emit_const_ty(rev_rid, n_scalar, base_ty.clone(), ctx.span);
    let n_m1 = n.sub(&Int::one());
    let pow_m1 = if n_m1 == Int::one() {
        pa
    } else {
        let ev = st
            .builder
            .emit_const_ty(rev_rid, ConstVal::Int(n_m1), ZirType::Int, ctx.span);
        st.builder
            .emit_prim_ty(rev_rid, PrimOp::Pow, &[pa, ev], base_ty.clone(), ctx.span)
    };
    let coef = st
        .builder
        .emit_prim_ty(rev_rid, PrimOp::Mul, &[n_val, pow_m1], base_ty, ctx.span);
    let uv = materialize_cotan(&mut st.builder, rev_rid, u, u_ty, ctx.span);
    let out_ty = join_scalar_tangent_ty(ctx.carrier, Some(u_ty), None, st.config.not_diff_atom());
    let da = st
        .builder
        .emit_prim_ty(rev_rid, PrimOp::Mul, &[coef, uv], out_ty.clone(), ctx.span);
    cotans.add_contrib(st, rev_rid, orig_a, CotanVal::Val(da), out_ty, ctx.span);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "exponent log term helper for reverse pow"
)]
fn emit_pow_exp_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    orig_b: ValueId,
    pa: ValueId,
    py: ValueId,
    uv: ValueId,
    out_ty: &ZirType,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let rev_rid = ctx.rcx.rev_rid;
    let base_ty = ctx.carrier.to_zir_type();
    let log_fid =
        st.lookup_primal_math_func(JvpMathOp::Log)
            .ok_or(VjpError::MissingMathCallee {
                op: JvpMathOp::Log,
                node: ctx.orig_nid,
            })?;
    let outs = st.builder.emit_apply(
        rev_rid,
        ApplyTarget::Direct(log_fid),
        &[pa],
        &[EdgeFact::typed(base_ty.clone())],
        ctx.span,
    );
    let [log_a] = st
        .builder
        .expect_n(&outs, ctx.orig_nid, "log callee output");
    let y_log = st
        .builder
        .emit_prim_ty(rev_rid, PrimOp::Mul, &[py, log_a], base_ty, ctx.span);
    let db = st
        .builder
        .emit_prim_ty(rev_rid, PrimOp::Mul, &[y_log, uv], out_ty.clone(), ctx.span);
    cotans.add_contrib(
        st,
        rev_rid,
        orig_b,
        CotanVal::Val(db),
        out_ty.clone(),
        ctx.span,
    );
    Ok(())
}

fn dec_const_exp(cval: &ConstVal, carrier: ScalarCarrier) -> Option<(ConstVal, ZirType)> {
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

fn is_zero_const_exp(cval: &ConstVal, carrier: ScalarCarrier) -> bool {
    match cval {
        ConstVal::F64(f) if carrier == ScalarCarrier::F64 => f.get() == 0.0,
        ConstVal::F32(f) if carrier == ScalarCarrier::F32 => f.get() == 0.0,
        ConstVal::Rat(r) if carrier == ScalarCarrier::Rat => r.is_zero(),
        _ => false,
    }
}
