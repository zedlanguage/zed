//! Reverse-mode scalar arithmetic adjoints (`Neg`, `Add`, `Sub`, `Mul`, `Div`)
//! delegating `Abs` to [`super::kink`] and `Pow` to [`super::arith_pow`].

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, is_differentiable_zir_type, join_scalar_tangent_ty};
use crate::ad_jvp::zero::is_positive_finite_const;
use crate::facts::ZirType;
use crate::ir::{NodeId, PrimOp, RegionId, ValueId};

use super::VjpError;
use super::arith_pow::emit_pow_vjp;
use super::cotan::{CotanMap, CotanVal, can_elide_zero_cotan, materialize_cotan};
use super::ctrl::{RevCtx, VjpState};
use super::kink::emit_abs_vjp;

/// Shared arguments for scalar reverse arithmetic rules.
pub(crate) struct ScalarVjpCtx<'a> {
    pub(crate) rcx: &'a RevCtx,
    pub(crate) orig_nid: NodeId,
    pub(crate) carrier: ScalarCarrier,
    pub(crate) orig_inputs: &'a [ValueId],
    pub(crate) orig_out: ValueId,
    pub(crate) span: Span,
}

/// Dispatches reverse-mode cotangent propagation for scalar arithmetic `op`.
pub(crate) fn emit_scalar_arith_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    op: PrimOp,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    match op {
        PrimOp::Neg => emit_neg_vjp(st, ctx, cotans),
        PrimOp::Abs => emit_abs_vjp(
            st,
            ctx.rcx,
            ctx.orig_nid,
            ctx.carrier,
            ctx.orig_inputs,
            ctx.orig_out,
            cotans,
            ctx.span,
        ),
        PrimOp::Add => emit_add_sub_vjp(st, ctx, false, cotans),
        PrimOp::Sub => emit_add_sub_vjp(st, ctx, true, cotans),
        PrimOp::Mul => emit_mul_vjp(st, ctx, cotans),
        PrimOp::Div => emit_div_vjp(st, ctx, cotans),
        PrimOp::Pow => emit_pow_vjp(st, ctx, cotans),
        _ => Err(VjpError::UnsupportedPrimOp {
            node: ctx.orig_nid,
            op,
        }),
    }
}

/// Rejects discrete non-differentiable operands fed into continuous scalar arithmetic.
pub(crate) fn require_diff_input(
    st: &VjpState<'_>,
    orig_val: ValueId,
    node: NodeId,
) -> Result<(), VjpError> {
    let ty = st
        .src
        .edge_fact(orig_val)
        .map_or(ZirType::Unknown, |f| f.ty.clone());
    if !is_differentiable_zir_type(&ty) {
        return Err(VjpError::MalformedOperand {
            node,
            reason: "discrete non-differentiable operand used in continuous scalar arithmetic",
        });
    }
    Ok(())
}

pub(crate) fn take_out_cotan(
    cotans: &CotanMap,
    orig_out: ValueId,
    carrier: ScalarCarrier,
) -> (CotanVal, ZirType) {
    let (v, ty_opt) = cotans.get(orig_out);
    let ty = match ty_opt {
        Some(t) => t.clone(),
        None => carrier.to_zir_type(),
    };
    (v, ty)
}

fn emit_neg_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let [orig_x] = st
        .builder
        .expect_n(ctx.orig_inputs, ctx.orig_nid, "Neg expects 1 input");
    require_diff_input(st, orig_x, ctx.orig_nid)?;
    let (u, u_ty) = take_out_cotan(cotans, ctx.orig_out, ctx.carrier);
    if u == CotanVal::Zero && can_elide_zero_cotan(st, ctx.carrier) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &u_ty, ctx.span);
    let dx_ty = join_scalar_tangent_ty(ctx.carrier, Some(&u_ty), None, st.config.not_diff_atom());
    let dx = st
        .builder
        .emit_prim_ty(ctx.rcx.rev_rid, PrimOp::Neg, &[uv], dx_ty.clone(), ctx.span);
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_x,
        CotanVal::Val(dx),
        dx_ty,
        ctx.span,
    );
    Ok(())
}

fn emit_add_sub_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    is_sub: bool,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let [orig_a, orig_b] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "Add/Sub expects 2 inputs");
    require_diff_input(st, orig_a, ctx.orig_nid)?;
    require_diff_input(st, orig_b, ctx.orig_nid)?;
    let (u, u_ty) = take_out_cotan(cotans, ctx.orig_out, ctx.carrier);
    if u == CotanVal::Zero && can_elide_zero_cotan(st, ctx.carrier) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &u_ty, ctx.span);
    let out_ty = join_scalar_tangent_ty(ctx.carrier, Some(&u_ty), None, st.config.not_diff_atom());
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_a,
        CotanVal::Val(uv),
        out_ty.clone(),
        ctx.span,
    );
    let db = if is_sub {
        st.builder.emit_prim_ty(
            ctx.rcx.rev_rid,
            PrimOp::Neg,
            &[uv],
            out_ty.clone(),
            ctx.span,
        )
    } else {
        uv
    };
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_b,
        CotanVal::Val(db),
        out_ty,
        ctx.span,
    );
    Ok(())
}

fn emit_mul_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let [orig_a, orig_b] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "Mul expects 2 inputs");
    require_diff_input(st, orig_a, ctx.orig_nid)?;
    require_diff_input(st, orig_b, ctx.orig_nid)?;
    let (u, u_ty) = take_out_cotan(cotans, ctx.orig_out, ctx.carrier);
    let pa = ctx.rcx.primal(orig_a);
    let pb = ctx.rcx.primal(orig_b);
    emit_mul_term(
        st,
        ctx.rcx.rev_rid,
        ctx.carrier,
        orig_a,
        orig_b,
        pb,
        u,
        &u_ty,
        cotans,
        ctx.span,
    );
    emit_mul_term(
        st,
        ctx.rcx.rev_rid,
        ctx.carrier,
        orig_b,
        orig_a,
        pa,
        u,
        &u_ty,
        cotans,
        ctx.span,
    );
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "product term helper for reverse mul/fma"
)]
pub(crate) fn emit_mul_term(
    st: &mut VjpState<'_>,
    rev_rid: RegionId,
    carrier: ScalarCarrier,
    target_orig: ValueId,
    other_orig: ValueId,
    other_primal: ValueId,
    u: CotanVal,
    u_ty: &ZirType,
    cotans: &mut CotanMap,
    span: Span,
) {
    if u == CotanVal::Zero
        && (can_elide_zero_cotan(st, carrier) || is_positive_finite_const(st.src, other_orig))
    {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let uv = materialize_cotan(&mut st.builder, rev_rid, u, u_ty, span);
    let out_ty = join_scalar_tangent_ty(carrier, Some(u_ty), None, st.config.not_diff_atom());
    let prod = st.builder.emit_prim_ty(
        rev_rid,
        PrimOp::Mul,
        &[uv, other_primal],
        out_ty.clone(),
        span,
    );
    cotans.add_contrib(st, rev_rid, target_orig, CotanVal::Val(prod), out_ty, span);
}

fn emit_div_vjp(
    st: &mut VjpState<'_>,
    ctx: &ScalarVjpCtx<'_>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let [orig_a, orig_b] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "Div expects 2 inputs");
    require_diff_input(st, orig_a, ctx.orig_nid)?;
    require_diff_input(st, orig_b, ctx.orig_nid)?;
    let (u, u_ty) = take_out_cotan(cotans, ctx.orig_out, ctx.carrier);
    if u == CotanVal::Zero && can_elide_zero_cotan(st, ctx.carrier) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let (pa, pb) = (ctx.rcx.primal(orig_a), ctx.rcx.primal(orig_b));
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &u_ty, ctx.span);
    let out_ty = join_scalar_tangent_ty(ctx.carrier, Some(&u_ty), None, st.config.not_diff_atom());
    let da = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Div,
        &[uv, pb],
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

    let u_pa = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Mul,
        &[uv, pa],
        out_ty.clone(),
        ctx.span,
    );
    let neg_u_pa = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Neg,
        &[u_pa],
        out_ty.clone(),
        ctx.span,
    );
    let b_sq = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Mul,
        &[pb, pb],
        ctx.carrier.to_zir_type(),
        ctx.span,
    );
    let db = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::Div,
        &[neg_u_pa, b_sq],
        out_ty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_b,
        CotanVal::Val(db),
        out_ty,
        ctx.span,
    );
    Ok(())
}
