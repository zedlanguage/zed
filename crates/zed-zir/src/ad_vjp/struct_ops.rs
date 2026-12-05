//! Reverse-mode primitive dispatcher and structural adjoints for tuples and
//! discrete pass-through operations (records live in [`super::record_ops`]).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, is_differentiable_zir_type, scalar_carrier_of};
use crate::ad_jvp::zero::emit_zero_for_type;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{NodeId, PrimOp, ValueId};

use super::VjpError;
use super::arith::{ScalarVjpCtx, emit_scalar_arith_vjp};
use super::array_ops::try_emit_array_prim_vjp;
use super::cotan::{CotanMap, CotanVal, cotan_type_for, materialize_cotan};
use super::ctrl::{RevCtx, VjpState};
use super::record_ops::{emit_record_get_vjp, emit_record_make_vjp, emit_record_with_vjp};

/// Shared context passed to primitive reverse-mode adjoint emitters.
pub(crate) struct PrimVjpCtx<'a> {
    pub(crate) rcx: &'a RevCtx,
    pub(crate) orig_nid: NodeId,
    pub(crate) orig_inputs: &'a [ValueId],
    pub(crate) orig_out: ValueId,
    pub(crate) orig_out_fact: &'a EdgeFact,
    pub(crate) span: Span,
}

/// Dispatches reverse-mode cotangent propagation for any `NodeKind::Prim(op)`.
pub(crate) fn emit_prim_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    op: PrimOp,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    if is_scalar_arith_op(op) {
        if let Some(carrier) = infer_arith_carrier(st, ctx.orig_inputs, &ctx.orig_out_fact.ty) {
            let sctx = ScalarVjpCtx {
                rcx: ctx.rcx,
                orig_nid: ctx.orig_nid,
                carrier,
                orig_inputs: ctx.orig_inputs,
                orig_out: ctx.orig_out,
                span: ctx.span,
            };
            return emit_scalar_arith_vjp(st, &sctx, op, cotans);
        }
        return Ok(());
    }
    if try_emit_array_prim_vjp(st, ctx, op, cotans)? {
        return Ok(());
    }
    match op {
        PrimOp::TupleMake => emit_tuple_make_vjp(st, ctx, cotans),
        PrimOp::TupleGet(idx) => emit_tuple_get_vjp(st, ctx, idx, cotans),
        PrimOp::RecordMake => return emit_record_make_vjp(st, ctx, cotans),
        PrimOp::RecordGet(sym) => emit_record_get_vjp(st, ctx, sym, cotans),
        PrimOp::RecordWith(sym) => emit_record_with_vjp(st, ctx, sym, cotans),
        _ => {}
    }
    Ok(())
}

/// Validates a `PrimOp` during the forward pass so unsupported ops fail closed.
pub(crate) fn validate_prim_supported(orig_nid: NodeId, op: PrimOp) -> Result<(), VjpError> {
    if is_scalar_arith_op(op)
        || is_discrete_passthrough_op(op)
        || matches!(
            op,
            PrimOp::TupleMake
                | PrimOp::TupleGet(_)
                | PrimOp::RecordMake
                | PrimOp::RecordGet(_)
                | PrimOp::RecordWith(_)
                | PrimOp::ArrayMake
                | PrimOp::ArrayGet
                | PrimOp::ArraySet
                | PrimOp::ArrayPush
                | PrimOp::ArrayPop
                | PrimOp::ArrayConcat
                | PrimOp::ArraySlice
        )
    {
        Ok(())
    } else {
        Err(VjpError::UnsupportedPrimOp { node: orig_nid, op })
    }
}

pub(crate) const fn is_scalar_arith_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Pow
    )
}

pub(crate) const fn is_discrete_passthrough_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayLen
            | PrimOp::Mod
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::Xor
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::AtomWrap(_)
            | PrimOp::AtomTag
            | PrimOp::AtomPayload
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
    )
}

fn infer_arith_carrier(
    st: &VjpState<'_>,
    orig_inputs: &[ValueId],
    out_ty: &ZirType,
) -> Option<ScalarCarrier> {
    scalar_carrier_of(out_ty).or_else(|| {
        orig_inputs
            .first()
            .and_then(|&v| st.src.edge_fact(v))
            .and_then(|f| scalar_carrier_of(&f.ty))
    })
}

fn emit_tuple_make_vjp(st: &mut VjpState<'_>, ctx: &PrimVjpCtx<'_>, cotans: &mut CotanMap) {
    let (u, tup_ty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &tup_ty, ctx.span);
    let elem_tys = match &tup_ty {
        ZirType::Tuple(es) => es.clone(),
        _ => Vec::new(),
    };
    for (i, &inp) in ctx.orig_inputs.iter().enumerate() {
        let orig_ty = st.orig_ty(inp);
        if !is_differentiable_zir_type(&orig_ty) {
            continue;
        }
        let el_ty = match elem_tys.get(i) {
            Some(t) => t.clone(),
            None => cotan_type_for(&orig_ty, st.slice_has_kinks, st.config.not_diff_atom()),
        };
        let proj = st.builder.emit_prim_ty(
            ctx.rcx.rev_rid,
            PrimOp::TupleGet(i as u32),
            &[uv],
            el_ty.clone(),
            ctx.span,
        );
        cotans.add_contrib(
            st,
            ctx.rcx.rev_rid,
            inp,
            CotanVal::Val(proj),
            el_ty,
            ctx.span,
        );
    }
}

fn emit_tuple_get_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    idx: u32,
    cotans: &mut CotanMap,
) {
    let [orig_tup] = st
        .builder
        .expect_n(ctx.orig_inputs, ctx.orig_nid, "TupleGet expects 1 input");
    let (u, el_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let tup_orig_ty = st.orig_ty(orig_tup);
    let mut tup_cty = cotan_type_for(&tup_orig_ty, st.slice_has_kinks, st.config.not_diff_atom());
    if let ZirType::Tuple(ref mut cts) = tup_cty
        && let Some(slot) = cts.get_mut(idx as usize)
    {
        *slot = el_cty.clone();
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &el_cty, ctx.span);
    let ZirType::Tuple(ref cts) = tup_cty else {
        return;
    };
    let mut parts = Vec::with_capacity(cts.len());
    for (i, ct) in cts.iter().enumerate() {
        parts.push(if i == idx as usize {
            uv
        } else {
            emit_zero_for_type(&mut st.builder, ctx.rcx.rev_rid, ct, ctx.span)
        });
    }
    let tup_v = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::TupleMake,
        &parts,
        tup_cty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_tup,
        CotanVal::Val(tup_v),
        tup_cty,
        ctx.span,
    );
}
