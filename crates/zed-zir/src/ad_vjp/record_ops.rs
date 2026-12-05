//! Reverse-mode structural record adjoints (`RecordMake`, `RecordGet`, `RecordWith`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ad_jvp::carrier::is_differentiable_zir_type;
use crate::ad_jvp::zero::{emit_zero_for_type, lookup_const_val};
use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeId, PrimOp, ValueId};

use super::VjpError;
use super::cotan::{CotanMap, CotanVal, cotan_type_for, materialize_cotan};
use super::ctrl::VjpState;
use super::struct_ops::PrimVjpCtx;

pub(crate) fn emit_record_make_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    if !ctx.orig_inputs.len().is_multiple_of(2) {
        return Err(VjpError::MalformedOperand {
            node: ctx.orig_nid,
            reason: "RecordMake expects alternating (key, value) pairs",
        });
    }
    let (u, rec_ty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return Ok(());
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &rec_ty, ctx.span);
    for &[orig_k, orig_v] in ctx.orig_inputs.as_chunks::<2>().0 {
        let key_sym = extract_record_key_sym(st, orig_k, ctx.orig_nid)?;
        let orig_v_ty = st.orig_ty(orig_v);
        if !is_differentiable_zir_type(&orig_v_ty) {
            continue;
        }
        let f_ty = find_record_field_ty(st, &rec_ty, key_sym, &orig_v_ty);
        let proj = st.builder.emit_prim_ty(
            ctx.rcx.rev_rid,
            PrimOp::RecordGet(key_sym),
            &[uv],
            f_ty.clone(),
            ctx.span,
        );
        cotans.add_contrib(
            st,
            ctx.rcx.rev_rid,
            orig_v,
            CotanVal::Val(proj),
            f_ty,
            ctx.span,
        );
    }
    Ok(())
}

pub(crate) fn emit_record_get_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    sym: SymId,
    cotans: &mut CotanMap,
) {
    let [orig_rec] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "RecordGet expects 1 input");
    let (u, f_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let rec_orig_ty = st.orig_ty(orig_rec);
    let mut rec_cty = cotan_type_for(&rec_orig_ty, st.slice_has_kinks, st.config.not_diff_atom());
    if let ZirType::Record(ref mut fs) = rec_cty
        && let Some((_, slot)) = fs.iter_mut().find(|(s, _)| *s == sym)
    {
        *slot = f_cty.clone();
    }
    let z_rec = emit_zero_for_type(&mut st.builder, ctx.rcx.rev_rid, &rec_cty, ctx.span);
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &f_cty, ctx.span);
    let upd = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::RecordWith(sym),
        &[z_rec, uv],
        rec_cty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_rec,
        CotanVal::Val(upd),
        rec_cty,
        ctx.span,
    );
}

pub(crate) fn emit_record_with_vjp(
    st: &mut VjpState<'_>,
    ctx: &PrimVjpCtx<'_>,
    sym: SymId,
    cotans: &mut CotanMap,
) {
    let [orig_rec, orig_val] =
        st.builder
            .expect_n(ctx.orig_inputs, ctx.orig_nid, "RecordWith expects 2 inputs");
    let (u, rec_cty) = cotans.get_with_ty(st, ctx.orig_out, &ctx.orig_out_fact.ty);
    if matches!(u, CotanVal::Zero | CotanVal::Unit) {
        st.stats.zero_cotangents_elided += 1;
        return;
    }
    let uv = materialize_cotan(&mut st.builder, ctx.rcx.rev_rid, u, &rec_cty, ctx.span);
    let val_cty = find_record_field_ty(st, &rec_cty, sym, &st.orig_ty(orig_val));
    let dv = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::RecordGet(sym),
        &[uv],
        val_cty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_val,
        CotanVal::Val(dv),
        val_cty.clone(),
        ctx.span,
    );
    let z_field = emit_zero_for_type(&mut st.builder, ctx.rcx.rev_rid, &val_cty, ctx.span);
    let drec = st.builder.emit_prim_ty(
        ctx.rcx.rev_rid,
        PrimOp::RecordWith(sym),
        &[uv, z_field],
        rec_cty.clone(),
        ctx.span,
    );
    cotans.add_contrib(
        st,
        ctx.rcx.rev_rid,
        orig_rec,
        CotanVal::Val(drec),
        rec_cty,
        ctx.span,
    );
}

fn find_record_field_ty(
    st: &VjpState<'_>,
    rec_cty: &ZirType,
    sym: SymId,
    fallback_orig_ty: &ZirType,
) -> ZirType {
    if let ZirType::Record(fs) = rec_cty
        && let Some((_, t)) = fs.iter().find(|(s, _)| *s == sym)
    {
        return t.clone();
    }
    cotan_type_for(
        fallback_orig_ty,
        st.slice_has_kinks,
        st.config.not_diff_atom(),
    )
}

fn extract_record_key_sym(
    st: &VjpState<'_>,
    orig_k: ValueId,
    orig_nid: NodeId,
) -> Result<SymId, VjpError> {
    if let Some(ConstVal::Atom(s)) = lookup_const_val(st.src, orig_k) {
        return Ok(*s);
    }
    if let Some(ZirType::Atom(Some(s))) = st.src.edge_fact(orig_k).map(|f| &f.ty) {
        return Ok(*s);
    }
    Err(VjpError::MalformedOperand {
        node: orig_nid,
        reason: "RecordMake field key is not a constant atom",
    })
}
