//! Tuple, record, and discrete pass-through primitive handlers for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, PrimOp, RegionId, ValueId};

use super::JvpError;
use super::arith::emit_scalar_arith_jvp;
use super::array_ops::try_emit_array_prim_jvp;
use super::carrier::{ScalarCarrier, TangentVal, scalar_carrier_of, tangent_zir_type};
use super::ctrl::JvpState;
use super::zero::{lookup_const_val, materialize_tangent};

/// Translates any `NodeKind::Prim(op)` node into its dual `(primal, tangent, tangent_type)`.
pub(crate) fn emit_prim_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: PrimOp,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    if is_scalar_arith_op(op) {
        if let Some(carrier) = infer_arith_carrier(st, orig_inputs, &orig_out_fact.ty) {
            return emit_scalar_arith_jvp(st, jvp_rid, orig_nid, op, carrier, orig_inputs, span);
        }
        return Ok(emit_discrete_passthrough(
            st,
            jvp_rid,
            orig_nid,
            op,
            orig_inputs,
            orig_out_fact,
            span,
        ));
    }
    if let Some(res) =
        try_emit_array_prim_jvp(st, jvp_rid, orig_nid, op, orig_inputs, orig_out_fact, span)
    {
        return Ok(res);
    }
    match op {
        PrimOp::TupleMake => Ok(emit_tuple_make_jvp(
            st,
            jvp_rid,
            orig_nid,
            orig_inputs,
            orig_out_fact,
            span,
        )),
        PrimOp::TupleGet(idx) => Ok(emit_tuple_get_jvp(
            st,
            jvp_rid,
            orig_nid,
            idx,
            orig_inputs,
            orig_out_fact,
            span,
        )),
        PrimOp::RecordMake => {
            emit_record_make_jvp(st, jvp_rid, orig_nid, orig_inputs, orig_out_fact, span)
        }
        PrimOp::RecordGet(sym) => Ok(emit_record_get_jvp(
            st,
            jvp_rid,
            orig_nid,
            sym,
            orig_inputs,
            orig_out_fact,
            span,
        )),
        PrimOp::RecordWith(sym) => Ok(emit_record_with_jvp(
            st,
            jvp_rid,
            orig_nid,
            sym,
            orig_inputs,
            orig_out_fact,
            span,
        )),
        _ if is_discrete_passthrough_op(op) => Ok(emit_discrete_passthrough(
            st,
            jvp_rid,
            orig_nid,
            op,
            orig_inputs,
            orig_out_fact,
            span,
        )),
        _ => Err(JvpError::UnsupportedPrimOp { node: orig_nid, op }),
    }
}

const fn is_scalar_arith_op(op: PrimOp) -> bool {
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

const fn is_discrete_passthrough_op(op: PrimOp) -> bool {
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
    st: &JvpState<'_>,
    orig_inputs: &[ValueId],
    out_ty: &ZirType,
) -> Option<ScalarCarrier> {
    if let Some(c) = scalar_carrier_of(out_ty) {
        return Some(c);
    }
    orig_inputs
        .first()
        .and_then(|&v| st.src.edge_fact(v))
        .and_then(|f| scalar_carrier_of(&f.ty))
}

fn emit_discrete_passthrough(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    op: PrimOp,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let mut primals = Vec::with_capacity(orig_inputs.len());
    for &inp in orig_inputs {
        let (p, _, _) = st.lookup_dual(inp, orig_nid);
        primals.push(p);
    }
    let py = st
        .builder
        .emit_prim_ty(jvp_rid, op, &primals, orig_out_fact.ty.clone(), span);
    (py, TangentVal::Unit, ZirType::Unit)
}

fn emit_tuple_make_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let mut p_args = Vec::with_capacity(orig_inputs.len());
    let mut t_args = Vec::with_capacity(orig_inputs.len());
    let mut t_tys = Vec::with_capacity(orig_inputs.len());
    for &inp in orig_inputs {
        let (p, t, tty) = st.lookup_dual(inp, orig_nid);
        p_args.push(p);
        let tv = materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span);
        t_args.push(tv);
        t_tys.push(tty);
    }
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::TupleMake,
        &p_args,
        orig_out_fact.ty.clone(),
        span,
    );
    let tan_ty = ZirType::Tuple(t_tys);
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::TupleMake, &t_args, tan_ty.clone(), span);
    (py, TangentVal::Val(dy), tan_ty)
}

fn emit_tuple_get_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    idx: u32,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_tup] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "TupleGet expects 1 input");
    let (pt, tt, tt_ty) = st.lookup_dual(orig_tup, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::TupleGet(idx),
        &[pt],
        orig_out_fact.ty.clone(),
        span,
    );
    let fallback = tangent_zir_type(&orig_out_fact.ty);
    let elem_tan_ty = if let ZirType::Tuple(elems) = &tt_ty {
        elems.get(idx as usize).cloned().unwrap_or(fallback)
    } else {
        fallback
    };
    match tt {
        TangentVal::Zero => (py, TangentVal::Zero, elem_tan_ty),
        TangentVal::Unit => (py, TangentVal::Unit, ZirType::Unit),
        TangentVal::Val(tv) => {
            let dy = st.builder.emit_prim_ty(
                jvp_rid,
                PrimOp::TupleGet(idx),
                &[tv],
                elem_tan_ty.clone(),
                span,
            );
            (py, TangentVal::Val(dy), elem_tan_ty)
        }
    }
}

fn emit_record_make_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> Result<(ValueId, TangentVal, ZirType), JvpError> {
    if !orig_inputs.len().is_multiple_of(2) {
        st.builder.latch_err(JvpError::MalformedOperand {
            node: orig_nid,
            reason: "RecordMake expects alternating (key, value) pairs",
        });
        return Ok((ValueId(0), TangentVal::Unit, ZirType::Unit));
    }
    let mut p_args = Vec::with_capacity(orig_inputs.len());
    let mut t_args = Vec::with_capacity(orig_inputs.len());
    let mut t_fields: Vec<(SymId, ZirType)> = Vec::with_capacity(orig_inputs.len() / 2);

    for &[orig_k, orig_v] in orig_inputs.as_chunks::<2>().0 {
        let (pk, _, _) = st.lookup_dual(orig_k, orig_nid);
        let (pv, tv, tv_ty) = st.lookup_dual(orig_v, orig_nid);
        p_args.push(pk);
        p_args.push(pv);

        let key_sym = extract_record_key_sym(st, orig_k, orig_nid)?;
        let tk = st.builder.emit_const_ty(
            jvp_rid,
            ConstVal::Atom(key_sym),
            ZirType::Atom(Some(key_sym)),
            span,
        );
        let mat_tv = materialize_tangent(&mut st.builder, jvp_rid, tv, &tv_ty, span);
        t_args.push(tk);
        t_args.push(mat_tv);
        t_fields.push((key_sym, tv_ty));
    }
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::RecordMake,
        &p_args,
        orig_out_fact.ty.clone(),
        span,
    );
    let tan_ty = ZirType::Record(t_fields);
    let dy = st
        .builder
        .emit_prim_ty(jvp_rid, PrimOp::RecordMake, &t_args, tan_ty.clone(), span);
    Ok((py, TangentVal::Val(dy), tan_ty))
}

fn extract_record_key_sym(
    st: &JvpState<'_>,
    orig_k: ValueId,
    orig_nid: NodeId,
) -> Result<SymId, JvpError> {
    if let Some(ConstVal::Atom(s)) = lookup_const_val(st.src, orig_k) {
        return Ok(*s);
    }
    if let Some(ZirType::Atom(Some(s))) = st.src.edge_fact(orig_k).map(|f| &f.ty) {
        return Ok(*s);
    }
    Err(JvpError::MalformedOperand {
        node: orig_nid,
        reason: "RecordMake field key is not a constant atom",
    })
}

fn emit_record_get_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    sym: SymId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_rec] = st
        .builder
        .expect_n(orig_inputs, orig_nid, "RecordGet expects 1 input");
    let (pr, tr, tr_ty) = st.lookup_dual(orig_rec, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::RecordGet(sym),
        &[pr],
        orig_out_fact.ty.clone(),
        span,
    );
    let fallback = tangent_zir_type(&orig_out_fact.ty);
    let field_tan_ty = if let ZirType::Record(fields) = &tr_ty {
        fields
            .iter()
            .find(|(f, _)| *f == sym)
            .map(|(_, t)| t.clone())
            .unwrap_or(fallback)
    } else {
        fallback
    };
    match tr {
        TangentVal::Zero => (py, TangentVal::Zero, field_tan_ty),
        TangentVal::Unit => (py, TangentVal::Unit, ZirType::Unit),
        TangentVal::Val(tv) => {
            let dy = st.builder.emit_prim_ty(
                jvp_rid,
                PrimOp::RecordGet(sym),
                &[tv],
                field_tan_ty.clone(),
                span,
            );
            (py, TangentVal::Val(dy), field_tan_ty)
        }
    }
}

fn emit_record_with_jvp(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_nid: NodeId,
    sym: SymId,
    orig_inputs: &[ValueId],
    orig_out_fact: &EdgeFact,
    span: Span,
) -> (ValueId, TangentVal, ZirType) {
    let [orig_rec, orig_val] =
        st.builder
            .expect_n(orig_inputs, orig_nid, "RecordWith expects 2 inputs");
    let (pr, tr, tr_ty) = st.lookup_dual(orig_rec, orig_nid);
    let (pv, tv, tv_ty) = st.lookup_dual(orig_val, orig_nid);
    let py = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::RecordWith(sym),
        &[pr, pv],
        orig_out_fact.ty.clone(),
        span,
    );
    let mat_tr = materialize_tangent(&mut st.builder, jvp_rid, tr, &tr_ty, span);
    let mat_tv = materialize_tangent(&mut st.builder, jvp_rid, tv, &tv_ty, span);
    let out_tan_ty = if let ZirType::Record(mut fields) = tr_ty {
        if let Some((_, slot)) = fields.iter_mut().find(|(f, _)| *f == sym) {
            *slot = tv_ty;
        } else {
            fields.push((sym, tv_ty));
        }
        ZirType::Record(fields)
    } else {
        tangent_zir_type(&orig_out_fact.ty)
    };
    let dy = st.builder.emit_prim_ty(
        jvp_rid,
        PrimOp::RecordWith(sym),
        &[mat_tr, mat_tv],
        out_tan_ty.clone(),
        span,
    );
    (py, TangentVal::Val(dy), out_tan_ty)
}
