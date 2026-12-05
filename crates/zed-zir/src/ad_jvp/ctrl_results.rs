//! Dual region result packing and callable return unpacking helpers for JVP.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::facts::ZirType;
use crate::ir::{NodeId, PrimOp, RegionId, ValueId};

use super::JvpError;
use super::carrier::{
    TangentVal, attach_not_diff_atom, dualize_primal_zir_type, is_differentiable_zir_type,
    tangent_zir_type,
};
use super::ctrl::{JvpState, RegionDualMode};
use super::zero::materialize_tangent;

/// Builds the dual output value list for any translated RVSDG region.
pub(crate) fn build_region_dual_results(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_results: &[ValueId],
    mode: &RegionDualMode,
    span: Span,
) -> Vec<ValueId> {
    match mode {
        RegionDualMode::Function { may_kink } | RegionDualMode::Lambda { may_kink, .. } => {
            build_callable_results(st, jvp_rid, orig_results, *may_kink, span)
        }
        RegionDualMode::Forwarded { out_tan_tys } | RegionDualMode::ElseHandler { out_tan_tys } => {
            build_paired_results(st, jvp_rid, orig_results, out_tan_tys, None, span)
        }
        RegionDualMode::ThetaBody { out_tan_tys } => {
            let Some((&pred_orig, carried_orig)) = orig_results.split_first() else {
                st.builder.latch_err(JvpError::MalformedOperand {
                    node: NodeId(0),
                    reason: "Theta body region missing continue predicate result",
                });
                return Vec::new();
            };
            let (p_pred, _, _) = st.lookup_dual(pred_orig, NodeId(0));
            build_paired_results(st, jvp_rid, carried_orig, out_tan_tys, Some(p_pred), span)
        }
    }
}

fn build_paired_results(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_results: &[ValueId],
    out_tan_tys: &[ZirType],
    prefix: Option<ValueId>,
    span: Span,
) -> Vec<ValueId> {
    let mut res = Vec::with_capacity(orig_results.len() * 2 + usize::from(prefix.is_some()));
    if let Some(p) = prefix {
        res.push(p);
    }
    for &ov in orig_results {
        let (p, _, _) = st.lookup_dual(ov, NodeId(0));
        res.push(p);
    }
    for (idx, &ov) in orig_results.iter().enumerate() {
        let (_, t, inferred_ty) = st.lookup_dual(ov, NodeId(0));
        let target_ty = out_tan_tys.get(idx).unwrap_or(&inferred_ty);
        res.push(materialize_tangent(
            &mut st.builder,
            jvp_rid,
            t,
            target_ty,
            span,
        ));
    }
    res
}

fn build_callable_results(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    orig_results: &[ValueId],
    may_kink: bool,
    span: Span,
) -> Vec<ValueId> {
    match orig_results {
        [] => Vec::new(),
        [single] => {
            let (py, ty_val, mut target_dy_ty) = st.lookup_dual(*single, NodeId(0));
            let orig_ty = st.src.edge_fact(*single).map_or(ZirType::Unknown, |f| {
                dualize_primal_zir_type(&f.ty, st.slice_has_kinks, st.config.not_diff_atom())
            });
            if may_kink {
                target_dy_ty = attach_not_diff_atom(target_dy_ty, st.config.not_diff_atom());
            }
            let dy = materialize_tangent(&mut st.builder, jvp_rid, ty_val, &target_dy_ty, span);
            let pair_ty = ZirType::Tuple(vec![orig_ty, target_dy_ty]);
            let pair =
                st.builder
                    .emit_prim_ty(jvp_rid, PrimOp::TupleMake, &[py, dy], pair_ty, span);
            vec![pair]
        }
        many => {
            let mut out = Vec::with_capacity(many.len() * 2);
            for &ov in many {
                let (p, _, _) = st.lookup_dual(ov, NodeId(0));
                out.push(p);
            }
            for &ov in many {
                let (_, t, mut tty) = st.lookup_dual(ov, NodeId(0));
                if may_kink {
                    tty = attach_not_diff_atom(tty, st.config.not_diff_atom());
                }
                out.push(materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span));
            }
            out
        }
    }
}

/// Unpacks 0-result, 1-result (2-tuple `(y, dy)`), or multi-result JVP call outputs.
#[expect(
    clippy::too_many_arguments,
    reason = "callable return unpacker handles 0, 1 (2-tuple), and multi-result returns"
)]
pub(crate) fn unpack_callable_outputs(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    orig_outputs: &[ValueId],
    orig_out_tys: &[ZirType],
    call_outs: &[ValueId],
    may_kink: bool,
    span: Span,
) {
    match orig_outputs {
        [] => {}
        [single] => {
            let [pair] = st
                .builder
                .expect_n(call_outs, nid, "single-result JVP call tuple");
            let orig_ty = orig_out_tys.first().cloned().unwrap_or(ZirType::Unknown);
            let mut dy_ty = tangent_zir_type(&orig_ty);
            if may_kink {
                dy_ty = attach_not_diff_atom(dy_ty, st.config.not_diff_atom());
            }
            let py = st
                .builder
                .emit_prim_ty(jvp_rid, PrimOp::TupleGet(0), &[pair], orig_ty, span);
            let dy =
                st.builder
                    .emit_prim_ty(jvp_rid, PrimOp::TupleGet(1), &[pair], dy_ty.clone(), span);
            let tval = if is_differentiable_zir_type(&dy_ty) {
                TangentVal::Val(dy)
            } else {
                TangentVal::Unit
            };
            st.record_dual(*single, py, tval, dy_ty);
        }
        many => {
            let r = many.len();
            for ((&ov, orig_ty), (&py, &dy)) in many
                .iter()
                .zip(orig_out_tys.iter())
                .zip(call_outs.iter().zip(call_outs.iter().skip(r)))
            {
                let mut dy_ty = tangent_zir_type(orig_ty);
                if may_kink {
                    dy_ty = attach_not_diff_atom(dy_ty, st.config.not_diff_atom());
                }
                let tval = if is_differentiable_zir_type(&dy_ty) {
                    TangentVal::Val(dy)
                } else {
                    TangentVal::Unit
                };
                st.record_dual(ov, py, tval, dy_ty);
            }
        }
    }
}
