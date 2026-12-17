//! Per-node JVP dispatch (`Const`, `LoadParam`, `Prim`, `Apply`, `PortCall`)
//! delegating structured regions to [`super::ctrl_regions`].

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstId, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId};

use super::JvpError;
use super::carrier::{
    ScalarCarrier, TangentVal, dual_result_types, dualize_primal_zir_type,
    is_differentiable_zir_type, scalar_carrier_of, tangent_zir_type, type_has_atom_union,
};
use super::ctrl::{JvpState, RegionDualMode};
use super::ctrl_lambda::translate_lambda;
use super::ctrl_regions::{translate_else_handle, translate_gamma, translate_theta};
use super::ctrl_results::unpack_callable_outputs;
use super::math::emit_math_call_jvp;
use super::struct_ops::emit_prim_jvp;
use super::zero::materialize_tangent;

/// Translates a single RVSDG node inside `orig_rid` into dual-number nodes inside `jvp_rid`.
pub(crate) fn translate_node(
    st: &mut JvpState<'_>,
    orig_rid: RegionId,
    jvp_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    mode: &RegionDualMode,
    span: Span,
) -> Result<(), JvpError> {
    let inputs = st.src.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = st.src.node_outputs(nid).unwrap_or(&[]).to_vec();

    match kind {
        NodeKind::Const(cid) => {
            translate_const(st, jvp_rid, nid, cid, &outputs, span);
            Ok(())
        }
        NodeKind::LoadParam { index } => {
            translate_load_param(st, orig_rid, jvp_rid, nid, index, &outputs, mode, span);
            Ok(())
        }
        NodeKind::Prim(op) => translate_prim(st, jvp_rid, nid, op, &inputs, &outputs, span),
        NodeKind::Apply { target } => {
            translate_apply(st, jvp_rid, nid, target, &inputs, &outputs, span)
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let sig = (body, param_count, result_count);
            translate_lambda_node(st, jvp_rid, nid, sig, (&inputs, &outputs), span);
            Ok(())
        }
        NodeKind::Gamma { branches } => {
            translate_gamma(st, jvp_rid, nid, branches, &inputs, &outputs, span);
            Ok(())
        }
        NodeKind::Theta { body } => {
            translate_theta(st, jvp_rid, nid, body, &inputs, &outputs, span);
            Ok(())
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            translate_else_handle(
                st,
                jvp_rid,
                nid,
                body,
                arms,
                default_arm,
                &inputs,
                &outputs,
                span,
            );
            Ok(())
        }
        NodeKind::PortCall { port, op } => Err(JvpError::ImpurePortCall {
            node: nid,
            port,
            op,
        }),
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            Err(JvpError::MalformedOperand {
                node: nid,
                reason: "parallel structured control nodes are not supported in forward-mode JVP",
            })
        }
        NodeKind::Return => Ok(()),
    }
}

fn translate_lambda_node(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    (body, param_count, result_count): (RegionId, u32, u32),
    (inputs, outputs): (&[ValueId], &[ValueId]),
    span: Span,
) {
    translate_lambda(
        st,
        jvp_rid,
        nid,
        body,
        param_count,
        result_count,
        inputs,
        outputs,
        span,
    );
}

fn translate_const(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    cid: ConstId,
    outputs: &[ValueId],
    span: Span,
) {
    let [orig_out] = st.builder.expect_n(outputs, nid, "Const expects 1 output");
    let cval = st
        .src
        .const_val(cid)
        .cloned()
        .unwrap_or(crate::ir::ConstVal::Unit);
    let fact = st
        .src
        .edge_fact(orig_out)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let pv = st.builder.emit_const(jvp_rid, cval, fact.clone(), span);
    let tan_ty = tangent_zir_type(&fact.ty);
    let tan = if is_differentiable_zir_type(&tan_ty) {
        TangentVal::Zero
    } else {
        TangentVal::Unit
    };
    st.record_dual(orig_out, pv, tan, tan_ty);
}

#[expect(
    clippy::too_many_arguments,
    reason = "LoadParam translation computes primal and tangent slot indices for all region kinds"
)]
fn translate_load_param(
    st: &mut JvpState<'_>,
    orig_rid: RegionId,
    jvp_rid: RegionId,
    nid: NodeId,
    index: u32,
    outputs: &[ValueId],
    mode: &RegionDualMode,
    span: Span,
) {
    let [orig_out] = st
        .builder
        .expect_n(outputs, nid, "LoadParam expects 1 output");
    let orig_params = st
        .src
        .regions
        .get(orig_rid)
        .map(|r| r.params.as_slice())
        .unwrap_or(&[]);
    let orig_param = orig_params
        .get(index as usize)
        .copied()
        .unwrap_or(ValueId(0));
    let (_, orig_t, tan_ty) = st.lookup_dual(orig_param, nid);
    let mut fact = st
        .src
        .edge_fact(orig_out)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    fact.ty = dualize_primal_zir_type(&fact.ty, st.slice_has_kinks, st.config.not_diff_atom());
    let (p_slot, t_slot_opt) = compute_load_param_slots(index as usize, orig_params.len(), mode);
    let pv = st
        .builder
        .emit_load_param(jvp_rid, p_slot as u32, fact, span);
    let tan = match (orig_t, t_slot_opt) {
        (TangentVal::Unit, _) | (_, None) => TangentVal::Unit,
        (_, Some(t_slot)) => {
            let tv = st.builder.emit_load_param(
                jvp_rid,
                t_slot as u32,
                EdgeFact::typed(tan_ty.clone()),
                span,
            );
            TangentVal::Val(tv)
        }
    };
    st.record_dual(orig_out, pv, tan, tan_ty);
}

fn compute_load_param_slots(
    idx: usize,
    orig_len: usize,
    mode: &RegionDualMode,
) -> (usize, Option<usize>) {
    match mode {
        RegionDualMode::Lambda {
            orig_param_count, ..
        } => {
            let m = *orig_param_count;
            let c = orig_len.saturating_sub(m);
            if idx < m {
                (idx, Some(m + idx))
            } else {
                let cap_idx = idx - m;
                (2 * m + cap_idx, Some(2 * m + c + cap_idx))
            }
        }
        RegionDualMode::ElseHandler { .. } => {
            if idx == 0 {
                (0, None)
            } else {
                let fwd_len = orig_len.saturating_sub(1);
                (idx, Some(idx + fwd_len))
            }
        }
        RegionDualMode::Function { .. }
        | RegionDualMode::Forwarded { .. }
        | RegionDualMode::ThetaBody { .. } => (idx, Some(orig_len + idx)),
    }
}

fn translate_prim(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Result<(), JvpError> {
    let [orig_out] = st.builder.expect_n(outputs, nid, "Prim expects 1 output");
    let out_fact = st
        .src
        .edge_fact(orig_out)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let (pv, tv, tty) = emit_prim_jvp(st, jvp_rid, nid, op, inputs, &out_fact, span)?;
    st.record_dual(orig_out, pv, tv, tty);
    Ok(())
}

fn translate_apply(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    target: ApplyTarget,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Result<(), JvpError> {
    match target {
        ApplyTarget::Direct(orig_fid) => {
            if let Some(math_op) = st.config.math.lookup_func(orig_fid) {
                let [orig_out] = st
                    .builder
                    .expect_n(outputs, nid, "math call expects 1 output");
                let carrier = st
                    .src
                    .edge_fact(orig_out)
                    .and_then(|f| scalar_carrier_of(&f.ty))
                    .unwrap_or(ScalarCarrier::F64);
                let (py, dy, dy_ty) =
                    emit_math_call_jvp(st, jvp_rid, nid, math_op, carrier, inputs, span)?;
                st.record_dual(orig_out, py, dy, dy_ty);
                return Ok(());
            }
            translate_direct_apply(st, jvp_rid, nid, orig_fid, inputs, outputs, span);
            Ok(())
        }
        ApplyTarget::Indirect => {
            translate_indirect_apply(st, jvp_rid, nid, inputs, outputs, span);
            Ok(())
        }
    }
}

fn translate_direct_apply(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    orig_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let Some(&jvp_fid) = st.func_map.get(orig_fid) else {
        st.builder.latch_err(JvpError::MalformedOperand {
            node: nid,
            reason: "unmapped direct callee in JVP",
        });
        return;
    };
    let call_args = pack_dual_call_args(st, jvp_rid, nid, None, inputs, span);
    let nd_opt = st.config.not_diff_atom();
    let orig_out_tys: Vec<ZirType> = outputs
        .iter()
        .map(|&v| {
            st.src.edge_fact(v).map_or(ZirType::Unknown, |f| {
                dualize_primal_zir_type(&f.ty, st.slice_has_kinks, nd_opt)
            })
        })
        .collect();
    let may_kink = st.is_func_kinky(orig_fid);
    let call_out_facts: Vec<EdgeFact> = dual_result_types(&orig_out_tys, may_kink, nd_opt)
        .into_iter()
        .map(EdgeFact::typed)
        .collect();
    let call_outs = st.builder.emit_apply(
        jvp_rid,
        ApplyTarget::Direct(jvp_fid),
        &call_args,
        &call_out_facts,
        span,
    );
    unpack_callable_outputs(
        st,
        jvp_rid,
        nid,
        outputs,
        &orig_out_tys,
        &call_outs,
        may_kink,
        span,
    );
}

fn translate_indirect_apply(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let Some((&orig_callee, arg_inputs)) = inputs.split_first() else {
        st.builder.latch_err(JvpError::MalformedOperand {
            node: nid,
            reason: "indirect apply missing callee operand",
        });
        return;
    };
    let (p_callee, _, _) = st.lookup_dual(orig_callee, nid);
    let call_args = pack_dual_call_args(st, jvp_rid, nid, Some(p_callee), arg_inputs, span);
    let nd_opt = st.config.not_diff_atom();
    let orig_out_tys: Vec<ZirType> = outputs
        .iter()
        .map(|&v| {
            st.src.edge_fact(v).map_or(ZirType::Unknown, |f| {
                dualize_primal_zir_type(&f.ty, st.slice_has_kinks, nd_opt)
            })
        })
        .collect();
    let callee_may_kink = (st.slice_has_kinks && nd_opt.is_some())
        || st
            .builder
            .module()
            .edge_fact(p_callee)
            .is_some_and(|f| match &f.ty {
                ZirType::Function { results, .. } => results.iter().any(|r| match r {
                    ZirType::Tuple(elems) => elems.get(1).is_some_and(type_has_atom_union),
                    other => type_has_atom_union(other),
                }),
                _ => false,
            });
    let call_out_facts: Vec<EdgeFact> = dual_result_types(&orig_out_tys, callee_may_kink, nd_opt)
        .into_iter()
        .map(EdgeFact::typed)
        .collect();
    let call_outs = st.builder.emit_apply(
        jvp_rid,
        ApplyTarget::Indirect,
        &call_args,
        &call_out_facts,
        span,
    );
    unpack_callable_outputs(
        st,
        jvp_rid,
        nid,
        outputs,
        &orig_out_tys,
        &call_outs,
        callee_may_kink,
        span,
    );
}

fn pack_dual_call_args(
    st: &mut JvpState<'_>,
    jvp_rid: RegionId,
    nid: NodeId,
    callee_prefix: Option<ValueId>,
    inputs: &[ValueId],
    span: Span,
) -> Vec<ValueId> {
    let mut call_args = Vec::with_capacity(inputs.len() * 2 + usize::from(callee_prefix.is_some()));
    if let Some(c) = callee_prefix {
        call_args.push(c);
    }
    for &inp in inputs {
        let (p, _, _) = st.lookup_dual(inp, nid);
        call_args.push(p);
    }
    for &inp in inputs {
        let (_, t, tty) = st.lookup_dual(inp, nid);
        call_args.push(materialize_tangent(&mut st.builder, jvp_rid, t, &tty, span));
    }
    call_args
}
