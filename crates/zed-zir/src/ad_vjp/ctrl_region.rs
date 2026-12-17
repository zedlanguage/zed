//! Per-region forward + reverse translators (`FlatTop`, `FwdWithPullback`) and
//! node-level forward/reverse sweeps.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, is_differentiable_zir_type, scalar_carrier_of};
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId};

use super::VjpError;
use super::cotan::{
    CotanMap, CotanVal, cotan_type_for, materialize_cotan_for_primal, pack_tuple_values,
};
use super::ctrl::{FwdRegionState, RevCtx, VjpState};
use super::ctrl_apply::{fwd_apply, fwd_lambda, rev_apply, rev_invoke_pullback};
use super::ctrl_clone::{check_node_purity, region_parts};
use super::ctrl_flow::{fwd_else_handle, fwd_gamma, pullback_fn_type, vjp_primal_zir_type};
use super::ctrl_pb::emit_pullback_lambda;
use super::struct_ops::{PrimVjpCtx, emit_prim_vjp, validate_prim_supported};
use super::theta::{fwd_theta, rev_theta};

/// Translates a top-level `vjp(f)` or `gradient(f)` flat region.
pub(crate) fn translate_flat_top(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: &[ValueId],
    is_gradient: bool,
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    let m = orig_params.len();
    let mut fwd = FwdRegionState::new(dst_rid);
    for (&op, &dp) in orig_params.iter().zip(dst_params.iter().take(m)) {
        fwd.record_primal(st, op, dp);
    }
    let ret_span = run_forward_nodes(st, orig_rid, &orig_nodes, &mut fwd)?;
    let mut cotans = seed_top_cotans(
        st,
        dst_rid,
        &orig_results,
        dst_params,
        m,
        is_gradient,
        ret_span,
    );
    let rcx = RevCtx {
        rev_rid: dst_rid,
        primal_map: fwd.local_primals.clone(),
        pb_map: fwd.node_pullbacks.clone(),
    };
    run_reverse_nodes(st, &rcx, &orig_nodes, &fwd.local_cap_lambdas, &mut cotans)?;

    let nd = st.config.not_diff_atom();
    let mut dx_vals = Vec::with_capacity(m);
    let mut dx_tys = Vec::with_capacity(m);
    for &op in &orig_params {
        let cty = cotan_type_for(&st.orig_ty(op), st.slice_has_kinks, nd);
        let (cv, _) = cotans.get(op);
        dx_vals.push(materialize_cotan_for_primal(
            &mut st.builder,
            dst_rid,
            cv,
            &cty,
            fwd.primal(op),
            ret_span,
        ));
        dx_tys.push(cty);
    }
    let final_res = build_top_results(
        st,
        dst_rid,
        &orig_results,
        &fwd,
        &dx_vals,
        &dx_tys,
        is_gradient,
        ret_span,
    );
    st.builder.set_region_results(dst_rid, &final_res);
    if orig_nodes
        .iter()
        .any(|&n| matches!(st.src.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)))
    {
        st.builder.emit_return(dst_rid, &final_res, ret_span);
    }
    Ok(())
}

fn seed_top_cotans(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    orig_results: &[ValueId],
    dst_params: &[ValueId],
    param_count: usize,
    is_gradient: bool,
    span: Span,
) -> CotanMap {
    let mut cotans = CotanMap::new();
    let nd = st.config.not_diff_atom();
    if is_gradient {
        if let Some(&res_v) = orig_results.first() {
            let carrier = scalar_carrier_of(&st.orig_ty(res_v)).unwrap_or(ScalarCarrier::F64);
            let cty = cotan_type_for(&st.orig_ty(res_v), st.slice_has_kinks, nd);
            let one = st
                .builder
                .emit_const_ty(dst_rid, carrier.one_const(), cty.clone(), span);
            cotans.seed(res_v, CotanVal::Val(one), cty);
        }
    } else {
        for (i, &res_v) in orig_results.iter().enumerate() {
            let u_vid = dst_params
                .get(param_count + i)
                .copied()
                .unwrap_or(ValueId(0));
            let cty = cotan_type_for(&st.orig_ty(res_v), st.slice_has_kinks, nd);
            let cv = if is_differentiable_zir_type(&st.orig_ty(res_v)) {
                CotanVal::Val(u_vid)
            } else {
                CotanVal::Unit
            };
            cotans.add_contrib(st, dst_rid, res_v, cv, cty, span);
        }
    }
    cotans
}

#[expect(
    clippy::too_many_arguments,
    reason = "packs top-level VJP or gradient return layout"
)]
fn build_top_results(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    orig_results: &[ValueId],
    fwd: &FwdRegionState,
    dx_vals: &[ValueId],
    dx_tys: &[ZirType],
    is_gradient: bool,
    span: Span,
) -> Vec<ValueId> {
    if is_gradient {
        let (dx_packed, _) = pack_tuple_values(&mut st.builder, dst_rid, dx_vals, dx_tys, span);
        return vec![dx_packed];
    }
    let nd = st.config.not_diff_atom();
    match orig_results {
        [] => dx_vals.to_vec(),
        [single] => {
            let py = fwd.primal(*single);
            let py_ty = vjp_primal_zir_type(&st.orig_ty(*single), st.slice_has_kinks, nd);
            let (dx_packed, dx_packed_ty) =
                pack_tuple_values(&mut st.builder, dst_rid, dx_vals, dx_tys, span);
            let pair_ty = ZirType::Tuple(vec![py_ty, dx_packed_ty]);
            vec![st.builder.emit_prim_ty(
                dst_rid,
                PrimOp::TupleMake,
                &[py, dx_packed],
                pair_ty,
                span,
            )]
        }
        many => {
            let mut out = Vec::with_capacity(many.len() + dx_vals.len());
            for &rv in many {
                out.push(fwd.primal(rv));
            }
            out.extend_from_slice(dx_vals);
            out
        }
    }
}

/// Translates a child or helper forward region returning `[p_out..., pb]` or `Tuple([Y_packed, pb])`.
#[expect(
    clippy::too_many_arguments,
    reason = "forward pass + pullback Lambda builder for child/helper regions"
)]
pub(crate) fn translate_fwd_with_pullback(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: &[ValueId],
    param_offset: usize,
    pack_result_tuple: bool,
    pb_in_tys: &[ZirType],
    pb_out_tys: &[ZirType],
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    let mut fwd = FwdRegionState::new(dst_rid);
    for (&op, &dp) in orig_params.iter().zip(dst_params.iter()) {
        fwd.record_primal(st, op, dp);
    }
    let ret_span = run_forward_nodes(st, orig_rid, &orig_nodes, &mut fwd)?;
    let pb_targets: Vec<ValueId> = orig_params
        .iter()
        .skip(param_offset)
        .take(pb_in_tys.len())
        .copied()
        .collect();
    let pb_val = emit_pullback_lambda(
        st,
        dst_rid,
        &orig_nodes,
        &orig_results,
        &pb_targets,
        pb_in_tys,
        pb_out_tys,
        &fwd,
        ret_span,
    )?;
    let nd = st.config.not_diff_atom();
    let mut res_vals: Vec<ValueId> = orig_results.iter().map(|&v| fwd.primal(v)).collect();
    if pack_result_tuple {
        let res_tys: Vec<ZirType> = orig_results
            .iter()
            .map(|&v| vjp_primal_zir_type(&st.orig_ty(v), st.slice_has_kinks, nd))
            .collect();
        let (y_packed, y_ty) =
            pack_tuple_values(&mut st.builder, dst_rid, &res_vals, &res_tys, ret_span);
        let pb_ty = pullback_fn_type(pb_in_tys, pb_out_tys, st.slice_has_kinks, nd);
        let pair = st.builder.emit_prim_ty(
            dst_rid,
            PrimOp::TupleMake,
            &[y_packed, pb_val],
            ZirType::Tuple(vec![y_ty, pb_ty]),
            ret_span,
        );
        st.builder.set_region_results(dst_rid, &[pair]);
    } else {
        res_vals.push(pb_val);
        st.builder.set_region_results(dst_rid, &res_vals);
    }
    Ok(())
}

/// Runs the forward-pass sweep over `orig_nodes`, recording primals and pullbacks in `fwd`.
pub(crate) fn run_forward_nodes(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    orig_nodes: &[NodeId],
    fwd: &mut FwdRegionState,
) -> Result<Span, VjpError> {
    let mut ret_span = Span::synthetic();
    for &nid in orig_nodes {
        let kind = st.src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        let span = st.src.node_span(nid).unwrap_or(Span::synthetic());
        if matches!(kind, NodeKind::Return) {
            ret_span = span;
            continue;
        }
        check_node_purity(st.src, nid)?;
        let inputs = st.src.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = st.src.node_outputs(nid).unwrap_or(&[]).to_vec();
        run_forward_one(st, orig_rid, nid, kind, &inputs, &outputs, fwd, span)?;
    }
    Ok(ret_span)
}

#[expect(clippy::too_many_arguments, reason = "single-node forward dispatcher")]
fn run_forward_one(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    fwd: &mut FwdRegionState,
    span: Span,
) -> Result<(), VjpError> {
    let nd = st.config.not_diff_atom();
    match kind {
        NodeKind::Const(cid) => {
            let [orig_out] = st.builder.expect_n(outputs, nid, "Const expects 1 output");
            let cv = st.src.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            let fact = st
                .src
                .edge_fact(orig_out)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            let pv = st.builder.emit_const(fwd.dst_rid, cv, fact, span);
            fwd.record_primal(st, orig_out, pv);
        }
        NodeKind::LoadParam { index } => fwd_load_param(st, orig_rid, nid, index, outputs, fwd)?,
        NodeKind::Prim(op) => fwd_prim_node(st, fwd, nid, op, inputs, outputs, nd, span)?,
        NodeKind::Apply { target } => fwd_apply(st, fwd, nid, target, inputs, outputs, span)?,
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            fwd_lambda(
                st,
                fwd,
                orig_rid,
                nid,
                body,
                param_count,
                inputs,
                outputs,
                span,
            )?;
        }
        NodeKind::Gamma { branches } => fwd_gamma(st, fwd, nid, branches, inputs, outputs, span),
        NodeKind::Theta { body } => fwd_theta(st, fwd, nid, body, inputs, outputs, span),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            fwd_else_handle(st, fwd, nid, body, arms, default_arm, inputs, outputs, span);
        }
        NodeKind::PortCall { port, op } => {
            return Err(VjpError::ImpurePortCall {
                node: nid,
                port,
                op,
            });
        }
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            return Err(VjpError::MalformedOperand {
                node: nid,
                reason: "parallel control nodes are not supported in reverse-mode VJP",
            });
        }
        NodeKind::Return => {}
    }
    Ok(())
}

fn fwd_load_param(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    nid: NodeId,
    index: u32,
    outputs: &[ValueId],
    fwd: &mut FwdRegionState,
) -> Result<(), VjpError> {
    let [orig_out] = st
        .builder
        .expect_n(outputs, nid, "LoadParam expects 1 output");
    let Some(&orig_param) = st
        .src
        .regions
        .get(orig_rid)
        .and_then(|r| r.params.get(index as usize))
    else {
        return Err(VjpError::MalformedOperand {
            node: nid,
            reason: "out-of-bounds LoadParam index in VJP",
        });
    };
    let pv = fwd.primal(orig_param);
    fwd.record_primal(st, orig_out, pv);
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "single-prim forward emission")]
fn fwd_prim_node(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    op: crate::ir::PrimOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
    nd: Option<zed_intern::SymId>,
    span: Span,
) -> Result<(), VjpError> {
    validate_prim_supported(nid, op)?;
    let [orig_out] = st.builder.expect_n(outputs, nid, "Prim expects 1 output");
    let mut fact = st
        .src
        .edge_fact(orig_out)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    fact.ty = vjp_primal_zir_type(&fact.ty, st.slice_has_kinks, nd);
    let p_in: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
    let pv = st.builder.emit_prim(fwd.dst_rid, op, &p_in, fact, span);
    fwd.record_primal(st, orig_out, pv);
    Ok(())
}

/// Runs the reverse-pass sweep over `orig_nodes` in exact reverse topological order.
pub(crate) fn run_reverse_nodes(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    orig_nodes: &[NodeId],
    local_cap_lambdas: &FastHashMap<ValueId, Vec<ValueId>>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    for &nid in orig_nodes.iter().rev() {
        run_reverse_node(st, rcx, nid, local_cap_lambdas, cotans)?;
    }
    Ok(())
}

fn run_reverse_node(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    local_cap_lambdas: &FastHashMap<ValueId, Vec<ValueId>>,
    cotans: &mut CotanMap,
) -> Result<(), VjpError> {
    let kind = st.src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
    let span = st.src.node_span(nid).unwrap_or(Span::synthetic());
    let inputs = st.src.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = st.src.node_outputs(nid).unwrap_or(&[]).to_vec();
    match kind {
        NodeKind::Const(_) | NodeKind::Lambda { .. } | NodeKind::Return => Ok(()),
        NodeKind::PortCall { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. } => Err(VjpError::MalformedOperand {
            node: nid,
            reason: "unsupported impure or parallel node in VJP reverse pass",
        }),
        NodeKind::LoadParam { index } => {
            rev_load_param(st, rcx, nid, index, &outputs, cotans, span);
            Ok(())
        }
        NodeKind::Prim(op) => {
            let [orig_out] = st.builder.expect_n(&outputs, nid, "Prim expects 1 output");
            let fact = st
                .src
                .edge_fact(orig_out)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            let pctx = PrimVjpCtx {
                rcx,
                orig_nid: nid,
                orig_inputs: &inputs,
                orig_out,
                orig_out_fact: &fact,
                span,
            };
            emit_prim_vjp(st, &pctx, op, cotans)
        }
        NodeKind::Apply { target } => rev_apply(
            st,
            rcx,
            nid,
            target,
            &inputs,
            &outputs,
            local_cap_lambdas,
            cotans,
            span,
        ),
        NodeKind::Gamma { .. } => {
            rev_invoke_pullback(
                st,
                rcx,
                nid,
                inputs.get(1..).unwrap_or(&[]),
                &outputs,
                cotans,
                span,
            );
            Ok(())
        }
        NodeKind::ElseHandle { .. } => {
            rev_invoke_pullback(st, rcx, nid, &inputs, &outputs, cotans, span);
            Ok(())
        }
        NodeKind::Theta { .. } => {
            rev_theta(st, rcx, nid, &inputs, &outputs, cotans, span);
            Ok(())
        }
    }
}

fn rev_load_param(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    index: u32,
    outputs: &[ValueId],
    cotans: &mut CotanMap,
    span: Span,
) {
    let [orig_out] = st
        .builder
        .expect_n(outputs, nid, "LoadParam expects 1 output");
    let (cv, cty) = cotans.get_with_ty(st, orig_out, &st.orig_ty(orig_out));
    let orig_rid = st.src.nodes.get(nid).map_or(RegionId(0), |n| n.region);
    if let Some(&orig_param) = st
        .src
        .regions
        .get(orig_rid)
        .and_then(|r| r.params.get(index as usize))
    {
        cotans.add_contrib(st, rcx.rev_rid, orig_param, cv, cty, span);
    }
}
