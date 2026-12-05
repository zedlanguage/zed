//! Reverse-mode AD translators for closures (`Lambda`), direct and indirect
//! calls (`Apply`), pullback closure invocation, and capture-escape checks.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, is_differentiable_zir_type, scalar_carrier_of};
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
};

use super::VjpError;
use super::cotan::{
    CotanMap, CotanVal, cotan_type_for, materialize_cotan, packed_tuple_type, unpack_tuple_values,
};
use super::ctrl::{FwdRegionState, RegionJob, RevCtx, VjpState};
use super::ctrl_flow::{pullback_fn_type, vjp_primal_zir_type};
use super::math::{emit_math_call_vjp, emit_math_primal_call};

/// Forward pass for `Lambda`: checks escape safety for differentiable captures,
/// emitting `(a...) -> Tuple([Y_packed, pb])` where `pb` returns either
/// `dA_packed` (capture-free) or `Tuple([dA..., dCaps...])` (local diff captures).
#[expect(
    clippy::too_many_arguments,
    reason = "lambda forward emitter with capture-escape guard"
)]
pub(crate) fn fwd_lambda(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    orig_parent_rid: RegionId,
    nid: NodeId,
    body: RegionId,
    param_count: u32,
    captures: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Result<(), VjpError> {
    let [orig_out] = st.builder.expect_n(outputs, nid, "Lambda expects 1 output");
    let has_diff_cap = captures
        .iter()
        .any(|&c| is_differentiable_zir_type(&st.orig_ty(c)));
    if has_diff_cap && lambda_value_escapes_region(st.src, orig_parent_rid, orig_out) {
        return Err(VjpError::EscapingDifferentiableCapture { node: nid });
    }
    let nd = st.config.not_diff_atom();
    let m = param_count as usize;
    let (orig_params, orig_results) = st
        .src
        .regions
        .get(body)
        .map_or((&[][..], &[][..]), |r| (&r.params[..], &r.results[..]));
    let call_orig_tys: Vec<ZirType> = orig_params.iter().take(m).map(|&v| st.orig_ty(v)).collect();
    let cap_orig_tys: Vec<ZirType> = captures.iter().map(|&v| st.orig_ty(v)).collect();
    let res_orig_tys: Vec<ZirType> = orig_results.iter().map(|&v| st.orig_ty(v)).collect();

    let mut specs = Vec::with_capacity(m + captures.len());
    let mut call_vjp_tys = Vec::with_capacity(m);
    for t in &call_orig_tys {
        let vt = vjp_primal_zir_type(t, st.slice_has_kinks, nd);
        call_vjp_tys.push(vt.clone());
        specs.push(ParamSpec::typed(None, vt));
    }
    for t in &cap_orig_tys {
        specs.push(ParamSpec::typed(
            None,
            vjp_primal_zir_type(t, st.slice_has_kinks, nd),
        ));
    }
    let (dst_body, dst_params) = st.builder.create_region(RegionKind::Lambda, &specs);
    let mut pb_in_tys = call_orig_tys;
    if has_diff_cap {
        pb_in_tys.extend(cap_orig_tys);
        fwd.local_cap_lambdas.insert(orig_out, captures.to_vec());
    }
    let pb_ty = pullback_fn_type(&pb_in_tys, &res_orig_tys, st.slice_has_kinks, nd);
    let res_vjp_tys: Vec<ZirType> = res_orig_tys
        .iter()
        .map(|t| vjp_primal_zir_type(t, st.slice_has_kinks, nd))
        .collect();
    let lam_fn_ty = ZirType::Function {
        params: call_vjp_tys,
        results: vec![ZirType::Tuple(vec![packed_tuple_type(&res_vjp_tys), pb_ty])],
    };
    let dst_caps: Vec<ValueId> = captures.iter().map(|&c| fwd.primal(c)).collect();
    let dst_lam = st.builder.emit_lambda(
        fwd.dst_rid,
        dst_body,
        param_count,
        1,
        &dst_caps,
        EdgeFact::typed(lam_fn_ty),
        span,
    );
    fwd.record_primal(st, orig_out, dst_lam);
    st.worklist.push(RegionJob::FwdWithPullback {
        orig_rid: body,
        dst_rid: dst_body,
        dst_params,
        param_offset: 0,
        pack_result_tuple: true,
        pb_in_tys,
        pb_out_tys: res_orig_tys,
    });
    Ok(())
}

/// Forward pass dispatcher for `Apply` (`Direct` vs `Indirect`).
pub(crate) fn fwd_apply(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    target: ApplyTarget,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Result<(), VjpError> {
    match target {
        ApplyTarget::Direct(orig_fid) => {
            fwd_apply_direct(st, fwd, nid, orig_fid, inputs, outputs, span)
        }
        ApplyTarget::Indirect => fwd_apply_indirect(st, fwd, nid, inputs, outputs, span),
    }
}

fn fwd_apply_direct(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    orig_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Result<(), VjpError> {
    if let Some(math_op) = st.config.math.lookup_func(orig_fid) {
        let [orig_out] = st
            .builder
            .expect_n(outputs, nid, "math call expects 1 output");
        let carrier = st
            .src
            .edge_fact(orig_out)
            .and_then(|f| scalar_carrier_of(&f.ty))
            .unwrap_or(ScalarCarrier::F64);
        let primals: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
        let py = emit_math_primal_call(st, fwd.dst_rid, nid, math_op, carrier, &primals, span)?;
        fwd.record_primal(st, orig_out, py);
        return Ok(());
    }
    let nd = st.config.not_diff_atom();
    let fwd_pb_fid = st
        .fwd_pb_func_map
        .get(orig_fid)
        .copied()
        .unwrap_or(FuncId(0));
    let call_args: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
    let in_orig_tys: Vec<ZirType> = inputs.iter().map(|&v| st.orig_ty(v)).collect();
    let out_orig_tys: Vec<ZirType> = outputs.iter().map(|&v| st.orig_ty(v)).collect();
    let pb_ty = pullback_fn_type(&in_orig_tys, &out_orig_tys, st.slice_has_kinks, nd);
    emit_fwd_pb_call(
        st,
        fwd,
        nid,
        ApplyTarget::Direct(fwd_pb_fid),
        &call_args,
        outputs,
        &out_orig_tys,
        pb_ty,
        span,
    );
    Ok(())
}

fn fwd_apply_indirect(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Result<(), VjpError> {
    let (&orig_callee, arg_inputs) = inputs.split_first().unwrap_or((&ValueId(0), &[]));
    let nd = st.config.not_diff_atom();
    let mut call_args = Vec::with_capacity(inputs.len());
    call_args.push(fwd.primal(orig_callee));
    call_args.extend(arg_inputs.iter().map(|&v| fwd.primal(v)));

    let mut pb_in_tys: Vec<ZirType> = arg_inputs.iter().map(|&v| st.orig_ty(v)).collect();
    if let Some(caps) = fwd.local_cap_lambdas.get(&orig_callee) {
        pb_in_tys.extend(caps.iter().map(|&c| st.orig_ty(c)));
    }
    let out_orig_tys: Vec<ZirType> = outputs.iter().map(|&v| st.orig_ty(v)).collect();
    let pb_ty = pullback_fn_type(&pb_in_tys, &out_orig_tys, st.slice_has_kinks, nd);
    emit_fwd_pb_call(
        st,
        fwd,
        nid,
        ApplyTarget::Indirect,
        &call_args,
        outputs,
        &out_orig_tys,
        pb_ty,
        span,
    );
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits packed (Y_packed, pb) call for both Direct and Indirect VJP targets"
)]
fn emit_fwd_pb_call(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    target: ApplyTarget,
    call_args: &[ValueId],
    outputs: &[ValueId],
    out_orig_tys: &[ZirType],
    pb_ty: ZirType,
    span: Span,
) {
    let nd = st.config.not_diff_atom();
    let out_vjp_tys: Vec<ZirType> = out_orig_tys
        .iter()
        .map(|t| vjp_primal_zir_type(t, st.slice_has_kinks, nd))
        .collect();
    let pair_ty = ZirType::Tuple(vec![packed_tuple_type(&out_vjp_tys), pb_ty.clone()]);
    let call_outs = st.builder.emit_apply(
        fwd.dst_rid,
        target,
        call_args,
        &[EdgeFact::typed(pair_ty)],
        span,
    );
    let [pair] = st.builder.expect_n(&call_outs, nid, "VJP call pair tuple");
    let y_packed = st.builder.emit_prim_ty(
        fwd.dst_rid,
        PrimOp::TupleGet(0),
        &[pair],
        packed_tuple_type(&out_vjp_tys),
        span,
    );
    let pb_val = st
        .builder
        .emit_prim_ty(fwd.dst_rid, PrimOp::TupleGet(1), &[pair], pb_ty, span);
    let unpacked = unpack_tuple_values(&mut st.builder, fwd.dst_rid, y_packed, &out_vjp_tys, span);
    for (&ov, &pv) in outputs.iter().zip(unpacked.iter()) {
        fwd.record_primal(st, ov, pv);
    }
    fwd.node_pullbacks.insert(nid, pb_val);
}

/// Reverse pass for `Gamma`, `ElseHandle`, and non-math `Apply`: invokes `pb(bar_outs...)`.
pub(crate) fn rev_invoke_pullback(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    orig_in_targets: &[ValueId],
    orig_outputs: &[ValueId],
    cotans: &mut CotanMap,
    span: Span,
) {
    let pb_val = rcx.pullback(nid);
    let nd = st.config.not_diff_atom();
    let mut pb_args = Vec::with_capacity(1 + orig_outputs.len());
    pb_args.push(pb_val);
    for &ov in orig_outputs {
        let expected_ty = cotan_type_for(&st.orig_ty(ov), st.slice_has_kinks, nd);
        let (cv, _) = cotans.get(ov);
        pb_args.push(materialize_cotan(
            &mut st.builder,
            rcx.rev_rid,
            cv,
            &expected_ty,
            span,
        ));
    }
    let in_ctys: Vec<ZirType> = orig_in_targets
        .iter()
        .map(|&v| cotan_type_for(&st.orig_ty(v), st.slice_has_kinks, nd))
        .collect();
    let ret_ty = packed_tuple_type(&in_ctys);
    let outs = st.builder.emit_apply(
        rcx.rev_rid,
        ApplyTarget::Indirect,
        &pb_args,
        &[EdgeFact::typed(ret_ty)],
        span,
    );
    let [packed] = st
        .builder
        .expect_n(&outs, nid, "pullback indirect apply output");
    let unpacked = unpack_tuple_values(&mut st.builder, rcx.rev_rid, packed, &in_ctys, span);
    for ((&orig_v, &dv), cty) in orig_in_targets.iter().zip(unpacked.iter()).zip(in_ctys) {
        cotans.add_contrib(st, rcx.rev_rid, orig_v, CotanVal::Val(dv), cty, span);
    }
}

/// Reverse pass dispatcher for `Apply` (`Direct` math vs pullback-invoking `Direct`/`Indirect`).
#[expect(clippy::too_many_arguments, reason = "apply reverse dispatcher")]
pub(crate) fn rev_apply(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    target: ApplyTarget,
    inputs: &[ValueId],
    outputs: &[ValueId],
    local_cap_lambdas: &FastHashMap<ValueId, Vec<ValueId>>,
    cotans: &mut CotanMap,
    span: Span,
) -> Result<(), VjpError> {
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
                return emit_math_call_vjp(
                    st, rcx, nid, math_op, carrier, inputs, orig_out, cotans, span,
                );
            }
            rev_invoke_pullback(st, rcx, nid, inputs, outputs, cotans, span);
            Ok(())
        }
        ApplyTarget::Indirect => {
            let (&orig_callee, arg_inputs) = inputs.split_first().unwrap_or((&ValueId(0), &[]));
            let mut targets = arg_inputs.to_vec();
            if let Some(caps) = local_cap_lambdas.get(&orig_callee) {
                targets.extend_from_slice(caps);
            }
            rev_invoke_pullback(st, rcx, nid, &targets, outputs, cotans, span);
            Ok(())
        }
    }
}

/// Returns `true` iff `lam_val` escapes `rid` (returned, stored, passed as an
/// argument, captured by another closure, or used inside any nested region).
fn lambda_value_escapes_region(src: &ZirModule, rid: RegionId, lam_val: ValueId) -> bool {
    let Some(reg) = src.regions.get(rid) else {
        return true;
    };
    if reg.results.contains(&lam_val) {
        return true;
    }
    let mut visited: FastHashSet<RegionId> = FastHashSet::default();
    let mut stack = vec![rid];
    while let Some(cur_rid) = stack.pop() {
        if !visited.insert(cur_rid) {
            continue;
        }
        let Some(cur_reg) = src.regions.get(cur_rid) else {
            continue;
        };
        if cur_rid != rid && cur_reg.results.contains(&lam_val) {
            return true;
        }
        for &nid in &cur_reg.nodes {
            let ins = src.node_inputs(nid).unwrap_or(&[]);
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if cur_rid == rid
                && matches!(
                    kind,
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect
                    }
                )
            {
                if ins.iter().skip(1).any(|&v| v == lam_val) {
                    return true;
                }
            } else if ins.contains(&lam_val) {
                return true;
            }
            push_child_regions(src, kind, &mut stack);
        }
    }
    false
}

fn push_child_regions(src: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches } => {
            stack.extend(src.gamma_branches(branches).unwrap_or(&[]).iter().copied());
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in src.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}
