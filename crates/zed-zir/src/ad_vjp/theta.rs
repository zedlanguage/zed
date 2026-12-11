//! Reverse-mode `Theta` loop dispatcher and [`VjpTapePolicy::LinearTape`]
//! lowering (pure-data persistent `Array(state_ty)` tape + direct `step_vjp`
//! helper, `O(T)` time & space, zero per-iteration closures, composable with
//! `ad_jvp` for higher-order `hvp`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_num::Int;
use zed_span::Span;

use crate::ad_jvp::carrier::is_differentiable_zir_type;
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule,
};

use super::cotan::{
    CotanMap, CotanVal, cotan_type_for, materialize_cotan, pack_tuple_values, packed_tuple_type,
    unpack_tuple_values,
};
use super::ctrl::{FwdRegionState, RegionJob, RevCtx, ThetaJob, ThetaRevInfo, VjpState};
use super::ctrl_clone::region_parts;
use super::ctrl_flow::vjp_primal_zir_type;
use super::ctrl_region::run_forward_nodes;
use super::theta_ckpt::{alloc_theta_vjp_helper, fwd_theta_checkpointed};
use super::theta_ckpt_rev::rev_theta_checkpointed;
use super::theta_step::region_needs_vjp_fn_types;
use super::{VjpError, VjpTapePolicy};

/// Returns `true` iff any target function contains a discrete-only `Theta` loop
/// (which may lower via `RegionJob::Verbatim` and invoke primal helper clones).
pub(crate) fn has_discrete_theta(src: &ZirModule, target_funcs: &[FuncId]) -> bool {
    let mut visited: FastHashSet<RegionId> = FastHashSet::default();
    let mut stack: Vec<RegionId> = target_funcs
        .iter()
        .filter_map(|&f| src.funcs.get(f).map(|d| d.body))
        .collect();
    while let Some(rid) = stack.pop() {
        if !visited.insert(rid) {
            continue;
        }
        let Some(reg) = src.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let kind = src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            match kind {
                NodeKind::Theta { body } => {
                    let ins = src.node_inputs(nid).unwrap_or(&[]);
                    let any_diff = ins.iter().any(|&v| {
                        src.edge_fact(v)
                            .is_some_and(|f| is_differentiable_zir_type(&f.ty))
                    });
                    if !any_diff {
                        return true;
                    }
                    stack.push(body);
                }
                NodeKind::Gamma { branches } => {
                    stack.extend(src.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                }
                NodeKind::Lambda { body, .. } => stack.push(body),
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
    }
    false
}

/// Forward pass for `Theta`: skips tape on discrete-only loops, otherwise
/// dispatches to linear pure-data tape or bounded-slot Revolve checkpointing.
pub(crate) fn fwd_theta(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    orig_body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let any_diff = inputs
        .iter()
        .any(|&v| is_differentiable_zir_type(&st.orig_ty(v)));
    if !any_diff {
        fwd_theta_discrete(st, fwd, nid, orig_body, inputs, outputs, span);
        return;
    }
    match st.config.tape_policy {
        VjpTapePolicy::LinearTape => {
            fwd_theta_linear(st, fwd, nid, orig_body, inputs, outputs, span);
        }
        VjpTapePolicy::Checkpointed {
            max_slots,
            step_hint,
        } => {
            fwd_theta_checkpointed(
                st, fwd, nid, orig_body, inputs, outputs, max_slots, step_hint, span,
            );
        }
    }
}

/// Reverse pass for `Theta`: unwinds either linear state tape or Revolve checkpoints.
pub(crate) fn rev_theta(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    cotans: &mut CotanMap,
    span: Span,
) {
    let Some(info) = st.theta_infos.get(&nid).cloned() else {
        return;
    };
    match info {
        ThetaRevInfo::Discrete => {}
        ThetaRevInfo::Linear {
            state_ty,
            step_vjp_fid,
        } => {
            let tape = rcx.pullback(nid);
            rev_theta_linear(
                st,
                rcx,
                nid,
                inputs,
                outputs,
                tape,
                &state_ty,
                step_vjp_fid,
                cotans,
                span,
            );
        }
        ThetaRevInfo::Checkpointed {
            max_slots,
            state_ty,
            step_primal_fid,
            step_vjp_fid,
        } => {
            let bundle = rcx.pullback(nid);
            rev_theta_checkpointed(
                st,
                rcx,
                nid,
                inputs,
                outputs,
                bundle,
                max_slots,
                &state_ty,
                step_primal_fid,
                step_vjp_fid,
                cotans,
                span,
            );
        }
    }
}

fn fwd_theta_discrete(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    orig_body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let state_orig_tys: Vec<ZirType> = inputs.iter().map(|&v| st.orig_ty(v)).collect();
    let use_fwd = region_needs_vjp_fn_types(st.src, orig_body, &state_orig_tys);
    let nd = st.config.not_diff_atom();
    let specs: Vec<ParamSpec> = inputs
        .iter()
        .map(|&v| {
            let mut fact = st
                .src
                .edge_fact(v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            if use_fwd {
                fact.ty = vjp_primal_zir_type(&fact.ty, st.slice_has_kinks, nd);
            }
            ParamSpec::new(fact)
        })
        .collect();
    let (dst_body, body_params) = st.builder.create_region(RegionKind::ThetaBody, &specs);
    if use_fwd {
        st.worklist.push(RegionJob::Theta(ThetaJob::DiscreteFwd {
            orig_rid: orig_body,
            dst_rid: dst_body,
            dst_params: body_params,
        }));
    } else {
        st.worklist.push(RegionJob::Verbatim {
            orig_rid: orig_body,
            dst_rid: dst_body,
            dst_params: body_params,
            parent_map: zed_hash::FastHashMap::default(),
        });
    }
    let inits: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
    let out_facts: Vec<EdgeFact> = outputs
        .iter()
        .map(|&v| {
            let mut fact = st
                .src
                .edge_fact(v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            if use_fwd {
                fact.ty = vjp_primal_zir_type(&fact.ty, st.slice_has_kinks, nd);
            }
            fact
        })
        .collect();
    let outs = st
        .builder
        .emit_theta(fwd.dst_rid, dst_body, &inits, &out_facts, span);
    for (&ov, &pv) in outputs.iter().zip(outs.iter()) {
        fwd.record_primal(st, ov, pv);
    }
    st.theta_infos.insert(nid, ThetaRevInfo::Discrete);
}

/// Translates a discrete `Theta` body containing VJP-typed closures/indirect calls.
pub(crate) fn translate_theta_discrete_fwd(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: &[ValueId],
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    let mut fwd = FwdRegionState::new(dst_rid);
    for (&op, &dp) in orig_params.iter().zip(dst_params.iter()) {
        fwd.record_primal(st, op, dp);
    }
    let _ = run_forward_nodes(st, orig_rid, &orig_nodes, &mut fwd)?;
    let res: Vec<ValueId> = orig_results.iter().map(|&v| fwd.primal(v)).collect();
    st.builder.set_region_results(dst_rid, &res);
    Ok(())
}

fn fwd_theta_linear(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    orig_body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) {
    let nd = st.config.not_diff_atom();
    let state_orig_tys: Vec<ZirType> = inputs.iter().map(|&v| st.orig_ty(v)).collect();
    let state_vjp_tys: Vec<ZirType> = state_orig_tys
        .iter()
        .map(|t| vjp_primal_zir_type(t, st.slice_has_kinks, nd))
        .collect();
    let state_ty = packed_tuple_type(&state_vjp_tys);
    let tape_ty = ZirType::Array(Box::new(state_ty.clone()));
    let step_vjp_fid = alloc_theta_vjp_helper(
        st,
        orig_body,
        &state_orig_tys,
        &state_vjp_tys,
        &state_ty,
        span,
    );

    let mut specs: Vec<ParamSpec> = state_vjp_tys
        .iter()
        .map(|t| ParamSpec::typed(None, t.clone()))
        .collect();
    specs.push(ParamSpec::typed(None, tape_ty.clone()));
    let (dst_body, body_params) = st.builder.create_region(RegionKind::ThetaBody, &specs);
    st.worklist.push(RegionJob::Theta(ThetaJob::LinearBody {
        orig_rid: orig_body,
        dst_rid: dst_body,
        dst_params: body_params,
        state_vjp_tys: state_vjp_tys.clone(),
    }));

    let init_tape =
        st.builder
            .emit_prim_ty(fwd.dst_rid, PrimOp::ArrayMake, &[], tape_ty.clone(), span);
    let mut inits: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
    inits.push(init_tape);
    let mut out_facts: Vec<EdgeFact> = state_vjp_tys.into_iter().map(EdgeFact::typed).collect();
    out_facts.push(EdgeFact::typed(tape_ty));
    let outs = st
        .builder
        .emit_theta(fwd.dst_rid, dst_body, &inits, &out_facts, span);

    let k = outputs.len();
    for (&ov, &pv) in outputs.iter().zip(outs.iter().take(k)) {
        fwd.record_primal(st, ov, pv);
    }
    if let Some(&tape_out) = outs.get(k) {
        fwd.node_pullbacks.insert(nid, tape_out);
    }
    st.theta_infos.insert(
        nid,
        ThetaRevInfo::Linear {
            state_ty,
            step_vjp_fid,
        },
    );
    st.stats.theta_loops_linear += 1;
}

/// Translates a linear-tape `Theta` body pushing packed step input state `s_t` onto `tape`.
pub(crate) fn translate_theta_linear_body(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: &[ValueId],
    state_vjp_tys: &[ZirType],
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    let k = state_vjp_tys.len();
    let mut fwd = FwdRegionState::new(dst_rid);
    for (&op, &dp) in orig_params.iter().zip(dst_params.iter().take(k)) {
        fwd.record_primal(st, op, dp);
    }
    let ret_span = run_forward_nodes(st, orig_rid, &orig_nodes, &mut fwd)?;
    let Some((&pred_orig, carried_orig)) = orig_results.split_first() else {
        return Err(VjpError::MalformedOperand {
            node: NodeId(0),
            reason: "Theta body missing continue predicate",
        });
    };
    let (s_in, state_ty) = pack_tuple_values(
        &mut st.builder,
        dst_rid,
        &dst_params[..k],
        state_vjp_tys,
        ret_span,
    );
    let tape_ty = ZirType::Array(Box::new(state_ty));
    let next_tape = st.builder.emit_prim_ty(
        dst_rid,
        PrimOp::ArrayPush,
        &[dst_params[k], s_in],
        tape_ty,
        ret_span,
    );
    let mut res = Vec::with_capacity(k + 2);
    res.push(fwd.primal(pred_orig));
    for &cv in carried_orig {
        res.push(fwd.primal(cv));
    }
    res.push(next_tape);
    st.builder.set_region_results(dst_rid, &res);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "linear theta reverse loop emitter"
)]
fn rev_theta_linear(
    st: &mut VjpState<'_>,
    rcx: &RevCtx,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    tape_in: ValueId,
    state_ty: &ZirType,
    step_vjp_fid: FuncId,
    cotans: &mut CotanMap,
    span: Span,
) {
    let nd = st.config.not_diff_atom();
    let state_ctys: Vec<ZirType> = inputs
        .iter()
        .map(|&v| cotan_type_for(&st.orig_ty(v), st.slice_has_kinks, nd))
        .collect();
    let bar_ty = packed_tuple_type(&state_ctys);
    let tape_ty = ZirType::Array(Box::new(state_ty.clone()));
    let mut init_bar_vals = Vec::with_capacity(outputs.len());
    for (&ov, cty) in outputs.iter().zip(state_ctys.iter()) {
        let (cv, _) = cotans.get(ov);
        init_bar_vals.push(materialize_cotan(
            &mut st.builder,
            rcx.rev_rid,
            cv,
            cty,
            span,
        ));
    }
    let (bar0, _) = pack_tuple_values(
        &mut st.builder,
        rcx.rev_rid,
        &init_bar_vals,
        &state_ctys,
        span,
    );
    let rb = build_linear_rev_body(st, nid, state_ty, &bar_ty, &tape_ty, step_vjp_fid, span);
    let rev_outs = st.builder.emit_theta(
        rcx.rev_rid,
        rb,
        &[bar0, tape_in],
        &[EdgeFact::typed(bar_ty), EdgeFact::typed(tape_ty)],
        span,
    );
    let unpacked =
        unpack_tuple_values(&mut st.builder, rcx.rev_rid, rev_outs[0], &state_ctys, span);
    for ((&orig_in, &bar_v), cty) in inputs.iter().zip(unpacked.iter()).zip(state_ctys) {
        cotans.add_contrib(st, rcx.rev_rid, orig_in, CotanVal::Val(bar_v), cty, span);
    }
}

fn build_linear_rev_body(
    st: &mut VjpState<'_>,
    nid: NodeId,
    state_ty: &ZirType,
    bar_ty: &ZirType,
    tape_ty: &ZirType,
    step_vjp_fid: FuncId,
    span: Span,
) -> RegionId {
    let specs = [
        ParamSpec::typed(None, bar_ty.clone()),
        ParamSpec::typed(None, tape_ty.clone()),
    ];
    let (rb, rbp) = st.builder.create_region(RegionKind::ThetaBody, &specs);
    let pop_ty = ZirType::Tuple(vec![tape_ty.clone(), state_ty.clone()]);
    let popped = st
        .builder
        .emit_prim_ty(rb, PrimOp::ArrayPop, &[rbp[1]], pop_ty, span);
    let tape_prev =
        st.builder
            .emit_prim_ty(rb, PrimOp::TupleGet(0), &[popped], tape_ty.clone(), span);
    let s_t = st
        .builder
        .emit_prim_ty(rb, PrimOp::TupleGet(1), &[popped], state_ty.clone(), span);
    let outs = st.builder.emit_apply(
        rb,
        ApplyTarget::Direct(step_vjp_fid),
        &[s_t, rbp[0]],
        &[EdgeFact::typed(bar_ty.clone())],
        span,
    );
    let [next_bar] = st
        .builder
        .expect_n(&outs, nid, "theta linear step_vjp output");
    let rem_len = st
        .builder
        .emit_prim_ty(rb, PrimOp::ArrayLen, &[tape_prev], ZirType::Int, span);
    let z0 = st
        .builder
        .emit_const_ty(rb, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let cont = st
        .builder
        .emit_prim_ty(rb, PrimOp::Gt, &[rem_len, z0], ZirType::Bool, span);
    st.builder
        .set_region_results(rb, &[cont, next_bar, tape_prev]);
    rb
}
