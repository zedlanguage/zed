//! Verbatim primal region cloner (using per-region local value maps), direct
//! helper callee discovery, gradient scalar-return validation, and purity guards.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;

use crate::ad_jvp::carrier::{ScalarCarrier, scalar_carrier_of};
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, Purity, ZirType};
use crate::ir::{
    ApplyTarget, ConstVal, ElseArm, FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId,
    ZirModule,
};

use super::ctrl::{RegionJob, VjpState};
use super::math::emit_math_primal_call;
use super::{JvpMathOp, VjpConfig, VjpError};

/// Returns `(params, nodes, results)` cloned out of `src.regions[rid]`.
pub(crate) fn region_parts(
    src: &ZirModule,
    rid: RegionId,
) -> (Vec<ValueId>, Vec<NodeId>, Vec<ValueId>) {
    src.regions.get(rid).map_or_else(Default::default, |r| {
        (r.params.clone(), r.nodes.clone(), r.results.clone())
    })
}

/// Validates that every target gradient function returns a single continuous scalar.
pub(crate) fn validate_gradient_returns(
    src: &ZirModule,
    root: Option<FuncId>,
    target_funcs: &[FuncId],
    config: &VjpConfig,
) -> Result<(), VjpError> {
    let check_list: Vec<FuncId> = if let Some(r) = root.or(src.entry) {
        vec![r]
    } else {
        target_funcs
            .iter()
            .copied()
            .filter(|&f| config.math.lookup_func(f).is_none())
            .collect()
    };
    for fid in check_list {
        let Some(body) = src.funcs.get(fid).and_then(|f| src.regions.get(f.body)) else {
            continue;
        };
        let ret_ty = match body.results.as_slice() {
            [single] => src
                .edge_fact(*single)
                .map_or(ZirType::Unknown, |f| f.ty.clone()),
            [] => ZirType::Unit,
            many => ZirType::Tuple(
                many.iter()
                    .map(|&v| src.edge_fact(v).map_or(ZirType::Unknown, |f| f.ty.clone()))
                    .collect(),
            ),
        };
        if scalar_carrier_of(&ret_ty).is_none() {
            return Err(VjpError::NonScalarGradientReturn {
                func: fid,
                ty: ret_ty,
            });
        }
    }
    Ok(())
}

/// Rejects any node whose output fact is non-`Pure`.
pub(crate) fn check_node_purity(src: &ZirModule, nid: NodeId) -> Result<(), VjpError> {
    for &ov in src.node_outputs(nid).unwrap_or(&[]) {
        if let Some(fact) = src.edge_fact(ov)
            && fact.purity != Purity::Pure
        {
            return Err(VjpError::ImpureNode {
                node: nid,
                purity: fact.purity,
            });
        }
    }
    Ok(())
}

/// Iteratively collects all non-math user [`FuncId`]s directly called from `target_funcs`.
pub(crate) fn collect_direct_helper_callees(
    src: &ZirModule,
    target_funcs: &[FuncId],
    config: &VjpConfig,
) -> Vec<FuncId> {
    let mut visited_regs: FastHashSet<RegionId> = FastHashSet::default();
    let mut stack: Vec<RegionId> = target_funcs
        .iter()
        .filter_map(|&f| src.funcs.get(f).map(|d| d.body))
        .collect();
    let mut callees: FastHashSet<FuncId> = FastHashSet::default();
    while let Some(rid) = stack.pop() {
        if !visited_regs.insert(rid) {
            continue;
        }
        let Some(reg) = src.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } if config.math.lookup_func(fid).is_none() => {
                    callees.insert(fid);
                }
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
    }
    let mut sorted: Vec<FuncId> = callees.into_iter().collect();
    sorted.sort();
    sorted
}

/// Clones `orig_rid` verbatim into `dst_rid` inheriting outer lexical value mappings.
pub(crate) fn clone_region_verbatim(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: &[ValueId],
    mut val_map: FastHashMap<ValueId, ValueId>,
) -> Result<(), VjpError> {
    let (orig_params, orig_nodes, orig_results) = region_parts(st.src, orig_rid);
    for (&op, &dp) in orig_params.iter().zip(dst_params.iter()) {
        val_map.insert(op, dp);
    }
    let mut had_ret = false;
    let mut ret_span = Span::synthetic();
    for nid in orig_nodes {
        let kind = st.src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        let span = st.src.node_span(nid).unwrap_or(Span::synthetic());
        if matches!(kind, NodeKind::Return) {
            had_ret = true;
            ret_span = span;
            continue;
        }
        clone_node_verbatim(st, dst_rid, nid, kind, &mut val_map, span)?;
    }
    let dst_res: Vec<ValueId> = orig_results
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or(ValueId(0)))
        .collect();
    st.builder.set_region_results(dst_rid, &dst_res);
    if had_ret {
        st.builder.emit_return(dst_rid, &dst_res, ret_span);
    }
    Ok(())
}

/// Clones one pure ZIR node verbatim into `dst_rid` using `val_map`.
pub(crate) fn clone_node_verbatim(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    span: Span,
) -> Result<(), VjpError> {
    let orig_in = st.src.node_inputs(nid).unwrap_or(&[]).to_vec();
    let orig_out = st.src.node_outputs(nid).unwrap_or(&[]).to_vec();
    let mapped_in: Vec<ValueId> = orig_in
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or(ValueId(0)))
        .collect();
    let out_facts: Vec<EdgeFact> = orig_out
        .iter()
        .map(|&v| {
            st.src
                .edge_fact(v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown)
        })
        .collect();
    let first = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
    let dst_outs = match kind {
        NodeKind::Const(cid) => {
            let cv = st.src.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            vec![st.builder.emit_const(dst_rid, cv, first, span)]
        }
        NodeKind::Prim(op) => vec![st.builder.emit_prim(dst_rid, op, &mapped_in, first, span)],
        NodeKind::LoadParam { index } => {
            let mapped = st
                .src
                .nodes
                .get(nid)
                .and_then(|n| st.src.regions.get(n.region))
                .and_then(|r| r.params.get(index as usize))
                .and_then(|orig_param| val_map.get(orig_param).copied())
                .ok_or(VjpError::MalformedOperand {
                    node: nid,
                    reason: "unmapped LoadParam in VJP verbatim clone",
                })?;
            vec![mapped]
        }
        NodeKind::Apply { target } => {
            clone_apply_verbatim(st, dst_rid, nid, target, &mapped_in, &out_facts, span)?
        }
        _ => clone_ctrl_verbatim(
            st, dst_rid, kind, &mapped_in, &out_facts, first, val_map, span,
        ),
    };
    for (&ov, &dv) in orig_out.iter().zip(dst_outs.iter()) {
        val_map.insert(ov, dv);
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "verbatim compound cloner forwards parent lexical map into child regions"
)]
fn clone_ctrl_verbatim(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    first: EdgeFact,
    val_map: &FastHashMap<ValueId, ValueId>,
    span: Span,
) -> Vec<ValueId> {
    match kind {
        NodeKind::Gamma { branches } => {
            let orig_brs = st.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let (&sel, fwd) = mapped_in.split_first().unwrap_or((&ValueId(0), &[]));
            let dst_brs: Vec<RegionId> = orig_brs
                .into_iter()
                .map(|b| alloc_verbatim_child(st, b, val_map))
                .collect();
            st.builder
                .emit_gamma(dst_rid, sel, fwd, &dst_brs, out_facts, span)
        }
        NodeKind::Theta { body } => {
            let dst_b = alloc_verbatim_child(st, body, val_map);
            st.builder
                .emit_theta(dst_rid, dst_b, mapped_in, out_facts, span)
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let dst_b = alloc_verbatim_child(st, body, val_map);
            vec![st.builder.emit_lambda(
                dst_rid,
                dst_b,
                param_count,
                result_count,
                mapped_in,
                first,
                span,
            )]
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let orig_arms = st.src.else_arms(arms).unwrap_or(&[]).to_vec();
            let dst_body = alloc_verbatim_child(st, body, val_map);
            let dst_arms: Vec<ElseArm> = orig_arms
                .into_iter()
                .map(|a| ElseArm {
                    atom: a.atom,
                    handler: alloc_verbatim_child(st, a.handler, val_map),
                })
                .collect();
            let dst_def = default_arm.map(|d| alloc_verbatim_child(st, d, val_map));
            st.builder.emit_else_handle(
                dst_rid, dst_body, &dst_arms, dst_def, mapped_in, out_facts, span,
            )
        }
        _ => Vec::new(),
    }
}

fn clone_apply_verbatim(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    nid: NodeId,
    target: ApplyTarget,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
) -> Result<Vec<ValueId>, VjpError> {
    match target {
        ApplyTarget::Direct(fid) => {
            if let Some(op @ (JvpMathOp::Min | JvpMathOp::Max)) = st.config.math.lookup_func(fid) {
                let carrier = out_facts
                    .first()
                    .and_then(|f| scalar_carrier_of(&f.ty))
                    .unwrap_or(ScalarCarrier::F64);
                return Ok(vec![emit_math_primal_call(
                    st, dst_rid, nid, op, carrier, mapped_in, span,
                )?]);
            }
            let target_fid =
                st.primal_func_map
                    .get(&fid)
                    .copied()
                    .ok_or(VjpError::MalformedOperand {
                        node: nid,
                        reason: "primal helper calls non-cloned function",
                    })?;
            Ok(st.builder.emit_apply(
                dst_rid,
                ApplyTarget::Direct(target_fid),
                mapped_in,
                out_facts,
                span,
            ))
        }
        ApplyTarget::Indirect => {
            Ok(st
                .builder
                .emit_apply(dst_rid, ApplyTarget::Indirect, mapped_in, out_facts, span))
        }
    }
}

fn alloc_verbatim_child(
    st: &mut VjpState<'_>,
    orig_rid: RegionId,
    parent_map: &FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let orig_reg = st.src.regions.get(orig_rid);
    let kind = orig_reg.map_or(RegionKind::Function, |r| r.kind);
    let orig_params = orig_reg.map(|r| r.params.clone()).unwrap_or_default();
    let specs: Vec<ParamSpec> = orig_params
        .iter()
        .map(|&pv| {
            ParamSpec::new(
                st.src
                    .edge_fact(pv)
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown),
            )
        })
        .collect();
    let (dst_rid, dst_params) = st.builder.create_region(kind, &specs);
    st.worklist.push(RegionJob::Verbatim {
        orig_rid,
        dst_rid,
        dst_params,
        parent_map: parent_map.clone(),
    });
    dst_rid
}
