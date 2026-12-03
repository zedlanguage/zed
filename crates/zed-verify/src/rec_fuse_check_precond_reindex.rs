//! Independent precondition verifier for [`super::ContainerFuseSubKind::ReindexMapFold`]
//! including the normative Entry-10 `is_affine` non-affine XOR swizzle guard
//! (`design/05-03 §4.3(2)`).

use zed_ds::Id;
use zed_zir::rc_liveness::ModuleLiveness;
use zed_zir::{
    FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType,
};

use super::precond::{
    EffectKind, PrecondCtx, classify_region_effect, region_has_metadata, region_uses_val_except,
};
use super::precond_rec::err_witness;
use super::precond_stream::{extract_array_fold_theta, match_gt_zero_node};
use super::{RecFuseCheckError, RecFuseWitness};

/// Verified plan for [`super::ContainerFuseSubKind::ReindexMapFold`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ReindexMapPlan {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) reindex_node: NodeId,
    pub(crate) drop_key_fn_node: Option<NodeId>,
    pub(crate) map_vals_node: NodeId,
    pub(crate) src_map_val: ValueId,
}

/// Verifies all soundness preconditions for `ReindexMapFold`.
pub(crate) fn verify_reindex_map_precond(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    step_index: usize,
) -> Result<ReindexMapPlan, RecFuseCheckError> {
    let RecFuseWitness::RecContainerFuse {
        caller_func,
        caller_region,
        producer_node,
        consumer_node,
        intermediate_value,
        aux_node: Some(fold_node),
        is_affine_layout,
        uses_linear_stride,
        deforested_allocs,
        ..
    } = witness
    else {
        return Err(err_witness(step_index, "invalid ReindexMapFold witness"));
    };
    if deforested_allocs == 0
        || ctx.module.funcs.get(caller_func).map(|f| f.body) != Some(caller_region)
    {
        return Err(err_witness(
            step_index,
            "invalid ReindexMapFold allocs or caller region",
        ));
    }
    let (src_map_val, key_fn_val) = verify_bijection_and_affine_guard(
        ctx.module,
        caller_region,
        producer_node,
        consumer_node,
        intermediate_value,
        is_affine_layout,
        uses_linear_stride,
        ctx.use_counts,
        step_index,
    )?;
    let (kf_node, kf_body) = verify_src_map_and_key_fn(
        ctx.module,
        ctx.func_impure,
        producer_node,
        src_map_val,
        key_fn_val,
        step_index,
    )?;
    let vals_out = ctx.module.node_outputs(consumer_node).unwrap_or(&[])[0];
    if !verify_commutative_int_fold_consumer(
        ctx.module,
        ctx.liveness,
        caller_region,
        vals_out,
        fold_node,
        ctx.use_counts,
    ) {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "MapValues output must feed only a commutative exact-Int reduction",
        });
    }
    let drop_key_fn_node = (ctx.use_counts[key_fn_val.index()] == 1
        && ctx.module.nodes.as_slice()[(kf_node).index()].region == caller_region
        && !region_has_metadata(ctx.module, kf_body, ctx.remap_nodes, ctx.keypath_regions)
        && !ctx.remap_nodes[kf_node.index()])
    .then_some(kf_node);
    Ok(ReindexMapPlan {
        caller_func,
        caller_region,
        reindex_node: producer_node,
        drop_key_fn_node,
        map_vals_node: consumer_node,
        src_map_val,
    })
}

fn verify_src_map_and_key_fn(
    module: &ZirModule,
    func_impure: &[bool],
    producer_node: NodeId,
    src_map_val: ValueId,
    key_fn_val: ValueId,
    step_index: usize,
) -> Result<(NodeId, RegionId), RecFuseCheckError> {
    if !matches!(
        module.edge_fact(src_map_val).map(|ef| &ef.ty),
        Some(ZirType::Map(_, v)) if **v == ZirType::Int
    ) {
        return Err(err_witness(
            step_index,
            "ReindexMapFold requires Map(_, Int) source",
        ));
    }
    let (kf_node, kf_body, param_count, result_count) =
        match module.values.as_slice()[(key_fn_val).index()].origin {
            ValueOrigin::NodeOutput { node, index: 0 } => {
                match module.nodes.as_slice()[(node).index()].kind {
                    NodeKind::Lambda {
                        body,
                        param_count,
                        result_count,
                    } => (node, body, param_count, result_count),
                    _ => {
                        return Err(RecFuseCheckError::ImpureReorderForbidden {
                            step_index,
                            node: producer_node,
                        });
                    }
                }
            }
            _ => {
                return Err(RecFuseCheckError::ImpureReorderForbidden {
                    step_index,
                    node: producer_node,
                });
            }
        };
    let kf_eff = classify_region_effect(module, func_impure, kf_body, None, &[])
        .map_err(|node| RecFuseCheckError::ImpureReorderForbidden { step_index, node })?;
    if !matches!(param_count, 1 | 2) || result_count != 1 || kf_eff != EffectKind::TotalPure {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "Reindex key_fn must be TotalPure with arity 1 or 2 and 1 result",
        });
    }
    Ok((kf_node, kf_body))
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies Reindex/MapValues wiring, single-use intermediate, bijective cert, and Entry-10 is_affine guard"
)]
fn verify_bijection_and_affine_guard(
    module: &ZirModule,
    caller_region: RegionId,
    producer_node: NodeId,
    consumer_node: NodeId,
    intermediate_value: ValueId,
    is_affine_layout: bool,
    uses_linear_stride: bool,
    use_counts: &[u32],
    step_index: usize,
) -> Result<(ValueId, ValueId), RecFuseCheckError> {
    let nodes_ok = match (
        module.nodes.get(producer_node),
        module.nodes.get(consumer_node),
    ) {
        (Some(p), Some(c)) => {
            p.region == caller_region
                && c.region == caller_region
                && p.kind == NodeKind::Prim(PrimOp::Reindex)
                && c.kind == NodeKind::Prim(PrimOp::MapValues)
        }
        _ => false,
    };
    let info = module.remaps.iter().find(|r| r.node == producer_node);
    let cert_ok = info.is_some_and(|i| {
        matches!(
            i.op,
            ZirRemapOp::Reindex {
                has_val_fn: false,
                ..
            }
        ) && i.is_layout_bijection()
            && i.cert
                .as_ref()
                .is_some_and(ZirInjectivityCert::verify_structure)
    });
    let p_ins = module.node_inputs(producer_node).unwrap_or(&[]);
    let wiring_ok = p_ins.len() == 2
        && module.node_outputs(producer_node) == Some(&[intermediate_value])
        && module.node_inputs(consumer_node) == Some(&[intermediate_value]);
    if !nodes_ok || !cert_ok || !wiring_ok {
        return Err(err_witness(
            step_index,
            "invalid Reindex -> MapValues wiring or injectivity cert",
        ));
    }
    let actual_affine = info.is_some_and(zed_zir::NodeRemapInfo::is_affine_layout_bijection);
    if (uses_linear_stride && !actual_affine) || is_affine_layout != actual_affine {
        return Err(RecFuseCheckError::NonAffineSwizzleStride {
            step_index,
            node: producer_node,
        });
    }
    if use_counts.get(intermediate_value.index()).copied() != Some(1) {
        return Err(RecFuseCheckError::IntermediateEscapes {
            step_index,
            value: intermediate_value,
        });
    }
    Ok((p_ins[0], p_ins[1]))
}

fn verify_commutative_int_fold_consumer(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    caller_region: RegionId,
    vals_out: ValueId,
    fold_gamma: NodeId,
    use_counts: &[u32],
) -> bool {
    let Some(g_node) = module.nodes.get(fold_gamma) else {
        return false;
    };
    let NodeKind::Gamma { branches } = g_node.kind else {
        return false;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let g_ins = module.node_inputs(fold_gamma).unwrap_or(&[]);
    if g_node.region != caller_region || brs.len() != 2 || g_ins.len() != 4 || g_ins[1] != vals_out
    {
        return false;
    }
    let len_ok = matches!(
        module.values.as_slice()[(g_ins[2]).index()].origin,
        ValueOrigin::NodeOutput { node, index: 0 }
            if module.nodes.as_slice()[(node).index()].region == caller_region
                && module.nodes.as_slice()[(node).index()].kind == NodeKind::Prim(PrimOp::ArrayLen)
                && module.node_inputs(node) == Some(&[vals_out])
    );
    let empty_reg = &module.regions.as_slice()[(brs[0]).index()];
    let guard_ok = match_gt_zero_node(module, g_ins[0], g_ins[2])
        .is_some_and(|gn| module.nodes.as_slice()[gn.index()].region == caller_region);
    if !len_ok
        || use_counts[vals_out.index()] != 2
        || !guard_ok
        || !empty_reg.nodes.is_empty()
        || empty_reg.results != vec![empty_reg.params[2]]
    {
        return false;
    }
    let Some((cons_body, _, elem_val, acc_p, next_acc, _)) =
        extract_array_fold_theta(module, liveness, brs[1], use_counts)
    else {
        return false;
    };
    let ValueOrigin::NodeOutput {
        node: comb_n,
        index: 0,
    } = module.values.as_slice()[(next_acc).index()].origin
    else {
        return false;
    };
    let comb_ins = module.node_inputs(comb_n).unwrap_or(&[]);
    module.regions.as_slice()[(cons_body).index()].nodes.len() == 5
        && module.nodes.as_slice()[comb_n.index()].region == cons_body
        && module.edge_fact(acc_p).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && module.edge_fact(elem_val).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && module.edge_fact(next_acc).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && matches!(
            module.nodes.as_slice()[(comb_n).index()].kind,
            NodeKind::Prim(PrimOp::Add | PrimOp::Mul | PrimOp::BitXor)
        )
        && (comb_ins == [acc_p, elem_val] || comb_ins == [elem_val, acc_p])
        && !region_uses_val_except(module, cons_body, acc_p, Some(comb_n))
        && !region_uses_val_except(module, cons_body, elem_val, Some(comb_n))
}
