//! Independent precondition verifier for [`super::ContainerFuseSubKind::ReindexMapFold`]
//! including the normative Entry-10 `is_affine` non-affine XOR swizzle guard
//! (`design/05-03 §4.3(2)`), structural cert-to-body binding, and runtime
//! `Map(_, Int)` value totality verification.

use zed_ds::Id;
use zed_zir::{
    FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType,
};

use super::precond::{
    EffectKind, PrecondCtx, classify_region_effect, region_has_metadata, region_uses_val_except,
};
use super::precond_rec::err_witness;
use super::precond_stream::{const_int_node, extract_array_fold_theta, match_gt_zero_node};
use super::reindex_bind::verify_reindex_cert_and_key_fn;
use super::reindex_int::verify_reindex_map_and_init_pure_int;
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
    if deforested_allocs != 1
        || ctx.module.funcs.get(caller_func).map(|f| f.body) != Some(caller_region)
    {
        return Err(err_witness(
            step_index,
            "invalid ReindexMapFold allocs (must equal derived 1) or caller region",
        ));
    }
    let (src_map_val, key_fn_val, cert) = verify_bijection_and_affine_guard(
        ctx.module,
        ctx.remap_index,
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
        ctx,
        producer_node,
        src_map_val,
        key_fn_val,
        cert,
        step_index,
    )?;
    let vals_out = ctx.module.node_outputs(consumer_node).unwrap_or(&[])[0];
    verify_fold_and_runtime_int(
        ctx,
        caller_region,
        src_map_val,
        vals_out,
        fold_node,
        step_index,
    )?;
    let drop_key_fn_node = (ctx.use_counts[key_fn_val.index()] == 1
        && ctx.module.nodes.as_slice()[kf_node.index()].region == caller_region
        && !region_has_metadata(ctx.module, kf_body, ctx.remap_index, ctx.keypath_regions)
        && ctx.remap_index[kf_node.index()].is_none())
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

fn verify_fold_and_runtime_int(
    ctx: PrecondCtx<'_>,
    caller_region: RegionId,
    src_map_val: ValueId,
    vals_out: ValueId,
    fold_node: NodeId,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    let Some(init_acc) = verify_commutative_int_fold_consumer(
        ctx.module,
        ctx.region_orders,
        caller_region,
        vals_out,
        fold_node,
        ctx.use_counts,
    ) else {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "MapValues output must feed only a commutative exact-Int reduction",
        });
    };
    if !verify_reindex_map_and_init_pure_int(
        ctx.module,
        caller_region,
        src_map_val,
        init_acc,
        ctx.remap_index,
    ) {
        return Err(RecFuseCheckError::FailureOrderViolation {
            step_index,
            reason: "Reindex source map values and fold init accumulator must be total-pure Int",
        });
    }
    Ok(())
}

fn verify_src_map_and_key_fn(
    ctx: PrecondCtx<'_>,
    producer_node: NodeId,
    src_map_val: ValueId,
    key_fn_val: ValueId,
    cert: &ZirInjectivityCert,
    step_index: usize,
) -> Result<(NodeId, RegionId), RecFuseCheckError> {
    let module = ctx.module;
    let func_impure = ctx.func_impure;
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
        match module.values.as_slice()[key_fn_val.index()].origin {
            ValueOrigin::NodeOutput { node, index: 0 } => {
                match module.nodes.as_slice()[node.index()].kind {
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
    if !verify_reindex_cert_and_key_fn(module, kf_node, kf_body, param_count, cert, ctx.interner) {
        return Err(err_witness(
            step_index,
            "Reindex injectivity cert digest or structural key_fn binding mismatch",
        ));
    }
    Ok((kf_node, kf_body))
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies Reindex/MapValues wiring, single-use, bijective cert, and affine guard"
)]
fn verify_bijection_and_affine_guard<'a>(
    module: &'a ZirModule,
    remap_index: &[Option<usize>],
    caller_region: RegionId,
    producer_node: NodeId,
    consumer_node: NodeId,
    intermediate_value: ValueId,
    is_affine_layout: bool,
    uses_linear_stride: bool,
    use_counts: &[u32],
    step_index: usize,
) -> Result<(ValueId, ValueId, &'a ZirInjectivityCert), RecFuseCheckError> {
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
    let info = remap_index
        .get(producer_node.index())
        .copied()
        .flatten()
        .and_then(|idx| module.remaps.get(idx));
    let cert = info.and_then(|i| {
        (matches!(
            i.op,
            ZirRemapOp::Reindex {
                has_val_fn: false,
                ..
            }
        ) && i.is_layout_bijection())
        .then_some(i.cert.as_ref())
        .flatten()
        .filter(|c| c.verify_structure())
    });
    let p_ins = module.node_inputs(producer_node).unwrap_or(&[]);
    let wiring_ok = p_ins.len() == 2
        && module.node_outputs(producer_node) == Some(&[intermediate_value])
        && module.node_inputs(consumer_node) == Some(&[intermediate_value]);
    let Some(cert) = cert.filter(|_| nodes_ok && wiring_ok) else {
        return Err(err_witness(
            step_index,
            "invalid Reindex -> MapValues wiring or injectivity cert",
        ));
    };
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
    Ok((p_ins[0], p_ins[1], cert))
}

fn verify_commutative_int_fold_consumer(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    caller_region: RegionId,
    vals_out: ValueId,
    fold_gamma: NodeId,
    use_counts: &[u32],
) -> Option<ValueId> {
    let g_node = module.nodes.get(fold_gamma)?;
    let NodeKind::Gamma { branches } = g_node.kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let g_ins = module.node_inputs(fold_gamma).unwrap_or(&[]);
    if g_node.region != caller_region || brs.len() != 2 || g_ins.len() != 4 || g_ins[1] != vals_out
    {
        return None;
    }
    let len_ok = matches!(
        module.values.as_slice()[g_ins[2].index()].origin,
        ValueOrigin::NodeOutput { node, index: 0 }
            if module.nodes.as_slice()[node.index()].region == caller_region
                && module.nodes.as_slice()[node.index()].kind == NodeKind::Prim(PrimOp::ArrayLen)
                && module.node_inputs(node) == Some(&[vals_out])
    );
    let empty_reg = &module.regions.as_slice()[brs[0].index()];
    let guard_ok = match_gt_zero_node(module, g_ins[0], g_ins[2])
        .is_some_and(|gn| module.nodes.as_slice()[gn.index()].region == caller_region);
    if !len_ok
        || use_counts[vals_out.index()] != 2
        || !guard_ok
        || !empty_reg.nodes.is_empty()
        || empty_reg.results != vec![empty_reg.params[2]]
    {
        return None;
    }
    let cons = extract_array_fold_theta(module, region_orders, brs[1], use_counts)?;
    let ValueOrigin::NodeOutput {
        node: comb_n,
        index: 0,
    } = module.values.as_slice()[cons.next_acc.index()].origin
    else {
        return None;
    };
    let comb_ins = module.node_inputs(comb_n).unwrap_or(&[]);
    let ok = module.regions.as_slice()[cons.body.index()].nodes.len() == 5
        && module.nodes.as_slice()[comb_n.index()].region == cons.body
        && module.edge_fact(cons.acc_param).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && module.edge_fact(cons.elem_val).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && module.edge_fact(cons.next_acc).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && matches!(
            module.nodes.as_slice()[comb_n.index()].kind,
            NodeKind::Prim(
                PrimOp::Add | PrimOp::Mul | PrimOp::BitXor | PrimOp::BitAnd | PrimOp::BitOr
            )
        )
        && (comb_ins == [cons.acc_param, cons.elem_val]
            || comb_ins == [cons.elem_val, cons.acc_param])
        && !region_uses_val_except(module, cons.body, cons.acc_param, Some(comb_n))
        && !region_uses_val_except(module, cons.body, cons.elem_val, Some(comb_n));
    ok.then_some(g_ins[3])
}

pub(crate) fn match_fold_loop_counter(
    module: &ZirModule,
    body: RegionId,
    use_counts: &[u32],
    idx_p: ValueId,
    len_p: ValueId,
    cont_v: ValueId,
    next_idx_v: ValueId,
) -> Option<[NodeId; 3]> {
    let ValueOrigin::NodeOutput {
        node: next_idx_n,
        index: 0,
    } = module.values.as_slice()[next_idx_v.index()].origin
    else {
        return None;
    };
    let add_ins = module.node_inputs(next_idx_n).unwrap_or(&[]);
    if module.nodes.as_slice()[next_idx_n.index()].region != body
        || module.nodes.as_slice()[next_idx_n.index()].kind != NodeKind::Prim(PrimOp::Add)
        || add_ins.len() != 2
    {
        return None;
    }
    let one_v = if add_ins[0] == idx_p {
        add_ins[1]
    } else if add_ins[1] == idx_p {
        add_ins[0]
    } else {
        return None;
    };
    let one_node = const_int_node(module, one_v, 1)?;
    let ValueOrigin::NodeOutput {
        node: cont_n,
        index: 0,
    } = module.values.as_slice()[cont_v.index()].origin
    else {
        return None;
    };
    let cont_ok = match module.nodes.as_slice()[cont_n.index()].kind {
        NodeKind::Prim(PrimOp::Lt) => module.node_inputs(cont_n) == Some(&[next_idx_v, len_p]),
        NodeKind::Prim(PrimOp::Gt) => module.node_inputs(cont_n) == Some(&[len_p, next_idx_v]),
        _ => false,
    };
    (module.nodes.as_slice()[one_node.index()].region == body
        && module.nodes.as_slice()[cont_n.index()].region == body
        && cont_ok
        && use_counts[one_v.index()] == 1
        && use_counts[next_idx_v.index()] == 2
        && use_counts[cont_v.index()] == 1)
        .then_some([one_node, next_idx_n, cont_n])
}
