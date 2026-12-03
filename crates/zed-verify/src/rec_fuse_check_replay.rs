//! Independent TCB structural replay driver for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::rc_liveness::{ModuleLiveness, analyze_liveness};
use zed_zir::{FuncId, NodeId, ParamSpec, PrimOp, RegionId, ZirModule};

use super::emit::{
    VerifyCloneScratch, VerifyEmitter, check_function_signatures, clone_node_iterative,
    clone_region_iterative, finalize_replayed_module, topo_nodes,
};
use super::emit_deforest::emit_deforested_theta;
use super::emit_rec::emit_fused_trmc_stage;
use super::emit_stream::emit_fused_stream_theta;
use super::precond::{
    DeforestPlan, PrecondCtx, TrmcStagePlan, compute_func_impure_mask, compute_metadata_masks,
    compute_value_use_counts,
};
use super::precond_rec::verify_deforest_precond;
use super::precond_reindex::{ReindexMapPlan, verify_reindex_map_precond};
use super::precond_stream::{ThetaStreamPlan, verify_theta_stream_precond};
use super::precond_trmc::verify_trmc_stage_precond;
use super::{ContainerFuseSubKind, RecFuseCheckError, RecFuseStep, RecFuseWitness};

/// Independently verifies preconditions and structurally replays `step` on `before`.
pub(crate) fn replay_and_verify_step(
    before: &ZirModule,
    step: &RecFuseStep,
    step_index: usize,
    _interner: &Interner,
) -> Result<ZirModule, RecFuseCheckError> {
    if step.kind != step.witness.kind() {
        return Err(RecFuseCheckError::InvalidStepWitness {
            step_index,
            reason: "RecFuseStep.kind disagrees with RecFuseWitness variant",
        });
    }
    let liveness = analyze_liveness(before)?;
    let use_counts = compute_value_use_counts(before);
    let (remap_nodes, keypath_regions) = compute_metadata_masks(before);
    let func_impure = compute_func_impure_mask(before);
    let ctx = PrecondCtx {
        module: before,
        liveness: &liveness,
        use_counts: &use_counts,
        remap_nodes: &remap_nodes,
        keypath_regions: &keypath_regions,
        func_impure: &func_impure,
    };

    let next = match step.witness {
        RecFuseWitness::RecDeforest { fused_theta, .. } => {
            replay_deforest_checked(ctx, step.witness, fused_theta, step_index)?
        }
        RecFuseWitness::TrmcStageFuse { fused_theta, .. } => {
            replay_trmc_checked(ctx, step.witness, fused_theta, step_index)?
        }
        RecFuseWitness::RecContainerFuse {
            sub_kind,
            fused_node,
            ..
        } => replay_container_checked(ctx, step.witness, sub_kind, fused_node, step_index)?,
    };

    check_function_signatures(before, &next, step_index)?;
    Ok(next)
}

fn replay_deforest_checked(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    fused_theta: NodeId,
    step_index: usize,
) -> Result<ZirModule, RecFuseCheckError> {
    let plan = verify_deforest_precond(ctx, witness, step_index)?;
    let (out, emitted) = replay_deforest(ctx.module, ctx.liveness, plan)?;
    if emitted != fused_theta {
        return Err(RecFuseCheckError::InvalidStepWitness {
            step_index,
            reason: "witness fused_theta does not match replayed Theta handle",
        });
    }
    Ok(out)
}

fn replay_trmc_checked(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    fused_theta: NodeId,
    step_index: usize,
) -> Result<ZirModule, RecFuseCheckError> {
    let plan = verify_trmc_stage_precond(ctx, witness, step_index)?;
    let (out, emitted) = replay_trmc_stage(ctx.module, ctx.liveness, &plan)?;
    if emitted != fused_theta {
        return Err(RecFuseCheckError::InvalidStepWitness {
            step_index,
            reason: "witness fused_theta does not match replayed TRMC Theta handle",
        });
    }
    Ok(out)
}

fn replay_container_checked(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    sub_kind: ContainerFuseSubKind,
    fused_node: NodeId,
    step_index: usize,
) -> Result<ZirModule, RecFuseCheckError> {
    let (out, emitted) = match sub_kind {
        ContainerFuseSubKind::ThetaStreamToFold => {
            let plan = verify_theta_stream_precond(ctx, witness, step_index)?;
            replay_theta_stream(ctx.module, ctx.liveness, plan)?
        }
        ContainerFuseSubKind::ReindexMapFold => {
            let plan = verify_reindex_map_precond(ctx, witness, step_index)?;
            replay_reindex_map(ctx.module, ctx.liveness, plan)?
        }
    };
    if emitted != fused_node {
        return Err(RecFuseCheckError::InvalidStepWitness {
            step_index,
            reason: "witness fused_node does not match replayed node handle",
        });
    }
    Ok(out)
}

fn replay_module_with_region_rewrite<F>(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    target_func: FuncId,
    target_region: RegionId,
    dropped_remap: Option<NodeId>,
    mut rewrite_region: F,
) -> Result<(ZirModule, NodeId), RecFuseCheckError>
where
    F: FnMut(
        &ZirModule,
        &ModuleLiveness,
        &mut VerifyEmitter,
        RegionId,
        RegionId,
        &mut VerifyCloneScratch,
    ) -> NodeId,
{
    let mut e = VerifyEmitter::new();
    let mut scratch = VerifyCloneScratch::for_module(module);
    let mut emitted_target = NodeId(0);
    for (fid, func) in module.funcs.iter_enumerated() {
        let orig_reg = &module.regions.as_slice()[func.body.index()];
        let specs: Vec<ParamSpec> = orig_reg
            .params
            .iter()
            .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
            .collect();
        let (new_fid, new_body, new_params) =
            e.begin_function(func.name, &specs, func.exported, func.span);
        scratch.rmap.insert(func.body, new_body);
        if module.entry == Some(fid) {
            e.set_entry(new_fid);
        }
        for (&op, &np) in orig_reg.params.iter().zip(new_params.iter()) {
            scratch.vmap.insert(op, np);
        }
        if fid == target_func && func.body == target_region {
            emitted_target =
                rewrite_region(module, liveness, &mut e, func.body, new_body, &mut scratch);
            let res: Vec<_> = orig_reg
                .results
                .iter()
                .map(|&rv| e.map_val(&scratch.vmap, rv))
                .collect();
            e.set_region_results(new_body, &res);
        } else {
            clone_region_iterative(module, liveness, &mut e, func.body, new_body, &mut scratch);
        }
    }
    let out = finalize_replayed_module(module, e, &scratch, dropped_remap)?;
    Ok((out, emitted_target))
}

fn replay_deforest(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    plan: DeforestPlan,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    replay_module_with_region_rewrite(
        module,
        liveness,
        plan.caller_func,
        plan.caller_region,
        None,
        |m, liv, e, src_r, dst_r, scratch| {
            let mut fused_theta = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == plan.prod_call {
                    continue;
                }
                if nid == plan.cons_call {
                    fused_theta = emit_deforested_theta(m, liv, e, dst_r, plan, scratch);
                } else {
                    clone_node_iterative(m, liv, e, dst_r, nid, scratch);
                }
            }
            fused_theta
        },
    )
}

fn replay_trmc_stage(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    plan: &TrmcStagePlan,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    replay_module_with_region_rewrite(
        module,
        liveness,
        plan.caller_func,
        plan.caller_region,
        None,
        |m, liv, e, src_r, dst_r, scratch| {
            let mut fused_theta = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == plan.stage1_call {
                    continue;
                }
                if nid == plan.stage2_call {
                    fused_theta = emit_fused_trmc_stage(m, liv, e, dst_r, plan, scratch);
                } else {
                    clone_node_iterative(m, liv, e, dst_r, nid, scratch);
                }
            }
            fused_theta
        },
    )
}

fn replay_theta_stream(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    plan: ThetaStreamPlan,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    replay_module_with_region_rewrite(
        module,
        liveness,
        plan.caller_func,
        plan.caller_region,
        None,
        |m, liv, e, src_r, dst_r, scratch| {
            let mut fused_theta = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == plan.arr_init_node
                    || nid == plan.prod_theta
                    || nid == plan.len_node
                    || nid == plan.guard_cmp_node
                {
                    continue;
                }
                if nid == plan.cons_gamma {
                    fused_theta = emit_fused_stream_theta(m, liv, e, dst_r, plan, scratch);
                } else {
                    clone_node_iterative(m, liv, e, dst_r, nid, scratch);
                }
            }
            fused_theta
        },
    )
}

fn replay_reindex_map(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    plan: ReindexMapPlan,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    replay_module_with_region_rewrite(
        module,
        liveness,
        plan.caller_func,
        plan.caller_region,
        Some(plan.reindex_node),
        |m, liv, e, src_r, dst_r, scratch| {
            let mut fused_mv = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == plan.reindex_node || plan.drop_key_fn_node == Some(nid) {
                    continue;
                }
                if nid == plan.map_vals_node {
                    let src_mapped = e.map_val(&scratch.vmap, plan.src_map_val);
                    let orig_out = m.node_outputs(nid).and_then(|o| o.first()).copied();
                    let out_fact = orig_out
                        .and_then(|v| m.edge_fact(v))
                        .cloned()
                        .unwrap_or_default();
                    let sp = m
                        .node_spans
                        .get(nid.index())
                        .copied()
                        .unwrap_or_else(Span::synthetic);
                    let (nn, nv) =
                        e.emit_prim(dst_r, PrimOp::MapValues, &[src_mapped], out_fact, sp);
                    scratch.nmap.insert(nid, nn);
                    if let Some(ov) = orig_out {
                        scratch.vmap.insert(ov, nv);
                    }
                    fused_mv = nn;
                } else {
                    clone_node_iterative(m, liv, e, dst_r, nid, scratch);
                }
            }
            fused_mv
        },
    )
}
