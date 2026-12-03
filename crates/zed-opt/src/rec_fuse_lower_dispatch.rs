//! Per-kind rewrite dispatchers for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_span::Span;
use zed_verify::{ContainerFuseSubKind, RecFuseWitness};
use zed_zir::rc_liveness::{ModuleLiveness, analyze_liveness};
use zed_zir::{NodeId, PrimOp, ZirError, ZirModule};

use super::analyze::{DeforestCand, FusionCandidate, TrmcStageCand, topo_nodes};
use super::analyze_reindex::ReindexMapCand;
use super::analyze_stream::ThetaStreamCand;
use super::lower::{clone_node_opt, rewrite_module_region};
use super::lower_emit::emit_opt_deforest_theta;
use super::lower_stream::emit_opt_stream_theta;
use super::lower_trmc::emit_opt_trmc_stage;

/// Applies `cand` to `module` in `O(V + E)` time, returning `(fused_module, witness)`.
pub(crate) fn apply_candidate(
    module: &ZirModule,
    cand: FusionCandidate,
    allow_affine_stride: bool,
) -> Result<(ZirModule, RecFuseWitness), ZirError> {
    let liveness = analyze_liveness(module)?;
    match cand {
        FusionCandidate::Deforest(c) => apply_deforest(module, &liveness, c),
        FusionCandidate::TrmcStage(c) => apply_trmc_stage(module, &liveness, &c),
        FusionCandidate::ThetaStream(c) => apply_theta_stream(module, &liveness, c),
        FusionCandidate::ReindexMap(c) => {
            apply_reindex_map(module, &liveness, c, allow_affine_stride)
        }
    }
}

fn apply_deforest(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    c: DeforestCand,
) -> Result<(ZirModule, RecFuseWitness), ZirError> {
    let (out, fused_theta) = rewrite_module_region(
        module,
        liveness,
        c.caller_func,
        c.caller_region,
        None,
        |m, liv, e, src_r, dst_r, scratch| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == c.prod_call {
                    continue;
                }
                if nid == c.cons_call {
                    out_nid = emit_opt_deforest_theta(m, liv, e, dst_r, c, scratch);
                } else {
                    clone_node_opt(m, liv, e, dst_r, nid, scratch);
                }
            }
            out_nid
        },
    )?;
    Ok((
        out,
        RecFuseWitness::RecDeforest {
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_func: c.producer_func,
            consumer_func: c.consumer_func,
            producer_call: c.prod_call,
            consumer_call: c.cons_call,
            intermediate_value: c.mid_val,
            consumer_list_slot: c.cons.list_slot as u32,
            fused_theta,
            deforested_allocs: 1,
        },
    ))
}

fn apply_trmc_stage(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    c: &TrmcStageCand,
) -> Result<(ZirModule, RecFuseWitness), ZirError> {
    let (out, fused_theta) = rewrite_module_region(
        module,
        liveness,
        c.caller_func,
        c.caller_region,
        None,
        |m, liv, e, src_r, dst_r, scratch| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == c.stage1_call {
                    continue;
                }
                if nid == c.stage2_call {
                    out_nid = emit_opt_trmc_stage(m, liv, e, dst_r, c, scratch);
                } else {
                    clone_node_opt(m, liv, e, dst_r, nid, scratch);
                }
            }
            out_nid
        },
    )?;
    Ok((
        out,
        RecFuseWitness::TrmcStageFuse {
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            stage1_func: c.stage1_func,
            stage2_func: c.stage2_func,
            stage1_call: c.stage1_call,
            stage2_call: c.stage2_call,
            intermediate_value: c.mid_val,
            hole_field_index: 1,
            fused_theta,
            deforested_allocs: 1,
        },
    ))
}

fn apply_theta_stream(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    c: ThetaStreamCand,
) -> Result<(ZirModule, RecFuseWitness), ZirError> {
    let (out, fused_node) = rewrite_module_region(
        module,
        liveness,
        c.caller_func,
        c.caller_region,
        None,
        |m, liv, e, src_r, dst_r, scratch| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == c.arr_init_node
                    || nid == c.prod_theta
                    || nid == c.len_node
                    || nid == c.guard_cmp_node
                {
                    continue;
                }
                if nid == c.cons_gamma {
                    out_nid = emit_opt_stream_theta(m, liv, e, dst_r, c, scratch);
                } else {
                    clone_node_opt(m, liv, e, dst_r, nid, scratch);
                }
            }
            out_nid
        },
    )?;
    Ok((
        out,
        RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_node: c.prod_theta,
            consumer_node: c.cons_gamma,
            intermediate_value: c.mid_arr,
            aux_node: Some(c.len_node),
            fused_node,
            is_affine_layout: false,
            uses_linear_stride: false,
            deforested_allocs: 1,
        },
    ))
}

fn apply_reindex_map(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    c: ReindexMapCand,
    allow_affine_stride: bool,
) -> Result<(ZirModule, RecFuseWitness), ZirError> {
    let (out, fused_node) = rewrite_module_region(
        module,
        liveness,
        c.caller_func,
        c.caller_region,
        Some(c.reindex_node),
        |m, liv, e, src_r, dst_r, scratch| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(liv, src_r) {
                if nid == c.reindex_node || c.drop_key_fn_node == Some(nid) {
                    continue;
                }
                if nid == c.map_vals_node {
                    let src = e.map_val(&scratch.vmap, c.src_map_val);
                    let orig_out = m.node_outputs(nid).and_then(|o| o.first()).copied();
                    let fact = orig_out
                        .and_then(|v| m.edge_fact(v))
                        .cloned()
                        .unwrap_or_default();
                    let sp = m
                        .node_spans
                        .get(nid.index())
                        .copied()
                        .unwrap_or_else(Span::synthetic);
                    let (nn, nv) = e.emit_prim(dst_r, PrimOp::MapValues, &[src], fact, sp);
                    scratch.nmap.insert(nid, nn);
                    if let Some(ov) = orig_out {
                        scratch.vmap.insert(ov, nv);
                    }
                    out_nid = nn;
                } else {
                    clone_node_opt(m, liv, e, dst_r, nid, scratch);
                }
            }
            out_nid
        },
    )?;
    Ok((
        out,
        RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_node: c.reindex_node,
            consumer_node: c.map_vals_node,
            intermediate_value: c.mid_map,
            aux_node: Some(c.fold_gamma),
            fused_node,
            is_affine_layout: c.is_affine_layout,
            uses_linear_stride: c.is_affine_layout && allow_affine_stride,
            deforested_allocs: 1,
        },
    ))
}
