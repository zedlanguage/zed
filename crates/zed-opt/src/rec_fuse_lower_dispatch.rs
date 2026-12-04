//! Single-function `O(|func|)` rewrite dispatchers for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_span::Span;
use zed_verify::rec_fuse_check::FuncNodeFenwick;
use zed_verify::{ContainerFuseSubKind, RecFuseWitness};
use zed_zir::{FuncId, NodeId, PrimOp, RegionId, ZirError, ZirModule};

use super::analyze::{AnalyzeIdx, DeforestCand, FusionCandidate, TrmcStageCand, topo_nodes};
use super::analyze_reindex::ReindexMapCand;
use super::analyze_stream::ThetaStreamCand;
use super::lower::{OptCloneScratch, clone_node_opt, rewrite_single_func_opt};
use super::lower_emit::emit_opt_deforest_theta;
use super::lower_stream::emit_opt_stream_theta;
use super::lower_trmc::emit_opt_trmc_stage;

/// Built single-function patch ready for `O(|patch| + log F)` splicing.
pub(crate) struct BuiltOptPatch {
    pub(crate) caller_func: FuncId,
    pub(crate) old_body: RegionId,
    pub(crate) patch: ZirModule,
    pub(crate) witness: RecFuseWitness,
}

/// Builds an isolated single-function patch for `cand` in `O(|caller_func|)` time.
pub(crate) fn build_candidate_patch(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fenwick: &FuncNodeFenwick,
    cand: FusionCandidate,
    allow_affine_stride: bool,
    scratch: &mut OptCloneScratch,
) -> Result<BuiltOptPatch, ZirError> {
    match cand {
        FusionCandidate::Deforest(c) => apply_deforest(module, idx, fenwick, c, scratch),
        FusionCandidate::TrmcStage(c) => apply_trmc_stage(module, idx, fenwick, &c, scratch),
        FusionCandidate::ThetaStream(c) => apply_theta_stream(module, idx, fenwick, c, scratch),
        FusionCandidate::ReindexMap(c) => {
            apply_reindex_map(module, idx, fenwick, c, allow_affine_stride, scratch)
        }
    }
}

fn canonical_node(fenwick: &FuncNodeFenwick, caller_func: FuncId, local: NodeId) -> NodeId {
    NodeId((fenwick.prefix_sum(caller_func.index()) as u32).wrapping_add(local.0))
}

fn apply_deforest(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fenwick: &FuncNodeFenwick,
    c: DeforestCand,
    scratch: &mut OptCloneScratch,
) -> Result<BuiltOptPatch, ZirError> {
    let (patch, local) = rewrite_single_func_opt(
        module,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        c.caller_func,
        c.caller_region,
        None,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == c.prod_call {
                    continue;
                }
                if nid == c.cons_call {
                    out_nid = emit_opt_deforest_theta(m, orders, e, dst_r, c, sc);
                } else {
                    clone_node_opt(m, orders, e, dst_r, nid, sc);
                }
            }
            out_nid
        },
    )?;
    Ok(BuiltOptPatch {
        caller_func: c.caller_func,
        old_body: c.caller_region,
        patch,
        witness: RecFuseWitness::RecDeforest {
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_func: c.producer_func,
            consumer_func: c.consumer_func,
            producer_call: c.prod_call,
            consumer_call: c.cons_call,
            intermediate_value: c.mid_val,
            consumer_list_slot: c.cons.list_slot as u32,
            fused_theta: canonical_node(fenwick, c.caller_func, local),
            deforested_allocs: 1,
        },
    })
}

fn apply_trmc_stage(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fenwick: &FuncNodeFenwick,
    c: &TrmcStageCand,
    scratch: &mut OptCloneScratch,
) -> Result<BuiltOptPatch, ZirError> {
    let (patch, local) = rewrite_single_func_opt(
        module,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        c.caller_func,
        c.caller_region,
        None,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == c.stage1_call {
                    continue;
                }
                if nid == c.stage2_call {
                    out_nid = emit_opt_trmc_stage(m, orders, e, dst_r, c, sc);
                } else {
                    clone_node_opt(m, orders, e, dst_r, nid, sc);
                }
            }
            out_nid
        },
    )?;
    Ok(BuiltOptPatch {
        caller_func: c.caller_func,
        old_body: c.caller_region,
        patch,
        witness: RecFuseWitness::TrmcStageFuse {
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            stage1_func: c.stage1_func,
            stage2_func: c.stage2_func,
            stage1_call: c.stage1_call,
            stage2_call: c.stage2_call,
            intermediate_value: c.mid_val,
            hole_field_index: 1,
            fused_theta: canonical_node(fenwick, c.caller_func, local),
            deforested_allocs: 1,
        },
    })
}

fn apply_theta_stream(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fenwick: &FuncNodeFenwick,
    c: ThetaStreamCand,
    scratch: &mut OptCloneScratch,
) -> Result<BuiltOptPatch, ZirError> {
    let (patch, local) = rewrite_single_func_opt(
        module,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        c.caller_func,
        c.caller_region,
        None,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == c.arr_init_node
                    || nid == c.prod_theta
                    || nid == c.len_node
                    || nid == c.guard_cmp_node
                {
                    continue;
                }
                if nid == c.cons_gamma {
                    out_nid = emit_opt_stream_theta(m, orders, e, dst_r, c, sc);
                } else {
                    clone_node_opt(m, orders, e, dst_r, nid, sc);
                }
            }
            out_nid
        },
    )?;
    Ok(BuiltOptPatch {
        caller_func: c.caller_func,
        old_body: c.caller_region,
        patch,
        witness: RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_node: c.prod_theta,
            consumer_node: c.cons_gamma,
            intermediate_value: c.mid_arr,
            aux_node: Some(c.len_node),
            fused_node: canonical_node(fenwick, c.caller_func, local),
            is_affine_layout: false,
            uses_linear_stride: false,
            deforested_allocs: 1,
        },
    })
}

fn apply_reindex_map(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fenwick: &FuncNodeFenwick,
    c: ReindexMapCand,
    allow_affine_stride: bool,
    scratch: &mut OptCloneScratch,
) -> Result<BuiltOptPatch, ZirError> {
    let (patch, local) = rewrite_single_func_opt(
        module,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        c.caller_func,
        c.caller_region,
        Some(c.reindex_node),
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut out_nid = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == c.reindex_node || c.drop_key_fn_node == Some(nid) {
                    continue;
                }
                if nid == c.map_vals_node {
                    let src = e.map_val(&sc.vmap, c.src_map_val);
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
                    sc.nmap.insert(nid, nn);
                    if let Some(ov) = orig_out {
                        sc.vmap.insert(ov, nv);
                    }
                    out_nid = nn;
                } else {
                    clone_node_opt(m, orders, e, dst_r, nid, sc);
                }
            }
            out_nid
        },
    )?;
    Ok(BuiltOptPatch {
        caller_func: c.caller_func,
        old_body: c.caller_region,
        patch,
        witness: RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_node: c.reindex_node,
            consumer_node: c.map_vals_node,
            intermediate_value: c.mid_map,
            aux_node: Some(c.fold_gamma),
            fused_node: canonical_node(fenwick, c.caller_func, local),
            is_affine_layout: c.is_affine_layout,
            uses_linear_stride: c.is_affine_layout && allow_affine_stride,
            deforested_allocs: 1,
        },
    })
}
