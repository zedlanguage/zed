//! Single-function `O(|caller|)` batched rewrite dispatcher for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_hash::{FastHashSet, FxHashMap};
use zed_span::Span;
use zed_verify::rec_fuse_check::FuncNodeFenwick;
use zed_verify::{ContainerFuseSubKind, RecFuseKind, RecFuseWitness};
use zed_zir::{FuncId, NodeId, PrimOp, RegionId, ZirError, ZirModule};

use super::analyze::{AnalyzeIdx, FusionCandidate, topo_nodes};
use super::lower::{OptCloneScratch, OptEmitter, clone_node_opt, rewrite_single_func_opt};
use super::lower_emit::emit_opt_deforest_theta;
use super::lower_stream::emit_opt_stream_theta;
use super::lower_trmc::emit_opt_trmc_stage;

/// Built single-function batched patch ready for ONE `O(|patch| + log F)` splice.
pub(crate) struct BuiltOptBatch {
    pub(crate) caller_func: FuncId,
    pub(crate) old_body: RegionId,
    pub(crate) patch: ZirModule,
    pub(crate) witnesses: Vec<(RecFuseKind, RecFuseWitness)>,
}

/// Builds an isolated single-function patch rewriting all disjoint same-caller
/// candidates in `batch` in ONE `O(|caller_func|)` pass.
pub(crate) fn build_batch_patch(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    fenwick: &FuncNodeFenwick,
    batch: &[FusionCandidate],
    allow_affine_stride: bool,
    scratch: &mut OptCloneScratch,
) -> Result<BuiltOptBatch, ZirError> {
    let (caller_func, caller_region) = candidate_caller(&batch[0]);
    let mut skip_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut replace_map: FxHashMap<NodeId, usize> = FxHashMap::default();
    let mut dropped_remaps: Vec<NodeId> = Vec::new();
    for (j, cand) in batch.iter().enumerate() {
        register_cand_nodes(
            cand,
            j,
            &mut skip_nodes,
            &mut replace_map,
            &mut dropped_remaps,
        );
    }
    let (patch, emitted_locals) = rewrite_single_func_opt(
        module,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        caller_func,
        caller_region,
        &dropped_remaps,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut locals = vec![NodeId(0); batch.len()];
            for &nid in topo_nodes(orders, src_r) {
                if skip_nodes.contains(&nid) {
                    continue;
                }
                if let Some(&j) = replace_map.get(&nid) {
                    locals[j] = emit_cand(m, orders, e, dst_r, &batch[j], sc);
                } else {
                    clone_node_opt(m, orders, e, dst_r, nid, sc);
                }
            }
            locals
        },
    )?;
    let witnesses = batch
        .iter()
        .zip(emitted_locals.iter().copied())
        .map(|(c, local)| {
            let canon = canonical_node(fenwick, caller_func, local);
            (c.kind(), build_witness(c, canon, allow_affine_stride))
        })
        .collect();
    Ok(BuiltOptBatch {
        caller_func,
        old_body: caller_region,
        patch,
        witnesses,
    })
}

fn canonical_node(fenwick: &FuncNodeFenwick, caller_func: FuncId, local: NodeId) -> NodeId {
    NodeId((fenwick.prefix_sum(caller_func.index()) as u32).wrapping_add(local.0))
}

const fn candidate_caller(cand: &FusionCandidate) -> (FuncId, RegionId) {
    match cand {
        FusionCandidate::Deforest(c) => (c.caller_func, c.caller_region),
        FusionCandidate::TrmcStage(c) => (c.caller_func, c.caller_region),
        FusionCandidate::ThetaStream(c) => (c.caller_func, c.caller_region),
        FusionCandidate::ReindexMap(c) => (c.caller_func, c.caller_region),
    }
}

fn register_cand_nodes(
    cand: &FusionCandidate,
    j: usize,
    skip_nodes: &mut FastHashSet<NodeId>,
    replace_map: &mut FxHashMap<NodeId, usize>,
    dropped_remaps: &mut Vec<NodeId>,
) {
    match cand {
        FusionCandidate::Deforest(c) => {
            skip_nodes.insert(c.prod_call);
            replace_map.insert(c.cons_call, j);
        }
        FusionCandidate::TrmcStage(c) => {
            skip_nodes.insert(c.stage1_call);
            replace_map.insert(c.stage2_call, j);
        }
        FusionCandidate::ThetaStream(c) => {
            skip_nodes.extend([c.arr_init_node, c.prod_theta, c.len_node, c.guard_cmp_node]);
            replace_map.insert(c.cons_gamma, j);
        }
        FusionCandidate::ReindexMap(c) => {
            skip_nodes.insert(c.reindex_node);
            if let Some(kf) = c.drop_key_fn_node {
                skip_nodes.insert(kf);
            }
            dropped_remaps.push(c.reindex_node);
            replace_map.insert(c.map_vals_node, j);
        }
    }
}

fn emit_cand(
    module: &ZirModule,
    orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    dst_r: RegionId,
    cand: &FusionCandidate,
    sc: &mut OptCloneScratch,
) -> NodeId {
    match cand {
        FusionCandidate::Deforest(c) => emit_opt_deforest_theta(module, orders, e, dst_r, *c, sc),
        FusionCandidate::TrmcStage(c) => emit_opt_trmc_stage(module, orders, e, dst_r, c, sc),
        FusionCandidate::ThetaStream(c) => emit_opt_stream_theta(module, orders, e, dst_r, *c, sc),
        FusionCandidate::ReindexMap(c) => {
            let nid = c.map_vals_node;
            let src = e.map_val(&sc.vmap, c.src_map_val);
            let orig_out = module.node_outputs(nid).and_then(|o| o.first()).copied();
            let fact = orig_out
                .and_then(|v| module.edge_fact(v))
                .cloned()
                .unwrap_or_default();
            let sp = module
                .node_spans
                .get(nid.index())
                .copied()
                .unwrap_or_else(Span::synthetic);
            let (nn, nv) = e.emit_prim(dst_r, PrimOp::MapValues, &[src], fact, sp);
            sc.nmap.insert(nid, nn);
            if let Some(ov) = orig_out {
                sc.vmap.insert(ov, nv);
            }
            nn
        }
    }
}

fn build_witness(
    cand: &FusionCandidate,
    canon: NodeId,
    allow_affine_stride: bool,
) -> RecFuseWitness {
    match cand {
        FusionCandidate::Deforest(c) => RecFuseWitness::RecDeforest {
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_func: c.producer_func,
            consumer_func: c.consumer_func,
            producer_call: c.prod_call,
            consumer_call: c.cons_call,
            intermediate_value: c.mid_val,
            consumer_list_slot: c.cons.list_slot as u32,
            fused_theta: canon,
            deforested_allocs: 1,
        },
        FusionCandidate::TrmcStage(c) => RecFuseWitness::TrmcStageFuse {
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            stage1_func: c.stage1_func,
            stage2_func: c.stage2_func,
            stage1_call: c.stage1_call,
            stage2_call: c.stage2_call,
            intermediate_value: c.mid_val,
            hole_field_index: 1,
            fused_theta: canon,
            deforested_allocs: 1,
        },
        FusionCandidate::ThetaStream(c) => RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_node: c.prod_theta,
            consumer_node: c.cons_gamma,
            intermediate_value: c.mid_arr,
            aux_node: Some(c.len_node),
            fused_node: canon,
            is_affine_layout: false,
            uses_linear_stride: false,
            deforested_allocs: 1,
        },
        FusionCandidate::ReindexMap(c) => RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: c.caller_func,
            caller_region: c.caller_region,
            producer_node: c.reindex_node,
            consumer_node: c.map_vals_node,
            intermediate_value: c.mid_map,
            aux_node: Some(c.fold_gamma),
            fused_node: canon,
            is_affine_layout: c.is_affine_layout,
            uses_linear_stride: c.is_affine_layout && allow_affine_stride,
            deforested_allocs: 1,
        },
    }
}
