//! Strictly `O(|func|)` `ReindexMapFold` matcher with normative Entry-10
//! `is_affine` non-affine XOR swizzle guard (`design/05-03 §4.3(2)`),
//! cert-to-`key_fn` structural binding, and runtime `Map(_, Int)` value totality
//! verification.

use zed_ds::Id;
use zed_intern::Interner;
use zed_verify::rec_fuse_check::{
    verify_reindex_cert_and_key_fn, verify_reindex_map_and_init_pure_int,
};
use zed_zir::{
    FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirRemapOp,
    ZirType,
};

use super::analyze::{
    AnalyzeIdx, OptEffect, region_effect, region_has_meta, region_uses_except, topo_nodes,
};
use super::analyze_stream::{extract_fold_theta, match_gt_zero};

/// Matched `ReindexMapFold` candidate.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ReindexMapCand {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) reindex_node: NodeId,
    pub(crate) drop_key_fn_node: Option<NodeId>,
    pub(crate) map_vals_node: NodeId,
    pub(crate) fold_gamma: NodeId,
    pub(crate) mid_map: ValueId,
    pub(crate) src_map_val: ValueId,
    pub(crate) is_affine_layout: bool,
}

/// Scans `caller_region` for the first sound `ReindexMapFold` candidate.
pub(crate) fn find_reindex_map_in_region(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    interner: &Interner,
    caller_func: FuncId,
    caller_region: RegionId,
) -> Option<ReindexMapCand> {
    for &fold_gamma in topo_nodes(&idx.region_orders, caller_region) {
        if let Some(c) = match_reindex_map_at(
            module,
            idx,
            interner,
            caller_func,
            caller_region,
            fold_gamma,
        ) {
            return Some(c);
        }
    }
    None
}

fn match_reindex_map_at(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    interner: &Interner,
    caller_func: FuncId,
    caller_region: RegionId,
    fold_gamma: NodeId,
) -> Option<ReindexMapCand> {
    let (map_vals_node, mid_map, init_acc) =
        match_fold_map_values(module, idx, caller_region, fold_gamma)?;
    let ValueOrigin::NodeOutput {
        node: reindex_node,
        index: 0,
    } = module.values.as_slice()[mid_map.index()].origin
    else {
        return None;
    };
    let rnode = &module.nodes.as_slice()[reindex_node.index()];
    let info = idx
        .remap_index
        .get(reindex_node.index())
        .copied()
        .flatten()
        .and_then(|i| module.remaps.get(i))?;
    let cert = info.cert.as_ref()?;
    let r_ins = module.node_inputs(reindex_node).unwrap_or(&[]);
    let ok = rnode.region == caller_region
        && rnode.kind == NodeKind::Prim(PrimOp::Reindex)
        && matches!(
            info.op,
            ZirRemapOp::Reindex {
                has_val_fn: false,
                ..
            }
        )
        && info.is_layout_bijection()
        && r_ins.len() == 2
        && matches!(
            module.edge_fact(r_ins[0]).map(|ef| &ef.ty),
            Some(ZirType::Map(_, v)) if **v == ZirType::Int
        );
    if !ok {
        return None;
    }
    let (src_map_val, key_fn_val) = (r_ins[0], r_ins[1]);
    let (kf_node, kf_body, param_count) =
        match_total_pure_lambda(module, &idx.func_impure, key_fn_val)?;
    if !verify_reindex_cert_and_key_fn(module, kf_node, kf_body, param_count, cert, interner)
        || !verify_reindex_map_and_init_pure_int(
            module,
            caller_region,
            src_map_val,
            init_acc,
            &idx.remap_index,
        )
    {
        return None;
    }
    let drop_key_fn_node = (idx.use_counts[key_fn_val.index()] == 1
        && module.nodes.as_slice()[kf_node.index()].region == caller_region
        && !region_has_meta(module, idx, kf_body)
        && idx.remap_index[kf_node.index()].is_none())
    .then_some(kf_node);
    Some(ReindexMapCand {
        caller_func,
        caller_region,
        reindex_node,
        drop_key_fn_node,
        map_vals_node,
        fold_gamma,
        mid_map,
        src_map_val,
        is_affine_layout: info.is_affine_layout_bijection(),
    })
}

fn match_fold_map_values(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    caller_region: RegionId,
    fold_gamma: NodeId,
) -> Option<(NodeId, ValueId, ValueId)> {
    let NodeKind::Gamma { branches } = module.nodes.as_slice()[fold_gamma.index()].kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let g_ins = module.node_inputs(fold_gamma).unwrap_or(&[]);
    if brs.len() != 2 || g_ins.len() != 4 {
        return None;
    }
    let vals_out = g_ins[1];
    let len_ok = matches!(
        module.values.as_slice()[g_ins[2].index()].origin,
        ValueOrigin::NodeOutput { node, index: 0 }
            if module.nodes.as_slice()[node.index()].region == caller_region
                && module.nodes.as_slice()[node.index()].kind == NodeKind::Prim(PrimOp::ArrayLen)
                && module.node_inputs(node) == Some(&[vals_out])
    );
    let empty_reg = &module.regions.as_slice()[brs[0].index()];
    let guard_ok = match_gt_zero(module, g_ins[0], g_ins[2])
        .is_some_and(|gn| module.nodes.as_slice()[gn.index()].region == caller_region);
    if idx.use_counts[vals_out.index()] != 2
        || !len_ok
        || !empty_reg.nodes.is_empty()
        || empty_reg.results != vec![empty_reg.params[2]]
        || !guard_ok
        || !is_commutative_int_fold(module, &idx.region_orders, brs[1], &idx.use_counts)
    {
        return None;
    }
    let ValueOrigin::NodeOutput {
        node: map_vals_node,
        index: 0,
    } = module.values.as_slice()[vals_out.index()].origin
    else {
        return None;
    };
    let mv_node = &module.nodes.as_slice()[map_vals_node.index()];
    let mv_ins = module.node_inputs(map_vals_node).unwrap_or(&[]);
    let ok = mv_node.region == caller_region
        && mv_node.kind == NodeKind::Prim(PrimOp::MapValues)
        && mv_ins.len() == 1
        && idx.use_counts[mv_ins[0].index()] == 1;
    ok.then(|| (map_vals_node, mv_ins[0], g_ins[3]))
}

fn match_total_pure_lambda(
    module: &ZirModule,
    func_impure: &[bool],
    v: ValueId,
) -> Option<(NodeId, RegionId, u32)> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.as_slice()[v.index()].origin
    else {
        return None;
    };
    let NodeKind::Lambda {
        body,
        param_count,
        result_count,
    } = module.nodes.as_slice()[node.index()].kind
    else {
        return None;
    };
    (matches!(param_count, 1 | 2)
        && result_count == 1
        && region_effect(module, func_impure, body, None, &[]) == OptEffect::TotalPure)
        .then_some((node, body, param_count))
}

fn is_commutative_int_fold(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    run_br: RegionId,
    use_counts: &[u32],
) -> bool {
    let Some(cons) = extract_fold_theta(module, region_orders, run_br, use_counts) else {
        return false;
    };
    let ValueOrigin::NodeOutput {
        node: comb_n,
        index: 0,
    } = module.values.as_slice()[cons.next_acc.index()].origin
    else {
        return false;
    };
    let cins = module.node_inputs(comb_n).unwrap_or(&[]);
    module.regions.as_slice()[cons.body.index()].nodes.len() == 5
        && module.nodes.as_slice()[comb_n.index()].region == cons.body
        && module.edge_fact(cons.acc_param).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && module.edge_fact(cons.elem_val).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && module.edge_fact(cons.next_acc).map(|ef| &ef.ty) == Some(&ZirType::Int)
        && matches!(
            module.nodes.as_slice()[comb_n.index()].kind,
            NodeKind::Prim(PrimOp::Add | PrimOp::Mul | PrimOp::BitXor)
        )
        && (cins == [cons.acc_param, cons.elem_val] || cins == [cons.elem_val, cons.acc_param])
        && !region_uses_except(module, cons.body, cons.acc_param, Some(comb_n))
        && !region_uses_except(module, cons.body, cons.elem_val, Some(comb_n))
}
