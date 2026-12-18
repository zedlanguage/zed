//! Algebraic Map cross-function fusion (`Phase UMP-4`: Laws M1, M2a, M2b, M2c)
//! and shared point-query / count-length fusion drivers for [`super::hoist_set`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::clone::push_value_slice;
use crate::inline_small_clone::alloc_value_pub;

use super::hoist_intra::try_fuse_else_wrapped_parfold;
use super::hoist_map_emit::{
    CollBuilderProducer, CollEmitKind, emit_post_atom_gamma, emit_post_else_gamma,
    finalize_coll_rewrite, rewrite_coll_producer,
};
use super::hoist_map_entries::try_fuse_map_entries_fold;
pub(super) use super::hoist_map_match::{
    collect_direct_uses_in_region, match_coll_builder_producer, mid_escapes_region,
    value_available_before,
};
use super::hoist_map_pipe::try_fuse_map_pipeline;
use super::hoist_parfold_emit::emit_const_in;
use super::hoist_set::{emit_scalar_zero_const, try_fuse_projected_stream};
use super::map_key_injective::prove_theta_keys_injective;

/// Which algebraic Map fusion law succeeded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum MapFuseOutcome {
    /// Law M1: `MapGet` / `MapContains` point-query inversion.
    PointQuery,
    /// Law M2a: Injective-key `MapLen` / `MapKeys` / `MapValues` fold.
    InjectiveStream,
    /// Law M2b: Duplicate-invariant / idempotent `MapKeys` fold.
    IdempotentFold,
    /// Law M2c: Key-preserving Map-to-Map pipeline fusion.
    Pipeline,
}

/// Attempts to fuse a non-escaping `MapMake` + `Theta` producer at `nid` in `rid`.
#[expect(
    clippy::too_many_arguments,
    reason = "matches Map producer and exclusive consumer across Laws M1, M2a, M2b, M2c"
)]
pub(super) fn try_hoist_map_producer(
    module: &mut ZirModule,
    root: RegionId,
    regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    nid: NodeId,
    pure_funcs: &[bool],
    coll_syms: (Option<SymId>, Option<SymId>),
) -> Option<MapFuseOutcome> {
    let prod = match_coll_builder_producer(module, uses, rid, nid, pure_funcs, false)?;
    if mid_escapes_region(module, regions, rid, prod.mid_val) {
        return None;
    }
    let consumers = collect_direct_uses_in_region(module, rid, prod.mid_val).unwrap_or_default();
    if consumers.len() == 2 {
        if try_fuse_map_pipeline(module, root, regions, &prod, &consumers, pure_funcs) {
            return Some(MapFuseOutcome::Pipeline);
        }
        return try_fuse_map_entries_fold(
            module, root, regions, uses, &prod, &consumers, pure_funcs,
        )
        .then_some(MapFuseOutcome::InjectiveStream);
    }
    if consumers.len() != 1 {
        return None;
    }
    let use_nid = consumers[0];
    match module.nodes.as_slice()[use_nid.0 as usize].kind {
        NodeKind::Prim(PrimOp::MapContains) => {
            try_fuse_contains(module, root, &prod, use_nid).then_some(MapFuseOutcome::PointQuery)
        }
        NodeKind::Prim(PrimOp::MapGet) => {
            try_fuse_bare_map_get(module, root, &prod, use_nid, coll_syms.0?)
                .then_some(MapFuseOutcome::PointQuery)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm: None,
        } => {
            if try_fuse_else_map_get(module, root, &prod, use_nid, body, arms) {
                Some(MapFuseOutcome::PointQuery)
            } else {
                try_fuse_else_wrapped_parfold(module, root, &prod, use_nid, body, arms, false)
            }
        }
        NodeKind::Prim(PrimOp::MapLen) => try_fuse_count_len(module, root, &prod, use_nid)
            .then_some(MapFuseOutcome::InjectiveStream),
        NodeKind::Prim(op @ (PrimOp::MapKeys | PrimOp::MapValues | PrimOp::SeqOrderedValues)) => {
            try_fuse_projected_stream(
                module,
                root,
                regions,
                uses,
                &prod,
                use_nid,
                op == PrimOp::MapValues,
                pure_funcs,
                coll_syms.1,
            )
        }
        _ => None,
    }
}

pub(super) fn try_fuse_contains(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    use_nid: NodeId,
) -> bool {
    let ins = module.node_inputs(use_nid).unwrap_or(&[]);
    if ins.len() != 2 || ins[0] != prod.mid_val {
        return false;
    }
    let query = ins[1];
    if !value_available_before(module, prod.region, query, prod.outer_node) {
        return false;
    }
    let out_v = module.node_outputs(use_nid).unwrap_or(&[])[0];
    let (init_n, init_v) = emit_const_in(module, prod.region, ConstVal::Bool(false), ZirType::Bool);
    let Some(final_outs) = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::Contains { query },
        &[init_v],
        &[EdgeFact::typed(ZirType::Bool)],
    ) else {
        return false;
    };
    let dead: FastHashSet<NodeId> = [prod.init_make_node, use_nid].into_iter().collect();
    let subst: FastHashMap<ValueId, ValueId> = [(out_v, final_outs[0])].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[init_n],
        &[],
        &dead,
        &subst,
    );
    true
}

fn try_fuse_bare_map_get(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    use_nid: NodeId,
    not_found_sym: SymId,
) -> bool {
    let ins = module.node_inputs(use_nid).unwrap_or(&[]);
    if ins.len() != 2 || ins[0] != prod.mid_val {
        return false;
    }
    let query = ins[1];
    if !value_available_before(module, prod.region, query, prod.outer_node) {
        return false;
    }
    let out_v = module.node_outputs(use_nid).unwrap_or(&[])[0];
    let val_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let Some((zv_n, zv_v)) = emit_scalar_zero_const(module, prod.region, &val_fact.ty) else {
        return false;
    };
    let (f_n, f_v) = emit_const_in(module, prod.region, ConstVal::Bool(false), ZirType::Bool);
    let Some(final_outs) = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::MapGet {
            query,
            val_fact: val_fact.clone(),
        },
        &[f_v, zv_v],
        &[EdgeFact::typed(ZirType::Bool), val_fact.clone()],
    ) else {
        return false;
    };
    let (post_g, post_v) = emit_post_atom_gamma(
        module,
        prod.region,
        final_outs[0],
        final_outs[1],
        not_found_sym,
        val_fact,
    );
    let dead: FastHashSet<NodeId> = [prod.init_make_node, use_nid].into_iter().collect();
    let subst: FastHashMap<ValueId, ValueId> = [(out_v, post_v)].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[f_n, zv_n],
        &[post_g],
        &dead,
        &subst,
    );
    true
}

fn try_fuse_else_map_get(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    else_nid: NodeId,
    body: RegionId,
    arms: zed_zir::IdSpan,
) -> bool {
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    if arm_slice.len() != 1 || !module.node_inputs(else_nid).unwrap_or(&[]).is_empty() {
        return false;
    }
    let handler_reg = arm_slice[0].handler;
    let breg = &module.regions.as_slice()[body.0 as usize];
    let ValueOrigin::NodeOutput { node: get_nid, .. } =
        module.values.as_slice()[breg.results[0].0 as usize].origin
    else {
        return false;
    };
    let gins = module.node_inputs(get_nid).unwrap_or(&[]);
    if !breg.nodes.iter().all(|&n| {
        n == get_nid
            || matches!(
                module.nodes.get(n).map(|x| x.kind),
                Some(NodeKind::Const(_))
            )
    }) || gins.len() != 2
        || gins[0] != prod.mid_val
    {
        return false;
    }
    let q_in_body = module.values.get(gins[1]).is_some_and(|v| v.region == body);
    let (query, q_const_node) =
        if !q_in_body && value_available_before(module, prod.region, gins[1], prod.outer_node) {
            (gins[1], None)
        } else if let Some(ValueOrigin::NodeOutput { node: cn, index: 0 }) =
            module.values.get(gins[1]).map(|v| v.origin)
            && let Some(NodeKind::Const(cid)) = module.nodes.get(cn).map(|n| n.kind)
            && let Some(cval) = module.consts.get(cid).cloned()
        {
            let cty = module
                .edge_fact(gins[1])
                .map(|f| f.ty.clone())
                .unwrap_or(ZirType::Int);
            let (qn, qv) = emit_const_in(module, prod.region, cval, cty);
            (qv, Some(qn))
        } else {
            return false;
        };
    let out_v = module.node_outputs(else_nid).unwrap_or(&[])[0];
    let val_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let Some((zv_n, zv_v)) = emit_scalar_zero_const(module, prod.region, &val_fact.ty) else {
        return false;
    };
    let (f_n, f_v) = emit_const_in(module, prod.region, ConstVal::Bool(false), ZirType::Bool);
    let Some(final_outs) = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::MapGet {
            query,
            val_fact: val_fact.clone(),
        },
        &[f_v, zv_v],
        &[EdgeFact::typed(ZirType::Bool), val_fact.clone()],
    ) else {
        return false;
    };
    let Some((post_g, post_v)) = emit_post_else_gamma(
        module,
        prod.region,
        final_outs[0],
        final_outs[1],
        handler_reg,
        val_fact,
    ) else {
        return false;
    };
    let dead: FastHashSet<NodeId> = [prod.init_make_node, else_nid].into_iter().collect();
    let subst: FastHashMap<ValueId, ValueId> = [(out_v, post_v)].into_iter().collect();
    let mut pre = vec![f_n, zv_n];
    if let Some(qn) = q_const_node {
        pre.push(qn);
    }
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &pre,
        &[post_g],
        &dead,
        &subst,
    );
    true
}

pub(super) fn try_fuse_count_len(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    use_nid: NodeId,
) -> bool {
    if prod.has_remove
        || !prove_theta_keys_injective(
            module,
            prod.prod_body,
            &prod.insert_keys,
            prod.max_inserts_per_iter,
        )
        .is_proven()
    {
        return false;
    }
    let out_v = module.node_outputs(use_nid).unwrap_or(&[])[0];
    let (z_n, z_v) = emit_const_in(
        module,
        prod.region,
        ConstVal::Int(Int::from(0)),
        ZirType::Int,
    );
    let Some(final_outs) = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::CountLen,
        &[z_v],
        &[EdgeFact::typed(ZirType::Int)],
    ) else {
        return false;
    };
    let dead: FastHashSet<NodeId> = [prod.init_make_node, use_nid].into_iter().collect();
    let subst: FastHashMap<ValueId, ValueId> = [(out_v, final_outs[0])].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[z_n],
        &[],
        &dead,
        &subst,
    );
    true
}

impl HoistStats {
    pub(super) fn record_into(
        &self,
        stats: &mut super::CrossFnFuseStats,
        pre_builders: usize,
        post_builders: usize,
        inlined_calls: usize,
        cluster_horizontal: bool,
    ) {
        let ms = self.maps_eliminated + self.sets_eliminated;
        let non_ms = pre_builders
            .saturating_sub(post_builders)
            .saturating_sub(ms);
        stats.cross_fn_collections_fused += 1;
        stats.cross_fn_intermediate_arrays_eliminated += non_ms.max(self.intermediates_eliminated);
        stats.map_point_query_fusions += self.map_point_query_fusions;
        stats.map_injective_stream_fusions += self.map_injective_stream_fusions;
        stats.map_idempotent_fusions += self.map_idempotent_fusions;
        stats.set_fusions += self.set_fusions;
        stats.cross_fn_intermediate_maps_eliminated += self.maps_eliminated;
        stats.cross_fn_intermediate_sets_eliminated += self.sets_eliminated;
        stats.inlined_calls += inlined_calls;
        stats.horizontal_fusions += usize::from(cluster_horizontal || self.horizontal_fusions > 0);
        stats.range_stream_hoists += self.range_stream_hoists;
    }
}

pub(super) fn collect_map_get_reads(
    module: &ZirModule,
    body: RegionId,
    mid_aliases: &FastHashSet<ValueId>,
    k_set: &FastHashSet<ValueId>,
) -> Vec<ValueId> {
    let mut out = Vec::new();
    let Some(reg) = module.regions.get(body) else {
        return out;
    };
    for &nid in &reg.nodes {
        let get_nid = match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::MapGet)) => Some(nid),
            Some(NodeKind::ElseHandle { body: eb, .. }) => module
                .regions
                .get(eb)
                .and_then(|r| (r.results.len() == 1).then_some(r.results[0]))
                .and_then(|rv| match module.values.get(rv)?.origin {
                    ValueOrigin::NodeOutput { node, index: 0 }
                        if module.nodes.get(node).map(|n| n.kind)
                            == Some(NodeKind::Prim(PrimOp::MapGet)) =>
                    {
                        Some(node)
                    }
                    _ => None,
                }),
            _ => None,
        };
        if let Some(gn) = get_nid
            && let Some(ins) = module.node_inputs(gn)
            && ins.len() == 2
            && mid_aliases.contains(&ins[0])
            && k_set.contains(&ins[1])
            && let Some(&ov) = module.node_outputs(nid).and_then(|o| o.first())
        {
            out.push(ov);
        }
    }
    out
}

pub(super) fn clone_flat_node(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Option<NodeId> {
    let kind = module.nodes.as_slice()[src_nid.0 as usize].kind;
    if !matches!(kind, NodeKind::Const(_) | NodeKind::Prim(_)) {
        return None;
    }
    let new_ins: Vec<ValueId> = module
        .node_inputs(src_nid)
        .unwrap_or(&[])
        .iter()
        .map(|v| vmap.get(v).copied().unwrap_or(*v))
        .collect();
    let old_outs: Vec<(ValueId, EdgeFact)> = module
        .node_outputs(src_nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| (v, module.edge_fact(v).cloned().unwrap_or_default()))
        .collect();
    let in_span = push_value_slice(module, &new_ins);
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let mut new_outs = Vec::with_capacity(old_outs.len());
    for (idx, (ov, fact)) in old_outs.into_iter().enumerate() {
        let nv = alloc_value_pub(
            module,
            dst_rid,
            ValueOrigin::NodeOutput {
                node: next_nid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            },
            None,
            fact,
        );
        vmap.insert(ov, nv);
        new_outs.push(nv);
    }
    let out_span = if new_outs.is_empty() {
        IdSpan::EMPTY
    } else {
        push_value_slice(module, &new_outs)
    };
    let nid = module.nodes.push(Node {
        region: dst_rid,
        kind,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(Span::synthetic());
    Some(nid)
}

#[derive(Default)]
pub(super) struct HoistStats {
    pub(super) intermediates_eliminated: usize,
    pub(super) horizontal_fusions: usize,
    pub(super) range_stream_hoists: usize,
    pub(super) map_point_query_fusions: usize,
    pub(super) map_injective_stream_fusions: usize,
    pub(super) map_idempotent_fusions: usize,
    pub(super) set_fusions: usize,
    pub(super) maps_eliminated: usize,
    pub(super) sets_eliminated: usize,
}
