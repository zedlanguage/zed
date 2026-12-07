//! Strictly `O(V + E)` in-place ZIR interval-set rewrite helper used when
//! attached metadata (`theta_plans`, `keypaths`, `remaps`, `ddg_ranks`) requires
//! stable existing `NodeId`/`ValueId`/`RegionId` numbering prior to tree-shaking.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, ValueDef, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use super::IntervalSetRewrite;

/// Applies planned [`IntervalSetRewrite`] replacements and neutralizes dead
/// pure setup nodes in-place without invalidating existing node/value/region IDs.
pub(super) fn apply_rewrites_in_place(
    module: &mut ZirModule,
    live: &[bool],
    rewrites: &FastHashMap<NodeId, IntervalSetRewrite>,
) {
    let orig_nodes = module.nodes.len();
    let mut unit_cid = None;
    let mut prepend: FastHashMap<RegionId, FastHashMap<NodeId, NodeId>> = FastHashMap::default();
    for (idx, &is_live) in live.iter().enumerate().take(orig_nodes) {
        let nid = NodeId(idx as u32);
        let Some(node) = module.nodes.get(nid).copied() else {
            continue;
        };
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some(&out) = outs.first() else {
            continue;
        };
        if let Some(rw) = rewrites.get(&nid) {
            rewrite_node_in_place(module, idx, nid, node.region, out, rw, &mut prepend);
        } else if !is_live && outs.len() == 1 && !matches!(node.kind, NodeKind::Const(_)) {
            let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
            replace_with_const(module, nid, out, cid, EdgeFact::typed(ZirType::Unit));
        }
    }
    insert_prepended_nodes(module, prepend);
}

fn rewrite_node_in_place(
    module: &mut ZirModule,
    idx: usize,
    nid: NodeId,
    region: RegionId,
    out: ValueId,
    rw: &IntervalSetRewrite,
    prepend: &mut FastHashMap<RegionId, FastHashMap<NodeId, NodeId>>,
) {
    match rw {
        IntervalSetRewrite::Const(cv, fact) => {
            let cid = module.consts.push(cv.clone());
            replace_with_const(module, nid, out, cid, fact.as_ref().clone());
        }
        IntervalSetRewrite::Test { spec, scrut } => {
            let cid = module.consts.push(ConstVal::Bytes(spec.encode()));
            let span = module
                .node_spans
                .get(idx)
                .copied()
                .unwrap_or_else(Span::synthetic);
            let spec_nid = NodeId(module.nodes.len() as u32);
            let spec_vid = module.values.push(ValueDef {
                region,
                origin: ValueOrigin::NodeOutput {
                    node: spec_nid,
                    index: 0,
                },
                name: None,
            });
            module.edge_facts.push(EdgeFact::typed(ZirType::Unit));
            let out_start = module.value_pool.len() as u32;
            module.value_pool.push(spec_vid);
            let _ = module.nodes.push(Node {
                region,
                kind: NodeKind::Const(cid),
                inputs: IdSpan::EMPTY,
                outputs: IdSpan::new(out_start, 1),
            });
            module.node_spans.push(span);
            let in_start = module.value_pool.len() as u32;
            module.value_pool.extend_from_slice(&[spec_vid, *scrut]);
            if let Some(n) = module.nodes.get_mut(nid) {
                n.kind = NodeKind::Prim(PrimOp::RangeContains);
                n.inputs = IdSpan::new(in_start, 2);
            }
            prepend.entry(region).or_default().insert(nid, spec_nid);
        }
    }
}

fn replace_with_const(
    module: &mut ZirModule,
    nid: NodeId,
    out: ValueId,
    cid: zed_zir::ConstId,
    fact: EdgeFact,
) {
    if let Some(n) = module.nodes.get_mut(nid) {
        n.kind = NodeKind::Const(cid);
        n.inputs = IdSpan::EMPTY;
    }
    if let Some(slot) = module.edge_facts.get_mut(out.index()) {
        *slot = fact;
    }
}

fn insert_prepended_nodes(
    module: &mut ZirModule,
    prepend: FastHashMap<RegionId, FastHashMap<NodeId, NodeId>>,
) {
    for (rid, map) in prepend {
        if let Some(reg) = module.regions.get_mut(rid) {
            let mut next = Vec::with_capacity(reg.nodes.len() + map.len());
            for &nid in &reg.nodes {
                if let Some(&prep) = map.get(&nid) {
                    next.push(prep);
                }
                next.push(nid);
            }
            reg.nodes = next;
        }
    }
}

/// Computes node liveness after applying `rewrites`, marking dead pure
/// interval-set setup nodes eliminable in strictly `O(V + E)` worklist time.
pub(super) fn compute_live_after_rewrites(
    module: &ZirModule,
    eliminable: &[bool],
    rewrites: &FastHashMap<NodeId, IntervalSetRewrite>,
) -> Vec<bool> {
    let mut live = vec![false; module.nodes.len()];
    let mut work: Vec<ValueId> = Vec::new();
    for (_, reg) in module.regions.iter_enumerated() {
        work.extend_from_slice(&reg.results);
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        if !eliminable[nid.index()] {
            live[nid.index()] = true;
            enqueue_effective_inputs(module, nid, rewrites, &mut work);
        }
    }
    while let Some(vid) = work.pop() {
        if let Some(def) = module.values.get(vid)
            && let ValueOrigin::NodeOutput { node, .. } = def.origin
            && !live[node.index()]
        {
            live[node.index()] = true;
            enqueue_effective_inputs(module, node, rewrites, &mut work);
        }
    }
    live
}

fn enqueue_effective_inputs(
    module: &ZirModule,
    nid: NodeId,
    rewrites: &FastHashMap<NodeId, IntervalSetRewrite>,
    work: &mut Vec<ValueId>,
) {
    match rewrites.get(&nid) {
        Some(IntervalSetRewrite::Test { scrut, .. }) => work.push(*scrut),
        Some(IntervalSetRewrite::Const(..)) => {}
        None => work.extend_from_slice(module.node_inputs(nid).unwrap_or(&[])),
    }
}
