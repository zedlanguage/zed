//! Low-level RVSDG ZIR node/value allocation, splicing, and cascading
//! dead-allocation cleanup for UMP-3A loop/branch Record SROA.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, ValueDef,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::InterprocSroaStats;

pub(crate) fn alloc_region_param_scalars(
    module: &mut ZirModule,
    rid: RegionId,
    orig_vid: ValueId,
    base_pos: usize,
    field_facts: &[EdgeFact],
) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(field_facts.len());
    for (k, fact) in field_facts.iter().enumerate() {
        let origin = ValueOrigin::RegionParam {
            region: rid,
            index: u32::try_from(base_pos + k).unwrap_or(u32::MAX),
        };
        let vid = if k == 0 {
            if let Some(def) = module.values.get_mut(orig_vid) {
                def.origin = origin;
            }
            module.edge_facts[orig_vid.index()] = fact.clone();
            orig_vid
        } else {
            let v = module.values.push(ValueDef {
                origin,
                region: rid,
                name: None,
            });
            module.edge_facts.push(fact.clone());
            v
        };
        out.push(vid);
    }
    out
}

pub(crate) fn alloc_node_out_scalars(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    reuse_first: Option<ValueId>,
    base_pos: usize,
    field_facts: &[EdgeFact],
) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(field_facts.len());
    for (k, fact) in field_facts.iter().enumerate() {
        let origin = ValueOrigin::NodeOutput {
            node: nid,
            index: u32::try_from(base_pos + k).unwrap_or(u32::MAX),
        };
        let vid = if k == 0
            && let Some(orig_vid) = reuse_first
        {
            if let Some(def) = module.values.get_mut(orig_vid) {
                def.origin = origin;
            }
            module.edge_facts[orig_vid.index()] = fact.clone();
            orig_vid
        } else {
            let v = module.values.push(ValueDef {
                origin,
                region: rid,
                name: None,
            });
            module.edge_facts.push(fact.clone());
            v
        };
        out.push(vid);
    }
    out
}

pub(crate) fn emit_record_gets(
    module: &mut ZirModule,
    rid: RegionId,
    rec_vid: ValueId,
    fields: &[SymId],
    field_facts: &[EdgeFact],
    span: Span,
    emitted: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(fields.len());
    for (&sym, fact) in fields.iter().zip(field_facts) {
        let in_span = push_pool(module, &[rec_vid]);
        let nid = module.nodes.push(Node {
            region: rid,
            kind: NodeKind::Prim(PrimOp::RecordGet(sym)),
            inputs: in_span,
            outputs: IdSpan::EMPTY,
        });
        module.node_spans.push(span);
        let vid = module.values.push(ValueDef {
            origin: ValueOrigin::NodeOutput {
                node: nid,
                index: 0,
            },
            region: rid,
            name: None,
        });
        module.edge_facts.push(fact.clone());
        let out_span = push_pool(module, &[vid]);
        if let Some(n) = module.nodes.get_mut(nid) {
            n.outputs = out_span;
        }
        emitted.push(nid);
        out.push(vid);
    }
    out
}

/// Emits a `RecordMake` node reusing `target_out` as its output `ValueId`.
pub(crate) fn emit_record_make_into(
    module: &mut ZirModule,
    rid: RegionId,
    fields: &[SymId],
    field_vals: &[ValueId],
    target_out: ValueId,
    span: Span,
    emitted: &mut Vec<NodeId>,
) {
    let mut make_ins = Vec::with_capacity(fields.len() * 2);
    for (&sym, &fv) in fields.iter().zip(field_vals) {
        let cid = module.consts.push(ConstVal::Atom(sym));
        let cnid = module.nodes.push(Node {
            region: rid,
            kind: NodeKind::Const(cid),
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        });
        module.node_spans.push(span);
        let kvid = module.values.push(ValueDef {
            origin: ValueOrigin::NodeOutput {
                node: cnid,
                index: 0,
            },
            region: rid,
            name: None,
        });
        module
            .edge_facts
            .push(EdgeFact::typed(ZirType::Atom(Some(sym))));
        let kout = push_pool(module, &[kvid]);
        if let Some(n) = module.nodes.get_mut(cnid) {
            n.outputs = kout;
        }
        emitted.push(cnid);
        make_ins.push(kvid);
        make_ins.push(fv);
    }
    let in_span = push_pool(module, &make_ins);
    let out_span = push_pool(module, &[target_out]);
    let mnid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Prim(PrimOp::RecordMake),
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    if let Some(def) = module.values.get_mut(target_out) {
        def.origin = ValueOrigin::NodeOutput {
            node: mnid,
            index: 0,
        };
        def.region = rid;
    }
    emitted.push(mnid);
}

pub(crate) fn splice_around_node(
    module: &mut ZirModule,
    rid: RegionId,
    anchor: NodeId,
    pre: Vec<NodeId>,
    post: Vec<NodeId>,
) {
    if let Some(reg) = module.regions.get_mut(rid)
        && let Some(pos) = reg.nodes.iter().position(|&n| n == anchor)
    {
        if !post.is_empty() {
            reg.nodes.splice((pos + 1)..(pos + 1), post);
        }
        if !pre.is_empty() {
            reg.nodes.splice(pos..pos, pre);
        }
    }
}

pub(crate) fn push_pool(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(vals.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(vals);
    IdSpan::new(start, len)
}

/// Applies value remaps, neutralizes dead projections, and cascades dead-allocation
/// cleanup over `RecordMake`/`RecordWith` chains in `O(V + E)`.
pub(crate) fn finalize_record_sroa(
    module: &mut ZirModule,
    val_remap: &FastHashMap<ValueId, ValueId>,
    dead_projs: &[NodeId],
    maybe_dead: &[NodeId],
    stats: &mut InterprocSroaStats,
) {
    let unit_cid = module.consts.push(ConstVal::Unit);
    for &pnid in dead_projs {
        neutralize(module, pnid, unit_cid);
    }
    if !val_remap.is_empty() {
        for (_, reg) in module.regions.iter_enumerated_mut() {
            for rv in &mut reg.results {
                *rv = resolve(val_remap, *rv);
            }
        }
        for idx in 0..module.nodes.len() {
            let nid = NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(range) = module
                .nodes
                .get(nid)
                .and_then(|n| n.inputs.checked_range(module.value_pool.len()))
            {
                for slot in &mut module.value_pool[range] {
                    *slot = resolve(val_remap, *slot);
                }
            }
        }
    }
    sweep_dead_record_nodes(module, maybe_dead, unit_cid, stats);
}

fn sweep_dead_record_nodes(
    module: &mut ZirModule,
    maybe_dead: &[NodeId],
    unit_cid: ConstId,
    stats: &mut InterprocSroaStats,
) {
    let mut use_counts = vec![0usize; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            use_counts[rv.index()] += 1;
        }
        for &nid in &reg.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                use_counts[iv.index()] += 1;
            }
        }
    }
    let candidate_set: FastHashSet<NodeId> = maybe_dead.iter().copied().collect();
    let mut worklist: Vec<NodeId> = candidate_set
        .iter()
        .copied()
        .filter(|&nid| {
            module
                .node_outputs(nid)
                .is_some_and(|outs| outs.len() == 1 && use_counts[outs[0].index()] == 0)
        })
        .collect();
    let mut killed: FastHashSet<NodeId> = FastHashSet::default();
    while let Some(nid) = worklist.pop() {
        if !killed.insert(nid) {
            continue;
        }
        let ins: Vec<ValueId> = module
            .node_inputs(nid)
            .map_or_else(Vec::new, <[ValueId]>::to_vec);
        neutralize(module, nid, unit_cid);
        stats.allocations_eliminated += 1;
        for iv in ins {
            use_counts[iv.index()] = use_counts[iv.index()].saturating_sub(1);
            if use_counts[iv.index()] == 0
                && let ValueOrigin::NodeOutput { node: prod, .. } =
                    module.values.as_slice()[iv.index()].origin
                && candidate_set.contains(&prod)
            {
                worklist.push(prod);
            }
        }
    }
}

fn resolve(val_remap: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..8 {
        if let Some(&next) = val_remap.get(&v)
            && next != v
        {
            v = next;
        } else {
            break;
        }
    }
    v
}

fn neutralize(module: &mut ZirModule, nid: NodeId, unit_cid: ConstId) {
    let outs: Vec<ValueId> = module
        .node_outputs(nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::EMPTY;
    }
    for vid in outs {
        module.edge_facts[vid.index()] = EdgeFact::typed(ZirType::Unit);
    }
}
