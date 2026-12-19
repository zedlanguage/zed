//! `PrimOp::RecordWith` chain classification and exclusivity verification for
//! [`super::theta_unpack_state`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::wave_o8_util::push_child_regions;

use super::{
    AggregateShape, ClassifiedMake, MAX_UNPACK_ARITY, NextFieldSource, extract_record_make_fields,
};

struct RecordWithChain {
    base: ValueId,
    makes: Vec<(NodeId, ValueId)>,
    updates: FastHashMap<SymId, ValueId>,
    last_nid: Option<NodeId>,
}

fn walk_record_with_chain(
    module: &ZirModule,
    body_rid: RegionId,
    start: ValueId,
) -> Option<RecordWithChain> {
    let mut chain_makes = Vec::new();
    let mut updates: FastHashMap<SymId, ValueId> = FastHashMap::default();
    let mut cur = start;
    let mut last_with_nid = None;
    for _ in 0..=(MAX_UNPACK_ARITY * 2) {
        let def = module.values.get(cur)?;
        if def.region != body_rid {
            break;
        }
        let ValueOrigin::NodeOutput { node: nid, .. } = def.origin else {
            break;
        };
        let Some(NodeKind::Prim(PrimOp::RecordWith(sym))) = module.nodes.get(nid).map(|n| n.kind)
        else {
            break;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        if ins.len() != 2 {
            return None;
        }
        updates.entry(sym).or_insert(ins[1]);
        chain_makes.push((nid, cur));
        last_with_nid = Some(nid);
        cur = ins[0];
    }
    (!chain_makes.is_empty()).then_some(RecordWithChain {
        base: cur,
        makes: chain_makes,
        updates,
        last_nid: last_with_nid,
    })
}

pub(super) fn classify_record_with_chain(
    module: &ZirModule,
    body_rid: RegionId,
    param_val: ValueId,
    init_val: ValueId,
    next_val: ValueId,
) -> Option<ClassifiedMake> {
    let RecordWithChain {
        base: cur,
        makes: mut chain_makes,
        updates,
        last_nid: last_with_nid,
    } = walk_record_with_chain(module, body_rid, next_val)?;
    if cur == param_val {
        let ZirType::Record(fields) = &module.edge_fact(init_val)?.ty else {
            return None;
        };
        if fields.is_empty() || fields.len() > MAX_UNPACK_ARITY {
            return None;
        }
        let (mut keys, mut seen) = (Vec::with_capacity(fields.len()), FastHashSet::default());
        for (k, _) in fields {
            if !seen.insert(*k) {
                return None;
            }
            keys.push(*k);
        }
        if !updates.keys().all(|k| seen.contains(k)) {
            return None;
        }
        let next_fields = keys
            .iter()
            .enumerate()
            .map(|(idx, k)| match updates.get(k) {
                Some(&v) => NextFieldSource::Value(v),
                None => NextFieldSource::SelfParam(idx),
            })
            .collect();
        return Some((
            chain_makes,
            AggregateShape::Record { keys },
            next_fields,
            last_with_nid,
        ));
    }
    let def = module.values.get(cur)?;
    if def.region != body_rid {
        return None;
    }
    let ValueOrigin::NodeOutput { node: base_nid, .. } = def.origin else {
        return None;
    };
    if !matches!(
        module.nodes.get(base_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::RecordMake))
    ) {
        return None;
    }
    let (keys, vals) = extract_record_make_fields(module, module.node_inputs(base_nid)?)?;
    if !updates.keys().all(|k| keys.contains(k)) {
        return None;
    }
    let next_fields = keys
        .iter()
        .zip(vals)
        .map(|(k, base_v)| NextFieldSource::Value(updates.get(k).copied().unwrap_or(base_v)))
        .collect();
    chain_makes.push((base_nid, cur));
    Some((
        chain_makes,
        AggregateShape::Record { keys },
        next_fields,
        None,
    ))
}

/// Returns `true` iff every node in a `param_val`-rooted `RecordWith` chain is
/// exclusively consumed within the chain itself and `body_rid.results[slot + 1]`.
pub(super) fn record_with_chain_is_exclusive(
    module: &ZirModule,
    body_rid: RegionId,
    chain: &[(NodeId, ValueId)],
    slot: usize,
) -> bool {
    let nodes: FastHashSet<NodeId> = chain.iter().map(|&(n, _)| n).collect();
    let vals: FastHashSet<ValueId> = chain.iter().map(|&(_, v)| v).collect();
    let top_val = chain[0].1;
    let mut stack = vec![(body_rid, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for (ri, &rv) in reg.results.iter().enumerate() {
                if vals.contains(&rv) && !(rid == body_rid && ri == slot + 1 && rv == top_val) {
                    return false;
                }
            }
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if !matches!(node.kind, NodeKind::Return)
                    && !nodes.contains(&nid)
                    && module
                        .node_inputs(nid)
                        .unwrap_or(&[])
                        .iter()
                        .any(|v| vals.contains(v))
                {
                    return false;
                }
                push_child_regions(module, node.kind, false, &mut stack);
            }
        }
    }
    true
}
