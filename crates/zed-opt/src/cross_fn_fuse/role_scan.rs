//! Structural collection-builder, exclusive-parameter-consumption, and local
//! loop-consumer scanners backing [`super::analyze`] and [`super::sites`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use crate::inline_small_clone::push_child_regions;

use super::analyze::CollectionRole;
use super::clone::{collect_subtree_regions, const_bool_of, const_i64_of};

pub(super) fn is_collection_candidate_param(module: &ZirModule, vid: ValueId) -> bool {
    matches!(
        module.edge_fact(vid).map(|f| &f.ty),
        Some(
            ZirType::Array(_)
                | ZirType::Range(_)
                | ZirType::Map(_, _)
                | ZirType::Set(_)
                | ZirType::Unknown
        )
    )
}

pub(super) fn value_is_fresh_collection(module: &ZirModule, vid: ValueId, depth: usize) -> bool {
    if depth > 6 {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node, index }) = module.values.get(vid).map(|d| d.origin)
    else {
        return false;
    };
    let Some(kind) = module.nodes.get(node).map(|n| n.kind) else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match kind {
        NodeKind::Prim(PrimOp::Reindex | PrimOp::Discard | PrimOp::Group | PrimOp::PrefixScan) => {
            true
        }
        NodeKind::Prim(PrimOp::TupleGet(i)) => ins.first().is_some_and(|&base| {
            tuple_or_record_field(module, base, Some(i), None)
                .is_some_and(|inner| value_is_fresh_collection(module, inner, depth + 1))
        }),
        NodeKind::Prim(PrimOp::RecordGet(sym)) => ins.first().is_some_and(|&base| {
            tuple_or_record_field(module, base, None, Some(sym))
                .is_some_and(|inner| value_is_fresh_collection(module, inner, depth + 1))
        }),
        NodeKind::Theta { body } => theta_slot_builds_collection(module, body, index as usize),
        NodeKind::Gamma { branches } => {
            let Some(brs) = module.gamma_branches(branches) else {
                return false;
            };
            if brs.len() != 2 || ins.is_empty() {
                return false;
            }
            if let Some(b) = const_bool_of(module, ins[0]) {
                return branch_mapped_result(
                    module,
                    &ins[1..],
                    brs[usize::from(b)],
                    index as usize,
                )
                .is_some_and(|v| value_is_fresh_collection(module, v, depth + 1));
            }
            gamma_wraps_collection_builder(module, &ins[1..], brs, index as usize, depth)
        }
        _ => false,
    }
}

fn tuple_or_record_field(
    module: &ZirModule,
    base: ValueId,
    tup_idx: Option<u32>,
    rec_sym: Option<zed_intern::SymId>,
) -> Option<ValueId> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(base)?.origin else {
        return None;
    };
    let ins = module.node_inputs(node)?;
    match (module.nodes.get(node)?.kind, tup_idx, rec_sym) {
        (NodeKind::Prim(PrimOp::TupleMake), Some(i), None) => ins.get(i as usize).copied(),
        (NodeKind::Prim(PrimOp::RecordMake), None, Some(sym)) => {
            for pair in ins.as_chunks::<2>().0 {
                if let ValueOrigin::NodeOutput { node: kn, .. } = module.values.get(pair[0])?.origin
                    && let NodeKind::Const(cid) = module.nodes.get(kn)?.kind
                    && matches!(module.const_val(cid), Some(ConstVal::Atom(s)) if *s == sym)
                {
                    return Some(pair[1]);
                }
            }
            None
        }
        _ => None,
    }
}

fn branch_mapped_result(
    module: &ZirModule,
    fwd: &[ValueId],
    br: RegionId,
    out_slot: usize,
) -> Option<ValueId> {
    let reg = module.regions.get(br)?;
    let rv = *reg.results.get(out_slot)?;
    Some(
        reg.params
            .iter()
            .position(|&p| p == rv)
            .and_then(|pi| fwd.get(pi).copied())
            .unwrap_or(rv),
    )
}

fn is_empty_coll_init(module: &ZirModule, vid: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|d| d.origin)
    else {
        return false;
    };
    matches!(
        module.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Prim(
            PrimOp::ArrayMake | PrimOp::MapMake | PrimOp::SetMake | PrimOp::SeqMake
        ))
    ) && module.node_inputs(node).unwrap_or(&[]).is_empty()
}

fn theta_slot_builds_collection(module: &ZirModule, body: RegionId, slot: usize) -> bool {
    let Some(reg) = module.regions.get(body) else {
        return false;
    };
    if slot >= reg.params.len() || 1 + slot >= reg.results.len() {
        return false;
    }
    let has_builder_op = collect_subtree_regions(module, body)
        .into_iter()
        .any(|rid| {
            module.regions.get(rid).is_some_and(|r| {
                r.nodes.iter().any(|&nid| {
                    matches!(
                        module.nodes.get(nid).map(|n| n.kind),
                        Some(NodeKind::Prim(
                            PrimOp::ArrayPush | PrimOp::MapSet | PrimOp::SetInsert
                        ))
                    )
                })
            })
        });
    has_builder_op && reg.results[1 + slot] != reg.params[slot]
}

fn gamma_wraps_collection_builder(
    module: &ZirModule,
    fwd: &[ValueId],
    brs: &[RegionId],
    out_slot: usize,
    depth: usize,
) -> bool {
    let check = |z: RegionId, r: RegionId| -> bool {
        branch_mapped_result(module, fwd, z, out_slot)
            .is_some_and(|iv| is_empty_coll_init(module, iv))
            && module
                .regions
                .get(r)
                .and_then(|reg| reg.results.get(out_slot).copied())
                .is_some_and(|rv| value_is_fresh_collection(module, rv, depth + 1))
    };
    check(brs[0], brs[1]) || check(brs[1], brs[0])
}

pub(super) fn param_is_exclusively_consumed(
    module: &ZirModule,
    body: RegionId,
    regions: &[RegionId],
    p_idx: usize,
    p_vid: ValueId,
    callee_roles: &[CollectionRole],
) -> bool {
    let mut aliases: FastHashSet<ValueId> = FastHashSet::default();
    aliases.insert(p_vid);
    if let Some(breg) = module.regions.get(body) {
        for &nid in &breg.nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::LoadParam { index }) if index as usize == p_idx
            ) && let Some(&ov) = module.node_outputs(nid).and_then(|o| o.first())
            {
                aliases.insert(ov);
            }
        }
    }
    propagate_forwarded_aliases(module, regions, &mut aliases);
    verify_collection_alias_uses(module, body, regions, &aliases, callee_roles)
}

fn forward_alias_edges(module: &ZirModule, nid: NodeId, cur: ValueId, out: &mut Vec<ValueId>) {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Gamma { branches }) => {
            for (fi, _) in ins.iter().skip(1).enumerate().filter(|(_, v)| **v == cur) {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    if let Some(&bp) = module.regions.get(br).and_then(|r| r.params.get(fi)) {
                        out.push(bp);
                    }
                }
            }
        }
        Some(NodeKind::Theta { body: tb }) => {
            for (ti, _) in ins.iter().enumerate().filter(|(_, v)| **v == cur) {
                if let Some(&tp) = module.regions.get(tb).and_then(|r| r.params.get(ti)) {
                    out.push(tp);
                }
            }
        }
        _ => {}
    }
}

fn propagate_forwarded_aliases(
    module: &ZirModule,
    regions: &[RegionId],
    aliases: &mut FastHashSet<ValueId>,
) {
    let mut work: Vec<ValueId> = aliases.iter().copied().collect();
    let mut next = Vec::new();
    while let Some(cur) = work.pop() {
        for &rid in regions {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                next.clear();
                forward_alias_edges(module, nid, cur, &mut next);
                for v in next.drain(..) {
                    if aliases.insert(v) {
                        work.push(v);
                    }
                }
            }
        }
    }
}

fn is_collection_read_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayLen
            | PrimOp::RangeLen
            | PrimOp::MapLen
            | PrimOp::SetLen
            | PrimOp::MapKeys
            | PrimOp::MapValues
            | PrimOp::SeqOrderedValues
            | PrimOp::ArrayGet
            | PrimOp::RangeGet
            | PrimOp::MapGet
            | PrimOp::MapContains
            | PrimOp::SetContains
            | PrimOp::Reindex
            | PrimOp::Discard
            | PrimOp::Group
            | PrimOp::PrefixScan
            | PrimOp::ParFold
    )
}

fn verify_collection_alias_uses(
    module: &ZirModule,
    root: RegionId,
    regions: &[RegionId],
    aliases: &FastHashSet<ValueId>,
    callee_roles: &[CollectionRole],
) -> bool {
    let mut read_count = 0usize;
    for &rid in regions {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        if (rid == root && reg.results.iter().any(|r| aliases.contains(r)))
            || (rid != root
                && reg
                    .results
                    .iter()
                    .any(|r| aliases.contains(r) && !reg.params.contains(r)))
        {
            return false;
        }
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if matches!(kind, NodeKind::Return) {
                continue;
            }
            for (slot, &iv) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                if !aliases.contains(&iv) {
                    continue;
                }
                match kind {
                    NodeKind::Gamma { .. } if slot >= 1 => {}
                    NodeKind::Theta { .. } => {}
                    NodeKind::Prim(op) if slot == 0 && is_collection_read_prim(op) => {
                        read_count += 1;
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(sub),
                    } if callee_roles
                        .get(sub.index())
                        .and_then(|r| r.consumed_param())
                        == Some(u32::try_from(slot).unwrap_or(u32::MAX)) =>
                    {
                        read_count += 1;
                    }
                    _ => return false,
                }
            }
        }
    }
    read_count > 0
}

pub(super) fn value_in_keypaths(module: &ZirModule, target: ValueId) -> bool {
    module.keypaths.iter().any(|kp| {
        kp.value == target
            || kp.source == Some(target)
            || kp
                .keypath
                .as_slice()
                .iter()
                .any(|s| s.dynamic_value() == Some(target))
    })
}

pub(super) fn is_local_loop_consumer(module: &ZirModule, loop_nid: NodeId, mid: ValueId) -> bool {
    if module.node_outputs(loop_nid).unwrap_or(&[]).contains(&mid)
        || !matches!(
            module.nodes.get(loop_nid).map(|n| n.kind),
            Some(NodeKind::Gamma { .. } | NodeKind::Theta { .. })
        )
    {
        return false;
    }
    let mut sub_regions = Vec::new();
    if let Some(node) = module.nodes.get(loop_nid) {
        let mut seeds = Vec::new();
        push_child_regions(module, node.kind, &mut seeds);
        for s in seeds {
            sub_regions.extend(collect_subtree_regions(module, s));
        }
    }
    let mut aliases: FastHashSet<ValueId> = [mid].into_iter().collect();
    let mut entry = Vec::new();
    forward_alias_edges(module, loop_nid, mid, &mut entry);
    aliases.extend(entry);
    propagate_forwarded_aliases(module, &sub_regions, &mut aliases);
    verify_collection_alias_uses(module, RegionId(u32::MAX), &sub_regions, &aliases, &[])
}

pub(super) fn verify_local_len_exclusivity(
    module: &ZirModule,
    all_regions: &[RegionId],
    rid: RegionId,
    local_len_nodes: &[NodeId],
    local_loop_nodes: &[NodeId],
) -> bool {
    if local_len_nodes.is_empty() {
        return true;
    }
    if local_loop_nodes.is_empty() {
        return false;
    }
    let mut loop_sub_regions: FastHashSet<RegionId> = FastHashSet::default();
    for &ln in local_loop_nodes {
        if let Some(node) = module.nodes.get(ln) {
            let mut seeds = Vec::new();
            push_child_regions(module, node.kind, &mut seeds);
            for s in seeds {
                loop_sub_regions.extend(collect_subtree_regions(module, s));
            }
        }
    }
    for &len_nid in local_len_nodes {
        let Some(&len_v) = module.node_outputs(len_nid).and_then(|o| o.first()) else {
            return false;
        };
        if value_in_keypaths(module, len_v) {
            return false;
        }
        for &crid in all_regions {
            if loop_sub_regions.contains(&crid) {
                continue;
            }
            let Some(creg) = module.regions.get(crid) else {
                continue;
            };
            if creg.results.contains(&len_v) {
                return false;
            }
            for &unid in &creg.nodes {
                if !matches!(
                    module.nodes.get(unid).map(|n| n.kind),
                    Some(NodeKind::Return)
                ) && module.node_inputs(unid).unwrap_or(&[]).contains(&len_v)
                    && (crid != rid
                        || (!local_loop_nodes.contains(&unid)
                            && !is_len_gt_zero_for_loops(
                                module,
                                all_regions,
                                rid,
                                unid,
                                len_v,
                                local_loop_nodes,
                            )))
                {
                    return false;
                }
            }
        }
    }
    true
}

fn is_len_gt_zero_for_loops(
    module: &ZirModule,
    all_regions: &[RegionId],
    rid: RegionId,
    cmp_nid: NodeId,
    len_v: ValueId,
    local_loop_nodes: &[NodeId],
) -> bool {
    let ins = module.node_inputs(cmp_nid).unwrap_or(&[]);
    let ok = ins.len() == 2
        && match module.nodes.get(cmp_nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::Lt)) => {
                const_i64_of(module, ins[0]) == Some(0) && ins[1] == len_v
            }
            Some(NodeKind::Prim(PrimOp::Gt)) => {
                ins[0] == len_v && const_i64_of(module, ins[1]) == Some(0)
            }
            _ => false,
        };
    if !ok {
        return false;
    }
    let Some(&pred_v) = module.node_outputs(cmp_nid).and_then(|o| o.first()) else {
        return false;
    };
    if value_in_keypaths(module, pred_v) {
        return false;
    }
    for &crid in all_regions {
        let Some(creg) = module.regions.get(crid) else {
            continue;
        };
        if creg.results.contains(&pred_v) {
            return false;
        }
        for &unid in &creg.nodes {
            if matches!(
                module.nodes.get(unid).map(|n| n.kind),
                Some(NodeKind::Return)
            ) || !module.node_inputs(unid).unwrap_or(&[]).contains(&pred_v)
            {
                continue;
            }
            if crid != rid
                || !local_loop_nodes.contains(&unid)
                || module.node_inputs(unid).and_then(|i| i.first()) != Some(&pred_v)
            {
                return false;
            }
        }
    }
    true
}
