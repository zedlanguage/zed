//! `O(V + E)` iterative orphaned-pure-definition cleanup for fusion replay.

use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule};

use super::index::{EditBatch, collect_child_regions, node_ins, node_outs};
pub(crate) use super::unique_alias::{
    downgrade_shared_container_aliases, find_multi_use_unique_values,
};

/// Cascade-deletes pure, non-failing definitions transitively orphaned by nodes
/// marked dead in `batch`, strictly in `O(V + E)` time.
pub(crate) fn prune_orphaned_pure_defs(module: &ZirModule, batch: &mut EditBatch) {
    let by_region = index_insertions_by_region(module, &batch.insert_before);
    let (mut live_uses, mut live_regions) = compute_live_use_counts(module, batch, &by_region);
    let mut worklist = seed_dead_node_inputs(module, batch);

    while let Some(v) = worklist.pop() {
        let Some(ValueOrigin::NodeOutput { node: def_nid, .. }) =
            module.values.get(v).map(|vd| vd.origin)
        else {
            continue;
        };
        let is_live_region = module
            .nodes
            .get(def_nid)
            .and_then(|n| live_regions.get(n.region.index()).copied())
            .unwrap_or(false);
        if !is_live_region || batch.is_dead(def_nid) || !is_orphan_prunable(module, def_nid) {
            continue;
        }
        let any_live_out = node_outs(module, def_nid).iter().any(|&o| {
            let ro = batch.resolve(o);
            live_uses.get(o.index()).copied().unwrap_or(0) > 0
                || live_uses.get(ro.index()).copied().unwrap_or(0) > 0
        });
        if any_live_out {
            continue;
        }
        batch.mark_dead(def_nid);
        decrement_node_uses(
            module,
            batch,
            def_nid,
            &by_region,
            &mut live_regions,
            &mut live_uses,
            &mut worklist,
        );
    }
}

fn index_insertions_by_region(
    module: &ZirModule,
    insertions: &[(RegionId, NodeId, NodeId)],
) -> Vec<Vec<NodeId>> {
    let mut by_region = vec![Vec::new(); module.regions.len()];
    for &(rid, _anchor, helper) in insertions {
        if let Some(slot) = by_region.get_mut(rid.index()) {
            slot.push(helper);
        }
    }
    by_region
}

fn compute_live_use_counts(
    module: &ZirModule,
    batch: &EditBatch,
    by_region: &[Vec<NodeId>],
) -> (Vec<u32>, Vec<bool>) {
    let mut live_uses = vec![0u32; module.values.len()];
    let mut visited = vec![false; module.regions.len()];
    let mut queue = Vec::with_capacity(module.regions.len());
    for (_, func) in module.funcs.iter_enumerated() {
        enqueue_region(func.body, &mut visited, &mut queue);
    }
    let mut head = 0usize;
    let mut child_buf = Vec::new();
    while head < queue.len() {
        let rid = queue[head];
        head += 1;
        if let Some(reg) = module.regions.get(rid) {
            for &rv in &reg.results {
                bump_use(&mut live_uses, batch.resolve(rv));
            }
            let extras = by_region.get(rid.index()).map_or(&[][..], Vec::as_slice);
            for &nid in reg.nodes.iter().chain(extras.iter()) {
                if !batch.is_dead(nid) {
                    for &iv in node_ins(module, nid) {
                        bump_use(&mut live_uses, batch.resolve(iv));
                    }
                    child_buf.clear();
                    collect_child_regions(module, nid, &mut child_buf);
                    for &cr in &child_buf {
                        enqueue_region(cr, &mut visited, &mut queue);
                    }
                }
            }
        }
    }
    for kp in &module.keypaths {
        bump_use(&mut live_uses, batch.resolve(kp.value));
        if let Some(src) = kp.source {
            bump_use(&mut live_uses, batch.resolve(src));
        }
        for step in kp.keypath.as_slice() {
            if let Some(dv) = step.dynamic_value() {
                bump_use(&mut live_uses, batch.resolve(dv));
            }
        }
    }
    (live_uses, visited)
}

fn seed_dead_node_inputs(module: &ZirModule, batch: &EditBatch) -> Vec<ValueId> {
    let mut worklist = Vec::new();
    let mut dead_regions = Vec::new();
    for (nid, _) in module.nodes.iter_enumerated() {
        if !batch.is_dead(nid) {
            continue;
        }
        for &iv in node_ins(module, nid) {
            worklist.push(batch.resolve(iv));
        }
        collect_child_regions(module, nid, &mut dead_regions);
    }
    while let Some(rid) = dead_regions.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &rv in &reg.results {
                worklist.push(batch.resolve(rv));
            }
            for &nid in &reg.nodes {
                for &iv in node_ins(module, nid) {
                    worklist.push(batch.resolve(iv));
                }
                collect_child_regions(module, nid, &mut dead_regions);
            }
        }
    }
    worklist
}

fn decrement_node_uses(
    module: &ZirModule,
    batch: &EditBatch,
    nid: NodeId,
    by_region: &[Vec<NodeId>],
    live_regions: &mut [bool],
    live_uses: &mut [u32],
    worklist: &mut Vec<ValueId>,
) {
    for &iv in node_ins(module, nid) {
        dec_use(live_uses, batch.resolve(iv), worklist);
    }
    let mut regions = Vec::new();
    collect_child_regions(module, nid, &mut regions);
    while let Some(rid) = regions.pop() {
        if let Some(slot) = live_regions.get_mut(rid.index())
            && *slot
            && let Some(reg) = module.regions.get(rid)
        {
            *slot = false;
            for &rv in &reg.results {
                dec_use(live_uses, batch.resolve(rv), worklist);
            }
            let extras = by_region.get(rid.index()).map_or(&[][..], Vec::as_slice);
            for &cnid in reg
                .nodes
                .iter()
                .chain(extras.iter())
                .filter(|&&n| !batch.is_dead(n))
            {
                for &iv in node_ins(module, cnid) {
                    dec_use(live_uses, batch.resolve(iv), worklist);
                }
                collect_child_regions(module, cnid, &mut regions);
            }
        }
    }
}

fn is_orphan_prunable(module: &ZirModule, nid: NodeId) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let pure_outs = node_outs(module, nid).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    });
    pure_outs
        && match node.kind {
            NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Lambda { .. } => true,
            NodeKind::Prim(op) => matches!(
                op,
                PrimOp::ArrayLen
                    | PrimOp::RangeLen
                    | PrimOp::MapLen
                    | PrimOp::Lt
                    | PrimOp::Le
                    | PrimOp::Gt
                    | PrimOp::Ge
                    | PrimOp::Eq
                    | PrimOp::Ne
                    | PrimOp::Not
                    | PrimOp::And
                    | PrimOp::Or
                    | PrimOp::Add
                    | PrimOp::Sub
                    | PrimOp::Mul
                    | PrimOp::BitAnd
                    | PrimOp::BitOr
                    | PrimOp::BitXor
                    | PrimOp::ArrayMake
                    | PrimOp::MapMake
                    | PrimOp::SetMake
                    | PrimOp::SeqMake
                    | PrimOp::TupleMake
                    | PrimOp::RecordMake
                    | PrimOp::RangeMake { .. }
            ),
            _ => false,
        }
}

fn bump_use(live_uses: &mut [u32], v: ValueId) {
    if let Some(c) = live_uses.get_mut(v.index()) {
        *c = c.saturating_add(1);
    }
}

fn dec_use(live_uses: &mut [u32], v: ValueId, worklist: &mut Vec<ValueId>) {
    if let Some(c) = live_uses.get_mut(v.index())
        && *c > 0
    {
        *c -= 1;
        if *c == 0 {
            worklist.push(v);
        }
    }
}

fn enqueue_region(rid: RegionId, visited: &mut [bool], queue: &mut Vec<RegionId>) {
    if let Some(slot) = visited.get_mut(rid.index())
        && !*slot
    {
        *slot = true;
        queue.push(rid);
    }
}
