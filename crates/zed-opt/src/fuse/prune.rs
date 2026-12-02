//! `O(V + E)` orphaned-pure-definition cleanup for fusion sweeps.
//!
//! After vertical or horizontal fusion marks producer/consumer loops dead,
//! auxiliary pure computations that fed ONLY those killed loops (such as
//! `len = ArrayLen(mid)`, `has = Lt(0, len)`, `zero = Const(0)`, dead producer
//! `ArrayMake`/`MapMake` inits, and fused High-ZIR `Lambda` arguments) must be
//! pruned before compaction so neither dangling SSA references nor spurious
//! use-counts on intermediates survive into subsequent fusion rounds.

use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::laws::index::RewriteBatch;

/// Cascade-deletes pure, non-failing definitions transitively orphaned by nodes
/// already marked dead in `batch`, strictly in `O(V + E)` time.
pub(crate) fn prune_orphaned_pure_defs(module: &ZirModule, batch: &mut RewriteBatch) {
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
        let any_live_out = module
            .node_outputs(def_nid)
            .unwrap_or(&[])
            .iter()
            .any(|&o| {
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
    batch: &RewriteBatch,
    by_region: &[Vec<NodeId>],
) -> (Vec<u32>, Vec<bool>) {
    let mut live_uses = vec![0u32; module.values.len()];
    let mut visited = vec![false; module.regions.len()];
    let mut queue = Vec::with_capacity(module.regions.len());

    for (_, func) in module.funcs.iter_enumerated() {
        enqueue_region(func.body, &mut visited, &mut queue);
    }
    let mut head = 0usize;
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
                    for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                        bump_use(&mut live_uses, batch.resolve(iv));
                    }
                    push_child_regions(module, nid, &mut visited, &mut queue);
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

fn seed_dead_node_inputs(module: &ZirModule, batch: &RewriteBatch) -> Vec<ValueId> {
    let mut worklist = Vec::new();
    let mut dead_regions = Vec::new();
    for (nid, _) in module.nodes.iter_enumerated() {
        if !batch.is_dead(nid) {
            continue;
        }
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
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
                for &iv in module.node_inputs(nid).unwrap_or(&[]) {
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
    batch: &RewriteBatch,
    nid: NodeId,
    by_region: &[Vec<NodeId>],
    live_regions: &mut [bool],
    live_uses: &mut [u32],
    worklist: &mut Vec<ValueId>,
) {
    for &iv in module.node_inputs(nid).unwrap_or(&[]) {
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
            for &cnid in reg.nodes.iter().chain(extras.iter()) {
                if !batch.is_dead(cnid) {
                    for &iv in module.node_inputs(cnid).unwrap_or(&[]) {
                        dec_use(live_uses, batch.resolve(iv), worklist);
                    }
                    collect_child_regions(module, cnid, &mut regions);
                }
            }
        }
    }
}

fn is_orphan_prunable(module: &ZirModule, nid: NodeId) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let pure_outs = module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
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

fn push_child_regions(
    module: &ZirModule,
    nid: NodeId,
    visited: &mut [bool],
    queue: &mut Vec<RegionId>,
) {
    let mut children = Vec::new();
    collect_child_regions(module, nid, &mut children);
    for cr in children {
        enqueue_region(cr, visited, queue);
    }
}

pub(crate) fn collect_child_regions(module: &ZirModule, nid: NodeId, out: &mut Vec<RegionId>) {
    if let Some(node) = module.nodes.get(nid) {
        match node.kind {
            NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
            NodeKind::Gamma { branches } => {
                out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                out.push(body);
                out.extend(
                    module
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .map(|a| a.handler),
                );
                out.extend(default_arm);
            }
            _ => {}
        }
    }
}
