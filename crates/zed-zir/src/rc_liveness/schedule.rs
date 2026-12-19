//! Live-range-tightening pure-read scheduler for [`crate::rc_liveness`].
//!
//! Hoists live, pure, total, non-consuming borrow-read operations (and their pure
//! scalar/constant dependency cones) ahead of independent CoW mutators,
//! control-flow nodes (`Gamma`, `ElseHandle`, `Theta`), and calls that consume
//! the same RC-tracked value. All data dependencies and the relative order of
//! anchored nodes are strictly preserved.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::{BitSet, Id};

use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{
    NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
};
use crate::prim_meta::prim_is_cow_mutator;

use super::tree::RegionTreeIndex;
use super::{collect_child_regions, for_each_local_producer_tree};

/// Pure, total, non-consuming borrow reads whose earlier evaluation shortens
/// RC live ranges and enables `rc == 1` reuse, moves, and early drops.
#[inline]
const fn is_pure_borrow_read_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::RecordGet(_)
            | PrimOp::TupleGet(_)
            | PrimOp::ArrayLen
            | PrimOp::ArrayGet
            | PrimOp::MapLen
            | PrimOp::MapGet
            | PrimOp::MapContains
            | PrimOp::SetLen
            | PrimOp::SetContains
            | PrimOp::BytesLen
            | PrimOp::BytesGet
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::StrByteAt
            | PrimOp::StrCharAt
            | PrimOp::RangeLen
            | PrimOp::RangeGet
            | PrimOp::RangeContains
            | PrimOp::AtomIs(_)
            | PrimOp::AtomTag
            | PrimOp::AtomPayload
            | PrimOp::IsAnyAtom
    )
}

/// Pure, total, non-consuming nodes safe to move ahead of independent anchored
/// nodes when feeding a promoted borrow-read of an RC-tracked value.
#[inline]
const fn is_pure_hoist_dep(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) => true,
        NodeKind::Prim(op) => {
            is_pure_borrow_read_prim(op)
                || matches!(
                    op,
                    PrimOp::Add
                        | PrimOp::Sub
                        | PrimOp::Mul
                        | PrimOp::Neg
                        | PrimOp::Abs
                        | PrimOp::Eq
                        | PrimOp::Ne
                        | PrimOp::Lt
                        | PrimOp::Le
                        | PrimOp::Gt
                        | PrimOp::Ge
                        | PrimOp::And
                        | PrimOp::Or
                        | PrimOp::Not
                        | PrimOp::Xor
                        | PrimOp::BitAnd
                        | PrimOp::BitOr
                        | PrimOp::BitXor
                        | PrimOp::BitNot
                        | PrimOp::Shl
                        | PrimOp::Shr
                )
        }
        _ => false,
    }
}

/// Consumers where avoiding an `rc == 2` duplicate unlocks in-place CoW reuse,
/// `moved_outer` ownership transfer, outcome restitution, or `DismantleTake`.
#[inline]
const fn is_cow_or_ctrl_consumer(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Prim(op) => prim_is_cow_mutator(op),
        NodeKind::Gamma { .. }
        | NodeKind::ElseHandle { .. }
        | NodeKind::Theta { .. }
        | NodeKind::Apply { .. } => true,
        _ => false,
    }
}

#[inline]
fn value_needs_rc(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(EdgeFact::needs_rc)
}

fn else_body_result_node(module: &ZirModule, rid: RegionId, region: &Region) -> Option<NodeId> {
    if region.kind != RegionKind::ElseBody || region.results.len() != 1 {
        return None;
    }
    let def = module.values.get(region.results[0])?;
    if def.region != rid {
        return None;
    }
    match def.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

/// Reorders a valid topological `base_order` of `rid` in `O((V + E) log V)` time
/// by hoisting live pure RC borrow-reads ahead of independent CoW/control consumers
/// of the same RC value, taking an `O(V + E)` fast path when no conflict exists.
pub(super) fn tighten_region_order(
    module: &ZirModule,
    rid: RegionId,
    region: &Region,
    base_order: Vec<NodeId>,
    tree: &RegionTreeIndex,
    (local_pos, child_buf, seen, touched): (
        &mut [u32],
        &mut Vec<RegionId>,
        &mut BitSet,
        &mut Vec<ValueId>,
    ),
) -> Result<Vec<NodeId>, ZirError> {
    if base_order.len() <= 1 {
        return Ok(base_order);
    }
    let pinned_result = else_body_result_node(module, rid, region);
    let Some((anchored, mut promote)) = classify_nodes(
        module,
        &base_order,
        tree,
        pinned_result,
        child_buf,
        (seen, touched),
    )?
    else {
        return Ok(base_order);
    };

    for (pos, &nid) in base_order.iter().enumerate() {
        local_pos[nid.index()] = u32::try_from(pos).unwrap_or(u32::MAX);
    }
    let (succs, indeg) = build_schedule_dag(
        module,
        rid,
        &base_order,
        tree,
        local_pos,
        child_buf,
        &anchored,
    )?;
    let has_live_promote = prune_dead_promotions(module, region, &base_order, &succs, &mut promote);
    if has_live_promote {
        propagate_promote_cones(
            module,
            rid,
            &base_order,
            tree,
            local_pos,
            child_buf,
            &anchored,
            &mut promote,
        )?;
    }
    for &nid in &base_order {
        local_pos[nid.index()] = u32::MAX;
    }
    if !has_live_promote {
        return Ok(base_order);
    }
    Ok(run_priority_kahn(&base_order, &promote, &succs, indeg))
}

fn prune_dead_promotions(
    module: &ZirModule,
    region: &Region,
    base_order: &[NodeId],
    succs: &[Vec<usize>],
    promote: &mut [bool],
) -> bool {
    let mut any_live = false;
    for (pos, &nid) in base_order.iter().enumerate() {
        if !promote[pos] {
            continue;
        }
        let used = !succs[pos].is_empty()
            || module
                .node_outputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|out| region.results.contains(out));
        if used {
            any_live = true;
        } else {
            promote[pos] = false;
        }
    }
    any_live
}

type PromotionMasks = (Vec<bool>, Vec<bool>);

fn classify_nodes(
    module: &ZirModule,
    base_order: &[NodeId],
    tree: &RegionTreeIndex,
    pinned_result: Option<NodeId>,
    child_buf: &mut Vec<RegionId>,
    (consumed_rc, touched): (&mut BitSet, &mut Vec<ValueId>),
) -> Result<Option<PromotionMasks>, ZirError> {
    let n = base_order.len();
    let mut anchored = vec![false; n];
    let mut promote = vec![false; n];
    let mut has_candidate = false;
    let res = (|| -> Result<bool, ZirError> {
        for (pos, &nid) in base_order.iter().enumerate() {
            let Some(node) = module.nodes.get(nid) else {
                return Ok(false);
            };
            if matches!(node.kind, NodeKind::Prim(PrimOp::WriteHoleSlot)) {
                return Ok(false);
            }
            let is_anc = pinned_result == Some(nid) || !is_pure_hoist_dep(node.kind);
            anchored[pos] = is_anc;
            if is_anc {
                if is_cow_or_ctrl_consumer(node.kind) {
                    record_consumed_rc(
                        module,
                        nid,
                        node.kind,
                        tree,
                        child_buf,
                        consumed_rc,
                        touched,
                    )?;
                }
            } else if let NodeKind::Prim(op) = node.kind
                && is_pure_borrow_read_prim(op)
                && module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .any(|&inp| consumed_rc.contains(inp.index()))
            {
                promote[pos] = true;
                has_candidate = true;
            }
        }
        Ok(has_candidate)
    })();
    for vid in touched.drain(..) {
        consumed_rc.remove(vid.index());
    }
    Ok(res?.then_some((anchored, promote)))
}

fn record_consumed_rc(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    tree: &RegionTreeIndex,
    child_buf: &mut Vec<RegionId>,
    consumed_rc: &mut BitSet,
    touched: &mut Vec<ValueId>,
) -> Result<(), ZirError> {
    for &inp in module.node_inputs(nid).unwrap_or(&[]) {
        if value_needs_rc(module, inp) && consumed_rc.insert(inp.index()) {
            touched.push(inp);
        }
    }
    child_buf.clear();
    collect_child_regions(module, kind, child_buf)?;
    for &child in child_buf.iter() {
        for &ov in tree.outer_live_in(child) {
            if value_needs_rc(module, ov) && consumed_rc.insert(ov.index()) {
                touched.push(ov);
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "reverse cone propagation shares module, region tree, and reusable scratch buffers"
)]
fn propagate_promote_cones(
    module: &ZirModule,
    rid: RegionId,
    base_order: &[NodeId],
    tree: &RegionTreeIndex,
    local_pos: &[u32],
    child_buf: &mut Vec<RegionId>,
    anchored: &[bool],
    promote: &mut [bool],
) -> Result<(), ZirError> {
    let n = base_order.len();
    for pos in (0..n).rev() {
        if !promote[pos] {
            continue;
        }
        for_each_local_producer_tree(module, rid, base_order[pos], tree, child_buf, |def_nid| {
            let dp = local_pos[def_nid.index()] as usize;
            if dp < n && !anchored[dp] {
                promote[dp] = true;
            }
        })?;
    }
    Ok(())
}

fn build_schedule_dag(
    module: &ZirModule,
    rid: RegionId,
    base_order: &[NodeId],
    tree: &RegionTreeIndex,
    local_pos: &[u32],
    child_buf: &mut Vec<RegionId>,
    anchored: &[bool],
) -> Result<(Vec<Vec<usize>>, Vec<u32>), ZirError> {
    let n = base_order.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg: Vec<u32> = vec![0; n];
    let mut prev_anchored: Option<usize> = None;

    for (pos, &nid) in base_order.iter().enumerate() {
        for_each_local_producer_tree(module, rid, nid, tree, child_buf, |def_nid| {
            let dp = local_pos[def_nid.index()] as usize;
            if dp < n {
                succs[dp].push(pos);
                indeg[pos] += 1;
            }
        })?;
        if anchored[pos] {
            if let Some(prev) = prev_anchored {
                succs[prev].push(pos);
                indeg[pos] += 1;
            }
            prev_anchored = Some(pos);
        }
    }
    Ok((succs, indeg))
}

fn run_priority_kahn(
    base_order: &[NodeId],
    promote: &[bool],
    succs: &[Vec<usize>],
    mut indeg: Vec<u32>,
) -> Vec<NodeId> {
    let n = base_order.len();
    let mut heap: BinaryHeap<Reverse<(u8, usize)>> = BinaryHeap::with_capacity(n);
    for (pos, &deg) in indeg.iter().enumerate() {
        if deg == 0 {
            heap.push(Reverse((u8::from(!promote[pos]), pos)));
        }
    }
    let mut out = Vec::with_capacity(n);
    while let Some(Reverse((_, pos))) = heap.pop() {
        out.push(base_order[pos]);
        for &next in &succs[pos] {
            indeg[next] -= 1;
            if indeg[next] == 0 {
                heap.push(Reverse((u8::from(!promote[next]), next)));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests;
