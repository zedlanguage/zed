//! Producer-affinity, struct/tuple aggregate lane matching, and shuffle
//! producer-pack matching helpers for SLP vectorization (`O(1)` per lane).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};

use super::MAX_SLP_LANES;
use super::mem::{IndexBase, classify_index};

/// Result of matching a candidate operand lane vector against already-packed producers.
pub(super) enum PackInputMatch {
    /// Lanes come from the same producer pack in identity order (`0, 1, ..., k-1`).
    Identity(usize),
    /// Lanes come from the same producer pack in a permuted/shuffled order.
    Shuffle(usize),
    /// Lanes do not share a single producer pack.
    None,
}

/// Identifies whether `vid` is projected from a struct (`RecordGet`) or tuple (`TupleGet`).
/// Returns `(aggregate_value, is_record, field_key)`.
pub(super) fn aggregate_lane_source(
    module: &ZirModule,
    vid: ValueId,
) -> Option<(ValueId, bool, u32)> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let &[agg] = module.node_inputs(node)? else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::TupleGet(idx)) => Some((agg, false, idx)),
        NodeKind::Prim(PrimOp::RecordGet(sym)) => Some((agg, true, sym.0)),
        _ => None,
    }
}

/// Returns `true` when every lane projects a distinct field from the exact same
/// struct (`RecordGet`) or consecutive slots of the same tuple (`TupleGet`).
pub(super) fn lanes_share_aggregate(module: &ZirModule, lanes: &[ValueId]) -> bool {
    if lanes.len() < 2 {
        return false;
    }
    let Some((agg0, is_rec0, f0)) = aggregate_lane_source(module, lanes[0]) else {
        return false;
    };
    let mut seen = [0u32; MAX_SLP_LANES];
    seen[0] = f0;
    for (i, &vid) in lanes.iter().enumerate().skip(1) {
        let Some((agg, is_rec, f)) = aggregate_lane_source(module, vid) else {
            return false;
        };
        if agg != agg0 || is_rec != is_rec0 || seen[..i].contains(&f) {
            return false;
        }
        if !is_rec && f != seen[i - 1].saturating_add(1) {
            return false;
        }
        if i < MAX_SLP_LANES {
            seen[i] = f;
        }
    }
    true
}

/// Deterministic `O(1)` producer-affinity sort key keeping contiguous array elements
/// (`a[i..i+4]`), tuple lanes (`t.0..t.3`), and struct fields (`v.x..v.w`) aligned.
pub(super) fn producer_affinity_key(
    module: &ZirModule,
    nid: NodeId,
) -> (u8, u32, u32, i64, NodeId) {
    if let Some(&first_in) = module.node_inputs(nid).and_then(|ins| ins.first()) {
        if let Some((agg, is_rec, field)) = aggregate_lane_source(module, first_in) {
            let kind = if is_rec { 2 } else { 1 };
            return (kind, agg.0, 0, i64::from(field), nid);
        }
        if let Some(ValueOrigin::NodeOutput { node, .. }) =
            module.values.get(first_in).map(|v| v.origin)
            && matches!(
                module.nodes.get(node).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::ArrayGet))
            )
            && let Some(&[arr, idx]) = module.node_inputs(node)
        {
            let (base, off) = classify_index(module, idx);
            let (b0, b1) = match base {
                IndexBase::Const => (0, 0),
                IndexBase::Rel(b) => (b.0.saturating_add(1), 0),
                IndexBase::Sum(a, b) => (a.0.saturating_add(1), b.0.saturating_add(1)),
            };
            return (0, arr.0, b0 ^ b1.rotate_left(16), off, nid);
        }
    }
    (3, 0, 0, 0, nid)
}

/// Classifies whether `lanes` are all produced by a single candidate pack in identity
/// or shuffled lane order.
pub(super) fn match_producer_pack(
    lanes: &[ValueId],
    val_to_pack: &FastHashMap<ValueId, (usize, usize)>,
) -> PackInputMatch {
    let Some(&(first_p, first_l)) = lanes.first().and_then(|v| val_to_pack.get(v)) else {
        return PackInputMatch::None;
    };
    let mut is_identity = first_l == 0;
    for (i, &vid) in lanes.iter().enumerate() {
        let Some(&(p, l)) = val_to_pack.get(&vid) else {
            return PackInputMatch::None;
        };
        if p != first_p {
            return PackInputMatch::None;
        }
        if l != i {
            is_identity = false;
        }
    }
    if is_identity {
        PackInputMatch::Identity(first_p)
    } else {
        PackInputMatch::Shuffle(first_p)
    }
}
