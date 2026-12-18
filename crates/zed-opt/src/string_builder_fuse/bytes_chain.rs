//! Multi-way `BytesConcat` tree fusion: empty-bytes identity elimination,
//! adjacent `ConstVal::Bytes` and `BytesMake` coalescing, and balanced binary
//! tree reassociation.

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstId, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::wave_o8_util::rewrite_uses_in_region_tree;

use super::chain::insert_nodes_before;
use super::{StringBuilderFuseReport, alloc_1out_node, neutralize_node};

const MAX_BYTES_MAKE_COALESCE: usize = 64;

enum BytesPart {
    Dyn(ValueId),
    Const(Vec<u8>),
    Make(Vec<ValueId>),
}

pub(super) fn is_bytes_concat_node(module: &ZirModule, nid: NodeId) -> bool {
    let is_op = module
        .nodes
        .get(nid)
        .is_some_and(|n| matches!(n.kind, NodeKind::Prim(PrimOp::BytesConcat)));
    if !is_op {
        return false;
    }
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    ins.len() == 2 && outs.len() == 1
}

fn collect_bytes_leaves(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    use_counts: &FastHashMap<ValueId, usize>,
    leaves: &mut Vec<ValueId>,
    internal: &mut Vec<NodeId>,
) {
    let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    for v in ins {
        if let Some(ValueOrigin::NodeOutput { node: child, .. }) =
            module.values.get(v).map(|d| d.origin)
            && module.nodes.get(child).is_some_and(|n| n.region == rid)
            && is_bytes_concat_node(module, child)
            && use_counts.get(&v).copied().unwrap_or(0) == 1
        {
            internal.push(child);
            collect_bytes_leaves(module, rid, child, use_counts, leaves, internal);
        } else {
            leaves.push(v);
        }
    }
}

fn classify_bytes_leaf(
    module: &ZirModule,
    rid: RegionId,
    v: ValueId,
    use_counts: &FastHashMap<ValueId, usize>,
) -> Option<(BytesPart, Option<NodeId>)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(v).map(|d| d.origin) else {
        return Some((BytesPart::Dyn(v), None));
    };
    let n = module.nodes.get(node)?;
    match n.kind {
        NodeKind::Const(cid) => match module.consts.get(cid) {
            Some(ConstVal::Bytes(bs)) if bs.is_empty() => None,
            Some(ConstVal::Bytes(bs)) => Some((BytesPart::Const(bs.clone()), None)),
            _ => Some((BytesPart::Dyn(v), None)),
        },
        NodeKind::Prim(PrimOp::BytesMake) if n.region == rid => {
            let ins = module.node_inputs(node).unwrap_or(&[]);
            if ins.is_empty() {
                None
            } else if use_counts.get(&v).copied().unwrap_or(0) == 1 {
                Some((BytesPart::Make(ins.to_vec()), Some(node)))
            } else {
                Some((BytesPart::Dyn(v), None))
            }
        }
        _ => Some((BytesPart::Dyn(v), None)),
    }
}

fn fold_bytes_leaves(
    module: &ZirModule,
    rid: RegionId,
    raw_leaves: &[ValueId],
    use_counts: &FastHashMap<ValueId, usize>,
) -> (Vec<BytesPart>, Vec<NodeId>, bool) {
    let mut folded: Vec<BytesPart> = Vec::with_capacity(raw_leaves.len());
    let mut dead_makes: Vec<NodeId> = Vec::new();
    let mut did_fold = false;

    for &v in raw_leaves {
        let Some((part, maybe_mk)) = classify_bytes_leaf(module, rid, v, use_counts) else {
            did_fold = true;
            continue;
        };
        match (folded.last_mut(), part) {
            (Some(BytesPart::Const(prev)), BytesPart::Const(next)) => {
                prev.extend_from_slice(&next);
                did_fold = true;
            }
            (Some(BytesPart::Make(prev)), BytesPart::Make(next))
                if prev.len() + next.len() <= MAX_BYTES_MAKE_COALESCE =>
            {
                prev.extend_from_slice(&next);
                if let Some(mk) = maybe_mk {
                    dead_makes.push(mk);
                }
                did_fold = true;
            }
            (_, p) => {
                if matches!(p, BytesPart::Make(_))
                    && let Some(mk) = maybe_mk
                {
                    dead_makes.push(mk);
                }
                folded.push(p);
            }
        }
    }
    (folded, dead_makes, did_fold)
}

fn materialize_bytes_parts(
    module: &mut ZirModule,
    rid: RegionId,
    parts: Vec<BytesPart>,
    inserted: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    let mut vals = Vec::with_capacity(parts.len());
    for p in parts {
        match p {
            BytesPart::Dyn(v) => vals.push(v),
            BytesPart::Const(bs) => {
                let cid = module.consts.push(ConstVal::Bytes(bs));
                let (cn, cv) =
                    alloc_1out_node(module, rid, NodeKind::Const(cid), &[], ZirType::Bytes);
                inserted.push(cn);
                vals.push(cv);
            }
            BytesPart::Make(elems) => {
                let (mn, mv) = alloc_1out_node(
                    module,
                    rid,
                    NodeKind::Prim(PrimOp::BytesMake),
                    &elems,
                    ZirType::Bytes,
                );
                inserted.push(mn);
                vals.push(mv);
            }
        }
    }
    vals
}

pub(super) fn try_fuse_bytes_tree(
    module: &mut ZirModule,
    rid: RegionId,
    root_nid: NodeId,
    use_counts: &FastHashMap<ValueId, usize>,
    consumed: &mut FastHashSet<NodeId>,
    unit_cid: &mut Option<ConstId>,
    report: &mut StringBuilderFuseReport,
) {
    let mut raw_leaves = Vec::new();
    let mut internal = Vec::new();
    collect_bytes_leaves(
        module,
        rid,
        root_nid,
        use_counts,
        &mut raw_leaves,
        &mut internal,
    );

    let (folded, dead_makes, did_fold) = fold_bytes_leaves(module, rid, &raw_leaves, use_counts);
    if !did_fold && folded.len() < 4 {
        return;
    }

    let root_out = module.node_outputs(root_nid).unwrap_or(&[])[0];
    let mut inserted = Vec::new();
    let vals = materialize_bytes_parts(module, rid, folded, &mut inserted);

    let replacement = if vals.is_empty() {
        let (mn, mv) = alloc_1out_node(
            module,
            rid,
            NodeKind::Prim(PrimOp::BytesMake),
            &[],
            ZirType::Bytes,
        );
        inserted.push(mn);
        report.identities_folded += 1;
        mv
    } else if vals.len() == 1 {
        report.bytes_chains_fused += 1;
        vals[0]
    } else {
        report.bytes_chains_fused += 1;
        emit_balanced_bytes_concat(module, rid, &vals, &mut inserted)
    };

    insert_nodes_before(module, rid, root_nid, &inserted);
    rewrite_uses_in_region_tree(module, rid, root_out, replacement);
    let ucid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
    neutralize_node(module, root_nid, ucid);
    for c in internal {
        neutralize_node(module, c, ucid);
        consumed.insert(c);
    }
    for mk in dead_makes {
        neutralize_node(module, mk, ucid);
        consumed.insert(mk);
    }
}

fn emit_balanced_bytes_concat(
    module: &mut ZirModule,
    rid: RegionId,
    vals: &[ValueId],
    inserted: &mut Vec<NodeId>,
) -> ValueId {
    if vals.len() == 1 {
        return vals[0];
    }
    let mid = vals.len() / 2;
    let lhs = emit_balanced_bytes_concat(module, rid, &vals[..mid], inserted);
    let rhs = emit_balanced_bytes_concat(module, rid, &vals[mid..], inserted);
    let (nid, vid) = alloc_1out_node(
        module,
        rid,
        NodeKind::Prim(PrimOp::BytesConcat),
        &[lhs, rhs],
        ZirType::Bytes,
    );
    inserted.push(nid);
    vid
}
