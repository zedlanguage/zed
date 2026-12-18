//! Multi-way `StrConcat` (`Add`/`SeqConcat` on `Utf8String`) tree fusion and
//! shared region chain-fusion driver.

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstId, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::wave_o8_util::rewrite_uses_in_region_tree;

use super::bytes_chain::{is_bytes_concat_node, try_fuse_bytes_tree};
use super::{
    StringBuilderFuseReport, alloc_1out_node, is_empty_str_const, is_str_concat_node,
    neutralize_node, str_const_of,
};

enum StrPart {
    Dyn(ValueId),
    Lit(String),
}

/// Fuses multi-way `StrConcat` and `BytesConcat` trees inside `rid`.
pub(super) fn fuse_concat_chains_in_region(
    module: &mut ZirModule,
    rid: RegionId,
    report: &mut StringBuilderFuseReport,
) {
    let nodes = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    if nodes.is_empty() {
        return;
    }

    let use_counts = count_uses_in_region_tree(module, rid);
    let mut consumed: FastHashSet<NodeId> = FastHashSet::default();
    let mut unit_cid: Option<ConstId> = None;

    for &nid in nodes.iter().rev() {
        if consumed.contains(&nid) {
            continue;
        }
        if is_str_concat_node(module, nid) {
            try_fuse_str_tree(
                module,
                rid,
                nid,
                &use_counts,
                &mut consumed,
                &mut unit_cid,
                report,
            );
        } else if is_bytes_concat_node(module, nid) {
            try_fuse_bytes_tree(
                module,
                rid,
                nid,
                &use_counts,
                &mut consumed,
                &mut unit_cid,
                report,
            );
        }
    }
}

fn count_uses_in_region_tree(module: &ZirModule, root: RegionId) -> FastHashMap<ValueId, usize> {
    let mut counts: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(r) = module.regions.get(rid) else {
            continue;
        };
        for &rv in &r.results {
            *counts.entry(rv).or_insert(0) += 1;
        }
        for &nid in &r.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                *counts.entry(iv).or_insert(0) += 1;
            }
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Gamma { branches }) => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                Some(NodeKind::Theta { body } | NodeKind::Lambda { body, .. }) => stack.push(body),
                _ => {}
            }
        }
    }
    counts
}

fn collect_str_leaves(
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
            && is_str_concat_node(module, child)
            && use_counts.get(&v).copied().unwrap_or(0) == 1
        {
            internal.push(child);
            collect_str_leaves(module, rid, child, use_counts, leaves, internal);
        } else {
            leaves.push(v);
        }
    }
}

fn fold_str_leaves(module: &ZirModule, raw_leaves: &[ValueId]) -> (Vec<StrPart>, bool) {
    let mut folded: Vec<StrPart> = Vec::with_capacity(raw_leaves.len());
    let mut did_fold = false;
    for &v in raw_leaves {
        if is_empty_str_const(module, v) {
            did_fold = true;
            continue;
        }
        if let Some(s) = str_const_of(module, v) {
            if let Some(StrPart::Lit(prev)) = folded.last_mut() {
                prev.push_str(s);
                did_fold = true;
            } else {
                folded.push(StrPart::Lit(s.to_owned()));
            }
        } else {
            folded.push(StrPart::Dyn(v));
        }
    }
    (folded, did_fold)
}

fn emit_str_replacement(
    module: &mut ZirModule,
    rid: RegionId,
    folded: &[StrPart],
    inserted: &mut Vec<NodeId>,
    report: &mut StringBuilderFuseReport,
) -> ValueId {
    match folded {
        [] => {
            let cid = module.consts.push(ConstVal::Str(String::new()));
            let (cn, cv) = alloc_1out_node(module, rid, NodeKind::Const(cid), &[], ZirType::Str);
            inserted.push(cn);
            report.identities_folded += 1;
            cv
        }
        [StrPart::Dyn(only)] => {
            report.identities_folded += 1;
            *only
        }
        [StrPart::Lit(s)] => {
            let cid = module.consts.push(ConstVal::Str(s.clone()));
            let (cn, cv) = alloc_1out_node(module, rid, NodeKind::Const(cid), &[], ZirType::Str);
            inserted.push(cn);
            report.identities_folded += 1;
            cv
        }
        parts => {
            let vals = materialize_str_parts(module, rid, parts, inserted);
            if vals.len() == 2 {
                let (add_n, add_v) = alloc_1out_node(
                    module,
                    rid,
                    NodeKind::Prim(PrimOp::Add),
                    &vals,
                    ZirType::Str,
                );
                inserted.push(add_n);
                report.identities_folded += 1;
                return add_v;
            }
            let arr_ty = ZirType::Array(Box::new(ZirType::Str));
            let (arr_n, arr_v) = alloc_1out_node(
                module,
                rid,
                NodeKind::Prim(PrimOp::ArrayMake),
                &vals,
                arr_ty,
            );
            let empty_cid = module.consts.push(ConstVal::Str(String::new()));
            let (sep_n, sep_v) =
                alloc_1out_node(module, rid, NodeKind::Const(empty_cid), &[], ZirType::Str);
            let (join_n, join_v) = alloc_1out_node(
                module,
                rid,
                NodeKind::Prim(PrimOp::StrJoin),
                &[arr_v, sep_v],
                ZirType::Str,
            );
            inserted.extend_from_slice(&[arr_n, sep_n, join_n]);
            report.str_chains_fused += 1;
            join_v
        }
    }
}

fn try_fuse_str_tree(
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
    collect_str_leaves(
        module,
        rid,
        root_nid,
        use_counts,
        &mut raw_leaves,
        &mut internal,
    );

    let (folded, did_fold) = fold_str_leaves(module, &raw_leaves);
    if !did_fold && folded.len() < 3 {
        return;
    }

    let root_out = module.node_outputs(root_nid).unwrap_or(&[])[0];
    let mut inserted = Vec::new();
    let replacement = emit_str_replacement(module, rid, &folded, &mut inserted, report);

    insert_nodes_before(module, rid, root_nid, &inserted);
    rewrite_uses_in_region_tree(module, rid, root_out, replacement);
    let ucid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
    neutralize_node(module, root_nid, ucid);
    for c in internal {
        neutralize_node(module, c, ucid);
        consumed.insert(c);
    }
}

fn materialize_str_parts(
    module: &mut ZirModule,
    rid: RegionId,
    parts: &[StrPart],
    inserted: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    let mut vals = Vec::with_capacity(parts.len());
    for p in parts {
        match p {
            StrPart::Dyn(v) => vals.push(*v),
            StrPart::Lit(s) => {
                let cid = module.consts.push(ConstVal::Str(s.clone()));
                let (cn, cv) =
                    alloc_1out_node(module, rid, NodeKind::Const(cid), &[], ZirType::Str);
                inserted.push(cn);
                vals.push(cv);
            }
        }
    }
    vals
}

pub(super) fn insert_nodes_before(
    module: &mut ZirModule,
    rid: RegionId,
    anchor: NodeId,
    new_nodes: &[NodeId],
) {
    if new_nodes.is_empty() {
        return;
    }
    if let Some(r) = module.regions.get_mut(rid) {
        let pos = r
            .nodes
            .iter()
            .position(|&n| n == anchor)
            .unwrap_or(r.nodes.len());
        r.nodes.splice(pos..pos, new_nodes.iter().copied());
    }
}
