//! Strictly `O(V + E)` iterative module-wide region topological sorting with
//! single-pass DFS `active_owner` capture dependency discovery.

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::FastHashMap;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::live_eval::types::{LiveEvalError, invalid_zir_err};

/// Returns `true` iff `op` is supported by the canonical M3 ZIR interpreter.
pub(crate) const fn prim_supported_in_m3(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Pow
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Xor
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::TupleGet(_)
            | PrimOp::ArrayLen
            | PrimOp::ArrayGet
            | PrimOp::ArrayPush
            | PrimOp::ArrayPop
            | PrimOp::ArraySet
            | PrimOp::RecordMake
            | PrimOp::RecordGet(_)
            | PrimOp::RecordWith(_)
            | PrimOp::BytesMake
            | PrimOp::BytesLen
            | PrimOp::BytesGet
            | PrimOp::BytesConcat
            | PrimOp::StrFromCodepoint
            | PrimOp::StrCharAt
            | PrimOp::StrSlice
            | PrimOp::StrByteAt
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::StrBytes
            | PrimOp::StrFromBytes
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit
            | PrimOp::StrJoin
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrNfc
            | PrimOp::StrNfd
            | PrimOp::StrNfkc
            | PrimOp::StrNfkd
            | PrimOp::CastToInt
            | PrimOp::CastToF64
            | PrimOp::CastToF32
            | PrimOp::CastFloatFormat
            | PrimOp::CastToStr
            | PrimOp::CastF32ToStr
            | PrimOp::AtomWrap(_)
            | PrimOp::AtomTag
            | PrimOp::AtomPayload
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
    )
}

/// Checks iteratively that every node and primitive in `module` is supported by M3
/// before any execution work is charged.
pub(crate) fn interp_supports_module(module: &ZirModule) -> Result<(), LiveEvalError> {
    for (_, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Const(_)
            | NodeKind::LoadParam { .. }
            | NodeKind::Return
            | NodeKind::Lambda { .. }
            | NodeKind::Gamma { .. }
            | NodeKind::Theta { .. }
            | NodeKind::Apply { .. }
            | NodeKind::ElseHandle { .. }
            | NodeKind::ParBool { .. } => {}
            NodeKind::Prim(op) => {
                if !prim_supported_in_m3(op) {
                    return Err(invalid_zir_err(format!("#unsupported {op:?} in M3")));
                }
            }
            kind => {
                return Err(invalid_zir_err(format!("#unsupported {kind:?} in M3")));
            }
        }
    }
    Ok(())
}

struct DfsFrame {
    rid: RegionId,
    child_idx: usize,
    active_ctrl: Option<NodeId>,
}

/// Computes a topological execution order for every region in `module` in
/// strictly `O(|R| + |N| + |E|)` time (zero `Vec::contains`, zero repeated
/// descendant re-walks across nested control regions).
pub(crate) fn compute_module_topo_orders(module: &ZirModule) -> Vec<Vec<NodeId>> {
    let r_count = module.regions.len();
    let capture_edges = collect_capture_edges(module, r_count);
    let mut orders = Vec::with_capacity(r_count);
    for (rid, reg) in module.regions.iter_enumerated() {
        let extra = &capture_edges[rid.0 as usize];
        orders.push(topo_sort_single_region(module, rid, &reg.nodes, extra));
    }
    orders
}

fn collect_capture_edges(module: &ZirModule, r_count: usize) -> Vec<Vec<(NodeId, NodeId)>> {
    let mut child_links: Vec<Vec<(NodeId, RegionId)>> = vec![Vec::new(); r_count];
    let mut has_parent = vec![false; r_count];
    let mut tmp_children = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        let r_idx = rid.0 as usize;
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                tmp_children.clear();
                push_child_regions(module, node.kind, &mut tmp_children);
                for &child in &tmp_children {
                    let c_idx = child.0 as usize;
                    if c_idx < r_count {
                        child_links[r_idx].push((nid, child));
                        has_parent[c_idx] = true;
                    }
                }
            }
        }
    }

    let mut capture_edges: Vec<Vec<(NodeId, NodeId)>> = vec![Vec::new(); r_count];
    let mut active_owner: Vec<u32> = vec![u32::MAX; r_count];
    let mut visited = vec![false; r_count];
    let mut stack: Vec<DfsFrame> = Vec::new();

    for root_idx in 0..r_count {
        if has_parent[root_idx] || visited[root_idx] {
            continue;
        }
        let root_rid = RegionId(root_idx as u32);
        visited[root_idx] = true;
        record_region_outer_uses(module, root_rid, &active_owner, &mut capture_edges);
        stack.push(DfsFrame {
            rid: root_rid,
            child_idx: 0,
            active_ctrl: None,
        });
        while let Some(top) = stack.last_mut() {
            let r_idx = top.rid.0 as usize;
            if top.active_ctrl.take().is_some() {
                active_owner[r_idx] = u32::MAX;
            }
            let links = &child_links[r_idx];
            if top.child_idx < links.len() {
                let (ctrl_nid, child_rid) = links[top.child_idx];
                top.child_idx += 1;
                let c_idx = child_rid.0 as usize;
                if visited[c_idx] {
                    continue;
                }
                visited[c_idx] = true;
                active_owner[r_idx] = ctrl_nid.0;
                top.active_ctrl = Some(ctrl_nid);
                record_region_outer_uses(module, child_rid, &active_owner, &mut capture_edges);
                stack.push(DfsFrame {
                    rid: child_rid,
                    child_idx: 0,
                    active_ctrl: None,
                });
            } else {
                stack.pop();
            }
        }
    }
    capture_edges
}

fn record_region_outer_uses(
    module: &ZirModule,
    rid: RegionId,
    active_owner: &[u32],
    capture_edges: &mut [Vec<(NodeId, NodeId)>],
) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    for &nid in &reg.nodes {
        for &vid in module.node_inputs(nid).unwrap_or(&[]) {
            record_outer_val_edge(module, rid, vid, active_owner, capture_edges);
        }
    }
    for &vid in &reg.results {
        record_outer_val_edge(module, rid, vid, active_owner, capture_edges);
    }
}

fn record_outer_val_edge(
    module: &ZirModule,
    use_rid: RegionId,
    vid: ValueId,
    active_owner: &[u32],
    capture_edges: &mut [Vec<(NodeId, NodeId)>],
) {
    let Some(vdef) = module.values.get(vid) else {
        return;
    };
    if vdef.region == use_rid {
        return;
    }
    let ValueOrigin::NodeOutput { node: src_nid, .. } = vdef.origin else {
        return;
    };
    let def_idx = vdef.region.0 as usize;
    if let Some(&owner_raw) = active_owner.get(def_idx)
        && owner_raw != u32::MAX
    {
        capture_edges[def_idx].push((src_nid, NodeId(owner_raw)));
    }
}

fn topo_sort_single_region(
    module: &ZirModule,
    region: RegionId,
    nodes: &[NodeId],
    capture_edges: &[(NodeId, NodeId)],
) -> Vec<NodeId> {
    let n = nodes.len();
    if n <= 1 {
        return nodes.to_vec();
    }
    let mut pos_by_node: FastHashMap<NodeId, usize> = FastHashMap::default();
    pos_by_node.reserve(n);
    for (idx, &nid) in nodes.iter().enumerate() {
        pos_by_node.insert(nid, idx);
    }
    let mut cap_by_dst: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(src_nid, dst_nid) in capture_edges {
        if let (Some(&src_idx), Some(&dst_idx)) =
            (pos_by_node.get(&src_nid), pos_by_node.get(&dst_nid))
            && src_idx != dst_idx
        {
            cap_by_dst[dst_idx].push(src_idx);
        }
    }
    let mut indeg = vec![0usize; n];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    // `O(1)` per-destination deduplication stamp (zero linear `Vec::contains`).
    let mut last_dst = vec![usize::MAX; n];
    for (dst_idx, &nid) in nodes.iter().enumerate() {
        for &vid in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(vdef) = module.values.get(vid)
                && vdef.region == region
                && let ValueOrigin::NodeOutput { node: src_nid, .. } = vdef.origin
                && let Some(&src_idx) = pos_by_node.get(&src_nid)
                && src_idx != dst_idx
                && last_dst[src_idx] != dst_idx
            {
                last_dst[src_idx] = dst_idx;
                succs[src_idx].push(dst_idx);
                indeg[dst_idx] += 1;
            }
        }
        for &src_idx in &cap_by_dst[dst_idx] {
            if last_dst[src_idx] != dst_idx {
                last_dst[src_idx] = dst_idx;
                succs[src_idx].push(dst_idx);
                indeg[dst_idx] += 1;
            }
        }
    }
    let mut ready: VecDeque<usize> = indeg
        .iter()
        .enumerate()
        .filter_map(|(i, &d)| (d == 0).then_some(i))
        .collect();
    let mut out = Vec::with_capacity(n);
    while let Some(u) = ready.pop_front() {
        out.push(nodes[u]);
        for &v in &succs[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.push_back(v);
            }
        }
    }
    if out.len() == n { out } else { nodes.to_vec() }
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ParBool { branches, .. } => {
            out.extend_from_slice(module.par_bool_branches(branches).unwrap_or(&[]));
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def_r) = default_arm {
                out.push(def_r);
            }
        }
        _ => {}
    }
}
