//! Post-inline RVSDG simplification (`TupleGet`/`RecordGet`/pass-through `Gamma`
//! folding, dead-`Theta`-slot neutralization, and pure DCE) for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::inline_small_clone::{alloc_value_pub, apply_subst_in_region_tree, resolve_subst};

use super::clone::{
    collect_subtree_regions, compute_subtree_uses, const_bool_of, const_i64_of, push_value_slice,
};

pub(super) fn const_atom_of(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Atom(sym) => Some(*sym),
        _ => None,
    }
}

pub(super) fn try_fold_trivial_gamma(
    module: &ZirModule,
    nid: NodeId,
    branches: IdSpan,
    subst: &FastHashMap<ValueId, ValueId>,
) -> Option<Vec<(ValueId, ValueId)>> {
    let brs = module.gamma_branches(branches)?;
    let ins = module.node_inputs(nid)?;
    let outs = module.node_outputs(nid)?;
    if brs.len() != 2 || ins.is_empty() {
        return None;
    }
    let pred = resolve_subst(subst, ins[0]);
    let fwd = &ins[1..];
    let map_br = |br_rid: RegionId| -> Option<Vec<ValueId>> {
        let reg = module.regions.get(br_rid)?;
        let has_work = reg
            .nodes
            .iter()
            .any(|&n| !matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)));
        if has_work || reg.params.len() != fwd.len() || reg.results.len() != outs.len() {
            return None;
        }
        Some(
            reg.results
                .iter()
                .map(|&rv| {
                    let v = reg
                        .params
                        .iter()
                        .position(|&p| p == rv)
                        .map_or(rv, |pi| fwd[pi]);
                    resolve_subst(subst, v)
                })
                .collect(),
        )
    };
    if let Some(b) = const_bool_of(module, pred) {
        return Some(
            outs.iter()
                .copied()
                .zip(map_br(brs[usize::from(b)])?)
                .collect(),
        );
    }
    let pred_pure_bool = module
        .edge_fact(pred)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == ZirType::Bool);
    if !pred_pure_bool {
        return None;
    }
    let (v0, v1) = (map_br(brs[0])?, map_br(brs[1])?);
    (v0 == v1).then(|| outs.iter().copied().zip(v0).collect())
}

fn try_fold_proj_node(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    subst: &mut FastHashMap<ValueId, ValueId>,
    folded: &mut FastHashSet<NodeId>,
) {
    let (Some(&base_in), Some(&out_vid)) = (
        module.node_inputs(nid).and_then(|i| i.first()),
        module.node_outputs(nid).and_then(|o| o.first()),
    ) else {
        return;
    };
    let base = resolve_subst(subst, base_in);
    let Some(ValueOrigin::NodeOutput { node: def_n, .. }) =
        module.values.get(base).map(|d| d.origin)
    else {
        return;
    };
    match (kind, module.nodes.get(def_n).map(|n| n.kind)) {
        (NodeKind::Prim(PrimOp::TupleGet(idx)), Some(NodeKind::Prim(PrimOp::TupleMake))) => {
            if let Some(&elem) = module.node_inputs(def_n).and_then(|m| m.get(idx as usize)) {
                subst.insert(out_vid, resolve_subst(subst, elem));
                folded.insert(nid);
            }
        }
        (NodeKind::Prim(PrimOp::RecordGet(field)), Some(NodeKind::Prim(PrimOp::RecordMake))) => {
            for pair in module.node_inputs(def_n).unwrap_or(&[]).as_chunks::<2>().0 {
                if const_atom_of(module, resolve_subst(subst, pair[0])) == Some(field) {
                    subst.insert(out_vid, resolve_subst(subst, pair[1]));
                    folded.insert(nid);
                    break;
                }
            }
        }
        _ => {}
    }
}

/// Folds `TupleGet(TupleMake)`, `RecordGet(RecordMake)`, and pass-through `Gamma`
/// nodes (`materialize_fresh_facet_val`), neutralizes unread/unused `Theta` state
/// slots, and prunes dead pure nodes across `root`'s region tree.
pub(super) fn simplify_region_tree(module: &mut ZirModule, root: RegionId) {
    let regions = collect_subtree_regions(module, root);
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut folded: FastHashSet<NodeId> = FastHashSet::default();
    for &rid in &regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if let NodeKind::Gamma { branches } = kind
                && let Some(pairs) = try_fold_trivial_gamma(module, nid, branches, &subst)
            {
                for (o, n) in pairs {
                    subst.insert(o, n);
                }
                folded.insert(nid);
                continue;
            }
            try_fold_proj_node(module, nid, kind, &mut subst, &mut folded);
        }
    }
    if !subst.is_empty() {
        apply_subst_in_region_tree(module, root, &subst);
        for &rid in &regions {
            if let Some(reg) = module.regions.get_mut(rid) {
                reg.nodes.retain(|n| !folded.contains(n));
            }
        }
    }
    let live_regions = collect_subtree_regions(module, root);
    neutralize_dead_theta_slots(module, &live_regions);
    for _ in 0..3 {
        if !prune_dead_pure_nodes_once(module, &live_regions) {
            break;
        }
    }
}

fn emit_unit_const_in(module: &mut ZirModule, rid: RegionId) -> ValueId {
    let cid = module.consts.push(ConstVal::Unit);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(Span::synthetic());
    let vid = alloc_value_pub(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        None,
        EdgeFact::typed(ZirType::Unit),
    );
    let out_span = push_value_slice(module, &[vid]);
    if let Some(n) = module.nodes.get_mut(nid) {
        n.outputs = out_span;
    }
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.nodes.insert(0, nid);
    }
    vid
}

fn neutralize_dead_theta_slots(module: &mut ZirModule, regions: &[RegionId]) {
    let uses = compute_subtree_uses(module, regions);
    for &rid in regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Gamma { branches }) => {
                    neutralize_guarded_theta_slots(module, rid, nid, branches, &uses);
                }
                Some(NodeKind::Theta { body }) => {
                    neutralize_bare_theta_slots(module, rid, nid, body, &uses);
                }
                _ => {}
            }
        }
    }
}

pub(super) fn neutralize_guarded_theta_slots(
    module: &mut ZirModule,
    rid: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
    uses: &FastHashMap<ValueId, u32>,
) {
    let Some([br_zero, br_run]) = module
        .gamma_branches(branches)
        .and_then(|b| <[RegionId; 2]>::try_from(b).ok())
    else {
        return;
    };
    let (Some(zreg), Some(rreg)) = (module.regions.get(br_zero), module.regions.get(br_run)) else {
        return;
    };
    let mut theta_found = None;
    for &rn in &rreg.nodes {
        if let Some(NodeKind::Theta { body }) = module.nodes.get(rn).map(|n| n.kind) {
            if theta_found.is_some() {
                return;
            }
            theta_found = Some((rn, body));
        }
    }
    let Some((theta_nid, tb)) = theta_found else {
        return;
    };
    let (z_params, z_res) = (zreg.params.clone(), zreg.results.clone());
    let (r_params, r_res) = (rreg.params.clone(), rreg.results.clone());
    let g_outs = module.node_outputs(gamma_nid).unwrap_or(&[]).to_vec();
    let t_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let t_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let Some(tb_reg) = module.regions.get(tb) else {
        return;
    };
    let (tb_params, tb_res) = (tb_reg.params.clone(), tb_reg.results.clone());
    let mut unit_v: Option<ValueId> = None;

    for (g_slot, &g_out) in g_outs.iter().enumerate() {
        if uses.get(&g_out).copied().unwrap_or(0) != 0 {
            continue;
        }
        let (Some(&zv), Some(&rv)) = (z_res.get(g_slot), r_res.get(g_slot)) else {
            continue;
        };
        let (Some(fwd_idx), Some(t_slot)) = (
            z_params.iter().position(|&p| p == zv),
            t_outs.iter().position(|&o| o == rv),
        ) else {
            continue;
        };
        if r_params.get(fwd_idx) != t_ins.get(t_slot)
            || uses.get(&zv).copied().unwrap_or(0) != 1
            || uses.get(&t_ins[t_slot]).copied().unwrap_or(0) != 1
            || uses.get(&rv).copied().unwrap_or(0) != 1
            || uses.get(&tb_params[t_slot]).copied().unwrap_or(0) != 0
            || (tb_res.get(1 + t_slot) == Some(&tb_params[t_slot])
                && module.edge_fact(g_out).map(|f| &f.ty) == Some(&ZirType::Unit))
        {
            continue;
        }
        let uv = *unit_v.get_or_insert_with(|| emit_unit_const_in(module, rid));
        set_node_input_at(module, gamma_nid, 1 + fwd_idx, uv);
        for vid in [zv, r_params[fwd_idx], tb_params[t_slot], rv, g_out] {
            if let Some(f) = module.edge_fact_mut(vid) {
                *f = EdgeFact::typed(ZirType::Unit);
            }
        }
        if let Some(tbr) = module.regions.get_mut(tb) {
            tbr.results[1 + t_slot] = tb_params[t_slot];
        }
    }
}

pub(super) fn neutralize_bare_theta_slots(
    module: &mut ZirModule,
    rid: RegionId,
    theta_nid: NodeId,
    tb: RegionId,
    uses: &FastHashMap<ValueId, u32>,
) {
    let t_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let Some(tb_reg) = module.regions.get(tb) else {
        return;
    };
    let (tb_params, tb_res) = (tb_reg.params.clone(), tb_reg.results.clone());
    let mut unit_v: Option<ValueId> = None;
    for (s, &tout) in t_outs.iter().enumerate() {
        if uses.get(&tout).copied().unwrap_or(0) != 0
            || uses.get(&tb_params[s]).copied().unwrap_or(0) != 0
            || (tb_res.get(1 + s) == Some(&tb_params[s])
                && module.edge_fact(tout).map(|f| &f.ty) == Some(&ZirType::Unit))
        {
            continue;
        }
        let uv = *unit_v.get_or_insert_with(|| emit_unit_const_in(module, rid));
        set_node_input_at(module, theta_nid, s, uv);
        for vid in [tb_params[s], tout] {
            if let Some(f) = module.edge_fact_mut(vid) {
                *f = EdgeFact::typed(ZirType::Unit);
            }
        }
        if let Some(tbr) = module.regions.get_mut(tb) {
            tbr.results[1 + s] = tb_params[s];
        }
    }
}

pub(super) fn set_node_input_at(
    module: &mut ZirModule,
    nid: NodeId,
    slot: usize,
    new_val: ValueId,
) {
    if let Some(span) = module.nodes.get(nid).map(|n| n.inputs)
        && let Some(range) = span.checked_range(module.value_pool.len())
        && let Some(dst) = module.value_pool[range].get_mut(slot)
    {
        *dst = new_val;
    }
}

fn known_array_make_len(module: &ZirModule, mut v: ValueId) -> Option<usize> {
    for _ in 0..8 {
        let ValueOrigin::NodeOutput { node, .. } = module.values.get(v)?.origin else {
            return None;
        };
        match module.nodes.get(node)?.kind {
            NodeKind::Prim(PrimOp::ArrayMake) => return Some(module.node_inputs(node)?.len()),
            NodeKind::Prim(PrimOp::ArraySet) => v = *module.node_inputs(node)?.first()?,
            _ => return None,
        }
    }
    None
}

pub(super) fn is_dead_prunable_node(module: &ZirModule, nid: NodeId) -> bool {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Lambda { .. } => true,
        NodeKind::Prim(op) => match op {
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
            | PrimOp::ArrayLen
            | PrimOp::RangeLen
            | PrimOp::MapLen
            | PrimOp::SetLen
            | PrimOp::BytesLen
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::ArrayMake
            | PrimOp::MapMake
            | PrimOp::SetMake
            | PrimOp::SeqMake
            | PrimOp::TupleMake
            | PrimOp::RecordMake
            | PrimOp::TupleGet(_)
            | PrimOp::RecordGet(_)
            | PrimOp::RangeMake { .. } => true,
            PrimOp::ArrayPush => module
                .node_inputs(nid)
                .and_then(|i| i.first())
                .and_then(|&a| module.edge_fact(a))
                .is_some_and(|f| matches!(f.ty, ZirType::Array(_))),
            PrimOp::ArraySet => {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                ins.len() == 3
                    && const_i64_of(module, ins[1]).is_some_and(|k| {
                        k >= 0
                            && known_array_make_len(module, ins[0])
                                .is_some_and(|len| (k as usize) < len)
                    })
            }
            _ => false,
        },
        _ => false,
    }
}

fn prune_dead_pure_nodes_once(module: &mut ZirModule, regions: &[RegionId]) -> bool {
    let uses = compute_subtree_uses(module, regions);
    let mut removed = false;
    for &rid in regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut kept = Vec::with_capacity(nodes.len());
        for nid in nodes {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Return)
            ) {
                removed = true;
                continue;
            }
            let dead = module
                .node_outputs(nid)
                .is_some_and(|outs| outs.iter().all(|v| uses.get(v).copied().unwrap_or(0) == 0));
            if dead && is_dead_prunable_node(module, nid) {
                removed = true;
                continue;
            }
            kept.push(nid);
        }
        if let Some(reg) = module.regions.get_mut(rid) {
            reg.nodes = kept;
        }
    }
    removed
}
