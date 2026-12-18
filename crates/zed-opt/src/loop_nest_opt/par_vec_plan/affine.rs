//! Affine induction-variable and 2D/3D row-major index analysis for [`super`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::super::signs::{is_exact_int_carrier, peel_load_param, propagate_aliases};
use super::super::util::push_owned_child_regions;

pub(super) fn is_loop_inv_val(
    module: &ZirModule,
    body_rid: RegionId,
    inv_params: &FastHashSet<ValueId>,
    v: ValueId,
) -> bool {
    let pv = peel_load_param(module, v);
    if inv_params.contains(&pv) {
        return true;
    }
    let Some(def) = module.values.get(pv) else {
        return false;
    };
    if def.region != body_rid {
        return true;
    }
    matches!(
        def.origin,
        ValueOrigin::NodeOutput { node, .. }
            if matches!(module.nodes.get(node).map(|n| n.kind), Some(NodeKind::Const(_)))
    )
}

pub(super) fn is_affine_iv_slot(
    module: &ZirModule,
    body_rid: RegionId,
    inv_params: &FastHashSet<ValueId>,
    bp: ValueId,
    next_v: ValueId,
) -> bool {
    let Some(&[a, b]) = module
        .edge_fact(bp)
        .filter(|f| is_exact_int_carrier(&f.ty))
        .and_then(|_| module.values.get(next_v))
        .and_then(|d| match d.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            _ => None,
        })
        .filter(|&n| {
            module.nodes.get(n).map(|nd| (nd.region, nd.kind))
                == Some((body_rid, NodeKind::Prim(PrimOp::Add)))
        })
        .and_then(|n| module.node_inputs(n))
    else {
        return false;
    };
    let (pa, pb) = (peel_load_param(module, a), peel_load_param(module, b));
    (pa == bp && is_loop_inv_val(module, body_rid, inv_params, pb))
        || (pb == bp && is_loop_inv_val(module, body_rid, inv_params, pa))
}

fn match_unit_or_affine_idx(
    module: &ZirModule,
    body_rid: RegionId,
    inv_params: &FastHashSet<ValueId>,
    iv_params: &FastHashSet<ValueId>,
    map_v: &dyn Fn(ValueId) -> ValueId,
    idx: ValueId,
) -> Option<(ValueId, Option<ValueId>)> {
    let mapped = map_v(idx);
    if iv_params.contains(&mapped) {
        return Some((mapped, None));
    }
    for cand in [idx, mapped] {
        let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(cand).map(|d| d.origin)
        else {
            continue;
        };
        if module.nodes.get(node).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::Add)) {
            continue;
        }
        let Some(&[a, b]) = module.node_inputs(node) else {
            continue;
        };
        let (ma, mb) = (map_v(a), map_v(b));
        if iv_params.contains(&ma) && is_loop_inv_val(module, body_rid, inv_params, mb) {
            return Some((ma, Some(mb)));
        }
        if iv_params.contains(&mb) && is_loop_inv_val(module, body_rid, inv_params, ma) {
            return Some((mb, Some(ma)));
        }
    }
    None
}

pub(super) type DisjointUpd = (NodeId, bool, ValueId, Option<ValueId>);

pub(super) fn match_disjoint_update(
    module: &ZirModule,
    body_rid: RegionId,
    arr_param: ValueId,
    arr_next: ValueId,
    inv_params: &FastHashSet<ValueId>,
    iv_params: &FastHashSet<ValueId>,
) -> Option<DisjointUpd> {
    let (node, nd) = match module.values.get(arr_next).map(|v| v.origin) {
        Some(ValueOrigin::NodeOutput { node, .. }) => (node, module.nodes.get(node)?),
        _ => return None,
    };
    if nd.region != body_rid {
        return None;
    }
    match nd.kind {
        NodeKind::Prim(PrimOp::ArraySet) => {
            let &[a, idx, _] = module.node_inputs(node)? else {
                return None;
            };
            let id_fn = |v: ValueId| peel_load_param(module, v);
            if id_fn(a) != arr_param {
                return None;
            }
            let (iv, base) =
                match_unit_or_affine_idx(module, body_rid, inv_params, iv_params, &id_fn, idx)?;
            Some((node, false, iv, base))
        }
        NodeKind::Prim(PrimOp::ArrayPush) => {
            let &[a, _] = module.node_inputs(node)? else {
                return None;
            };
            let iv = *iv_params.iter().next()?;
            (peel_load_param(module, a) == arr_param).then_some((node, true, iv, None))
        }
        NodeKind::ElseHandle { body: eh_body, .. } => {
            let (eh_ins, eh_reg) = module.node_inputs(node).zip(module.regions.get(eh_body))?;
            let set_nid = match eh_reg
                .results
                .first()
                .and_then(|&r| module.values.get(r))
                .map(|v| v.origin)
            {
                Some(ValueOrigin::NodeOutput { node: sn, .. }) => sn,
                _ => return None,
            };
            let &[a, idx, _] = module
                .nodes
                .get(set_nid)
                .filter(|n| n.kind == NodeKind::Prim(PrimOp::ArraySet))
                .and_then(|_| module.node_inputs(set_nid))?
            else {
                return None;
            };
            let map_eh = |v: ValueId| {
                let pv = peel_load_param(module, v);
                eh_reg
                    .params
                    .iter()
                    .position(|&p| p == pv)
                    .and_then(|i| eh_ins.get(i).copied())
                    .map_or(pv, |ov| peel_load_param(module, ov))
            };
            if map_eh(a) != arr_param {
                return None;
            }
            let (iv, base) =
                match_unit_or_affine_idx(module, body_rid, inv_params, iv_params, &map_eh, idx)?;
            Some((set_nid, false, iv, base))
        }
        _ => None,
    }
}

pub(super) fn reads_are_local(
    module: &ZirModule,
    body_rid: RegionId,
    arr_param: ValueId,
    (write_nid, is_push, iv_param, opt_base): DisjointUpd,
) -> bool {
    let (mut arr_set, mut iv_set) = (FastHashSet::default(), FastHashSet::default());
    let (mut base_set, mut aff_set) = (FastHashSet::default(), FastHashSet::default());
    arr_set.insert(arr_param);
    iv_set.insert(iv_param);
    if let Some(b) = opt_base {
        base_set.insert(b);
    }
    let mut stack = vec![body_rid];
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    if let NodeKind::LoadParam { index } = node.kind {
                        if let (Some(&p), Some(&out)) = (
                            reg.params.get(index as usize),
                            module.node_outputs(nid).and_then(|o| o.first()),
                        ) {
                            for s in [&mut arr_set, &mut iv_set, &mut base_set, &mut aff_set] {
                                if s.contains(&p) {
                                    s.insert(out);
                                }
                            }
                        }
                        continue;
                    }
                    if node.kind == NodeKind::Prim(PrimOp::Add)
                        && let Some(&[x, y]) = module.node_inputs(nid)
                        && let Some(&[out]) = module.node_outputs(nid)
                        && ((base_set.contains(&x) && iv_set.contains(&y))
                            || (base_set.contains(&y) && iv_set.contains(&x)))
                    {
                        aff_set.insert(out);
                    }
                    propagate_aliases(module, nid, node.kind, &mut arr_set, &mut iv_set);
                    propagate_aliases(module, nid, node.kind, &mut base_set, &mut aff_set);
                    push_owned_child_regions(module, node.kind, &mut stack);
                    if nid == write_nid || node.kind == NodeKind::Return {
                        continue;
                    }
                    let ins = module.node_inputs(nid).unwrap_or(&[]);
                    if !ins.iter().any(|v| arr_set.contains(v)) {
                        continue;
                    }
                    match node.kind {
                        NodeKind::ElseHandle { .. } | NodeKind::Gamma { .. } => {}
                        NodeKind::Prim(PrimOp::ArrayLen) if !is_push => {}
                        NodeKind::Prim(PrimOp::ArrayGet) if !is_push => {
                            let Some(&[a, idx]) = module.node_inputs(nid) else {
                                return false;
                            };
                            let idx_ok = if opt_base.is_some() {
                                aff_set.contains(&idx)
                            } else {
                                iv_set.contains(&idx)
                            };
                            if !arr_set.contains(&a) || !idx_ok {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                }
            }
        }
    }
    true
}
