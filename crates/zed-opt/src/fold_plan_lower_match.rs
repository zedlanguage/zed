//! Pattern matching and non-empty guard verification for upgrading pure
//! `Theta` array-reduction loops into [`PrimOp::ParFold`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::fold_plan::FoldCarrier;
use crate::fold_plan_zir::ExtractedFold;
use crate::laws::index::ModuleIndex;

pub(crate) fn region_in_cryptosafe_func(
    idx: &ModuleIndex,
    crypto_roots: &[RegionId],
    mut rid: RegionId,
) -> bool {
    if crypto_roots.is_empty() {
        return false;
    }
    while let Some(parent) = idx.region_parent.get(rid.index()).copied().flatten() {
        rid = parent;
    }
    crypto_roots.contains(&rid)
}

pub(crate) fn match_array_reduce_theta(
    module: &ZirModule,
    idx: &ModuleIndex,
    ef: &ExtractedFold,
) -> Option<(RegionId, ValueId, ValueId, ValueId)> {
    let theta_node = module.nodes.get(ef.theta)?;
    let NodeKind::Theta { body } = theta_node.kind else {
        return None;
    };
    let (t_in, t_out) = (
        module.node_inputs(ef.theta).unwrap_or(&[]),
        module.node_outputs(ef.theta).unwrap_or(&[]),
    );
    let breg = module.regions.get(body)?;
    if t_in.len() != 2
        || t_out.len() != 2
        || ef.slot > 1
        || breg.params.len() != 2
        || breg.results.len() != 3
    {
        return None;
    }
    let (acc_slot, idx_slot) = (ef.slot as usize, 1 - ef.slot as usize);
    if idx.use_counts.get(t_out[idx_slot].index()).copied() != Some(0)
        || const_i64(module, idx, t_in[idx_slot]) != Some(0)
    {
        return None;
    }
    let (idx_param, acc_param, next_idx) = (
        breg.params[idx_slot],
        breg.params[acc_slot],
        breg.results[1 + idx_slot],
    );
    let inc_ok = idx
        .producer(next_idx)
        .and_then(|nid| module.nodes.get(nid).map(|n| (nid, n)))
        .is_some_and(|(nid, n)| {
            n.region == body
                && n.kind == NodeKind::Prim(PrimOp::Add)
                && matches!(
                    module.node_inputs(nid),
                    Some([a, b])
                        if (*a == idx_param && const_i64(module, idx, *b) == Some(1))
                            || (*b == idx_param && const_i64(module, idx, *a) == Some(1))
                )
        });
    if !inc_ok {
        return None;
    }
    let elem = match module.node_inputs(ef.update)? {
        [a, b] if *a == acc_param => *b,
        [a, b] if *b == acc_param => *a,
        _ => return None,
    };
    let elem_nid = idx.producer(elem)?;
    let elem_node = module.nodes.get(elem_nid)?;
    let [arr, get_idx] = module.node_inputs(elem_nid).unwrap_or(&[]) else {
        return None;
    };
    let arr_ok = matches!(
        (module.edge_fact(*arr).map(|f| &f.ty), ef.plan.spec.carrier),
        (Some(ZirType::Array(e)), FoldCarrier::Int) if matches!(e.as_ref(), ZirType::Int)
    ) || matches!(
        (module.edge_fact(*arr).map(|f| &f.ty), ef.plan.spec.carrier),
        (Some(ZirType::Array(e)), FoldCarrier::F64) if matches!(e.as_ref(), ZirType::F64)
    ) || matches!(
        (module.edge_fact(*arr).map(|f| &f.ty), ef.plan.spec.carrier),
        (Some(ZirType::Array(e)), FoldCarrier::Bool) if matches!(e.as_ref(), ZirType::Bool)
    );
    if elem_node.region != body
        || elem_node.kind != NodeKind::Prim(PrimOp::ArrayGet)
        || *get_idx != idx_param
        || value_defined_in_region(module, *arr, body)
        || !arr_ok
    {
        return None;
    }
    let len_val = match_lt_array_len(module, idx, body, breg.results[0], next_idx, *arr)?;
    Some((theta_node.region, *arr, len_val, t_out[acc_slot]))
}

pub(crate) fn match_lt_array_len(
    module: &ZirModule,
    idx: &ModuleIndex,
    body: RegionId,
    cont: ValueId,
    next_idx: ValueId,
    arr: ValueId,
) -> Option<ValueId> {
    let cont_nid = idx.producer(cont)?;
    let [a, b] = module.node_inputs(cont_nid).unwrap_or(&[]) else {
        return None;
    };
    let len_cand = match module.nodes.get(cont_nid)?.kind {
        NodeKind::Prim(PrimOp::Lt) if *a == next_idx => *b,
        NodeKind::Prim(PrimOp::Gt) if *b == next_idx => *a,
        NodeKind::Prim(PrimOp::Ne) if *a == next_idx => *b,
        NodeKind::Prim(PrimOp::Ne) if *b == next_idx => *a,
        _ => return None,
    };
    if value_defined_in_region(module, len_cand, body) {
        return None;
    }
    let len_nid = idx.producer(len_cand)?;
    let is_len = module.nodes.get(len_nid)?.kind == NodeKind::Prim(PrimOp::ArrayLen);
    (is_len && module.node_inputs(len_nid).unwrap_or(&[]) == [arr]).then_some(len_cand)
}

pub(crate) fn theta_region_guards_non_empty(
    module: &ZirModule,
    idx: &ModuleIndex,
    theta_region: RegionId,
    len_val: ValueId,
) -> bool {
    let static_pos = const_i64(module, idx, len_val).is_some_and(|n| n >= 1)
        || module
            .edge_fact(len_val)
            .and_then(|f| f.domain.as_ref())
            .and_then(|d| d.interval.as_ref())
            .and_then(|iv| iv.lo.as_ref())
            .is_some_and(|lo| *lo >= Int::one());
    if static_pos {
        return true;
    }
    let parent_id = idx
        .region_parent
        .get(theta_region.index())
        .copied()
        .flatten();
    let Some(parent) = parent_id.and_then(|rid| module.regions.get(rid)) else {
        return false;
    };
    let is_k = |v: ValueId, k: i64| const_i64(module, idx, v) == Some(k);
    let eq_zero = |a, b| (a == len_val && is_k(b, 0)) || (b == len_val && is_k(a, 0));
    parent.nodes.iter().any(|&nid| {
        let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) else {
            return false;
        };
        let brs = module.gamma_branches(branches).unwrap_or(&[]);
        let pnid = module
            .node_inputs(nid)
            .and_then(|s| s.first())
            .and_then(|&p| idx.producer(p));
        let Some((pnid, pnode)) = pnid.and_then(|id| Some((id, module.nodes.get(id)?))) else {
            return false;
        };
        if brs.len() != 2 {
            return false;
        }
        let pin = module.node_inputs(pnid).unwrap_or(&[]);
        let ne_true = match (pnode.kind, pin) {
            (NodeKind::Prim(PrimOp::Lt), [a, b]) => *b == len_val && is_k(*a, 0),
            (NodeKind::Prim(PrimOp::Gt), [a, b]) => *a == len_val && is_k(*b, 0),
            (NodeKind::Prim(PrimOp::Ge), [a, b]) => *a == len_val && is_k(*b, 1),
            (NodeKind::Prim(PrimOp::Le), [a, b]) => *b == len_val && is_k(*a, 1),
            (NodeKind::Prim(PrimOp::Ne), [a, b]) => eq_zero(*a, *b),
            _ => false,
        };
        let eq_true = match (pnode.kind, pin) {
            (NodeKind::Prim(PrimOp::Eq), [a, b]) => eq_zero(*a, *b),
            (NodeKind::Prim(PrimOp::Le), [a, b]) => *a == len_val && is_k(*b, 0),
            (NodeKind::Prim(PrimOp::Ge), [a, b]) => *b == len_val && is_k(*a, 0),
            _ => false,
        };
        (ne_true && brs[1] == theta_region) || (eq_true && brs[0] == theta_region)
    })
}

pub(crate) fn value_defined_in_region(module: &ZirModule, vid: ValueId, region: RegionId) -> bool {
    match module.values.get(vid).map(|v| v.origin) {
        Some(ValueOrigin::RegionParam { region: r, .. }) => r == region,
        Some(ValueOrigin::NodeOutput { node, .. }) => {
            module.nodes.get(node).is_some_and(|n| n.region == region)
        }
        None => false,
    }
}

pub(crate) fn const_i64(module: &ZirModule, idx: &ModuleIndex, vid: ValueId) -> Option<i64> {
    if let ConstVal::Int(n) = idx.const_of(module, vid)? {
        n.to_i64()
    } else {
        None
    }
}
