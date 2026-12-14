//! `O(|V| + |E|)` sign-domain propagation and carrier type predicates for [`super`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_num::Int;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, NodeId, NodeKind, PrimOp, RegionId,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::vectorize::SimdElemKind;
use crate::wave_o8_util::{CmpOp, compute_region_preorder_and_crypto, domain_i128_bounds_of};

pub(super) struct ValueSignFacts {
    non_neg: Vec<bool>,
    pos_ge_one: Vec<bool>,
}

impl ValueSignFacts {
    pub(super) fn is_non_neg(&self, vid: ValueId) -> bool {
        self.non_neg.get(vid.index()).copied().unwrap_or(false)
    }
    pub(super) fn is_pos_ge_one(&self, vid: ValueId) -> bool {
        self.pos_ge_one.get(vid.index()).copied().unwrap_or(false)
    }
}

pub(super) fn const_int_i64(module: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

pub(super) fn value_bounds_i128(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    const_int_i64(module, vid)
        .map(|c| (i128::from(c), i128::from(c)))
        .or_else(|| domain_i128_bounds_of(module, vid))
}

pub(super) fn peel_load_param(module: &ZirModule, vid: ValueId) -> ValueId {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|d| d.origin)
        && let Some(nd) = module.nodes.get(node)
        && let NodeKind::LoadParam { index } = nd.kind
        && let Some(&p) = module
            .regions
            .get(nd.region)
            .and_then(|r| r.params.get(index as usize))
    {
        return p;
    }
    vid
}

pub(super) const fn is_exact_int_carrier(ty: &ZirType) -> bool {
    matches!(ty, ZirType::Int)
}

pub(super) fn is_int_or_atom_carrier(ty: &ZirType) -> bool {
    match ty {
        ZirType::Int => true,
        ZirType::Union(arms) => {
            arms.iter().any(|a| matches!(a, ZirType::Int))
                && arms
                    .iter()
                    .all(|a| matches!(a, ZirType::Int | ZirType::Atom(_)))
        }
        _ => false,
    }
}

pub(super) fn is_float_carrier(ty: &ZirType) -> bool {
    match ty {
        ZirType::F64 | ZirType::F32 => true,
        ZirType::Union(arms) => arms.iter().any(is_float_carrier),
        _ => false,
    }
}

pub(super) fn elem_kind_of_type(ty: &ZirType) -> SimdElemKind {
    match ty {
        ZirType::F64 => SimdElemKind::F64,
        ZirType::F32 => SimdElemKind::F32,
        ZirType::Union(arms) if arms.iter().any(|a| matches!(a, ZirType::F64)) => SimdElemKind::F64,
        ZirType::Union(arms) if arms.iter().any(|a| matches!(a, ZirType::F32)) => SimdElemKind::F32,
        _ => SimdElemKind::I64,
    }
}

pub(super) fn int_interval_fact(lo: i64, hi_opt: Option<i64>) -> EdgeFact {
    let iv = match hi_opt {
        Some(hi) if lo <= hi => IntInterval::closed(Int::from(lo), Int::from(hi)),
        _ => IntInterval::at_least(Int::from(lo)),
    };
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

pub(super) fn is_unit_increment_of(
    module: &ZirModule,
    body_rid: RegionId,
    param: ValueId,
    next_v: ValueId,
) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(next_v).map(|d| d.origin)
    else {
        return false;
    };
    if module.nodes.get(node).map(|n| (n.region, n.kind))
        != Some((body_rid, NodeKind::Prim(PrimOp::Add)))
    {
        return false;
    }
    let Some(&[a, b]) = module.node_inputs(node) else {
        return false;
    };
    (peel_load_param(module, a) == param && const_int_i64(module, b) == Some(1))
        || (peel_load_param(module, b) == param && const_int_i64(module, a) == Some(1))
}

pub(super) fn prove_value_signs(module: &ZirModule) -> ValueSignFacts {
    let v_len = module.values.len();
    let (mut non_neg, mut pos_ge_one) = (vec![false; v_len], vec![false; v_len]);
    for (vid, fact) in module.edge_facts.iter().enumerate() {
        let lo_opt = value_bounds_i128(module, ValueId(vid as u32))
            .map(|(lo, _)| lo)
            .or_else(|| {
                fact.domain
                    .as_ref()?
                    .interval
                    .as_ref()?
                    .lo
                    .as_ref()?
                    .to_i128()
            });
        if let Some(lo) = lo_opt {
            non_neg[vid] |= lo >= 0;
            pos_ge_one[vid] |= lo >= 1;
        }
    }
    let (preorder, _) = compute_region_preorder_and_crypto(module);
    for rid in preorder {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            propagate_node_signs(module, rid, nid, &mut non_neg, &mut pos_ge_one);
        }
    }
    ValueSignFacts {
        non_neg,
        pos_ge_one,
    }
}

fn propagate_node_signs(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    non_neg: &mut [bool],
    pos: &mut [bool],
) {
    for node in module.nodes.get(nid).as_slice() {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                if let (Some(&o), Some(ConstVal::Int(n))) = (outs.first(), module.const_val(cid)) {
                    non_neg[o.index()] |= !n.is_negative();
                    pos[o.index()] |= n.is_positive();
                }
            }
            NodeKind::LoadParam { index } => {
                if let (Some(&o), Some(&p)) = (
                    outs.first(),
                    module
                        .regions
                        .get(rid)
                        .and_then(|r| r.params.get(index as usize)),
                ) {
                    non_neg[o.index()] |= non_neg[p.index()];
                    pos[o.index()] |= pos[p.index()];
                }
            }
            NodeKind::Prim(op) => propagate_prim_signs(module, op, ins, outs, non_neg, pos),
            NodeKind::Gamma { branches } => {
                propagate_gamma_signs(module, branches, ins, non_neg, pos);
            }
            NodeKind::Theta { body } => {
                propagate_theta_signs(module, body, ins, outs, non_neg, pos);
            }
            _ => {}
        }
    }
}

fn propagate_prim_signs(
    module: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    outs: &[ValueId],
    non_neg: &mut [bool],
    pos: &mut [bool],
) {
    let Some(&o) = outs.first() else {
        return;
    };
    match op {
        PrimOp::ArrayLen
        | PrimOp::BytesLen
        | PrimOp::StrLen
        | PrimOp::StrByteLen
        | PrimOp::MapLen
        | PrimOp::SetLen
        | PrimOp::RangeLen
        | PrimOp::Abs => non_neg[o.index()] = true,
        PrimOp::Add if ins.len() == 2 => {
            let (a, b) = (ins[0], ins[1]);
            if module
                .edge_fact(o)
                .is_some_and(|f| is_int_or_atom_carrier(&f.ty))
                && non_neg[a.index()]
                && non_neg[b.index()]
            {
                non_neg[o.index()] = true;
                pos[o.index()] |= pos[a.index()] || pos[b.index()];
            }
        }
        _ => {}
    }
}

fn propagate_gamma_signs(
    module: &ZirModule,
    branches: IdSpan,
    ins: &[ValueId],
    non_neg: &mut [bool],
    pos: &mut [bool],
) {
    let Some((&sel, fwd)) = ins.split_first() else {
        return;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    for &br in brs {
        if let Some(breg) = module.regions.get(br) {
            for (&fv, &bp) in fwd.iter().zip(breg.params.iter()) {
                non_neg[bp.index()] |= non_neg[fv.index()];
                pos[bp.index()] |= pos[fv.index()];
            }
        }
    }
    if let &[br_f, br_t] = brs
        && let Some((target, cmp, k)) = match_const_cmp_pred(module, sel)
    {
        for (br, c) in [(br_t, cmp), (br_f, cmp.negate())] {
            let min_lo = match c {
                CmpOp::Eq | CmpOp::Ge => Some(k),
                CmpOp::Gt => k.checked_add(1),
                _ => None,
            };
            if let (Some(lo), Some(breg)) = (min_lo, module.regions.get(br)) {
                for (&fv, &bp) in fwd.iter().zip(breg.params.iter()) {
                    if peel_load_param(module, fv) == target {
                        non_neg[bp.index()] |= lo >= 0;
                        pos[bp.index()] |= lo >= 1;
                    }
                }
            }
        }
    }
}

fn match_const_cmp_pred(module: &ZirModule, sel: ValueId) -> Option<(ValueId, CmpOp, i128)> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(sel)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = module.nodes.get(node)?.kind else {
        return None;
    };
    let cmp = CmpOp::from_prim(op)?;
    let &[a, b] = module.node_inputs(node)? else {
        return None;
    };
    if let Some(k) = const_int_i64(module, b) {
        return Some((peel_load_param(module, a), cmp, i128::from(k)));
    }
    const_int_i64(module, a).map(|k| (peel_load_param(module, b), cmp.flip(), i128::from(k)))
}

fn propagate_theta_signs(
    module: &ZirModule,
    body: RegionId,
    ins: &[ValueId],
    outs: &[ValueId],
    non_neg: &mut [bool],
    pos: &mut [bool],
) {
    for breg in module.regions.get(body).as_slice() {
        for (slot, ((&bp, &init_v), &next_v)) in breg
            .params
            .iter()
            .zip(ins)
            .zip(breg.results.iter().skip(1))
            .enumerate()
        {
            let next_peeled = peel_load_param(module, next_v);
            if next_peeled == bp {
                non_neg[bp.index()] |= non_neg[init_v.index()];
                pos[bp.index()] |= pos[init_v.index()];
            } else if non_neg[init_v.index()]
                && is_non_neg_step_of(module, body, bp, next_v, non_neg)
            {
                non_neg[bp.index()] = true;
            }
            if let Some(&out_v) = outs.get(slot) {
                non_neg[out_v.index()] |= non_neg[bp.index()] && (next_peeled == bp);
                pos[out_v.index()] |= pos[bp.index()] && (next_peeled == bp);
            }
        }
    }
}

fn is_non_neg_step_of(
    module: &ZirModule,
    body: RegionId,
    bp: ValueId,
    next_v: ValueId,
    non_neg: &[bool],
) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(next_v).map(|d| d.origin)
    else {
        return false;
    };
    if module.nodes.get(node).map(|n| (n.region, n.kind))
        != Some((body, NodeKind::Prim(PrimOp::Add)))
    {
        return false;
    }
    let Some(&[a, b]) = module.node_inputs(node) else {
        return false;
    };
    let step_ok =
        |v: ValueId| const_int_i64(module, v).is_some_and(|k| k >= 0) || non_neg[v.index()];
    (peel_load_param(module, a) == bp && step_ok(b))
        || (peel_load_param(module, b) == bp && step_ok(a))
}

pub(super) fn is_trivial_slot(module: &ZirModule, bp: ValueId, next_v: ValueId) -> bool {
    module
        .edge_fact(bp)
        .is_some_and(|f| matches!(f.ty, ZirType::Unit))
        || matches!(
            module.values.get(next_v).and_then(|d| match d.origin {
                ValueOrigin::NodeOutput { node, .. } => module.nodes.get(node),
                ValueOrigin::RegionParam { .. } => None,
            }),
            Some(n) if matches!(n.kind, NodeKind::Const(_))
        )
}

pub(super) fn array_elem_type(ty: &ZirType) -> Option<&ZirType> {
    match ty {
        ZirType::Array(elem) => Some(elem),
        ZirType::Union(arms) => arms.iter().find_map(array_elem_type),
        _ => None,
    }
}

pub(super) fn propagate_aliases(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    arr_set: &mut FastHashSet<ValueId>,
    iv_set: &mut FastHashSet<ValueId>,
) {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let mut prop = |fv: ValueId, bp: ValueId| {
        if arr_set.contains(&fv) {
            arr_set.insert(bp);
        }
        if iv_set.contains(&fv) {
            iv_set.insert(bp);
        }
    };
    match kind {
        NodeKind::Gamma { branches } => {
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(breg) = module.regions.get(br) {
                    for (&fv, &bp) in fwd.iter().zip(breg.params.iter()) {
                        prop(fv, bp);
                    }
                }
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(breg) = module.regions.get(body) {
                for (&fv, &bp) in ins.iter().zip(breg.params.iter()) {
                    prop(fv, bp);
                }
            }
            let handlers = module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| a.handler)
                .chain(default_arm);
            for h in handlers {
                if let Some(hreg) = module.regions.get(h) {
                    for (&fv, &hp) in ins.iter().zip(hreg.params.iter().skip(1)) {
                        prop(fv, hp);
                    }
                }
            }
        }
        NodeKind::Theta { body } => {
            if let Some(breg) = module.regions.get(body) {
                for (s, (&fv, &bp)) in ins.iter().zip(breg.params.iter()).enumerate() {
                    if breg
                        .results
                        .get(1 + s)
                        .is_some_and(|&nv| peel_load_param(module, nv) == bp)
                    {
                        prop(fv, bp);
                    }
                }
            }
        }
        _ => {}
    }
}

/// Returns `true` iff outer-`Gamma` selector `sel` (running the inner `Theta` on `run_on_true`)
/// is sound as a 0-trip pre-header guard: either `sel` is invariant across outer iterations, or
/// `sel` is a monotonic upper-bound check against a unit-increment outer IV (`iv < bound` /
/// `iv <= bound` when `run_on_true`, or `iv >= bound` / `iv > bound` when `!run_on_true`), so
/// being non-taken on iteration 0 guarantees the inner `Theta` executes 0 times overall.
pub(super) fn outer_guard_is_zero_trip_sound(
    module: &ZirModule,
    outer_body: RegionId,
    sel: ValueId,
    run_on_true: bool,
    is_inv: impl Fn(ValueId) -> bool,
) -> bool {
    if is_inv(sel) {
        return true;
    }
    let Some((op, lhs, rhs)) = module.values.get(sel).and_then(|v| match v.origin {
        ValueOrigin::NodeOutput { node, .. } => match (
            module.nodes.get(node).map(|n| n.kind),
            module.node_inputs(node),
        ) {
            (Some(NodeKind::Prim(op)), Some(&[lhs, rhs])) => Some((op, lhs, rhs)),
            _ => None,
        },
        _ => None,
    }) else {
        return false;
    };
    let is_pos_iv = |v: ValueId| {
        let p = peel_load_param(module, v);
        module.regions.get(outer_body).is_some_and(|reg| {
            reg.params.iter().enumerate().any(|(slot, &rp)| {
                rp == p
                    && reg
                        .results
                        .get(1 + slot)
                        .is_some_and(|&next| is_unit_increment_of(module, outer_body, rp, next))
            })
        })
    };
    match (op, run_on_true) {
        (PrimOp::Lt | PrimOp::Le, true) | (PrimOp::Ge | PrimOp::Gt, false) => {
            is_pos_iv(lhs) && is_inv(rhs)
        }
        (PrimOp::Gt | PrimOp::Ge, true) | (PrimOp::Le | PrimOp::Lt, false) => {
            is_inv(lhs) && is_pos_iv(rhs)
        }
        _ => false,
    }
}
