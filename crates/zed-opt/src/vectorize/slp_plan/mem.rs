//! Memory-access, struct/tuple producer-affinity, and integer-overflow helpers
//! for [`super::plan_module_slp_packs`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::{SlpAcc, SlpPackOp, emit_packs_for_bucket};

pub(super) fn exact_i64_bounds(dom: &DomainSummary) -> Option<(Int, Int)> {
    if dom.is_bottom {
        return None;
    }
    let i64_lo = Int::from(i64::MIN);
    let i64_hi = Int::from(i64::MAX);
    if let Some(iv) = &dom.interval
        && let (Some(lo), Some(hi)) = (&iv.lo, &iv.hi)
        && lo <= hi
        && *lo >= i64_lo
        && *hi <= i64_hi
    {
        return Some((lo.clone(), hi.clone()));
    }
    if let Some(cong) = &dom.congruence
        && cong.modulus.is_zero()
        && cong.rem >= i64_lo
        && cong.rem <= i64_hi
    {
        return Some((cong.rem.clone(), cong.rem.clone()));
    }
    if let Some(vals) = &dom.finite_set
        && let (Some(lo), Some(hi)) = (vals.iter().min(), vals.iter().max())
        && *lo >= i64_lo
        && *hi <= i64_hi
    {
        return Some((lo.clone(), hi.clone()));
    }
    None
}

pub(super) fn int_op_proved_no_i64_overflow(
    module: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    out_fact: &EdgeFact,
) -> bool {
    if out_fact
        .domain
        .as_ref()
        .and_then(exact_i64_bounds)
        .is_none()
    {
        return false;
    }
    let Some([a, b]) = module.node_inputs(nid) else {
        return false;
    };
    let Some((a_lo, a_hi)) = module
        .edge_fact(*a)
        .and_then(|f| f.domain.as_ref())
        .and_then(exact_i64_bounds)
    else {
        return false;
    };
    let Some((b_lo, b_hi)) = module
        .edge_fact(*b)
        .and_then(|f| f.domain.as_ref())
        .and_then(exact_i64_bounds)
    else {
        return false;
    };
    let i64_lo = Int::from(i64::MIN);
    let i64_hi = Int::from(i64::MAX);
    match op {
        PrimOp::Add => a_lo.add(&b_lo) >= i64_lo && a_hi.add(&b_hi) <= i64_hi,
        PrimOp::Sub => a_lo.sub(&b_hi) >= i64_lo && a_hi.sub(&b_lo) <= i64_hi,
        PrimOp::Mul => {
            let corners = [
                a_lo.mul(&b_lo),
                a_lo.mul(&b_hi),
                a_hi.mul(&b_lo),
                a_hi.mul(&b_hi),
            ];
            corners.iter().all(|c| *c >= i64_lo && *c <= i64_hi)
        }
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => true,
        _ => false,
    }
}

pub(super) fn inputs_match_elem_type(
    module: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    out_fact: &EdgeFact,
) -> bool {
    let ty_ok = module.node_inputs(nid).is_some_and(|ins| {
        ins.len() == 2
            && ins
                .iter()
                .all(|&iv| module.edge_fact(iv).is_some_and(|f| f.ty == out_fact.ty))
    });
    if !ty_ok {
        return false;
    }
    if out_fact.ty == ZirType::Int {
        int_op_proved_no_i64_overflow(module, nid, op, out_fact)
    } else {
        true
    }
}

fn const_int_val(module: &ZirModule, vid: ValueId) -> Option<i64> {
    let node = match module.values.get(vid).map(|v| v.origin) {
        Some(ValueOrigin::NodeOutput { node, .. }) => node,
        _ => return None,
    };
    let cid = match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Const(cid)) => cid,
        _ => return None,
    };
    match module.const_val(cid) {
        Some(ConstVal::Int(n)) => n.to_i64(),
        _ => None,
    }
}

fn affine_const_offset(module: &ZirModule, idx: ValueId) -> (Option<ValueId>, i64) {
    if let Some(c) = const_int_val(module, idx) {
        return (None, c);
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(idx).map(|d| d.origin)
        && let Some(nd) = module.nodes.get(node)
        && let Some(&[a, b]) = module.node_inputs(node)
    {
        match nd.kind {
            NodeKind::Prim(PrimOp::Add) => {
                if let Some(c) = const_int_val(module, b) {
                    return (Some(a), c);
                }
                if let Some(c) = const_int_val(module, a) {
                    return (Some(b), c);
                }
            }
            NodeKind::Prim(PrimOp::Sub) => {
                if let Some(c) = const_int_val(module, b).and_then(i64::checked_neg) {
                    return (Some(a), c);
                }
            }
            _ => {}
        }
    }
    (Some(idx), 0)
}

/// Deterministic `O(1)` producer-affinity sort key keeping contiguous array elements
/// (`a[i..i+4]`), tuple lanes (`t.0..t.3`), and struct fields (`v.x..v.w`) aligned.
pub(super) fn producer_affinity_key(
    module: &ZirModule,
    nid: NodeId,
) -> (u8, u32, u32, i64, NodeId) {
    if let Some(&first_in) = module.node_inputs(nid).and_then(|ins| ins.first())
        && let Some(ValueOrigin::NodeOutput { node, .. }) =
            module.values.get(first_in).map(|d| d.origin)
        && let Some(kind) = module.nodes.get(node).map(|n| n.kind)
    {
        match (kind, module.node_inputs(node)) {
            (NodeKind::Prim(PrimOp::ArrayGet), Some(&[arr, idx])) => {
                let (base, off) = affine_const_offset(module, idx);
                let base_id = base.map_or(0, |b| b.0.saturating_add(1));
                return (0, arr.0, base_id, off, nid);
            }
            (NodeKind::Prim(PrimOp::TupleGet(field)), Some(&[agg])) => {
                return (1, agg.0, 0, i64::from(field), nid);
            }
            (NodeKind::Prim(PrimOp::RecordGet(sym)), Some(&[agg])) => {
                return (2, agg.0, 0, i64::from(sym.0), nid);
            }
            _ => {}
        }
    }
    (3, 0, 0, 0, nid)
}

fn array_set_chain_root(module: &ZirModule, rid: RegionId, mut arr: ValueId) -> ValueId {
    let mut steps = 0usize;
    while steps < 32 {
        let Some(prev) = module
            .values
            .get(arr)
            .filter(|d| d.region == rid)
            .and_then(|d| match d.origin {
                ValueOrigin::NodeOutput { node, .. } => Some(node),
                _ => None,
            })
            .filter(|&n| {
                module.nodes.get(n).map(|nd| nd.kind) == Some(NodeKind::Prim(PrimOp::ArraySet))
            })
            .and_then(|n| module.node_inputs(n))
            .filter(|ins| ins.len() == 3)
            .map(|ins| ins[0])
        else {
            break;
        };
        arr = prev;
        steps += 1;
    }
    arr
}

pub(super) fn classify_mem_slp(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    prim: PrimOp,
    depth: u32,
    out_fact: &EdgeFact,
) -> Option<(u32, SlpPackOp, ValueId, Option<ValueId>, i64)> {
    let ins = module.node_inputs(nid)?;
    match prim {
        PrimOp::ArrayGet if ins.len() == 2 => {
            let op = match out_fact.ty {
                ZirType::F64 => SlpPackOp::LoadF64,
                ZirType::F32 => SlpPackOp::LoadF32,
                ZirType::Int => SlpPackOp::LoadI64,
                _ => return None,
            };
            let (base, off) = affine_const_offset(module, ins[1]);
            if base.is_none() && off < 0 {
                return None;
            }
            Some((depth, op, ins[0], base, off))
        }
        PrimOp::ArraySet if ins.len() == 3 => {
            let vty = &module.edge_fact(ins[2])?.ty;
            let op = match vty {
                ZirType::F64 => SlpPackOp::StoreF64,
                ZirType::F32 => SlpPackOp::StoreF32,
                ZirType::Int => SlpPackOp::StoreI64,
                _ => return None,
            };
            let root = array_set_chain_root(module, rid, ins[0]);
            let (base, off) = affine_const_offset(module, ins[1]);
            if base.is_none() && off < 0 {
                return None;
            }
            Some((0, op, root, base, off))
        }
        _ => None,
    }
}

pub(super) fn emit_contiguous_mem_packs(
    rid: RegionId,
    depth: u32,
    op: SlpPackOp,
    max_lanes: usize,
    items: &mut [(i64, NodeId, ValueId)],
    acc: &mut SlpAcc,
) {
    items.sort_unstable_by_key(|&(off, nid, _)| (off, nid));
    let mut run: Vec<(NodeId, ValueId)> = Vec::new();
    let mut prev_off: Option<i64> = None;
    for &(off, nid, vid) in items.iter() {
        if prev_off.is_some_and(|p| p.checked_add(1) == Some(off)) {
            run.push((nid, vid));
        } else {
            if !run.is_empty() {
                emit_packs_for_bucket(rid, depth, op, max_lanes, &run, acc);
                run.clear();
            }
            run.push((nid, vid));
        }
        prev_off = Some(off);
    }
    if !run.is_empty() {
        emit_packs_for_bucket(rid, depth, op, max_lanes, &run, acc);
    }
}
