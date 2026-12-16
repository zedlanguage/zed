//! Forward `O(V + E)` integer-interval tightening for [`ZirModule`] (`Wave O21`).
//!
//! Propagates sound closed `i64`-fitting [`IntInterval`] domains across pure
//! integer `Const`, `Prim` (`Add`, `Sub`, `Mul`, `Div`, `Mod`, `Neg`, `Abs`,
//! `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`, `ArrayLen`, `StrByteLen`,
//! `BytesLen`), `Gamma` joins, and
//! `ElseHandle` joins (including `StrByteAt` / `BytesGet` byte bodies). Keeping
//! provably `i64`-bounded values in
//! [`zed_zir::ValueRepr::UnboxedScalar`] eliminates redundant overflow checks,
//! `Mixed` tag boxing, and Perceus `Drop` guards.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, NodeKind, PrimOp, Purity, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::wave_o8_util::compute_region_preorder_and_crypto;

/// Sound runtime upper bound for any in-memory collection length on 64-bit targets.
const MAX_RUNTIME_COLL_LEN: i128 = 1i128 << 60;

/// Returns a tight [`EdgeFact`] for an integer constant if `v` fits in `i64`.
#[must_use]
pub fn int_const_fact(v: &Int) -> EdgeFact {
    let base = EdgeFact::typed(ZirType::Int);
    match v.to_i64() {
        Some(n) => {
            let iv = IntInterval::closed(Int::from(n), Int::from(n));
            base.with_domain(DomainSummary::from_interval(iv))
        }
        None => base,
    }
}

/// Extracts a closed `[lo, hi]` `i128` interval for a pure `Int` value if known to fit `i64`.
#[must_use]
pub fn zir_int_closed_i128(m: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    let f = m.edge_fact(vid)?;
    if f.ty != ZirType::Int || f.purity != Purity::Pure {
        return None;
    }
    if let Some(dom) = f.domain.as_ref() {
        if let Some(iv) = dom.interval.as_ref()
            && let (Some(lo), Some(hi)) = (iv.lo.as_ref()?.to_i64(), iv.hi.as_ref()?.to_i64())
        {
            return Some((i128::from(lo), i128::from(hi)));
        }
        if let Some(fs) = dom.finite_set.as_ref()
            && let (Some(lo), Some(hi)) = (
                fs.first().and_then(Int::to_i64),
                fs.last().and_then(Int::to_i64),
            )
        {
            return Some((i128::from(lo), i128::from(hi)));
        }
    }
    if let Some(def) = m.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = def.origin
        && let Some(n) = m.nodes.get(node)
        && let NodeKind::Const(cid) = n.kind
        && let Some(ConstVal::Int(v)) = m.const_val(cid)
        && let Some(n64) = v.to_i64()
    {
        let k = i128::from(n64);
        return Some((k, k));
    }
    None
}

/// Computes a sound closed `i128` interval for a pure integer `PrimOp` from its operand intervals.
#[must_use]
pub fn prim_int_bounds(m: &ZirModule, op: PrimOp, args: &[ValueId]) -> Option<(i128, i128)> {
    match (op, args) {
        (PrimOp::ArrayLen | PrimOp::StrByteLen | PrimOp::BytesLen, _) => {
            Some((0, MAX_RUNTIME_COLL_LEN))
        }
        (PrimOp::Neg, [a]) => {
            let (alo, ahi) = zir_int_closed_i128(m, *a)?;
            ahi.checked_neg().zip(alo.checked_neg())
        }
        (PrimOp::Abs, [a]) => {
            let (alo, ahi) = zir_int_closed_i128(m, *a)?;
            if alo >= 0 {
                Some((alo, ahi))
            } else if ahi <= 0 {
                ahi.checked_neg().zip(alo.checked_neg())
            } else {
                Some((0, (-alo).max(ahi)))
            }
        }
        (PrimOp::BitAnd, [a, b]) => {
            match (zir_int_closed_i128(m, *a), zir_int_closed_i128(m, *b)) {
                (Some((alo, ahi)), Some((blo, bhi))) if alo >= 0 && blo >= 0 => {
                    Some((0, ahi.min(bhi)))
                }
                (_, Some((blo, bhi))) if blo >= 0 => Some((0, bhi)),
                (Some((alo, ahi)), _) if alo >= 0 => Some((0, ahi)),
                _ => None,
            }
        }
        (PrimOp::Mod, [a, b]) => {
            let (blo, bhi) = zir_int_closed_i128(m, *b)?;
            if blo < 1 {
                return None;
            }
            let hi = match zir_int_closed_i128(m, *a) {
                Some((alo, ahi)) if alo >= 0 => ahi.min(bhi - 1),
                _ => bhi - 1,
            };
            Some((0, hi))
        }
        (_, [a, b]) => {
            let (alo, ahi) = zir_int_closed_i128(m, *a)?;
            let (blo, bhi) = zir_int_closed_i128(m, *b)?;
            prim_binop_bounds(op, alo, ahi, blo, bhi)
        }
        _ => None,
    }
}

fn prim_binop_bounds(
    op: PrimOp,
    alo: i128,
    ahi: i128,
    blo: i128,
    bhi: i128,
) -> Option<(i128, i128)> {
    match op {
        PrimOp::Add => alo.checked_add(blo).zip(ahi.checked_add(bhi)),
        PrimOp::Sub => alo.checked_sub(bhi).zip(ahi.checked_sub(blo)),
        PrimOp::Mul => mul_bounds(alo, ahi, blo, bhi),
        PrimOp::Div if blo >= 1 => {
            let d_lo = if alo >= 0 { bhi } else { blo };
            let d_hi = if ahi >= 0 { blo } else { bhi };
            Some((alo.div_euclid(d_lo), ahi.div_euclid(d_hi)))
        }
        PrimOp::BitOr | PrimOp::BitXor if alo >= 0 && blo >= 0 => {
            Some((0, nonneg_bit_ceil_mask(ahi | bhi)))
        }
        PrimOp::Shr if alo >= 0 && blo >= 0 && bhi <= 63 => Some((alo >> bhi, ahi >> blo)),
        PrimOp::Shl => shl_bounds(alo, ahi, blo, bhi),
        _ => None,
    }
}

fn mul_bounds(alo: i128, ahi: i128, blo: i128, bhi: i128) -> Option<(i128, i128)> {
    let p1 = alo.checked_mul(blo)?;
    let p2 = alo.checked_mul(bhi)?;
    let p3 = ahi.checked_mul(blo)?;
    let p4 = ahi.checked_mul(bhi)?;
    Some((p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4)))
}

fn shl_bounds(alo: i128, ahi: i128, blo: i128, bhi: i128) -> Option<(i128, i128)> {
    if blo < 0 || bhi > 62 {
        return None;
    }
    let s_lo = u32::try_from(blo).ok()?;
    let s_hi = u32::try_from(bhi).ok()?;
    let m_lo = 1i128.checked_shl(s_lo)?;
    let m_hi = 1i128.checked_shl(s_hi)?;
    mul_bounds(alo, ahi, m_lo, m_hi)
}

const fn nonneg_bit_ceil_mask(v: i128) -> i128 {
    if v <= 0 {
        0
    } else {
        let bits = 128 - v.leading_zeros();
        (1i128 << bits) - 1
    }
}

/// Tightens `fact` with a closed `i64` interval derived from `(op, args)` when `fact`
/// is a pure `Int` lacking closed `i64` bounds.
#[must_use]
pub fn tighten_prim_int_fact(
    m: &ZirModule,
    op: PrimOp,
    args: &[ValueId],
    fact: EdgeFact,
) -> EdgeFact {
    if fact.ty != ZirType::Int || fact.purity != Purity::Pure || has_closed_i64(&fact) {
        return fact;
    }
    let Some((lo, hi)) = prim_int_bounds(m, op, args) else {
        return fact;
    };
    intersect_into_fact(fact, lo, hi)
}

fn has_closed_i64(fact: &EdgeFact) -> bool {
    fact.domain
        .as_ref()
        .and_then(|d| d.interval.as_ref())
        .is_some_and(|iv| {
            iv.lo.as_ref().and_then(Int::to_i64).is_some()
                && iv.hi.as_ref().and_then(Int::to_i64).is_some()
        })
}

fn intersect_into_fact(fact: EdgeFact, mut lo: i128, mut hi: i128) -> EdgeFact {
    if let Some(iv) = fact.domain.as_ref().and_then(|d| d.interval.as_ref()) {
        if let Some(el) = iv.lo.as_ref().and_then(Int::to_i64) {
            lo = lo.max(i128::from(el));
        }
        if let Some(eh) = iv.hi.as_ref().and_then(Int::to_i64) {
            hi = hi.min(i128::from(eh));
        }
    }
    if lo <= hi
        && let (Ok(lo64), Ok(hi64)) = (i64::try_from(lo), i64::try_from(hi))
    {
        fact.with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo64),
            Int::from(hi64),
        )))
    } else {
        fact
    }
}

/// Iterative `O(V + E)` forward integer-interval propagation over an already-validated
/// [`ZirModule`]. Returns the number of `EdgeFact` entries tightened.
pub(crate) fn propagate_int_intervals_validated(module: &mut ZirModule) -> usize {
    let (preorder, _) = compute_region_preorder_and_crypto(module);
    let mut tightened = 0usize;
    for &rid in &preorder {
        tightened += propagate_region_nodes(module, rid);
    }
    for &rid in preorder.iter().rev() {
        tightened += propagate_region_joins(module, rid);
    }
    tightened
}

fn propagate_region_nodes(module: &mut ZirModule, rid: zed_zir::RegionId) -> usize {
    let nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut count = 0usize;
    for nid in nodes {
        let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let Some(out_v) = module.node_outputs(nid).and_then(|o| o.first()).copied() else {
            continue;
        };
        let Some(cur_fact) = module.edge_fact(out_v).cloned() else {
            continue;
        };
        if cur_fact.ty != ZirType::Int
            || cur_fact.purity != Purity::Pure
            || has_closed_i64(&cur_fact)
        {
            continue;
        }
        let next_fact = match kind {
            NodeKind::Const(cid) => {
                if let Some(ConstVal::Int(v)) = module.const_val(cid)
                    && let Some(n64) = v.to_i64()
                {
                    let k = i128::from(n64);
                    intersect_into_fact(cur_fact.clone(), k, k)
                } else {
                    continue;
                }
            }
            NodeKind::Prim(op) => {
                let args = module.node_inputs(nid).unwrap_or(&[]).to_vec();
                tighten_prim_int_fact(module, op, &args, cur_fact.clone())
            }
            _ => continue,
        };
        if next_fact != cur_fact {
            module.edge_facts[out_v.index()] = next_fact;
            count += 1;
        }
    }
    count
}

fn propagate_region_joins(module: &mut ZirModule, rid: zed_zir::RegionId) -> usize {
    let nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut count = 0usize;
    for nid in nodes {
        let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let (child_regions, else_body): (Vec<zed_zir::RegionId>, _) = match kind {
            NodeKind::Gamma { branches } => (
                module.gamma_branches(branches).unwrap_or(&[]).to_vec(),
                None,
            ),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let mut rs = vec![body];
                for a in module.else_arms(arms).unwrap_or(&[]) {
                    rs.push(a.handler);
                }
                if let Some(d) = default_arm {
                    rs.push(d);
                }
                (rs, Some(body))
            }
            _ => continue,
        };
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        for (slot, out_v) in outs.into_iter().enumerate() {
            let Some(cur_fact) = module.edge_fact(out_v).cloned() else {
                continue;
            };
            if cur_fact.ty != ZirType::Int
                || cur_fact.purity != Purity::Pure
                || has_closed_i64(&cur_fact)
            {
                continue;
            }
            if let Some((lo, hi)) = hull_child_results(module, &child_regions, slot, else_body) {
                let next_fact = intersect_into_fact(cur_fact.clone(), lo, hi);
                if next_fact != cur_fact {
                    module.edge_facts[out_v.index()] = next_fact;
                    count += 1;
                }
            }
        }
    }
    count
}

fn hull_child_results(
    module: &ZirModule,
    regions: &[zed_zir::RegionId],
    slot: usize,
    else_body: Option<zed_zir::RegionId>,
) -> Option<(i128, i128)> {
    let mut acc: Option<(i128, i128)> = None;
    for &br in regions {
        let rv = *module.regions.get(br)?.results.get(slot)?;
        let (lo, hi) = zir_int_closed_i128(module, rv)
            .or_else(|| else_body_byte_bounds(module, br, rv, else_body))?;
        acc = Some(match acc {
            None => (lo, hi),
            Some((alo, ahi)) => (alo.min(lo), ahi.max(hi)),
        });
    }
    acc
}

/// `ElseHandle` body results produced directly by `StrByteAt` / `BytesGet` are either a
/// failure atom (routed to an arm, since the `ElseHandle` output is `Int`-typed) or a
/// single byte `0..=255`, so the success slot is bounded even though its fact is a union.
fn else_body_byte_bounds(
    module: &ZirModule,
    br: zed_zir::RegionId,
    rv: ValueId,
    else_body: Option<zed_zir::RegionId>,
) -> Option<(i128, i128)> {
    if else_body != Some(br) {
        return None;
    }
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(rv)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::StrByteAt | PrimOp::BytesGet) => Some((0, 255)),
        _ => None,
    }
}

#[cfg(test)]
#[path = "int_interval_prop_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "int_interval_prop_byte_tests.rs"]
mod byte_tests;
