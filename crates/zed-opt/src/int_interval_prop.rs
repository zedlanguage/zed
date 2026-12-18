//! Forward `O(V + E)` integer-interval tightening & verified bitwise/modulo strength reduction.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, Node, NodeId, NodeKind, PrimOp, Purity,
    RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::bv_peephole::{
    bitand_zero_static, can_elide_nonneg_mask, combine_shift_amounts, nonneg_interval_bit_bounds,
    pow2_shift_nonneg,
};
use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, push_value_pool,
    rewrite_uses_map_in_region_tree,
};

const MAX_RUNTIME_COLL_LEN: i128 = 1i128 << 60;

/// Returns a tight [`EdgeFact`] for an integer constant if `v` fits in `i64`.
#[must_use]
pub fn int_const_fact(v: &Int) -> EdgeFact {
    intersect_const_int(EdgeFact::typed(ZirType::Int), v)
}

fn intersect_const_int(f: EdgeFact, v: &Int) -> EdgeFact {
    match v.to_i64() {
        Some(n) => intersect_into_fact(f, n.into(), n.into()),
        None => f,
    }
}

/// Extracts a closed `[lo, hi]` `i128` interval for a pure `Int` value if known to fit `i64`.
#[must_use]
pub fn zir_int_closed_i128(m: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    let f = m.edge_fact(vid)?;
    if f.ty != ZirType::Int || f.purity != Purity::Pure {
        return None;
    }
    if let Some((l, h)) = i64_iv(f) {
        return Some((l.into(), h.into()));
    }
    if let Some(fs) = f.domain.as_ref().and_then(|d| d.finite_set.as_ref())
        && let (Some(l), Some(h)) = (fs.first()?.to_i64(), fs.last()?.to_i64())
    {
        return Some((l.into(), h.into()));
    }
    if let ValueOrigin::NodeOutput { node, .. } = m.values.get(vid)?.origin
        && let NodeKind::Const(cid) = m.nodes.get(node)?.kind
        && let ConstVal::Int(v) = m.const_val(cid)?
    {
        let n = i128::from(v.to_i64()?);
        return Some((n, n));
    }
    None
}

/// Computes a sound closed `i128` interval for a pure integer `PrimOp` from its operand intervals.
#[must_use]
pub fn prim_int_bounds(m: &ZirModule, op: PrimOp, args: &[ValueId]) -> Option<(i128, i128)> {
    use PrimOp as P;
    match (op, args) {
        (P::ArrayLen | P::StrByteLen | P::BytesLen, _) => Some((0, MAX_RUNTIME_COLL_LEN)),
        (P::Neg | P::BitNot | P::Abs, [a]) => {
            let (l, h) = zir_int_closed_i128(m, *a)?;
            match op {
                P::Neg => h.checked_neg().zip(l.checked_neg()),
                P::BitNot => h
                    .checked_neg()?
                    .checked_sub(1)
                    .zip(l.checked_neg()?.checked_sub(1)),
                _ if l >= 0 => Some((l, h)),
                _ if h <= 0 => h.checked_neg().zip(l.checked_neg()),
                _ => Some((0, (-l).max(h))),
            }
        }
        (P::BitAnd, [a, b]) => match (zir_int_closed_i128(m, *a), zir_int_closed_i128(m, *b)) {
            (Some((al, ah)), Some((bl, bh))) if al >= 0 && bl >= 0 => {
                let (ma, ya) = nonneg_interval_bit_bounds(al, ah)?;
                let (mb, yb) = nonneg_interval_bit_bounds(bl, bh)?;
                let lo = i128::from(ma & mb);
                Some((lo, i128::from(ya & yb).min(ah).min(bh).max(lo)))
            }
            (_, Some((bl, bh))) if bl >= 0 => Some((0, bh)),
            (Some((al, ah)), _) if al >= 0 => Some((0, ah)),
            _ => None,
        },
        (P::Mod, [a, b]) => {
            let (bl, bh) = zir_int_closed_i128(m, *b)?;
            (bl >= 1).then(|| match zir_int_closed_i128(m, *a) {
                Some((al, ah)) if al >= 0 && ah < bl => (al, ah),
                Some((al, ah)) if al >= 0 => (0, ah.min(bh - 1)),
                _ => (0, bh - 1),
            })
        }
        (_, [a, b]) => {
            let ((al, ah), (bl, bh)) = (zir_int_closed_i128(m, *a)?, zir_int_closed_i128(m, *b)?);
            prim_binop_bounds(op, al, ah, bl, bh)
        }
        _ => None,
    }
}

fn prim_binop_bounds(op: PrimOp, al: i128, ah: i128, bl: i128, bh: i128) -> Option<(i128, i128)> {
    use PrimOp as P;
    match op {
        P::Add => al.checked_add(bl).zip(ah.checked_add(bh)),
        P::Sub => al.checked_sub(bh).zip(ah.checked_sub(bl)),
        P::Mul => mul_bounds(al, ah, bl, bh),
        P::Div if bl >= 1 => Some((
            al.div_euclid(if al >= 0 { bh } else { bl }),
            ah.div_euclid(if ah >= 0 { bl } else { bh }),
        )),
        P::BitOr | P::BitXor if al >= 0 && bl >= 0 => {
            let (ma, ya) = nonneg_interval_bit_bounds(al, ah)?;
            let (mb, yb) = nonneg_interval_bit_bounds(bl, bh)?;
            if op == P::BitOr {
                Some((al.max(bl).max(i128::from(ma | mb)), i128::from(ya | yb)))
            } else {
                let lo = i128::from((ma & !yb) | (mb & !ya));
                Some((lo, i128::from((ya & !mb) | (yb & !ma)).max(lo)))
            }
        }
        P::Shr if bl >= 0 && bh <= 63 => Some((
            if al >= 0 { al >> bh } else { al >> bl },
            if ah >= 0 { ah >> bl } else { ah >> bh },
        )),
        P::Shl if bl >= 0 && bh <= 62 => mul_bounds(al, ah, 1i128 << bl, 1i128 << bh),
        _ => None,
    }
}

fn mul_bounds(al: i128, ah: i128, bl: i128, bh: i128) -> Option<(i128, i128)> {
    let (p1, p2) = (al.checked_mul(bl)?, al.checked_mul(bh)?);
    let (p3, p4) = (ah.checked_mul(bl)?, ah.checked_mul(bh)?);
    Some((p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4)))
}

/// Tightens `f` with a closed `i64` interval from `(op, args)` when lacking closed bounds.
#[must_use]
pub fn tighten_prim_int_fact(m: &ZirModule, op: PrimOp, args: &[ValueId], f: EdgeFact) -> EdgeFact {
    if f.ty != ZirType::Int || f.purity != Purity::Pure || has_closed_i64(&f) {
        return f;
    }
    match prim_int_bounds(m, op, args) {
        Some((l, h)) => intersect_into_fact(f, l, h),
        None => f,
    }
}

fn i64_iv(f: &EdgeFact) -> Option<(i64, i64)> {
    let iv = f.domain.as_ref()?.interval.as_ref()?;
    Some((iv.lo.as_ref()?.to_i64()?, iv.hi.as_ref()?.to_i64()?))
}

fn has_closed_i64(f: &EdgeFact) -> bool {
    i64_iv(f).is_some()
}

fn intersect_into_fact(fact: EdgeFact, mut lo: i128, mut hi: i128) -> EdgeFact {
    if let Some(iv) = fact.domain.as_ref().and_then(|d| d.interval.as_ref()) {
        if let Some(e) = iv.lo.as_ref().and_then(Int::to_i64) {
            lo = lo.max(e.into());
        }
        if let Some(e) = iv.hi.as_ref().and_then(Int::to_i64) {
            hi = hi.min(e.into());
        }
    }
    if lo <= hi
        && let (Ok(l), Ok(h)) = (i64::try_from(lo), i64::try_from(hi))
    {
        let iv = IntInterval::closed(l.into(), h.into());
        return fact.with_domain(DomainSummary::from_interval(iv));
    }
    fact
}

fn pure_i64_const(m: &ZirModule, vid: ValueId) -> Option<i64> {
    zir_int_closed_i128(m, vid).and_then(|(l, h)| (l == h).then(|| i64::try_from(l).ok())?)
}

fn pure_prim_pair(m: &ZirModule, vid: ValueId, want: PrimOp) -> Option<(ValueId, i64)> {
    let f = m.edge_fact(vid)?;
    if f.ty == ZirType::Int
        && f.purity == Purity::Pure
        && let ValueOrigin::NodeOutput { node, index: 0 } = m.values.get(vid)?.origin
        && m.nodes.get(node)?.kind == NodeKind::Prim(want)
        && let [a, b] = *m.node_inputs(node)?
    {
        let comm = matches!(want, PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor);
        return pure_i64_const(m, b)
            .map(|c| (a, c))
            .or_else(|| comm.then(|| pure_i64_const(m, a).map(|c| (b, c))).flatten());
    }
    None
}

enum Peep {
    Alias(ValueId),
    Const(ConstVal),
    PrimConst(PrimOp, ValueId, i64),
}

fn plan_bv_peephole(m: &ZirModule, op: PrimOp, args: &[ValueId], t: &ZirType) -> Option<Peep> {
    use {Peep as R, PrimOp as P};
    let [a, b] = *args else { return None };
    let cb = pure_i64_const(m, b);
    if *t == ZirType::Bool && matches!(op, P::Eq | P::Ne) {
        let other = match (pure_i64_const(m, a), cb) {
            (_, Some(0)) => a,
            (Some(0), _) => b,
            _ => return None,
        };
        let (x, mask) = pure_prim_pair(m, other, P::BitAnd)?;
        let (xl, xh) = zir_int_closed_i128(m, x)?;
        let z = bitand_zero_static(xl, xh, mask)?;
        return Some(R::Const(ConstVal::Bool(z == (op == P::Eq))));
    }
    if *t != ZirType::Int {
        return None;
    }
    match op {
        P::Mod => {
            let (c, k, (al, ah)) = (cb?, pow2_shift_nonneg(cb?)?, zir_int_closed_i128(m, a)?);
            (al >= 0).then(|| match (k == 0, ah < i128::from(c)) {
                (true, _) => R::Const(ConstVal::Int(0.into())),
                (_, true) => R::Alias(a),
                _ => R::PrimConst(P::BitAnd, a, (1i64 << k) - 1),
            })
        }
        P::Div => {
            let (k, (al, _)) = (pow2_shift_nonneg(cb?)?, zir_int_closed_i128(m, a)?);
            (al >= 0).then(|| match k {
                0 => R::Alias(a),
                _ => R::PrimConst(P::Shr, a, k.into()),
            })
        }
        P::BitAnd | P::BitOr | P::BitXor => plan_bit_peep(m, op, a, b, cb),
        P::Shr | P::Shl => {
            let sh2 = cb?;
            if sh2 == 0 {
                return Some(R::Alias(a));
            }
            let (y, sh1) = pure_prim_pair(m, a, op)?;
            let sum = combine_shift_amounts(sh1.into(), sh2.into())?;
            let (yl, yh) = zir_int_closed_i128(m, y)?;
            let ok = op != P::Shl
                || yh
                    .checked_shl(sum.into())
                    .is_some_and(|v| v <= i64::MAX.into());
            (yl >= 0 && ok).then(|| R::PrimConst(op, y, sum.into()))
        }
        _ => None,
    }
}

fn plan_bit_peep(
    m: &ZirModule,
    op: PrimOp,
    a: ValueId,
    b: ValueId,
    cb: Option<i64>,
) -> Option<Peep> {
    use {Peep as R, PrimOp as P};
    if a == b {
        return Some(match op {
            P::BitXor => R::Const(ConstVal::Int(0.into())),
            _ => R::Alias(a),
        });
    }
    let (x, c) = cb
        .map(|v| (a, v))
        .or_else(|| pure_i64_const(m, a).map(|v| (b, v)))?;
    match (op, c) {
        (P::BitAnd, -1) | (P::BitOr | P::BitXor, 0) => return Some(R::Alias(x)),
        (P::BitAnd, 0) => return Some(R::Const(ConstVal::Int(0.into()))),
        (P::BitOr, -1) => return Some(R::Const(ConstVal::Int((-1i64).into()))),
        (P::BitAnd, _)
            if zir_int_closed_i128(m, x).is_some_and(|(l, h)| can_elide_nonneg_mask(l, h, c)) =>
        {
            return Some(R::Alias(x));
        }
        _ => {}
    }
    let (y, m1) = pure_prim_pair(m, x, op)?;
    Some(match op {
        P::BitAnd if m1 & c == 0 => R::Const(ConstVal::Int(0.into())),
        P::BitAnd => R::PrimConst(op, y, m1 & c),
        P::BitOr if m1 | c == -1 => R::Const(ConstVal::Int((-1i64).into())),
        P::BitOr => R::PrimConst(op, y, m1 | c),
        P::BitXor if m1 == c => R::Alias(y),
        _ => R::PrimConst(op, y, m1 ^ c),
    })
}

fn resolve_alias(repl: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    while let Some(&n) = repl.get(&v).filter(|&&n| n != v) {
        v = n;
    }
    v
}

/// Forward `O(V + E)` integer-interval propagation & bitwise/modulo peephole pass.
pub(crate) fn propagate_int_intervals_validated(m: &mut ZirModule) -> usize {
    let (pre, cry) = compute_region_preorder_and_crypto(m);
    let mut n = 0;
    for &r in &pre {
        n += propagate_region_nodes(m, r, cry[r.index()]);
    }
    for &r in pre.iter().rev() {
        n += propagate_region_joins(m, r);
    }
    n
}

fn apply_peephole(m: &mut ZirModule, rid: RegionId, nid: NodeId, rw: Peep) -> Option<NodeId> {
    match rw {
        Peep::Const(cv) => {
            let cid = m.consts.push(cv);
            if let Some(n) = m.nodes.get_mut(nid) {
                (n.kind, n.inputs) = (NodeKind::Const(cid), IdSpan::EMPTY);
            }
            None
        }
        Peep::PrimConst(op, lhs, cval) => {
            let cid = m.consts.push(ConstVal::Int(cval.into()));
            let span = m.node_span(nid).unwrap_or_else(Span::synthetic);
            let cnid = m.nodes.push(Node {
                region: rid,
                kind: NodeKind::Const(cid),
                inputs: IdSpan::EMPTY,
                outputs: IdSpan::EMPTY,
            });
            m.node_spans.push(span);
            let origin = ValueOrigin::NodeOutput {
                node: cnid,
                index: 0,
            };
            let cv = alloc_value(m, rid, origin, int_const_fact(&cval.into()));
            let (outs, ins) = (push_value_pool(m, &[cv]), push_value_pool(m, &[lhs, cv]));
            if let Some(n) = m.nodes.get_mut(cnid) {
                n.outputs = outs;
            }
            if let Some(n) = m.nodes.get_mut(nid) {
                (n.kind, n.inputs) = (NodeKind::Prim(op), ins);
            }
            Some(cnid)
        }
        Peep::Alias(_) => None,
    }
}

fn propagate_region_nodes(m: &mut ZirModule, rid: RegionId, in_crypto: bool) -> usize {
    let Some(nodes) = m.regions.get(rid).map(|r| r.nodes.clone()) else {
        return 0;
    };
    let (orig_len, mut count, mut repl) = (nodes.len(), 0, FastHashMap::default());
    let mut rebuilt = Vec::with_capacity(orig_len);
    for nid in nodes {
        let mut aliased = false;
        if let Some(kind) = m.nodes.get(nid).map(|n| n.kind)
            && let Some(out_v) = m.node_outputs(nid).and_then(|o| o.first()).copied()
            && let Some(fact) = m
                .edge_fact(out_v)
                .cloned()
                .filter(|f| f.purity == Purity::Pure)
        {
            let args = |m: &ZirModule, r: &_| -> Vec<_> {
                m.node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&v| resolve_alias(r, v))
                    .collect()
            };
            if !in_crypto
                && let NodeKind::Prim(op) = kind
                && let Some(rw) = plan_bv_peephole(m, op, &args(m, &repl), &fact.ty)
            {
                count += 1;
                if let Peep::Alias(to) = rw {
                    repl.insert(out_v, resolve_alias(&repl, to));
                    aliased = true;
                } else if let Some(cnid) = apply_peephole(m, rid, nid, rw) {
                    rebuilt.push(cnid);
                }
            }
            if !aliased && fact.ty == ZirType::Int && !has_closed_i64(&fact) {
                let next = match m.nodes.get(nid).map_or(kind, |n| n.kind) {
                    NodeKind::Const(cid) => match m.const_val(cid) {
                        Some(ConstVal::Int(v)) => intersect_const_int(fact.clone(), v),
                        _ => fact.clone(),
                    },
                    NodeKind::Prim(op) => {
                        tighten_prim_int_fact(m, op, &args(m, &repl), fact.clone())
                    }
                    _ => fact.clone(),
                };
                if next != fact {
                    m.edge_facts[out_v.index()] = next;
                    count += 1;
                }
            }
        }
        rebuilt.push(nid);
    }
    if rebuilt.len() != orig_len
        && let Some(reg) = m.regions.get_mut(rid)
    {
        reg.nodes = rebuilt;
    }
    if !repl.is_empty() {
        rewrite_uses_map_in_region_tree(m, rid, &repl);
    }
    count
}

fn propagate_region_joins(m: &mut ZirModule, rid: RegionId) -> usize {
    let Some(nodes) = m.regions.get(rid).map(|r| r.nodes.clone()) else {
        return 0;
    };
    let mut count = 0;
    for nid in nodes {
        let (regions, eb): (Vec<RegionId>, _) = match m.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Gamma { branches }) => {
                (m.gamma_branches(branches).unwrap_or(&[]).to_vec(), None)
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                let mut rs = vec![body];
                rs.extend(
                    m.else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .map(|arm| arm.handler),
                );
                rs.extend(default_arm);
                (rs, Some(body))
            }
            _ => continue,
        };
        let Some(outs) = m.node_outputs(nid).map(<[ValueId]>::to_vec) else {
            continue;
        };
        for (slot, out_v) in outs.into_iter().enumerate() {
            let Some(fact) = m
                .edge_fact(out_v)
                .cloned()
                .filter(|f| f.ty == ZirType::Int && f.purity == Purity::Pure && !has_closed_i64(f))
            else {
                continue;
            };
            if let Some((lo, hi)) = hull_res(m, &regions, slot, eb) {
                let next = intersect_into_fact(fact.clone(), lo, hi);
                if next != fact {
                    m.edge_facts[out_v.index()] = next;
                    count += 1;
                }
            }
        }
    }
    count
}

fn hull_res(
    m: &ZirModule,
    rs: &[RegionId],
    s: usize,
    eb: Option<RegionId>,
) -> Option<(i128, i128)> {
    let mut acc: Option<(i128, i128)> = None;
    for &br in rs {
        let rv = *m.regions.get(br)?.results.get(s)?;
        let (lo, hi) = zir_int_closed_i128(m, rv).or_else(|| {
            let ValueOrigin::NodeOutput { node, index: 0 } = m.values.get(rv)?.origin else {
                return None;
            };
            let k = m.nodes.get(node)?.kind;
            (eb == Some(br) && matches!(k, NodeKind::Prim(PrimOp::StrByteAt | PrimOp::BytesGet)))
                .then_some((0, 255))
        })?;
        acc = Some(acc.map_or((lo, hi), |(al, ah)| (al.min(lo), ah.max(hi))));
    }
    acc
}

#[cfg(test)]
#[path = "int_interval_prop_byte_tests.rs"]
mod byte_tests;
#[cfg(test)]
#[path = "int_interval_prop_tests.rs"]
mod tests;
