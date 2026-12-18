//! Interval transfer functions and induction-variable pattern matchers for
//! [`crate::theta_iv_refine`] and [`crate::interproc_arr_domain`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ConstVal, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

pub(crate) const I64_MIN_128: i128 = i64::MIN as i128;
pub(crate) const I64_MAX_128: i128 = i64::MAX as i128;
pub(crate) const MAX_CONTIG_COLL_LEN: i128 = 1i128 << 48;
pub(crate) const MAX_RUNTIME_COLL_LEN: i128 = 1i128 << 60;

pub(crate) const fn fits_i64(lo: i128, hi: i128) -> bool {
    lo <= hi && lo >= I64_MIN_128 && hi <= I64_MAX_128
}

pub(crate) fn is_pure_int(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
}

#[inline]
pub(crate) fn b_at(bounds: &[Option<(i128, i128)>], vid: ValueId) -> Option<(i128, i128)> {
    bounds.get(vid.index()).copied().flatten()
}

pub(crate) fn update_bound(
    bounds: &mut [Option<(i128, i128)>],
    vid: ValueId,
    (nlo, nhi): (i128, i128),
) -> bool {
    let Some(slot) = fits_i64(nlo, nhi)
        .then(|| bounds.get_mut(vid.index()))
        .flatten()
    else {
        return false;
    };
    let (lo, hi) = slot.map_or((nlo, nhi), |(l, h)| (l.max(nlo), h.min(nhi)));
    (lo <= hi && *slot != Some((lo, hi)))
        .then(|| *slot = Some((lo, hi)))
        .is_some()
}

pub(crate) fn peel_load_param(m: &ZirModule, mut vid: ValueId) -> ValueId {
    for _ in 0..4 {
        let next = m.values.get(vid).and_then(|d| {
            let ValueOrigin::NodeOutput { node, .. } = d.origin else {
                return None;
            };
            let NodeKind::LoadParam { index } = m.nodes.get(node)?.kind else {
                return None;
            };
            m.regions.get(d.region)?.params.get(index as usize)
        });
        let Some(&pv) = next else { break };
        vid = pv;
    }
    vid
}

pub(crate) fn decompose_iv_offset(
    m: &ZirModule,
    (target, alias): (ValueId, Option<ValueId>),
    vid: ValueId,
    bds: &[Option<(i128, i128)>],
    d: usize,
) -> Option<(i128, i128)> {
    let v = peel_load_param(m, vid);
    if v == peel_load_param(m, target) || Some(v) == alias.map(|a| peel_load_param(m, a)) {
        return Some((0, 0));
    }
    let ValueOrigin::NodeOutput { node, .. } = (d < 5).then(|| m.values.get(v))??.origin else {
        return None;
    };
    let [a, b] = m.node_inputs(node)? else {
        return None;
    };
    let rec = |x| decompose_iv_offset(m, (target, alias), x, bds, d + 1);
    let add_iv =
        |(x0, x1): (i128, i128), (y0, y1): (i128, i128)| x0.checked_add(y0).zip(x1.checked_add(y1));
    match m.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::Add) => b_at(bds, *b)
            .and_then(|bv| add_iv(rec(*a)?, bv))
            .or_else(|| add_iv(b_at(bds, *a)?, rec(*b)?)),
        NodeKind::Prim(PrimOp::Sub) => {
            let ((b0, b1), (a0, a1)) = (b_at(bds, *b)?, rec(*a)?);
            a0.checked_sub(b1).zip(a1.checked_sub(b0))
        }
        _ => None,
    }
}

pub(crate) fn extract_asc_step(
    m: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    bds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    extract_asc_step_aliased(m, (pvid, None), next_v, bds)
}

pub(crate) fn extract_asc_step_aliased(
    m: &ZirModule,
    (pvid, alias): (ValueId, Option<ValueId>),
    next_v: ValueId,
    bds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let v = peel_load_param(m, next_v);
    (v != peel_load_param(m, pvid) && Some(v) != alias.map(|a| peel_load_param(m, a)))
        .then(|| decompose_iv_offset(m, (pvid, alias), next_v, bds, 0))
        .flatten()
}

pub(crate) fn extract_desc_step(
    m: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    bds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    let (dlo, dhi) = extract_asc_step_aliased(m, (pvid, None), next_v, bds)?;
    (dhi <= -1)
        .then(|| dhi.checked_neg().zip(dlo.checked_neg()))
        .flatten()
}

pub(crate) fn region_const_bool(m: &ZirModule, rid: RegionId) -> Option<bool> {
    let rv = *m.regions.get(rid).and_then(|r| r.results.first())?;
    if let ValueOrigin::NodeOutput { node, .. } = m.values.get(rv)?.origin
        && let Some(NodeKind::Const(cid)) = m.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Bool(b)) = m.const_val(cid)
    {
        return Some(*b);
    }
    None
}

pub(crate) fn resolve_barrier_slot(
    m: &ZirModule,
    cont_cond: ValueId,
    pvid: ValueId,
    next_v: ValueId,
) -> Option<(ValueId, Option<ValueId>)> {
    let ValueOrigin::NodeOutput { node: cn, index: 0 } = m.values.get(cont_cond)?.origin else {
        return None;
    };
    let ValueOrigin::NodeOutput { node: nn, index } = m.values.get(next_v)?.origin else {
        return None;
    };
    let NodeKind::Gamma { branches } = (cn == nn).then(|| m.nodes.get(cn)).flatten()?.kind else {
        return None;
    };
    let [b0, b1] = m.gamma_branches(branches)? else {
        return None;
    };
    let fwd = m.node_inputs(cn)?.get(1..).unwrap_or(&[]);
    let (cont_br, brk_br) = match (region_const_bool(m, *b0), region_const_bool(m, *b1)) {
        (_, Some(false)) => (*b0, *b1),
        (Some(false), _) => (*b1, *b0),
        _ => return None,
    };
    let brk_rv = peel_load_param(m, *m.regions.get(brk_br)?.results.get(index as usize)?);
    let pp = peel_load_param(m, pvid);
    let is_id = brk_rv == pp
        || matches!(
            m.values.get(brk_rv).map(|v| v.origin),
            Some(ValueOrigin::RegionParam { region, index })
                if region == brk_br && fwd.get(index as usize).is_some_and(|&f| peel_load_param(m, f) == pp)
        );
    let creg = is_id.then(|| m.regions.get(cont_br)).flatten()?;
    let al = fwd
        .iter()
        .position(|&f| peel_load_param(m, f) == pp)
        .and_then(|i| creg.params.get(i).copied());
    Some((*creg.results.get(index as usize)?, al))
}

pub(crate) fn walk_guard_cmps(
    m: &ZirModule,
    cond: ValueId,
    init_neg: bool,
    on_cmp: &mut dyn FnMut(PrimOp, ValueId, ValueId, bool),
) {
    let (mut stack, mut visited) = (vec![(cond, init_neg)], 0usize);
    while let Some((v, neg)) = stack.pop() {
        visited += 1;
        if visited > 32 {
            break;
        }
        let Some(ValueOrigin::NodeOutput { node, .. }) =
            m.values.get(peel_load_param(m, v)).map(|d| d.origin)
        else {
            continue;
        };
        let ins = m.node_inputs(node).unwrap_or(&[]);
        match m.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Gamma { branches }) => {
                let (Some([b0, b1]), Some(&sel)) = (m.gamma_branches(branches), ins.first()) else {
                    continue;
                };
                let (c0, c1) = (region_const_bool(m, *b0), region_const_bool(m, *b1));
                for (cd, cl, lbr, sn) in [(c0, c1, *b1, false), (c1, c0, *b0, true)] {
                    if cd == Some(neg) {
                        if cl != Some(!neg)
                            && let Some(&rv) = m.regions.get(lbr).and_then(|r| r.results.first())
                        {
                            stack.push((rv, neg));
                        }
                        stack.push((sel, sn));
                        break;
                    }
                }
            }
            Some(NodeKind::Prim(PrimOp::Not)) if ins.len() == 1 => stack.push((ins[0], !neg)),
            Some(NodeKind::Prim(PrimOp::And)) if !neg && ins.len() == 2 => {
                stack.extend([(ins[0], false), (ins[1], false)]);
            }
            Some(NodeKind::Prim(PrimOp::Or)) if neg && ins.len() == 2 => {
                stack.extend([(ins[0], true), (ins[1], true)]);
            }
            Some(NodeKind::Prim(op)) if ins.len() == 2 => on_cmp(op, ins[0], ins[1], neg),
            _ => {}
        }
    }
}

#[cfg(test)]
pub(crate) fn find_upper_bound(
    m: &ZirModule,
    cond: ValueId,
    pvid: ValueId,
    next_v: ValueId,
    step_hi: i128,
    bds: &[Option<(i128, i128)>],
) -> Option<i128> {
    find_dir_bound(m, (cond, true, step_hi), (pvid, None, next_v), bds, &[])
}

pub(crate) fn find_dir_bound(
    m: &ZirModule,
    (cond, upper, step_hi): (ValueId, bool, i128),
    (pvid, alias, next_v): (ValueId, Option<ValueId>, ValueId),
    bds: &[Option<(i128, i128)>],
    halves: &[(Option<i128>, Option<i128>)],
) -> Option<i128> {
    let mut best: Option<i128> = None;
    walk_guard_cmps(m, cond, false, &mut |op, a, b, neg| {
        let Some((lo_e, hi_e, strict)) = norm_lt_cmp(op, a, b, neg) else {
            return;
        };
        let (lhs, rhs) = if upper { (lo_e, hi_e) } else { (hi_e, lo_e) };
        let h_lim = halves
            .get(rhs.index())
            .and_then(|&(l, h)| if upper { h } else { l });
        let Some(lim) = b_at(bds, rhs)
            .map(|(l, h)| if upper { h } else { l })
            .or(h_lim)
        else {
            return;
        };
        let adj = i128::from(strict) * if upper { -1 } else { 1 };
        let cand = if peel_load_param(m, lhs) == peel_load_param(m, next_v) {
            lim.checked_add(adj)
        } else {
            decompose_iv_offset(m, (pvid, alias), lhs, bds, 0).and_then(|(olo, ohi)| {
                let d = if upper {
                    step_hi.checked_sub(olo)?
                } else {
                    -ohi.checked_add(step_hi)?
                };
                lim.checked_add(adj)?.checked_add(d)
            })
        };
        if let Some(c) = cand {
            best = Some(best.map_or(c, |cur| if upper { cur.min(c) } else { cur.max(c) }));
        }
    });
    best
}

pub(crate) const fn norm_lt_cmp(
    op: PrimOp,
    a: ValueId,
    b: ValueId,
    neg: bool,
) -> Option<(ValueId, ValueId, bool)> {
    match (op, neg) {
        (PrimOp::Lt, false) | (PrimOp::Ge, true) => Some((a, b, true)),
        (PrimOp::Le, false) | (PrimOp::Gt, true) => Some((a, b, false)),
        (PrimOp::Gt, false) | (PrimOp::Le, true) => Some((b, a, true)),
        (PrimOp::Ge, false) | (PrimOp::Lt, true) => Some((b, a, false)),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NonNegShrinkKind {
    AlwaysNonNeg,
    EntryOnly,
}

pub(crate) fn nonneg_shrink_kind(
    m: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    cont_cond: Option<ValueId>,
    bds: &[Option<(i128, i128)>],
) -> Option<NonNegShrinkKind> {
    let np = peel_load_param(m, next_v);
    let ValueOrigin::NodeOutput { node, .. } = m.values.get(np)?.origin else {
        return None;
    };
    let (NodeKind::Prim(op), [a, b]) = (m.nodes.get(node)?.kind, m.node_inputs(node)?) else {
        return None;
    };
    if peel_load_param(m, *a) != peel_load_param(m, pvid) {
        return None;
    }
    let biv = b_at(bds, *b);
    match op {
        PrimOp::Shr if biv.is_some_and(|(lo, hi)| (0..=62).contains(&lo) && hi <= 62) => {
            Some(NonNegShrinkKind::AlwaysNonNeg)
        }
        PrimOp::Div if biv.is_some_and(|(lo, _)| lo >= 1) => Some(NonNegShrinkKind::AlwaysNonNeg),
        PrimOp::Sub if biv.is_some_and(|(lo, _)| lo >= 0) => {
            let mut ok = false;
            walk_guard_cmps(m, cont_cond?, false, &mut |cop, x, y, neg| {
                ok |= norm_lt_cmp(cop, x, y, neg).is_some_and(|(lo_e, hi_e, _)| {
                    peel_load_param(m, hi_e) == np && b_at(bds, lo_e).is_some_and(|(l, _)| l >= 0)
                });
            });
            ok.then_some(NonNegShrinkKind::EntryOnly)
        }
        _ => None,
    }
}

pub(crate) fn eval_static_bool_with(
    m: &ZirModule,
    cond: ValueId,
    lookup: &dyn Fn(ValueId) -> Option<(i128, i128)>,
    d: usize,
) -> Option<bool> {
    let ValueOrigin::NodeOutput { node, .. } = (d < 6)
        .then(|| m.values.get(peel_load_param(m, cond)))??
        .origin
    else {
        return None;
    };
    let ins = m.node_inputs(node).unwrap_or(&[]);
    match m.nodes.get(node)?.kind {
        NodeKind::Const(cid) => match m.const_val(cid)? {
            ConstVal::Bool(b) => Some(*b),
            _ => None,
        },
        NodeKind::Prim(PrimOp::Not) if ins.len() == 1 => {
            eval_static_bool_with(m, ins[0], lookup, d + 1).map(|b| !b)
        }
        NodeKind::Prim(op @ (PrimOp::And | PrimOp::Or)) if ins.len() == 2 => {
            let l = eval_static_bool_with(m, ins[0], lookup, d + 1);
            let r = eval_static_bool_with(m, ins[1], lookup, d + 1);
            let sc = op == PrimOp::Or;
            (l == Some(sc) || r == Some(sc))
                .then_some(sc)
                .or_else(|| (l == Some(!sc) && r == Some(!sc)).then_some(!sc))
        }
        NodeKind::Prim(op) if ins.len() == 2 => eval_cmp_bool(op, lookup(ins[0])?, lookup(ins[1])?),
        _ => None,
    }
}

pub(crate) fn eval_cmp_bool(
    op: PrimOp,
    (a0, a1): (i128, i128),
    (b0, b1): (i128, i128),
) -> Option<bool> {
    match op {
        PrimOp::Lt => (a1 < b0)
            .then_some(true)
            .or_else(|| (a0 >= b1).then_some(false)),
        PrimOp::Le => (a1 <= b0)
            .then_some(true)
            .or_else(|| (a0 > b1).then_some(false)),
        PrimOp::Gt => (a0 > b1)
            .then_some(true)
            .or_else(|| (a1 <= b0).then_some(false)),
        PrimOp::Ge => (a0 >= b1)
            .then_some(true)
            .or_else(|| (a1 < b0).then_some(false)),
        PrimOp::Eq if a0 == a1 && b0 == b1 && a0 == b0 => Some(true),
        PrimOp::Eq if a1 < b0 || a0 > b1 => Some(false),
        PrimOp::Ne if a1 < b0 || a0 > b1 => Some(true),
        PrimOp::Ne if a0 == a1 && b0 == b1 && a0 == b0 => Some(false),
        _ => None,
    }
}

pub(crate) fn eval_prim_interval(
    op: PrimOp,
    inputs: &[ValueId],
    bds: &[Option<(i128, i128)>],
) -> Option<(i128, i128)> {
    eval_prim_interval_with(op, inputs, &|v| b_at(bds, v))
}

pub(crate) fn eval_prim_interval_with(
    op: PrimOp,
    inputs: &[ValueId],
    lookup: &dyn Fn(ValueId) -> Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    use PrimOp as P;
    match op {
        P::BytesLen | P::MapLen | P::SetLen => Some((0, MAX_CONTIG_COLL_LEN)),
        P::ArrayLen | P::StrLen | P::StrByteLen => Some((0, MAX_RUNTIME_COLL_LEN)),
        P::RangeLen => Some((0, I64_MAX_128)),
        P::BytesGet | P::StrByteAt => Some((0, 255)),
        P::BitAnd if inputs.len() == 2 => {
            let fa = lookup(inputs[0]).filter(|(l, _)| *l >= 0).map(|(_, h)| h);
            let fb = lookup(inputs[1]).filter(|(l, _)| *l >= 0).map(|(_, h)| h);
            fa.zip(fb)
                .map(|(a, b)| (0, a.min(b)))
                .or_else(|| fa.or(fb).map(|h| (0, h)))
        }
        P::Mod if inputs.len() == 2 => {
            let (b0, b1) = lookup(inputs[1])?;
            let hi = lookup(inputs[0])
                .filter(|(l, _)| *l >= 0)
                .map_or(b1 - 1, |(_, h)| h.min(b1 - 1));
            (b0 >= 1 && fits_i64(0, b1 - 1)).then_some((0, hi))
        }
        P::Neg if inputs.len() == 1 => {
            let (a0, a1) = lookup(inputs[0])?;
            let (lo, hi) = (a1.checked_neg()?, a0.checked_neg()?);
            fits_i64(lo, hi).then_some((lo, hi))
        }
        P::Abs if inputs.len() == 1 => {
            let (a0, a1) = lookup(inputs[0])?;
            let lo = if a0 >= 0 {
                a0
            } else {
                a1.checked_neg()?.max(0)
            };
            fits_i64(lo, a1.max(a0.checked_neg()?)).then_some((lo, a1.max(a0.checked_neg()?)))
        }
        _ => eval_binary_with(op, inputs, lookup),
    }
}

fn eval_binary_with(
    op: PrimOp,
    inputs: &[ValueId],
    lookup: &dyn Fn(ValueId) -> Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    use PrimOp as P;
    let [a, b] = inputs else { return None };
    let ((alo, ahi), (blo, bhi)) = (lookup(*a)?, lookup(*b)?);
    let (lo, hi) = match op {
        P::Add => (alo.checked_add(blo)?, ahi.checked_add(bhi)?),
        P::Sub => (alo.checked_sub(bhi)?, ahi.checked_sub(blo)?),
        P::Mul => {
            let (p0, p1) = (alo.checked_mul(blo)?, alo.checked_mul(bhi)?);
            let (p2, p3) = (ahi.checked_mul(blo)?, ahi.checked_mul(bhi)?);
            (p0.min(p1).min(p2).min(p3), p0.max(p1).max(p2).max(p3))
        }
        P::Div if blo >= 1 => (
            alo.div_euclid(if alo >= 0 { bhi } else { blo }),
            ahi.div_euclid(if ahi >= 0 { blo } else { bhi }),
        ),
        P::Shr if (0..=62).contains(&blo) && bhi <= 62 => {
            let (s0, s1) = (blo as u32, bhi as u32);
            ((alo >> s0).min(alo >> s1), (ahi >> s0).max(ahi >> s1))
        }
        P::Shl if alo >= 0 && (0..=31).contains(&blo) && bhi <= 31 => (
            alo.checked_mul(1i128 << (blo as u32))?,
            ahi.checked_mul(1i128 << (bhi as u32))?,
        ),
        P::BitOr | P::BitXor if alo >= 0 && blo >= 0 => {
            let bits = 128 - (ahi | bhi).leading_zeros();
            (bits <= 62).then_some((0, if bits == 0 { 0 } else { (1i128 << bits) - 1 }))?
        }
        _ => return None,
    };
    fits_i64(lo, hi).then_some((lo, hi))
}

#[cfg(test)]
pub(crate) fn is_nonneg_shrinking(
    m: &ZirModule,
    p: ValueId,
    n: ValueId,
    c: Option<ValueId>,
    b: &[Option<(i128, i128)>],
) -> bool {
    nonneg_shrink_kind(m, p, n, c, b).is_some()
}
