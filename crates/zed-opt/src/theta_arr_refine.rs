//! Local `Array`/`Bytes` length and `Array(Int)` element-interval tracking,
//! `Gamma`-aware `RecordGet`/`TupleGet` forwarding, and `EdgeFact` domain helpers.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    DomainSummary, IntInterval, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::interproc_arr_domain::slice_len_interval;
use crate::theta_iv_eval::{b_at, fits_i64, is_pure_int, peel_load_param, update_bound};

#[path = "theta_arr_refine_util.rs"]
mod util;

use util::{direct_push_elem_iv, is_any_array, resolve_proj};
pub(crate) use util::{
    find_record_make_field, is_any_int, is_direct_push_on, is_int_array, is_len_coll,
    update_arr_bound,
};

pub(super) const MAX_REC_DEPTH: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArrElemIv {
    Empty,
    Bounded(i128, i128),
}

impl ArrElemIv {
    pub(crate) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x,
            (Self::Bounded(a, b), Self::Bounded(c, d)) => Self::Bounded(a.min(c), b.max(d)),
        }
    }

    pub(crate) fn is_nonneg(self) -> bool {
        matches!(self, Self::Empty | Self::Bounded(0.., _))
    }
}

fn a_at(tbl: &[Option<ArrElemIv>], v: ValueId) -> Option<ArrElemIv> {
    tbl.get(v.index()).copied().flatten()
}

fn join_pair((a, b): (i128, i128), (c, d): (i128, i128)) -> (i128, i128) {
    (a.min(c), b.max(d))
}

pub(crate) fn write_back_i64_bounds(
    m: &mut ZirModule,
    in_crypto: &[bool],
    bounds: &[Option<(i128, i128)>],
) -> usize {
    let mut refined = 0;
    for (idx, &bound) in bounds.iter().enumerate() {
        let Some((lo, hi)) = bound.filter(|&(l, h)| fits_i64(l, h)) else {
            continue;
        };
        let vid = ValueId(idx as u32);
        let ok = m
            .values
            .get(vid)
            .is_some_and(|v| !in_crypto.get(v.region.index()).copied().unwrap_or(true));
        refined += usize::from(ok && apply_i64_interval(m, vid, lo, hi));
    }
    refined
}

fn apply_i64_interval(m: &mut ZirModule, vid: ValueId, lo: i128, hi: i128) -> bool {
    let Some(fact) = m
        .edge_facts
        .get_mut(vid.index())
        .filter(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
    else {
        return false;
    };
    let iv_cur = fact.domain.as_ref().and_then(|d| d.interval.as_ref());
    if iv_cur.is_some_and(|iv| {
        let lo_ok = iv
            .lo
            .as_ref()
            .and_then(Int::to_i128)
            .is_some_and(|l| l >= lo);
        lo_ok
            && iv
                .hi
                .as_ref()
                .and_then(Int::to_i128)
                .is_some_and(|h| h <= hi)
    }) {
        return false;
    }
    let iv_new = IntInterval::closed(Int::from(lo as i64), Int::from(hi as i64));
    fact.domain
        .get_or_insert_with(DomainSummary::default)
        .interval = Some(iv_new);
    true
}

pub(crate) fn propagate_array_elem_node(
    m: &ZirModule,
    (kind, ins, outs): (NodeKind, &[ValueId], &[ValueId]),
    bounds: &mut [Option<(i128, i128)>],
    arr_bds: &mut [Option<ArrElemIv>],
    lens: &mut [Option<(i128, i128)>],
) -> bool {
    let Some(&out) = outs.first() else {
        return false;
    };
    let mut changed = propagate_coll_len_node(m, kind, ins, out, bounds, lens);
    changed |= match (kind, ins) {
        (NodeKind::Prim(PrimOp::ArrayMake), _)
            if is_int_array(m, out) || (ins.is_empty() && is_any_array(m, out)) =>
        {
            ins.iter()
                .try_fold(ArrElemIv::Empty, |iv, &e| {
                    b_at(bounds, e).map(|(l, h)| iv.join(ArrElemIv::Bounded(l, h)))
                })
                .is_some_and(|iv| update_arr_bound(arr_bds, out, iv))
        }
        (NodeKind::Prim(PrimOp::ArrayPush), [a, el])
        | (NodeKind::Prim(PrimOp::ArraySet), [a, _, el])
            if is_int_array(m, out) =>
        {
            a_at(arr_bds, *a)
                .zip(b_at(bounds, *el))
                .is_some_and(|(av, (l, h))| {
                    update_arr_bound(arr_bds, out, av.join(ArrElemIv::Bounded(l, h)))
                })
        }
        (NodeKind::Prim(PrimOp::ArrayConcat), [a, b]) if is_int_array(m, out) => a_at(arr_bds, *a)
            .zip(a_at(arr_bds, *b))
            .is_some_and(|(ia, ib)| update_arr_bound(arr_bds, out, ia.join(ib))),
        (NodeKind::Prim(PrimOp::ArraySlice), [a, ..]) if is_int_array(m, out) => {
            a_at(arr_bds, *a).is_some_and(|ia| update_arr_bound(arr_bds, out, ia))
        }
        (NodeKind::Prim(PrimOp::ArrayGet), [a, _]) if is_any_int(m, out) => {
            matches!(a_at(arr_bds, *a), Some(ArrElemIv::Bounded(l, h)) if update_bound(bounds, out, (l, h)))
        }
        (NodeKind::Prim(PrimOp::RecordGet(f)), [rec, ..]) => {
            propagate_agg_proj(m, *rec, out, bounds, arr_bds, lens, |n| {
                find_record_make_field(m, n, f)
            })
        }
        (NodeKind::Prim(PrimOp::TupleGet(idx)), [tup, ..]) => {
            propagate_agg_proj(m, *tup, out, bounds, arr_bds, lens, |n| {
                (m.nodes.get(n)?.kind == NodeKind::Prim(PrimOp::TupleMake))
                    .then(|| m.node_inputs(n)?.get(idx as usize).copied())
                    .flatten()
            })
        }
        _ => false,
    };
    changed
}

fn propagate_coll_len_node(
    m: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    out: ValueId,
    bounds: &mut [Option<(i128, i128)>],
    lens: &mut [Option<(i128, i128)>],
) -> bool {
    match (kind, ins) {
        (NodeKind::Prim(PrimOp::ArrayMake | PrimOp::BytesMake), _) if is_len_coll(m, out) => {
            let k = ins.len() as i128;
            update_bound(lens, out, (k, k))
        }
        (NodeKind::Prim(PrimOp::ArrayPush), [a, _]) => b_at(lens, *a)
            .and_then(|(l, h)| l.checked_add(1).zip(h.checked_add(1)))
            .is_some_and(|iv| update_bound(lens, out, iv)),
        (NodeKind::Prim(PrimOp::ArraySet), [a, _, _]) => {
            b_at(lens, *a).is_some_and(|iv| update_bound(lens, out, iv))
        }
        (NodeKind::Prim(PrimOp::ArrayConcat | PrimOp::BytesConcat), [a, b]) => b_at(lens, *a)
            .zip(b_at(lens, *b))
            .and_then(|((la, ha), (lb, hb))| la.checked_add(lb).zip(ha.checked_add(hb)))
            .is_some_and(|iv| update_bound(lens, out, iv)),
        (NodeKind::Prim(PrimOp::ArraySlice | PrimOp::BytesSlice), [a, s, e]) => b_at(lens, *a)
            .is_some_and(|cl| {
                let sl = slice_len_interval(cl, b_at(bounds, *s), b_at(bounds, *e));
                update_bound(lens, out, sl)
            }),
        (NodeKind::Prim(PrimOp::ArrayLen | PrimOp::BytesLen), [a]) if is_pure_int(m, out) => {
            b_at(lens, *a).is_some_and(|iv| update_bound(bounds, out, iv))
        }
        _ => false,
    }
}

fn propagate_agg_proj(
    m: &ZirModule,
    agg: ValueId,
    out: ValueId,
    bounds: &mut [Option<(i128, i128)>],
    arr_bds: &mut [Option<ArrElemIv>],
    lens: &mut [Option<(i128, i128)>],
    extract: impl Copy + Fn(NodeId) -> Option<ValueId>,
) -> bool {
    let mut c = is_int_array(m, out)
        && resolve_proj(m, agg, 0, extract, |v| a_at(arr_bds, v), ArrElemIv::join)
            .is_some_and(|iv| update_arr_bound(arr_bds, out, iv));
    c |= is_len_coll(m, out)
        && resolve_proj(m, agg, 0, extract, |v| b_at(lens, v), join_pair)
            .is_some_and(|iv| update_bound(lens, out, iv));
    c | (is_pure_int(m, out)
        && resolve_proj(m, agg, 0, extract, |v| b_at(bounds, v), join_pair)
            .is_some_and(|iv| update_bound(bounds, out, iv)))
}

pub(crate) fn join_arr_branch_outputs(
    m: &ZirModule,
    brs: &[RegionId],
    outs: &[ValueId],
    arr_bds: &mut [Option<ArrElemIv>],
    lens: &mut [Option<(i128, i128)>],
) -> bool {
    let mut c = false;
    for (i, &out) in outs.iter().enumerate().filter(|_| !brs.is_empty()) {
        c |= is_int_array(m, out)
            && join_slot(m, brs, i, |v| a_at(arr_bds, v), ArrElemIv::join)
                .is_some_and(|iv| update_arr_bound(arr_bds, out, iv));
        c |= is_len_coll(m, out)
            && join_slot(m, brs, i, |v| b_at(lens, v), join_pair)
                .is_some_and(|lv| update_bound(lens, out, lv));
    }
    c
}

fn join_slot<T: Copy>(
    m: &ZirModule,
    brs: &[RegionId],
    idx: usize,
    lookup: impl Fn(ValueId) -> Option<T>,
    join: impl Fn(T, T) -> T,
) -> Option<T> {
    brs.iter()
        .try_fold(None::<T>, |acc, &br| {
            let v = lookup(*m.regions.get(br)?.results.get(idx)?)?;
            Some(Some(acc.map_or(v, |cur| join(cur, v))))
        })
        .flatten()
}

pub(crate) fn refine_theta_array_slots(
    m: &ZirModule,
    (body, trips): (RegionId, Option<(i128, i128)>),
    (ins, outs): (&[ValueId], &[ValueId]),
    bounds: &[Option<(i128, i128)>],
    arr_bds: &mut [Option<ArrElemIv>],
    lens: &mut [Option<(i128, i128)>],
) -> bool {
    let Some(breg) = m.regions.get(body) else {
        return false;
    };
    let mut c = false;
    for (slot, &pv) in breg.params.iter().enumerate() {
        let (Some(&iv_id), Some(&nv)) = (ins.get(slot), breg.results.get(slot + 1)) else {
            continue;
        };
        if is_int_array(m, pv)
            && let Some(init_iv) = a_at(arr_bds, iv_id)
        {
            let joined = if peel_load_param(m, nv) == pv {
                Some(init_iv)
            } else {
                a_at(arr_bds, nv)
                    .or_else(|| direct_push_elem_iv(m, pv, nv, bounds))
                    .map(|niv| init_iv.join(niv))
            };
            if let Some(iv) = joined {
                c |= update_arr_bound(arr_bds, pv, iv);
                c |= outs
                    .get(slot)
                    .is_some_and(|&ov| update_arr_bound(arr_bds, ov, iv));
            }
        }
        if is_len_coll(m, pv)
            && let Some((l0, h0)) = b_at(lens, iv_id)
        {
            if preserves_coll_len(m, nv, pv, 0) {
                c |= update_bound(lens, pv, (l0, h0));
                c |= outs
                    .get(slot)
                    .is_some_and(|&ov| update_bound(lens, ov, (l0, h0)));
            } else if is_direct_push_on(m, pv, nv)
                && let Some((t0, t1)) = trips.filter(|(l, _)| *l >= 1)
                && let (Some(bh), Some(ol), Some(oh)) = (
                    h0.checked_add(t1 - 1),
                    l0.checked_add(t0),
                    h0.checked_add(t1),
                )
            {
                c |= update_bound(lens, pv, (l0, bh));
                c |= outs
                    .get(slot)
                    .is_some_and(|&ov| update_bound(lens, ov, (ol, oh)));
            }
        }
    }
    c
}

pub(crate) fn preserves_coll_len(m: &ZirModule, vid: ValueId, pv: ValueId, d: usize) -> bool {
    preserves_len_al(m, vid, (pv, None), d)
}

fn preserves_len_al(
    m: &ZirModule,
    vid: ValueId,
    (pv, alias): (ValueId, Option<ValueId>),
    d: usize,
) -> bool {
    let (v, pp) = (peel_load_param(m, vid), peel_load_param(m, pv));
    if v == pp || Some(v) == alias.map(|a| peel_load_param(m, a)) {
        return true;
    }
    let Some(ValueOrigin::NodeOutput { node, index }) =
        (d < 6).then(|| m.values.get(v)).flatten().map(|x| x.origin)
    else {
        return false;
    };
    let (ins, idx) = (m.node_inputs(node).unwrap_or(&[]), index as usize);
    match m.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::ArraySet)) => ins
            .first()
            .is_some_and(|&a| preserves_len_al(m, a, (pv, alias), d + 1)),
        Some(NodeKind::Gamma { branches }) => {
            let (brs, fwd) = (
                m.gamma_branches(branches).unwrap_or(&[]),
                ins.get(1..).unwrap_or(&[]),
            );
            !brs.is_empty()
                && brs
                    .iter()
                    .all(|&b| br_preserves(m, (b, 0, idx), fwd, (pv, alias), d + 1))
        }
        Some(NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        }) => {
            br_preserves(m, (body, 0, idx), ins, (pv, alias), d + 1)
                && m.else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .all(|a| br_preserves(m, (a.handler, 1, idx), ins, (pv, alias), d + 1))
                && default_arm
                    .is_none_or(|dr| br_preserves(m, (dr, 1, idx), ins, (pv, alias), d + 1))
        }
        _ => false,
    }
}

fn br_preserves(
    m: &ZirModule,
    (br, off, idx): (RegionId, usize, usize),
    fwd: &[ValueId],
    (pv, alias): (ValueId, Option<ValueId>),
    d: usize,
) -> bool {
    let Some((reg, &rv)) = m
        .regions
        .get(br)
        .and_then(|r| Some((r, r.results.get(idx)?)))
    else {
        return false;
    };
    let rp = peel_load_param(m, rv);
    if let Some(ValueOrigin::RegionParam { region, index }) = m.values.get(rp).map(|v| v.origin)
        && region == br
        && (index as usize) >= off
    {
        return fwd
            .get((index as usize) - off)
            .is_some_and(|&o| preserves_len_al(m, o, (pv, alias), d));
    }
    let pp = peel_load_param(m, pv);
    let next_al = fwd
        .iter()
        .position(|&f| {
            let fp = peel_load_param(m, f);
            fp == pp || Some(fp) == alias.map(|a| peel_load_param(m, a))
        })
        .and_then(|pos| reg.params.get(pos + off).copied())
        .or(alias);
    preserves_len_al(m, rp, (pv, next_al), d)
}

#[cfg(test)]
#[path = "theta_arr_refine_tests.rs"]
mod tests;
