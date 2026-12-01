//! `BTreeMap` span/range set operations and discriminated-record indexing
//! helpers for [`crate::union_tracker_fast`].

use std::collections::BTreeMap;

use zed_domains::{Bound, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::dnf::{Dnf, FloatSet};
use crate::float_domain::{FloatDomain, FloatKind};
use crate::int_set::IntSpan;
use crate::union::{PatArena, PatIdx, PatNode};
use zed_num::Rat;

pub(crate) fn try_index_discriminated_records(
    arena: &TypeArena,
    scrutinee: TypeId,
) -> Option<(SymId, FastHashMap<SymId, TypeId>)> {
    let TypeNode::Union(members) = arena.get(scrutinee)? else {
        return None;
    };
    if members.len() < 4 {
        return None;
    }
    let TypeNode::Record(first) = arena.get(members[0])? else {
        return None;
    };
    for cand_field in &first.fields {
        if !matches!(arena.get(cand_field.ty), Some(TypeNode::Atom(_))) {
            continue;
        }
        let mut by_tag: FastHashMap<SymId, TypeId> = FastHashMap::default();
        let mut ok = true;
        for &m in members.iter() {
            let Some(TypeNode::Record(rec)) = arena.get(m) else {
                ok = false;
                break;
            };
            let Some(ft) = rec.field(cand_field.name) else {
                ok = false;
                break;
            };
            let Some(TypeNode::Atom(tag)) = arena.get(ft) else {
                ok = false;
                break;
            };
            if by_tag.insert(*tag, m).is_some() {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((cand_field.name, by_tag));
        }
    }
    None
}

pub(crate) fn extract_record_disc_tags(
    arena: &TypeArena,
    ty: TypeId,
    disc_field: SymId,
) -> Option<Vec<SymId>> {
    let mut tags = Vec::new();
    let mut stack = vec![ty];
    while let Some(id) = stack.pop() {
        match arena.get(id) {
            Some(TypeNode::Union(items)) => stack.extend(items.iter().copied()),
            Some(TypeNode::Record(rec)) => {
                let fty = rec.field(disc_field)?;
                extract_bare_atoms_into(arena, fty, &mut tags)?;
            }
            _ => return None,
        }
    }
    tags.sort_unstable();
    tags.dedup();
    (!tags.is_empty()).then_some(tags)
}

fn extract_bare_atoms_into(arena: &TypeArena, ty: TypeId, out: &mut Vec<SymId>) -> Option<()> {
    let mut stack = vec![ty];
    while let Some(id) = stack.pop() {
        match arena.get(id) {
            Some(TypeNode::Atom(sym)) => out.push(*sym),
            Some(TypeNode::Union(items)) => stack.extend(items.iter().copied()),
            _ => return None,
        }
    }
    Some(())
}

pub(crate) fn materialize_atoms(
    arena: &mut TypeArena,
    live_bare: &FastHashSet<SymId>,
    live_payloads: &FastHashMap<SymId, TypeId>,
) -> TypeId {
    let mut bare: Vec<SymId> = live_bare.iter().copied().collect();
    bare.sort_unstable();
    let mut pays: Vec<(SymId, TypeId)> = live_payloads.iter().map(|(&k, &v)| (k, v)).collect();
    pays.sort_unstable_by_key(|(k, _)| *k);
    let mut items = Vec::with_capacity(bare.len() + pays.len());
    for tag in bare {
        items.push(arena.atom(tag));
    }
    for (tag, pty) in pays {
        items.push(arena.atom_payload(tag, pty));
    }
    arena.union(items)
}

pub(crate) fn materialize_float_ranges(
    arena: &mut TypeArena,
    kind: FloatKind,
    ranges: &BTreeMap<u64, u64>,
    may_nan: bool,
) -> TypeId {
    let mut items = Vec::with_capacity(ranges.len() + usize::from(may_nan));
    for (idx, (&lo, &hi)) in ranges.iter().enumerate() {
        items.push(arena.float(FloatDomain::from_key_range(
            kind,
            Some((lo, hi)),
            idx == 0 && may_nan,
        )));
    }
    if items.is_empty() && may_nan {
        items.push(arena.float(FloatDomain::from_key_range(kind, None, true)));
    }
    arena.union(items)
}

pub(crate) fn dnf_float_set(dnf: &Dnf, kind: FloatKind) -> &FloatSet {
    match kind {
        FloatKind::F16 => &dnf.f16,
        FloatKind::Bf16 => &dnf.bf16,
        FloatKind::F32 => &dnf.f32,
        FloatKind::F64 => &dnf.f64,
    }
}

pub(crate) fn intersect_btree_int_spans(
    spans: &BTreeMap<Bound, Bound>,
    query: &[IntSpan],
) -> Vec<IntSpan> {
    let mut out = Vec::new();
    for q in query {
        let mut hits = Vec::new();
        for (lo, hi) in spans.range(..=q.hi.clone()).rev() {
            if *hi < q.lo {
                break;
            }
            hits.push((lo.clone(), hi.clone()));
        }
        for (lo, hi) in hits.into_iter().rev() {
            let ilo = lo.max(q.lo.clone());
            let ihi = hi.min(q.hi.clone());
            if ilo <= ihi {
                out.push(IntSpan { lo: ilo, hi: ihi });
            }
        }
    }
    out
}

pub(crate) fn subtract_btree_int_span(spans: &mut BTreeMap<Bound, Bound>, sub: &IntSpan) {
    let mut overlapping = Vec::new();
    for (lo, hi) in spans.range(..=sub.hi.clone()).rev() {
        if *hi < sub.lo {
            break;
        }
        overlapping.push((lo.clone(), hi.clone()));
    }
    for (lo, hi) in overlapping {
        spans.remove(&lo);
        if let Bound::Finite(s_lo) = &sub.lo
            && lo < sub.lo
        {
            spans.insert(lo, Bound::Finite(s_lo.sub(&Int::one())));
        }
        if let Bound::Finite(s_hi) = &sub.hi
            && hi > sub.hi
        {
            spans.insert(Bound::Finite(s_hi.add(&Int::one())), hi);
        }
    }
}

pub(crate) fn intersect_btree_u64_ranges(
    ranges: &BTreeMap<u64, u64>,
    query: &[(u64, u64)],
) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for &(qlo, qhi) in query {
        let mut hits = Vec::new();
        for (&lo, &hi) in ranges.range(..=qhi).rev() {
            if hi < qlo {
                break;
            }
            hits.push((lo, hi));
        }
        for (lo, hi) in hits.into_iter().rev() {
            let ilo = lo.max(qlo);
            let ihi = hi.min(qhi);
            if ilo <= ihi {
                out.push((ilo, ihi));
            }
        }
    }
    out
}

pub(crate) fn btree_spans_contain(spans: &BTreeMap<Bound, Bound>, x: &Int) -> bool {
    let key = Bound::Finite(x.clone());
    if let Some((_, hi)) = spans.range(..=key.clone()).next_back() {
        return *hi >= key;
    }
    false
}

pub(crate) fn fast_int_is_empty(spans: &BTreeMap<Bound, Bound>, holes: &FastHashSet<Int>) -> bool {
    if spans.is_empty() {
        return true;
    }
    if holes.is_empty() {
        return false;
    }
    let hole_count = Int::from(holes.len() as i64);
    let mut total_width = Int::zero();
    for (lo, hi) in spans {
        match (lo, hi) {
            (Bound::Finite(a), Bound::Finite(b)) => {
                let w = b.sub(a).add(&Int::one());
                total_width = total_width.add(&w);
                if total_width > hole_count {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let mut cloned = spans.clone();
    for h in holes {
        let sp = IntSpan {
            lo: Bound::Finite(h.clone()),
            hi: Bound::Finite(h.clone()),
        };
        subtract_btree_int_span(&mut cloned, &sp);
    }
    cloned.is_empty()
}

pub(crate) fn flush_int_holes(spans: &mut BTreeMap<Bound, Bound>, holes: &mut FastHashSet<Int>) {
    for h in holes.drain() {
        let sp = IntSpan {
            lo: Bound::Finite(h.clone()),
            hi: Bound::Finite(h),
        };
        subtract_btree_int_span(spans, &sp);
    }
}

fn bound_lt_int(b: &Bound, x: &Int) -> bool {
    matches!(b, Bound::NegInf) || matches!(b, Bound::Finite(a) if a < x)
}

fn bound_gt_int(b: &Bound, x: &Int) -> bool {
    matches!(b, Bound::Finite(a) if a > x)
}

fn bound_ge_int(b: &Bound, x: &Int) -> bool {
    matches!(b, Bound::PosInf) || matches!(b, Bound::Finite(a) if a >= x)
}

pub(crate) fn materialize_int_with_holes(
    arena: &mut TypeArena,
    spans: &BTreeMap<Bound, Bound>,
    holes: &FastHashSet<Int>,
) -> TypeId {
    if holes.is_empty() {
        let items: Vec<TypeId> = spans
            .iter()
            .map(|(lo, hi)| arena.int_interval(Interval::closed(lo.clone(), hi.clone())))
            .collect();
        return arena.union(items);
    }
    let mut sorted_holes: Vec<&Int> = holes.iter().collect();
    sorted_holes.sort_unstable();
    let mut items: Vec<TypeId> = Vec::with_capacity(spans.len() + 1);
    let mut h_idx = 0usize;
    for (lo, hi) in spans {
        while h_idx < sorted_holes.len() && bound_gt_int(lo, sorted_holes[h_idx]) {
            h_idx += 1;
        }
        let mut cur_lo = lo.clone();
        while h_idx < sorted_holes.len() && bound_ge_int(hi, sorted_holes[h_idx]) {
            let h = sorted_holes[h_idx];
            if bound_lt_int(&cur_lo, h) {
                items.push(
                    arena.int_interval(Interval::closed(cur_lo, Bound::Finite(h.sub(&Int::one())))),
                );
            }
            cur_lo = Bound::Finite(h.add(&Int::one()));
            h_idx += 1;
        }
        if cur_lo <= *hi {
            items.push(arena.int_interval(Interval::closed(cur_lo, hi.clone())));
        }
    }
    arena.union(items)
}

pub(crate) fn subtract_btree_u64_range(ranges: &mut BTreeMap<u64, u64>, qlo: u64, qhi: u64) {
    let mut overlapping = Vec::new();
    for (&lo, &hi) in ranges.range(..=qhi).rev() {
        if hi < qlo {
            break;
        }
        overlapping.push((lo, hi));
    }
    for (lo, hi) in overlapping {
        ranges.remove(&lo);
        if lo < qlo {
            ranges.insert(lo, qlo - 1);
        }
        if hi > qhi {
            ranges.insert(qhi + 1, hi);
        }
    }
}

pub(crate) fn check_fast_int_direct(
    arena: &mut TypeArena,
    spans: &mut BTreeMap<Bound, Bound>,
    holes: &mut FastHashSet<Int>,
    accept_ty: TypeId,
    guarded: bool,
) -> Option<TypeId> {
    let Some(TypeNode::Int(dom)) = arena.get(accept_ty) else {
        return None;
    };
    if let Some(set) = dom.finite_set()
        && set.as_slice().len() == 1
    {
        let x = &set.as_slice()[0];
        if holes.contains(x) || !btree_spans_contain(spans, x) {
            return Some(arena.never);
        }
        if !guarded {
            holes.insert(x.clone());
        }
        return Some(accept_ty);
    }
    if dom.congruence().is_top()
        && dom.finite_set().is_none()
        && let Some(sp) = IntSpan::from_interval(dom.interval())
    {
        if !holes.is_empty() {
            flush_int_holes(spans, holes);
        }
        let matched = intersect_btree_int_spans(spans, std::slice::from_ref(&sp));
        if matched.is_empty() {
            return Some(arena.never);
        }
        if !guarded {
            subtract_btree_int_span(spans, &sp);
        }
        let tys: Vec<TypeId> = matched
            .into_iter()
            .map(|s| arena.int_interval(s.to_interval()))
            .collect();
        return Some(arena.union(tys));
    }
    None
}

pub(crate) enum PureLitOr {
    Strs(Vec<SymId>),
    Rats(Vec<Rat>),
}

pub(crate) fn collect_pure_lit_or(pats: &PatArena, root: PatIdx) -> Option<PureLitOr> {
    let mut stack = vec![root];
    let mut strs = Vec::new();
    let mut rats = Vec::new();
    while let Some(cur) = stack.pop() {
        match pats.get(cur)? {
            PatNode::StrLit(s) => strs.push(*s),
            PatNode::RatLit(r) => rats.push(r.clone()),
            PatNode::Or(alts) if !alts.is_empty() => stack.extend(alts.iter().rev().copied()),
            _ => return None,
        }
    }
    match (strs.is_empty(), rats.is_empty()) {
        (false, true) => Some(PureLitOr::Strs(strs)),
        (true, false) => Some(PureLitOr::Rats(rats)),
        _ => None,
    }
}

pub(crate) fn collect_top_or_lits(pats: &PatArena, root: PatIdx) -> (Vec<SymId>, Vec<Rat>) {
    let mut stack = vec![root];
    let mut strs = Vec::new();
    let mut rats = Vec::new();
    while let Some(cur) = stack.pop() {
        match pats.get(cur) {
            Some(PatNode::StrLit(s)) => strs.push(*s),
            Some(PatNode::RatLit(r)) => rats.push(r.clone()),
            Some(PatNode::Or(alts)) => stack.extend(alts.iter().rev().copied()),
            _ => {}
        }
    }
    (strs, rats)
}

pub(crate) fn or_alt_shadowed_by_prev_lits(
    pats: &PatArena,
    prev_alts: &[PatIdx],
    alt: PatIdx,
) -> bool {
    let Some(target) = collect_pure_lit_or(pats, alt) else {
        return false;
    };
    let mut prev_strs = FastHashSet::default();
    let mut prev_rats = FastHashSet::default();
    for &p in prev_alts {
        let (s, r) = collect_top_or_lits(pats, p);
        prev_strs.extend(s);
        prev_rats.extend(r);
    }
    match target {
        PureLitOr::Strs(syms) => syms.iter().all(|s| prev_strs.contains(s)),
        PureLitOr::Rats(rats) => rats.iter().all(|r| prev_rats.contains(r)),
    }
}
