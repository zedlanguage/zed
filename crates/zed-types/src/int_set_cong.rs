//! Indexed congruence-aware integer difference solver (`S3-09`, `S3-10`, `S3-25`).
//!
//! Splits residual progressions at partially-overlapping negative endpoints via
//! a coordinate sweep-line so every sub-segment has uniform active congruences,
//! and evaluates finite coverage strictly on in-range literals.

use std::collections::BTreeSet;

use zed_domains::{Bound, Congruence, DomainProduct, FiniteSet, IntDomain, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{DEFAULT_CRT_MAX_BITS, Int, Rat, floor_div};

use crate::error::TypeRefusal;
use crate::int_set::{IntSpan, merge_int_spans, subtract_spans, subtract_spans_many};
use crate::int_set_index::{
    NegCongIndex, combined_density_lt_one, count_class_in_interval, divisor_chain_fresh_classes,
    is_divisor_chain, is_unbounded,
};

pub(crate) fn congruence_int_diff_is_empty(
    pos: &[IntDomain],
    neg: &[IntDomain],
) -> Result<bool, TypeRefusal> {
    let mut neg_pure_spans = Vec::new();
    let mut neg_finite_vec = Vec::new();
    let mut neg_congs: Vec<&IntDomain> = Vec::new();
    for d in neg {
        if let Some(set) = d.finite_set() {
            neg_finite_vec.extend(set.iter().cloned());
        } else if d.congruence().is_top() {
            if let Some(span) = IntSpan::from_interval(d.interval()) {
                neg_pure_spans.push(span);
            }
        } else {
            neg_congs.push(d);
        }
    }
    merge_int_spans(&mut neg_pure_spans);
    let neg_finite = FiniteSet::from_vec(neg_finite_vec);
    let neg_index = NegCongIndex::build(&neg_congs);

    let mut pos_finite_elems: Vec<Int> = Vec::new();
    let mut pos_groups: Vec<(Congruence, Vec<IntSpan>)> = Vec::new();
    let mut pos_group_slot: FastHashMap<Congruence, usize> = FastHashMap::default();
    for p in pos {
        if let Some(set) = p.finite_set() {
            pos_finite_elems.extend(set.iter().cloned());
        } else if let Some(sp) = IntSpan::from_interval(p.interval()) {
            let c = p.congruence().clone();
            if let Some(&slot) = pos_group_slot.get(&c) {
                pos_groups[slot].1.push(sp);
            } else {
                let slot = pos_groups.len();
                pos_group_slot.insert(c.clone(), slot);
                pos_groups.push((c, vec![sp]));
            }
        }
    }
    if !finite_elems_covered(
        &mut pos_finite_elems,
        &neg_pure_spans,
        &neg_finite,
        &neg_index,
    ) {
        return Ok(false);
    }
    let mut hits = Vec::new();
    for (pos_cong, mut spans) in pos_groups {
        merge_int_spans(&mut spans);
        let mut rem = subtract_spans_many(&spans, &neg_pure_spans);
        if let Some(exact_neg) = neg_index.by_cong.get(&pos_cong) {
            rem = subtract_spans_many(&rem, exact_neg);
        }
        for res in rem {
            if !check_reduced_span(&res, &pos_cong, &neg_finite, &neg_index, &mut hits)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn finite_elems_covered(
    elems: &mut Vec<Int>,
    neg_spans: &[IntSpan],
    neg_finite: &FiniteSet<Int>,
    neg_index: &NegCongIndex,
) -> bool {
    if elems.is_empty() {
        return true;
    }
    elems.sort();
    elems.dedup();
    let nf = neg_finite.as_slice();
    let mut s_idx = 0usize;
    let mut f_idx = 0usize;
    let mut uncovered: Vec<&Int> = Vec::new();
    for x in elems.iter() {
        let target = Bound::Finite(x.clone());
        while s_idx < neg_spans.len() && neg_spans[s_idx].hi < target {
            s_idx += 1;
        }
        if neg_spans.get(s_idx).is_some_and(|sp| sp.contains(x)) {
            continue;
        }
        while f_idx < nf.len() && nf[f_idx] < *x {
            f_idx += 1;
        }
        if nf.get(f_idx) == Some(x) {
            continue;
        }
        uncovered.push(x);
    }
    neg_index.covers_all_sorted(&uncovered)
}

fn check_reduced_span(
    span: &IntSpan,
    cong: &Congruence,
    neg_finite: &FiniteSet<Int>,
    neg_index: &NegCongIndex,
    hits: &mut Vec<usize>,
) -> Result<bool, TypeRefusal> {
    let reduced = DomainProduct::reduce(span.to_interval(), cong.clone());
    if reduced.interval.is_empty() {
        return Ok(true);
    }
    if let Some(v) = reduced.interval.as_singleton() {
        return Ok(neg_finite.contains(v) || neg_index.contains_elem(v));
    }
    residual_progression_covered(
        &reduced.interval,
        &reduced.congruence,
        neg_finite,
        neg_index,
        hits,
    )
}

fn residual_progression_covered(
    iv: &Interval,
    cong: &Congruence,
    neg_finite: &FiniteSet<Int>,
    neg_index: &NegCongIndex,
    hits: &mut Vec<usize>,
) -> Result<bool, TypeRefusal> {
    let Some(base_span) = IntSpan::from_interval(iv) else {
        return Ok(true);
    };
    if neg_index
        .unbounded_congs
        .iter()
        .any(|nc| cong.is_subset_of(nc))
    {
        return Ok(true);
    }
    neg_index.bounded_tree.query_overlapping(&base_span, hits);
    let mut coarser_spans = Vec::new();
    for &idx in hits.iter() {
        let entry = &neg_index.bounded_tree.entries[idx];
        if cong.is_subset_of(&entry.cong) {
            coarser_spans.push(entry.span.clone());
        }
    }
    let (sub_spans, need_requery) = if coarser_spans.is_empty() {
        (vec![base_span], false)
    } else {
        merge_int_spans(&mut coarser_spans);
        (subtract_spans(&base_span, &coarser_spans), true)
    };
    let mut sub_hits = Vec::new();
    for sub_sp in sub_spans {
        let red = DomainProduct::reduce(sub_sp.to_interval(), cong.clone());
        if red.interval.is_empty() {
            continue;
        }
        if let Some(v) = red.interval.as_singleton() {
            if !neg_finite.contains(v) && !neg_index.contains_elem(v) {
                return Ok(false);
            }
            continue;
        }
        let active_hits: &[usize] = if need_requery {
            neg_index
                .bounded_tree
                .query_overlapping(&sub_sp, &mut sub_hits);
            &sub_hits
        } else {
            hits
        };
        if !check_strict_residual(
            &red.interval,
            &red.congruence,
            neg_finite,
            neg_index,
            active_hits,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn check_strict_residual(
    iv: &Interval,
    cong: &Congruence,
    neg_finite: &FiniteSet<Int>,
    neg_index: &NegCongIndex,
    hits: &[usize],
) -> Result<bool, TypeRefusal> {
    let Some(base) = IntSpan::from_interval(iv) else {
        return Ok(true);
    };
    let mut full_effs: Vec<Congruence> = Vec::new();
    for nc in &neg_index.unbounded_congs {
        if let Some(eff) = cong.meet(nc, DEFAULT_CRT_MAX_BITS)? {
            full_effs.push(eff);
        }
    }
    let mut partial: Vec<(IntSpan, Congruence)> = Vec::new();
    for &idx in hits.iter() {
        let entry = &neg_index.bounded_tree.entries[idx];
        let clipped_lo = (&base.lo).max(&entry.span.lo).clone();
        let clipped_hi = (&base.hi).min(&entry.span.hi).clone();
        if clipped_lo > clipped_hi {
            continue;
        }
        let Some(eff) = cong.meet(&entry.cong, DEFAULT_CRT_MAX_BITS)? else {
            continue;
        };
        if clipped_lo <= base.lo && clipped_hi >= base.hi {
            full_effs.push(eff);
        } else {
            partial.push((
                IntSpan {
                    lo: clipped_lo,
                    hi: clipped_hi,
                },
                eff,
            ));
        }
    }
    dedup_congruences(&mut full_effs);
    if partial.is_empty() {
        return uniform_segment_covered(iv, cong, &full_effs, neg_finite);
    }
    let ctx = SweepCtx {
        cong,
        full_effs: &full_effs,
        partial: &partial,
        neg_finite,
    };
    ctx.run(&base)
}

struct SweepCtx<'a> {
    cong: &'a Congruence,
    full_effs: &'a [Congruence],
    partial: &'a [(IntSpan, Congruence)],
    neg_finite: &'a FiniteSet<Int>,
}

impl SweepCtx<'_> {
    fn run(&self, base: &IntSpan) -> Result<bool, TypeRefusal> {
        let mut active: BTreeSet<usize> = BTreeSet::new();
        let mut events: Vec<(Int, bool, usize)> = Vec::with_capacity(self.partial.len() * 2);
        for (idx, (sp, _)) in self.partial.iter().enumerate() {
            if sp.lo <= base.lo {
                active.insert(idx);
            } else if let Bound::Finite(a) = &sp.lo {
                events.push((a.clone(), true, idx));
            }
            if sp.hi < base.hi
                && let Bound::Finite(b) = &sp.hi
            {
                events.push((b.add(&Int::one()), false, idx));
            }
        }
        events.sort_by(|a, b| a.0.cmp(&b.0));

        let mut cur_lo = base.lo.clone();
        let mut first_err: Option<TypeRefusal> = None;
        let mut i = 0usize;
        while i < events.len() {
            let ev_x = events[i].0.clone();
            let seg_hi = Bound::Finite(ev_x.sub(&Int::one()));
            if cur_lo <= seg_hi && !self.eval_segment(&cur_lo, &seg_hi, &active, &mut first_err) {
                return Ok(false);
            }
            while i < events.len() && events[i].0 == ev_x {
                if events[i].1 {
                    active.insert(events[i].2);
                } else {
                    active.remove(&events[i].2);
                }
                i += 1;
            }
            cur_lo = Bound::Finite(ev_x);
        }
        if cur_lo <= base.hi && !self.eval_segment(&cur_lo, &base.hi, &active, &mut first_err) {
            return Ok(false);
        }
        match first_err {
            Some(err) => Err(err),
            None => Ok(true),
        }
    }

    fn eval_segment(
        &self,
        lo: &Bound,
        hi: &Bound,
        active: &BTreeSet<usize>,
        first_err: &mut Option<TypeRefusal>,
    ) -> bool {
        let red =
            DomainProduct::reduce(Interval::closed(lo.clone(), hi.clone()), self.cong.clone());
        if red.interval.is_empty() {
            return true;
        }
        let mut effs: Vec<Congruence> = Vec::with_capacity(self.full_effs.len() + active.len());
        effs.extend(self.full_effs.iter().cloned());
        for &idx in active {
            effs.push(self.partial[idx].1.clone());
        }
        dedup_congruences(&mut effs);
        if let Some(v) = red.interval.as_singleton() {
            return self.neg_finite.contains(v) || effs.iter().any(|c| c.contains(v));
        }
        match uniform_segment_covered(&red.interval, &red.congruence, &effs, self.neg_finite) {
            Ok(covered) => covered,
            Err(err) => {
                if first_err.is_none() {
                    *first_err = Some(err);
                }
                true
            }
        }
    }
}

fn uniform_segment_covered(
    iv: &Interval,
    cong: &Congruence,
    full_effective: &[Congruence],
    neg_finite: &FiniteSet<Int>,
) -> Result<bool, TypeRefusal> {
    if full_effective.is_empty() {
        return Ok(finite_only_progression_covered(iv, cong, neg_finite));
    }
    if is_divisor_chain(full_effective) {
        return Ok(divisor_chain_residual_covered(
            iv,
            cong,
            full_effective,
            neg_finite,
        ));
    }
    if finite_only_progression_covered(iv, cong, neg_finite) {
        return Ok(true);
    }
    if is_unbounded(iv) && combined_density_lt_one(cong, full_effective) {
        return Ok(false);
    }
    if bounded_union_bound_lt_total(iv, cong, full_effective, neg_finite) {
        return Ok(false);
    }
    Err(TypeRefusal::coprime_congruence_cover(full_effective.len()))
}

fn slice_in_range<'a>(sorted: &'a [Int], lo: &Int, hi: &Int) -> &'a [Int] {
    let start = sorted.partition_point(|x| x < lo);
    let end = sorted.partition_point(|x| x <= hi);
    &sorted[start..end]
}

fn finite_only_progression_covered(
    iv: &Interval,
    cong: &Congruence,
    neg_finite: &FiniteSet<Int>,
) -> bool {
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return false;
    };
    let in_range = slice_in_range(neg_finite.as_slice(), lo, hi);
    let steps = floor_div(&hi.sub(lo), &cong.modulus).unwrap_or_default();
    let total = steps.add(&Int::one());
    if Int::from(in_range.len() as u64) < total {
        return false;
    }
    let hits = in_range.iter().filter(|x| cong.contains(x)).count() as u64;
    Int::from(hits) >= total
}

fn dedup_congruences(congs: &mut Vec<Congruence>) {
    if congs.len() <= 1 {
        return;
    }
    let mut seen: FastHashSet<Congruence> = FastHashSet::default();
    congs.retain(|c| seen.insert(c.clone()));
}

fn bounded_union_bound_lt_total(
    iv: &Interval,
    base: &Congruence,
    effective: &[Congruence],
    neg_finite: &FiniteSet<Int>,
) -> bool {
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return false;
    };
    let steps = floor_div(&hi.sub(lo), &base.modulus).unwrap_or_default();
    let total = steps.add(&Int::one());
    let cong_sum = effective.iter().fold(Int::zero(), |acc, c| {
        acc.add(&count_class_in_interval(lo, hi, &c.modulus, &c.residue))
    });
    let in_range = slice_in_range(neg_finite.as_slice(), lo, hi);
    let fin_hits = in_range.iter().filter(|x| base.contains(x)).count() as u64;
    cong_sum.add(&Int::from(fin_hits)) < total
}

fn divisor_chain_residual_covered(
    iv: &Interval,
    base: &Congruence,
    effective: &[Congruence],
    neg_finite: &FiniteSet<Int>,
) -> bool {
    let (fresh, covered_frac, by_mod, mods) = divisor_chain_fresh_classes(base, effective);
    if covered_frac >= Rat::one() {
        return true;
    }
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return false;
    };
    let steps = floor_div(&hi.sub(lo), &base.modulus).unwrap_or_default();
    let total = steps.add(&Int::one());
    let cong_covered = fresh.iter().fold(Int::zero(), |acc, (m, r)| {
        acc.add(&count_class_in_interval(lo, hi, m, r))
    });
    let uncovered = total.sub(&cong_covered);
    if uncovered <= Int::zero() {
        return true;
    }
    let in_range = slice_in_range(neg_finite.as_slice(), lo, hi);
    if Int::from(in_range.len() as u64) < uncovered {
        return false;
    }
    let finite_hits = in_range
        .iter()
        .filter(|x| {
            base.contains(x)
                && !mods.iter().any(|m| {
                    if m.is_zero() {
                        by_mod.get(m).is_some_and(|s| s.contains(x))
                    } else {
                        x.rem_positive(m)
                            .ok()
                            .and_then(|r| by_mod.get(m).map(|s| s.contains(&r)))
                            .unwrap_or(false)
                    }
                })
        })
        .count() as u64;
    Int::from(finite_hits) >= uncovered
}
