//! Exact integer-domain set algebra (`O(n log n)` interval/finite-set sweeps,
//! divisor-chain modular coverage, and deterministic structural refusal on
//! coNP-complete coprime covering systems).

use std::cmp::Ordering;

use zed_domains::{Bound, Congruence, DomainProduct, FiniteSet, IntDomain, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{DEFAULT_CRT_MAX_BITS, Int, Rat, floor_div};

use crate::error::TypeRefusal;

/// Non-empty closed integer span `[lo, hi]` with invariant `lo <= hi`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntSpan {
    /// Inclusive lower bound.
    pub lo: Bound,
    /// Inclusive upper bound.
    pub hi: Bound,
}

impl IntSpan {
    /// Converts a non-empty [`Interval`] into an [`IntSpan`].
    #[must_use]
    pub fn from_interval(iv: &Interval) -> Option<Self> {
        match iv {
            Interval::Empty => None,
            Interval::Range { lo, hi } => Some(Self {
                lo: lo.clone(),
                hi: hi.clone(),
            }),
        }
    }

    /// Converts back into a canonical [`Interval`].
    #[must_use]
    pub fn to_interval(&self) -> Interval {
        Interval::closed(self.lo.clone(), self.hi.clone())
    }

    /// Returns `true` when `x` lies inside `[self.lo, self.hi]`.
    #[must_use]
    pub fn contains(&self, x: &Int) -> bool {
        let ge =
            matches!(&self.lo, Bound::NegInf) || matches!(&self.lo, Bound::Finite(a) if x >= a);
        let le =
            matches!(&self.hi, Bound::PosInf) || matches!(&self.hi, Bound::Finite(b) if x <= b);
        ge && le
    }
}

/// Returns `true` when sorted spans `[_, hi1]` and `[lo2, _]` overlap or touch
/// (`hi1 + 1 >= lo2`).
#[must_use]
pub fn bounds_adjacent_or_overlap(hi1: &Bound, lo2: &Bound) -> bool {
    match (hi1, lo2) {
        (Bound::PosInf, _) | (_, Bound::NegInf) => true,
        (Bound::NegInf, _) | (_, Bound::PosInf) => false,
        (Bound::Finite(a), Bound::Finite(b)) => a.add(&Int::one()) >= *b,
    }
}

/// Merges `spans` into canonical sorted disjoint non-adjacent spans in `O(k log k)`.
pub fn merge_int_spans(spans: &mut Vec<IntSpan>) {
    if spans.len() <= 1 {
        return;
    }
    spans.sort();
    let mut write = 0usize;
    for read in 1..spans.len() {
        let overlap = bounds_adjacent_or_overlap(&spans[write].hi, &spans[read].lo);
        if overlap {
            if spans[read].hi > spans[write].hi {
                spans[write].hi = spans[read].hi.clone();
            }
        } else {
            write += 1;
            spans.swap(write, read);
        }
    }
    spans.truncate(write + 1);
}

/// Exact `O(P + N)` check that every merged positive span lies inside a merged
/// negative span (because merged negative spans are non-adjacent, a connected
/// positive span is covered iff a single merged negative span contains it).
#[must_use]
pub fn spans_covered_by(pos: &[IntSpan], neg: &[IntSpan]) -> bool {
    let mut j = 0usize;
    for p in pos {
        while j < neg.len() && neg[j].hi < p.lo {
            j += 1;
        }
        if j >= neg.len() || neg[j].lo > p.lo || neg[j].hi < p.hi {
            return false;
        }
    }
    true
}

/// Subtracts sorted disjoint `neg` spans from `base` in `O(|neg|)` time.
#[must_use]
pub fn subtract_spans(base: &IntSpan, neg: &[IntSpan]) -> Vec<IntSpan> {
    let mut out = Vec::new();
    let mut cur_lo = base.lo.clone();
    for n in neg {
        if n.hi < cur_lo {
            continue;
        }
        if n.lo > base.hi {
            break;
        }
        if let Bound::Finite(n_lo) = &n.lo
            && cur_lo < n.lo
        {
            let prev_lo = std::mem::replace(&mut cur_lo, n.lo.clone());
            out.push(IntSpan {
                lo: prev_lo,
                hi: Bound::Finite(n_lo.sub(&Int::one())),
            });
        }
        match &n.hi {
            Bound::PosInf => return out,
            Bound::Finite(n_hi) => {
                let next = Bound::Finite(n_hi.add(&Int::one()));
                if next > base.hi {
                    return out;
                }
                cur_lo = next;
            }
            Bound::NegInf => {}
        }
    }
    if cur_lo <= base.hi {
        out.push(IntSpan {
            lo: cur_lo,
            hi: base.hi.clone(),
        });
    }
    out
}

/// Checks whether integer `x` belongs to any sorted disjoint span in `O(log |spans|)`.
#[must_use]
pub fn spans_contain(spans: &[IntSpan], x: &Int) -> bool {
    let target = Bound::Finite(x.clone());
    let idx = spans.partition_point(|s| s.hi < target);
    spans.get(idx).is_some_and(|s| s.contains(x))
}

/// Deterministic canonical ordering over [`IntDomain`] for order-independent printing.
#[must_use]
pub fn cmp_int_domain(a: &IntDomain, b: &IntDomain) -> Ordering {
    a.interval()
        .lo()
        .cmp(&b.interval().lo())
        .then_with(|| a.interval().hi().cmp(&b.interval().hi()))
        .then_with(|| a.congruence().modulus.cmp(&b.congruence().modulus))
        .then_with(|| a.congruence().residue.cmp(&b.congruence().residue))
        .then_with(|| {
            a.finite_set()
                .map(FiniteSet::as_slice)
                .cmp(&b.finite_set().map(FiniteSet::as_slice))
        })
}

/// Exact `O((P + N) log(P + N))` emptiness decision for `(⋃ pos) \ (⋃ neg)` over
/// [`IntDomain`] (intervals, congruences, and finite sets).
///
/// Returns `Err(`[`TypeRefusal`]`)` only when a negative disjunction consists of
/// mutually non-dividing coprime congruence classes with combined density `>= 1`
/// (the coNP-complete exact covering system boundary).
pub fn int_diff_is_empty(pos: &[IntDomain], neg: &[IntDomain]) -> Result<bool, TypeRefusal> {
    if pos.is_empty() {
        return Ok(true);
    }
    if neg.is_empty() {
        return Ok(false);
    }
    let all_no_cong = pos
        .iter()
        .all(|d| d.congruence().is_top() || d.finite_set().is_some())
        && neg
            .iter()
            .all(|d| d.congruence().is_top() || d.finite_set().is_some());
    if all_no_cong {
        return Ok(pure_int_diff_is_empty(pos, neg));
    }
    congruence_int_diff_is_empty(pos, neg)
}

fn pure_int_diff_is_empty(pos: &[IntDomain], neg: &[IntDomain]) -> bool {
    let mut pos_spans = Vec::with_capacity(pos.len());
    pos.iter()
        .for_each(|d| push_domain_as_spans(d, &mut pos_spans));
    let mut neg_spans = Vec::with_capacity(neg.len());
    neg.iter()
        .for_each(|d| push_domain_as_spans(d, &mut neg_spans));
    merge_int_spans(&mut pos_spans);
    merge_int_spans(&mut neg_spans);
    spans_covered_by(&pos_spans, &neg_spans)
}

fn push_domain_as_spans(d: &IntDomain, out: &mut Vec<IntSpan>) {
    if let Some(set) = d.finite_set() {
        out.extend(set.iter().map(|e| IntSpan {
            lo: Bound::Finite(e.clone()),
            hi: Bound::Finite(e.clone()),
        }));
    } else if let Some(span) = IntSpan::from_interval(d.interval()) {
        out.push(span);
    }
}

fn congruence_int_diff_is_empty(pos: &[IntDomain], neg: &[IntDomain]) -> Result<bool, TypeRefusal> {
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

    for p in pos {
        if let Some(set) = p.finite_set() {
            for elem in set.iter() {
                if !elem_covered(elem, &neg_pure_spans, &neg_finite, &neg_congs) {
                    return Ok(false);
                }
            }
            continue;
        }
        if !progression_covered(p, &neg_pure_spans, &neg_finite, &neg_congs)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn elem_covered(
    x: &Int,
    neg_spans: &[IntSpan],
    neg_finite: &FiniteSet<Int>,
    neg_congs: &[&IntDomain],
) -> bool {
    spans_contain(neg_spans, x) || neg_finite.contains(x) || neg_congs.iter().any(|n| n.contains(x))
}

fn progression_covered(
    pos: &IntDomain,
    neg_pure_spans: &[IntSpan],
    neg_finite: &FiniteSet<Int>,
    neg_congs: &[&IntDomain],
) -> Result<bool, TypeRefusal> {
    let Some(base_span) = IntSpan::from_interval(pos.interval()) else {
        return Ok(true);
    };
    let cong = pos.congruence();
    let mut cover_spans = neg_pure_spans.to_vec();
    for n in neg_congs {
        if cong.is_subset_of(n.congruence())
            && let Some(sp) = IntSpan::from_interval(n.interval())
        {
            cover_spans.push(sp);
        }
    }
    merge_int_spans(&mut cover_spans);
    let residuals = subtract_spans(&base_span, &cover_spans);
    for res in residuals {
        let reduced = DomainProduct::reduce(res.to_interval(), cong.clone());
        if reduced.interval.is_empty() {
            continue;
        }
        if let Some(v) = reduced.interval.as_singleton() {
            if !elem_covered(v, neg_pure_spans, neg_finite, neg_congs) {
                return Ok(false);
            }
            continue;
        }
        if !residual_progression_covered(
            &reduced.interval,
            &reduced.congruence,
            neg_finite,
            neg_congs,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn residual_progression_covered(
    iv: &Interval,
    cong: &Congruence,
    neg_finite: &FiniteSet<Int>,
    neg_congs: &[&IntDomain],
) -> Result<bool, TypeRefusal> {
    if finite_progression_covered(iv, cong, neg_finite, neg_congs) {
        return Ok(true);
    }
    let mut full_effective = Vec::new();
    let mut has_partial = false;
    for n in neg_congs {
        if iv.meet(n.interval()).is_empty() {
            continue;
        }
        let Some(eff) = cong.meet(n.congruence(), DEFAULT_CRT_MAX_BITS)? else {
            continue;
        };
        if iv.is_subset_of(n.interval()) {
            full_effective.push(eff);
        } else {
            has_partial = true;
        }
    }
    if full_effective.is_empty() && !has_partial {
        return Ok(false);
    }
    if !full_effective.is_empty() && is_divisor_chain(&full_effective) {
        let covered = divisor_chain_residual_covered(iv, cong, &full_effective, neg_finite);
        if covered {
            return Ok(true);
        }
        if !has_partial {
            return Ok(false);
        }
    }
    if has_partial {
        return Err(TypeRefusal::coprime_congruence_cover(
            full_effective.len() + 1,
        ));
    }
    // Unbounded progression with natural density < 1 is provably uncovered!
    if is_unbounded(iv) && combined_density_lt_one(cong, &full_effective) {
        return Ok(false);
    }
    Err(TypeRefusal::coprime_congruence_cover(full_effective.len()))
}

fn divisor_chain_residual_covered(
    iv: &Interval,
    base: &Congruence,
    effective: &[Congruence],
    neg_finite: &FiniteSet<Int>,
) -> bool {
    let (fresh, covered_frac) = divisor_chain_fresh_classes(base, effective);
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
    let finite_hits = neg_finite
        .iter()
        .filter(|x| {
            *x >= lo && *x <= hi && base.contains(x) && !effective.iter().any(|c| c.contains(x))
        })
        .count() as u64;
    Int::from(finite_hits) >= uncovered
}

fn count_class_in_interval(lo: &Int, hi: &Int, m: &Int, r: &Int) -> Int {
    let offset = r.sub(lo).rem_positive(m).unwrap_or_default();
    let first = lo.add(&offset);
    if first > *hi {
        return Int::zero();
    }
    floor_div(&hi.sub(&first), m)
        .unwrap_or_default()
        .add(&Int::one())
}

fn finite_progression_covered(
    iv: &Interval,
    cong: &Congruence,
    neg_finite: &FiniteSet<Int>,
    neg_congs: &[&IntDomain],
) -> bool {
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return false;
    };
    let m = &cong.modulus;
    if m.is_zero() {
        return neg_finite.contains(lo) || neg_congs.iter().any(|n| n.contains(lo));
    }
    let Ok(steps) = floor_div(&hi.sub(lo), m) else {
        return false;
    };
    if steps >= Int::from(neg_finite.len() as u64) {
        return false;
    }
    let mut cur = lo.clone();
    while cur <= *hi {
        if !neg_finite.contains(&cur) && !neg_congs.iter().any(|n| n.contains(&cur)) {
            return false;
        }
        cur = cur.add(m);
    }
    true
}

fn is_unbounded(iv: &Interval) -> bool {
    matches!(
        (iv.lo(), iv.hi()),
        (Some(Bound::NegInf), _) | (_, Some(Bound::PosInf))
    )
}

fn is_divisor_chain(congs: &[Congruence]) -> bool {
    let mut mods: Vec<&Int> = congs.iter().map(|c| &c.modulus).collect();
    mods.sort();
    mods.dedup();
    mods.windows(2)
        .all(|w| w[1].rem_positive(w[0]).is_ok_and(|r| r.is_zero()))
}

fn divisor_chain_fresh_classes(
    base: &Congruence,
    effective: &[Congruence],
) -> (Vec<(Int, Int)>, Rat) {
    let mut by_mod: FastHashMap<Int, FastHashSet<Int>> = FastHashMap::default();
    let mut mods: Vec<Int> = Vec::new();
    for c in effective {
        let entry = by_mod.entry(c.modulus.clone()).or_insert_with(|| {
            mods.push(c.modulus.clone());
            FastHashSet::default()
        });
        entry.insert(c.residue.clone());
    }
    mods.sort();
    let mut fresh = Vec::new();
    let mut covered_frac = Rat::zero();
    let mut prior_mods: Vec<&Int> = Vec::new();
    for m in &mods {
        let Some(residues) = by_mod.get(m) else {
            continue;
        };
        let mut fresh_count = 0u64;
        for r in residues {
            let already = prior_mods.iter().any(|pm| {
                r.rem_positive(pm)
                    .ok()
                    .and_then(|pr| by_mod.get(*pm).map(|s| s.contains(&pr)))
                    .unwrap_or(false)
            });
            if !already {
                fresh.push((m.clone(), r.clone()));
                fresh_count += 1;
            }
        }
        if fresh_count > 0 {
            let denom = floor_div(m, &base.modulus).unwrap_or_else(|_| Int::one());
            if let Ok(share) = Rat::new(Int::from(fresh_count), denom) {
                covered_frac = covered_frac.add(&share);
            }
        }
        prior_mods.push(m);
    }
    (fresh, covered_frac)
}

fn combined_density_lt_one(base: &Congruence, effective: &[Congruence]) -> bool {
    let mut sum = Rat::zero();
    for c in effective {
        let Ok(step) = floor_div(&c.modulus, &base.modulus) else {
            return false;
        };
        let Ok(share) = Rat::new(Int::one(), step) else {
            return false;
        };
        sum = sum.add(&share);
        if sum >= Rat::one() {
            return false;
        }
    }
    sum < Rat::one()
}
