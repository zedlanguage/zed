//! Exact integer-domain set algebra (`O(n log n)` interval/finite-set sweeps,
//! divisor-chain modular coverage, and deterministic structural refusal on
//! coNP-complete coprime covering systems).

use std::cmp::Ordering;

use zed_domains::{Bound, FiniteSet, IntDomain, Interval};
use zed_num::Int;

use crate::error::TypeRefusal;
use crate::int_set_cong::congruence_int_diff_is_empty;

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

/// Subtracts sorted disjoint `neg` spans from `base` in `O(log |neg| + overlaps)` time.
#[must_use]
pub fn subtract_spans(base: &IntSpan, neg: &[IntSpan]) -> Vec<IntSpan> {
    let mut out = Vec::new();
    let start = neg.partition_point(|n| n.hi < base.lo);
    subtract_one_span(base, &neg[start..], &mut out);
    out
}

/// Subtracts sorted disjoint `neg` spans from sorted disjoint `pos` spans in
/// a single `O(|pos| + |neg|)` two-pointer sweep.
#[must_use]
pub(crate) fn subtract_spans_many(pos: &[IntSpan], neg: &[IntSpan]) -> Vec<IntSpan> {
    if pos.is_empty() || neg.is_empty() {
        return pos.to_vec();
    }
    let mut out = Vec::with_capacity(pos.len());
    let mut j = 0usize;
    for p in pos {
        while j < neg.len() && neg[j].hi < p.lo {
            j += 1;
        }
        let consumed = subtract_one_span(p, &neg[j..], &mut out);
        j += consumed;
    }
    out
}

fn subtract_one_span(base: &IntSpan, neg: &[IntSpan], out: &mut Vec<IntSpan>) -> usize {
    let mut cur_lo = base.lo.clone();
    let mut consumed = 0usize;
    for (idx, n) in neg.iter().enumerate() {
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
        if n.hi <= base.hi {
            consumed = idx + 1;
        }
        match &n.hi {
            Bound::PosInf => return consumed,
            Bound::Finite(n_hi) => {
                let next = Bound::Finite(n_hi.add(&Int::one()));
                if next > base.hi {
                    return consumed;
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
    consumed
}

/// Checks whether integer `x` belongs to any sorted disjoint span in `O(log |spans|)`.
#[must_use]
pub fn spans_contain(spans: &[IntSpan], x: &Int) -> bool {
    let idx = spans.partition_point(|s| {
        matches!(&s.hi, Bound::NegInf) || matches!(&s.hi, Bound::Finite(hi) if hi < x)
    });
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
    if pos.len() == 1
        && neg.len() == 1
        && pos[0].finite_set().is_none()
        && neg[0].finite_set().is_none()
    {
        return pos[0].interval().is_subset_of(neg[0].interval());
    }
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

/// Merges two already-sorted disjoint non-adjacent [`IntSpan`] vectors in `O(|a| + |b|)`.
#[must_use]
pub(crate) fn merge_sorted_int_spans(a: Vec<IntSpan>, b: Vec<IntSpan>) -> Vec<IntSpan> {
    if a.is_empty() {
        return b;
    }
    if b.is_empty() {
        return a;
    }
    let mut out: Vec<IntSpan> = Vec::with_capacity(a.len() + b.len());
    let mut ia = a.into_iter().peekable();
    let mut ib = b.into_iter().peekable();
    while ia.peek().is_some() || ib.peek().is_some() {
        let take_a = match (ia.peek(), ib.peek()) {
            (Some(x), Some(y)) => x.lo <= y.lo,
            (Some(_), None) => true,
            (None, _) => false,
        };
        let Some(next) = (if take_a { ia.next() } else { ib.next() }) else {
            break;
        };
        if let Some(last) = out.last_mut()
            && bounds_adjacent_or_overlap(&last.hi, &next.lo)
        {
            if next.hi > last.hi {
                last.hi = next.hi;
            }
        } else {
            out.push(next);
        }
    }
    out
}

pub(crate) fn negate_int_spans(spans: &[IntSpan]) -> Vec<IntSpan> {
    let mut out = Vec::with_capacity(spans.len() + 1);
    let mut cur = Bound::NegInf;
    for sp in spans {
        if let Bound::Finite(lo) = &sp.lo {
            let hi = Bound::Finite(lo.sub(&Int::one()));
            if cur <= hi {
                let prev = std::mem::replace(&mut cur, Bound::PosInf);
                out.push(IntSpan { lo: prev, hi });
            }
        }
        match &sp.hi {
            Bound::PosInf => return out,
            Bound::Finite(hi) => cur = Bound::Finite(hi.add(&Int::one())),
            Bound::NegInf => {}
        }
    }
    out.push(IntSpan {
        lo: cur,
        hi: Bound::PosInf,
    });
    out
}

pub(crate) fn intersect_int_spans(a: &[IntSpan], b: &[IntSpan]) -> Vec<IntSpan> {
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < a.len() && j < b.len() {
        let lo = (&a[i].lo).max(&b[j].lo);
        let hi = (&a[i].hi).min(&b[j].hi);
        if lo <= hi {
            out.push(IntSpan {
                lo: lo.clone(),
                hi: hi.clone(),
            });
        }
        if a[i].hi < b[j].hi {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}
