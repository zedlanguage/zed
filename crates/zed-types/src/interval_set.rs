//! Canonical sorted, strictly disjoint, non-adjacent closed `i64` interval sets
//! (`design/04-01 §1.2`, `design/05-04 §5c.1–§5c.2`).
//!
//! Every [`CanonicalIntervalSet`] maintains the invariant:
//! - For every interval `[lo_i, hi_i]`, `lo_i <= hi_i`.
//! - Adjacent and overlapping intervals are eagerly coalesced (`hi_i + 1 < lo_{i+1}`,
//!   with overflow-safe handling of `i64::MIN` and `i64::MAX`).
//!
//! Set algebra (`union`, `intersect`, `diff`) runs in strict `O(K_1 + K_2)`,
//! dynamic normalization runs in `O(K log K)`, and membership runs in inline
//! linear scan for `K <= 4` and `O(log K)` binary search for `K > 4`.

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};

use crate::arena::{TypeArena, TypeId, TypeNode};

/// Maximum total span (`hi - lo + 1`) eligible for a single-word 64-bit bitmask.
pub const BITMASK64_MAX_SPAN: u128 = 64;

/// Maximum disjoint interval count eligible for inline linear unsigned checks.
pub const LINEAR_MAX_INTERVALS: usize = 4;

/// Maximum bounded span (`hi - lo + 1`) eligible for a `.rodata` compact bitset.
pub const RODATA_BITSET_MAX_SPAN: u128 = 4096;

/// Minimum dense-prefix interval count before splitting off a sparse high tail.
pub const DENSE_PREFIX_MIN_INTERVALS: usize = 3;

/// Minimum gap (`tail_lo - prefix_hi`) required to trigger a dense-prefix split.
pub const DENSE_PREFIX_MIN_GAP: u128 = 64;

/// Non-empty closed 64-bit signed integer interval `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosedInterval {
    /// Inclusive lower bound.
    pub lo: i64,
    /// Inclusive upper bound.
    pub hi: i64,
}

impl ClosedInterval {
    /// Constructs a closed interval `[lo, hi]`, returning `None` if `lo > hi`.
    #[must_use]
    pub const fn new(lo: i64, hi: i64) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Constructs a singleton closed interval `[val, val]`.
    #[must_use]
    pub const fn singleton(val: i64) -> Self {
        Self { lo: val, hi: val }
    }

    /// Constructs a closed interval from a half-open range `[lo, hi)`, returning
    /// `None` if empty (`lo >= hi`) without underflowing `i64::MIN`.
    #[must_use]
    pub const fn from_half_open(lo: i64, hi: i64) -> Option<Self> {
        if hi == i64::MIN || lo >= hi {
            None
        } else {
            Some(Self { lo, hi: hi - 1 })
        }
    }

    /// Returns `true` when `x` lies inside `[self.lo, self.hi]`.
    #[inline]
    #[must_use]
    pub const fn contains(self, x: i64) -> bool {
        x >= self.lo && x <= self.hi
    }

    /// Exact integer cardinality `hi - lo + 1` in `u128` (`1..=2^64`).
    #[inline]
    #[must_use]
    pub const fn width_u128(self) -> u128 {
        (self.hi as i128 - self.lo as i128 + 1) as u128
    }

    /// Returns `true` when this interval covers the entire `i64` range.
    #[inline]
    #[must_use]
    pub const fn is_universal(self) -> bool {
        self.lo == i64::MIN && self.hi == i64::MAX
    }

    /// Returns `true` when sorted intervals `self` (`self.lo <= next.lo`) and
    /// `next` overlap or are immediately adjacent (`self.hi + 1 >= next.lo`).
    #[inline]
    #[must_use]
    pub const fn touches_or_overlaps(self, next: Self) -> bool {
        self.hi == i64::MAX || self.hi.saturating_add(1) >= next.lo
    }
}

/// Canonical sorted, strictly disjoint, non-adjacent set of closed `i64` intervals.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CanonicalIntervalSet {
    intervals: Vec<ClosedInterval>,
}

impl CanonicalIntervalSet {
    /// Returns the empty interval set (`∅`).
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            intervals: Vec::new(),
        }
    }

    /// Returns the universal `i64` interval set (`[i64::MIN..=i64::MAX]`).
    #[must_use]
    pub fn universal() -> Self {
        Self {
            intervals: vec![ClosedInterval {
                lo: i64::MIN,
                hi: i64::MAX,
            }],
        }
    }

    /// Constructs a singleton interval set `{val}`.
    #[must_use]
    pub fn from_singleton(val: i64) -> Self {
        Self {
            intervals: vec![ClosedInterval::singleton(val)],
        }
    }

    /// Constructs a single closed interval set `[lo..=hi]` (empty if `lo > hi`).
    #[must_use]
    pub fn from_closed(lo: i64, hi: i64) -> Self {
        match ClosedInterval::new(lo, hi) {
            Some(iv) => Self {
                intervals: vec![iv],
            },
            None => Self::empty(),
        }
    }

    /// Constructs a single half-open interval set `[lo..<hi]` (empty if `lo >= hi`).
    #[must_use]
    pub fn from_half_open(lo: i64, hi: i64) -> Self {
        match ClosedInterval::from_half_open(lo, hi) {
            Some(iv) => Self {
                intervals: vec![iv],
            },
            None => Self::empty(),
        }
    }

    /// Normalizes an arbitrary collection of closed intervals into canonical
    /// sorted, disjoint, non-adjacent form in `O(K log K)` time.
    #[must_use]
    pub fn from_intervals<I: IntoIterator<Item = ClosedInterval>>(iter: I) -> Self {
        let mut raw: Vec<ClosedInterval> = iter.into_iter().filter(|iv| iv.lo <= iv.hi).collect();
        coalesce_in_place(&mut raw);
        Self { intervals: raw }
    }

    /// Wraps already-sorted, strictly disjoint, non-adjacent intervals after
    /// verifying invariants (falls back to full normalization if out of order).
    #[must_use]
    pub fn from_raw_pairs(pairs: &[(i64, i64)]) -> Self {
        Self::from_intervals(
            pairs
                .iter()
                .filter_map(|&(lo, hi)| ClosedInterval::new(lo, hi)),
        )
    }

    /// Borrows the canonical disjoint closed intervals in ascending order.
    #[inline]
    #[must_use]
    pub fn intervals(&self) -> &[ClosedInterval] {
        &self.intervals
    }

    /// Returns the number of disjoint coalesced intervals `K`.
    #[inline]
    #[must_use]
    pub fn interval_count(&self) -> usize {
        self.intervals.len()
    }

    /// Returns `true` when the set contains no integers (`K == 0`).
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    /// Returns `true` when the set covers every `i64` (`[i64::MIN..=i64::MAX]`).
    #[inline]
    #[must_use]
    pub fn is_universal(&self) -> bool {
        self.intervals.len() == 1 && self.intervals[0].is_universal()
    }

    /// Returns the exact total integer cardinality across all disjoint intervals.
    #[must_use]
    pub fn total_len(&self) -> u128 {
        self.intervals
            .iter()
            .fold(0u128, |acc, iv| acc.saturating_add(iv.width_u128()))
    }

    /// Returns `(lo_0, total_span)` where `total_span = hi_{K-1} - lo_0 + 1` in
    /// `u128`, or `None` when empty.
    #[must_use]
    pub fn span(&self) -> Option<(i64, u128)> {
        let first = self.intervals.first()?;
        let last = self.intervals.last()?;
        let width = (last.hi as i128 - first.lo as i128 + 1) as u128;
        Some((first.lo, width))
    }

    /// Tests membership using inline linear checks for `K <= 4` and iterative
    /// `O(log K)` binary search for `K > 4`.
    #[inline]
    #[must_use]
    pub fn contains(&self, x: i64) -> bool {
        if self.intervals.len() <= LINEAR_MAX_INTERVALS {
            return self.intervals.iter().any(|iv| iv.contains(x));
        }
        let idx = self.intervals.partition_point(|iv| iv.hi < x);
        self.intervals.get(idx).is_some_and(|iv| iv.contains(x))
    }

    /// Computes `self ∪ other` in strict `O(K_1 + K_2)` two-pointer merge time.
    #[must_use]
    pub fn union(&self, other: &Self) -> Self {
        let (a, b) = (&self.intervals, &other.intervals);
        let mut out: Vec<ClosedInterval> = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() || j < b.len() {
            let next = match (a.get(i), b.get(j)) {
                (Some(&x), Some(&y)) if x.lo <= y.lo => {
                    i += 1;
                    x
                }
                (Some(_), Some(&y)) => {
                    j += 1;
                    y
                }
                (Some(&x), None) => {
                    i += 1;
                    x
                }
                (None, Some(&y)) => {
                    j += 1;
                    y
                }
                (None, None) => break,
            };
            push_coalesced(&mut out, next);
        }
        Self { intervals: out }
    }

    /// Computes `self ∩ other` in strict `O(K_1 + K_2)` two-pointer sweep time.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Self {
        let (a, b) = (&self.intervals, &other.intervals);
        let mut out: Vec<ClosedInterval> = Vec::with_capacity(a.len().min(b.len()));
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            let (x, y) = (a[i], b[j]);
            let lo = x.lo.max(y.lo);
            let hi = x.hi.min(y.hi);
            if lo <= hi {
                out.push(ClosedInterval { lo, hi });
            }
            if x.hi < y.hi {
                i += 1;
            } else {
                j += 1;
            }
        }
        Self { intervals: out }
    }

    /// Computes `self \ other` in strict `O(K_1 + K_2)` two-pointer subtraction
    /// time without overflowing `i64::MIN` or `i64::MAX`.
    #[must_use]
    pub fn diff(&self, other: &Self) -> Self {
        let (a, b) = (&self.intervals, &other.intervals);
        if a.is_empty() || b.is_empty() {
            return self.clone();
        }
        let mut out: Vec<ClosedInterval> = Vec::with_capacity(a.len());
        let mut j = 0usize;
        for &iv in a {
            let mut cur_lo = iv.lo;
            let mut exhausted = false;
            while j < b.len() && b[j].hi < cur_lo {
                j += 1;
            }
            let mut k = j;
            while k < b.len() && b[k].lo <= iv.hi {
                if b[k].lo > cur_lo {
                    out.push(ClosedInterval {
                        lo: cur_lo,
                        hi: b[k].lo - 1,
                    });
                }
                if b[k].hi >= iv.hi || b[k].hi == i64::MAX {
                    exhausted = true;
                    break;
                }
                cur_lo = b[k].hi + 1;
                k += 1;
            }
            if !exhausted && cur_lo <= iv.hi {
                out.push(ClosedInterval {
                    lo: cur_lo,
                    hi: iv.hi,
                });
            }
        }
        Self { intervals: out }
    }

    /// Splits a large sparse-tail set into `(dense_prefix, sparse_tail)` when a
    /// qualifying low prefix of at least [`DENSE_PREFIX_MIN_INTERVALS`] intervals
    /// fits within [`RODATA_BITSET_MAX_SPAN`] and is followed by a gap exceeding
    /// [`DENSE_PREFIX_MIN_GAP`].
    #[must_use]
    pub fn split_dense_prefix(&self) -> Option<(Self, Self)> {
        let ivs = &self.intervals;
        if ivs.len() <= LINEAR_MAX_INTERVALS {
            return None;
        }
        let base = ivs[0].lo;
        let total_span = (ivs[ivs.len() - 1].hi as i128 - base as i128 + 1) as u128;
        if total_span <= RODATA_BITSET_MAX_SPAN {
            return None;
        }
        let mut best_split: Option<usize> = None;
        for p in DENSE_PREFIX_MIN_INTERVALS..ivs.len() {
            let pref_hi = ivs[p - 1].hi;
            let pref_span = (pref_hi as i128 - base as i128 + 1) as u128;
            if pref_span > RODATA_BITSET_MAX_SPAN {
                break;
            }
            let gap = (ivs[p].lo as i128 - pref_hi as i128) as u128;
            if gap > DENSE_PREFIX_MIN_GAP {
                best_split = Some(p);
            }
        }
        let p = best_split?;
        Some((
            Self {
                intervals: ivs[..p].to_vec(),
            },
            Self {
                intervals: ivs[p..].to_vec(),
            },
        ))
    }
}

fn push_coalesced(out: &mut Vec<ClosedInterval>, next: ClosedInterval) {
    if let Some(last) = out.last_mut()
        && last.touches_or_overlaps(next)
    {
        if next.hi > last.hi {
            last.hi = next.hi;
        }
        return;
    }
    out.push(next);
}

fn coalesce_in_place(spans: &mut Vec<ClosedInterval>) {
    if spans.len() <= 1 {
        return;
    }
    spans.sort_unstable();
    let mut write = 0usize;
    for read in 1..spans.len() {
        if spans[write].touches_or_overlaps(spans[read]) {
            if spans[read].hi > spans[write].hi {
                spans[write].hi = spans[read].hi;
            }
        } else {
            write += 1;
            spans[write] = spans[read];
        }
    }
    spans.truncate(write + 1);
}

/// Extracts a finite-`i64` [`CanonicalIntervalSet`] from a pure-integer
/// [`TypeId`] (single `TypeNode::Int` or union of `TypeNode::Int` nodes without
/// modular congruence constraints).
///
/// Returns `None` when `ty` includes non-integer carriers, unbounded endpoints,
/// integers outside `i64::MIN..=i64::MAX`, or modular congruences.
#[must_use]
pub fn extract_i64_interval_set(arena: &TypeArena, ty: TypeId) -> Option<CanonicalIntervalSet> {
    let mut intervals = Vec::new();
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match arena.get(cur)? {
            TypeNode::Never => {}
            TypeNode::Union(members) => stack.extend(members.iter().copied()),
            TypeNode::Int(dom) => {
                if !dom.congruence().is_top() && dom.finite_set().is_none() {
                    return None;
                }
                if let Some(set) = dom.finite_set() {
                    for elem in set.iter() {
                        let v = elem.to_i64()?;
                        intervals.push(ClosedInterval::singleton(v));
                    }
                } else {
                    match dom.interval() {
                        Interval::Empty => {}
                        Interval::Range {
                            lo: Bound::Finite(lo),
                            hi: Bound::Finite(hi),
                        } => {
                            let lo_i = lo.to_i64()?;
                            let hi_i = hi.to_i64()?;
                            if let Some(iv) = ClosedInterval::new(lo_i, hi_i) {
                                intervals.push(iv);
                            }
                        }
                        Interval::Range { .. } => return None,
                    }
                }
            }
            _ => return None,
        }
    }
    Some(CanonicalIntervalSet::from_intervals(intervals))
}

/// Lowers a [`CanonicalIntervalSet`] back into a canonical union of integer
/// interval [`TypeId`]s inside `arena`.
#[must_use]
pub fn interval_set_to_type(arena: &mut TypeArena, set: &CanonicalIntervalSet) -> TypeId {
    if set.is_empty() {
        return arena.never;
    }
    let members: Vec<TypeId> = set
        .intervals()
        .iter()
        .map(|iv| arena.int_interval(Interval::from_i64(iv.lo, iv.hi)))
        .collect();
    arena.union(members)
}
