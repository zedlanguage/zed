//! Closed `O(n log n)` scalar-carrier Boolean sets for IEEE floats ([`FloatSet`])
//! and exact integers ([`IntSet`], [`IntClause`]).

use zed_domains::{Bound, Congruence, IntDomain};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, DEFAULT_CRT_MAX_BITS, Int};

use crate::arena::is_int_top;
use crate::error::TypeRefusal;
use crate::float_domain::{
    FloatKind, bf16_to_key, f16_to_key, f32_to_key, f64_to_key, merge_key_ranges,
};
use crate::int_set::{
    IntSpan, intersect_int_spans, merge_int_spans, merge_sorted_int_spans, negate_int_spans,
};

/// Closed exact Boolean representation of a single IEEE float precision carrier.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FloatSet {
    /// Sorted, disjoint, non-adjacent inclusive `totalOrder` key ranges.
    pub ranges: Vec<(u64, u64)>,
    /// Whether canonical `NaN` belongs to this float set.
    pub may_nan: bool,
}

impl FloatSet {
    /// Empty float set `∅`.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            ranges: Vec::new(),
            may_nan: false,
        }
    }

    /// Universal float set `[-Inf, +Inf] | NaN` for `kind`.
    #[must_use]
    pub fn full(kind: FloatKind) -> Self {
        Self {
            ranges: vec![float_full_key_range(kind)],
            may_nan: true,
        }
    }

    /// Returns `true` when this float set has no values (not even `NaN`).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty() && !self.may_nan
    }

    /// Appends `other` without sorting yet; caller MUST invoke [`Self::finish_merge`]
    /// once all branches have been appended.
    pub(crate) fn push_unmerged(&mut self, other: Self) {
        self.may_nan |= other.may_nan;
        self.ranges.extend(other.ranges);
    }

    /// Canonicalizes accumulated ranges in a single `O(n log n)` pass.
    pub(crate) fn finish_merge(&mut self) {
        merge_key_ranges(&mut self.ranges);
    }

    /// Exact union `self | other` in `O(n + m)` via sorted two-pointer merge.
    #[must_use]
    pub fn union(mut self, other: Self) -> Self {
        let may_nan = self.may_nan || other.may_nan;
        if self.ranges.is_empty() {
            return Self {
                ranges: other.ranges,
                may_nan,
            };
        }
        if other.ranges.is_empty() {
            return Self {
                ranges: self.ranges,
                may_nan,
            };
        }
        if self.ranges[self.ranges.len() - 1].1.saturating_add(1) < other.ranges[0].0 {
            self.ranges.extend_from_slice(&other.ranges);
            return Self {
                ranges: self.ranges,
                may_nan,
            };
        }
        let mut out: Vec<(u64, u64)> = Vec::with_capacity(self.ranges.len() + other.ranges.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.ranges.len() || j < other.ranges.len() {
            let next = match (self.ranges.get(i), other.ranges.get(j)) {
                (Some(&a), Some(&b)) if a.0 <= b.0 => {
                    i += 1;
                    a
                }
                (_, Some(&b)) => {
                    j += 1;
                    b
                }
                (Some(&a), None) => {
                    i += 1;
                    a
                }
                (None, None) => break,
            };
            if let Some(last) = out.last_mut()
                && next.0 <= last.1.saturating_add(1)
            {
                if next.1 > last.1 {
                    last.1 = next.1;
                }
            } else {
                out.push(next);
            }
        }
        Self {
            ranges: out,
            may_nan,
        }
    }

    /// Exact intersection `self & other` in `O(n + m)`.
    #[must_use]
    pub fn inter(&self, other: &Self) -> Self {
        let may_nan = self.may_nan && other.may_nan;
        if self.ranges.is_empty()
            || other.ranges.is_empty()
            || self.ranges[self.ranges.len() - 1].1 < other.ranges[0].0
            || other.ranges[other.ranges.len() - 1].1 < self.ranges[0].0
        {
            return Self {
                ranges: Vec::new(),
                may_nan,
            };
        }
        let mut out = Vec::new();
        let mut i = 0usize;
        let mut j = 0usize;
        while i < self.ranges.len() && j < other.ranges.len() {
            let lo = self.ranges[i].0.max(other.ranges[j].0);
            let hi = self.ranges[i].1.min(other.ranges[j].1);
            if lo <= hi {
                out.push((lo, hi));
            }
            if self.ranges[i].1 < other.ranges[j].1 {
                i += 1;
            } else {
                j += 1;
            }
        }
        Self {
            ranges: out,
            may_nan,
        }
    }

    /// Exact complement inside `kind` in `O(n)`.
    #[must_use]
    pub fn neg(&self, kind: FloatKind) -> Self {
        let (min_k, max_k) = float_full_key_range(kind);
        let mut out = Vec::with_capacity(self.ranges.len() + 1);
        let mut cur = min_k;
        let mut exhausted = false;
        for &(lo, hi) in &self.ranges {
            if lo > cur {
                out.push((cur, lo - 1));
            }
            if hi >= max_k {
                exhausted = true;
                break;
            }
            cur = hi + 1;
        }
        if !exhausted && cur <= max_k {
            out.push((cur, max_k));
        }
        Self {
            ranges: out,
            may_nan: !self.may_nan,
        }
    }
}

/// Closed exact representation of an integer carrier subset.
#[derive(Clone, Debug)]
pub enum IntSet {
    /// Pure intervals and finite sets (closed under `|`, `&`, `!` in `O(n log n)`).
    Pure(Vec<IntSpan>),
    /// Disjunction of factored clauses involving congruences.
    General(Vec<IntClause>),
}

/// A single factored integer clause `(⋃ pos) \ (⋃ neg)`.
#[derive(Clone, Debug)]
pub struct IntClause {
    /// Positive integer domains (unioned).
    pub pos: Vec<IntDomain>,
    /// Negative integer domains (unioned then subtracted).
    pub neg: Vec<IntDomain>,
}

impl IntSet {
    /// Empty integer set `∅`.
    #[must_use]
    pub const fn empty() -> Self {
        Self::Pure(Vec::new())
    }

    /// Full integer set `ℤ`.
    #[must_use]
    pub fn full() -> Self {
        Self::Pure(vec![IntSpan {
            lo: Bound::NegInf,
            hi: Bound::PosInf,
        }])
    }

    /// Converts a single [`IntDomain`] into an [`IntSet`].
    #[must_use]
    pub fn from_domain(dom: &IntDomain) -> Self {
        if let Some(set) = dom.finite_set() {
            let mut spans: Vec<IntSpan> = Vec::new();
            for x in set.iter() {
                if let Some(last) = spans.last_mut()
                    && let Bound::Finite(hi) = &last.hi
                    && hi.add(&Int::one()) == *x
                {
                    last.hi = Bound::Finite(x.clone());
                } else {
                    spans.push(IntSpan {
                        lo: Bound::Finite(x.clone()),
                        hi: Bound::Finite(x.clone()),
                    });
                }
            }
            return Self::Pure(spans);
        }
        if dom.congruence().is_top() {
            return match IntSpan::from_interval(dom.interval()) {
                Some(sp) => Self::Pure(vec![sp]),
                None => Self::empty(),
            };
        }
        Self::General(vec![IntClause {
            pos: vec![dom.clone()],
            neg: Vec::new(),
        }])
    }

    /// Returns `true` when syntactically empty.
    #[must_use]
    pub fn is_syntactically_empty(&self) -> bool {
        match self {
            Self::Pure(spans) => spans.is_empty(),
            Self::General(clauses) => clauses.is_empty(),
        }
    }

    /// Exact `O(n log n)` union of an iterator of [`IntSet`]s (merges pure
    /// spans in a single final sort rather than sorting at every fold step).
    #[must_use]
    pub fn union_many(items: impl IntoIterator<Item = Self>) -> Self {
        let mut iter = items.into_iter();
        let Some(first) = iter.next() else {
            return Self::empty();
        };
        let Some(second) = iter.next() else {
            return first;
        };
        let Some(third) = iter.next() else {
            return first.union(second);
        };
        let mut pure_spans: Vec<IntSpan> = Vec::new();
        let mut general: Option<Vec<IntClause>> = None;
        for item in [first, second, third].into_iter().chain(iter) {
            match (item, &mut general) {
                (Self::Pure(spans), None) => pure_spans.extend(spans),
                (other, Some(clauses)) => merge_into_clauses(clauses, other.into_clauses()),
                (Self::General(g), None) => {
                    merge_int_spans(&mut pure_spans);
                    let mut base = Self::Pure(std::mem::take(&mut pure_spans)).into_clauses();
                    merge_into_clauses(&mut base, g);
                    general = Some(base);
                }
            }
        }
        match general {
            Some(clauses) => Self::General(clauses),
            None => {
                merge_int_spans(&mut pure_spans);
                Self::Pure(pure_spans)
            }
        }
    }

    /// Exact union `self | other` (`O(|a| + |b|)` two-pointer merge on pure spans).
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Pure(a), Self::Pure(b)) => Self::Pure(merge_sorted_int_spans(a, b)),
            (a, b) => {
                let mut clauses = a.into_clauses();
                merge_into_clauses(&mut clauses, b.into_clauses());
                Self::General(clauses)
            }
        }
    }

    /// Exact complement `ℤ \ self`.
    pub fn complement(self) -> Result<Self, TypeRefusal> {
        match self {
            Self::Pure(spans) => Ok(Self::Pure(negate_int_spans(&spans))),
            Self::General(clauses) => {
                if clauses.len() == 1 && clauses[0].neg.is_empty() {
                    return Ok(Self::General(vec![IntClause {
                        pos: vec![IntDomain::top()],
                        neg: clauses.into_iter().flat_map(|c| c.pos).collect(),
                    }]));
                }
                let mut acc = Self::full();
                for c in clauses {
                    let mut branch = Self::General(vec![IntClause {
                        pos: vec![IntDomain::top()],
                        neg: c.pos,
                    }]);
                    if !c.neg.is_empty() {
                        branch = branch.union(Self::General(vec![IntClause {
                            pos: c.neg,
                            neg: Vec::new(),
                        }]));
                    }
                    acc = acc.inter(branch)?;
                }
                Ok(acc)
            }
        }
    }

    /// Exact intersection `self & other`.
    pub fn inter(self, other: Self) -> Result<Self, TypeRefusal> {
        match (self, other) {
            (Self::Pure(a), Self::Pure(b)) => Ok(Self::Pure(intersect_int_spans(&a, &b))),
            (a, b) => intersect_int_clauses(&a.into_clauses(), &b.into_clauses()),
        }
    }

    fn into_clauses(self) -> Vec<IntClause> {
        match self {
            Self::Pure(spans) => {
                let pos: Vec<IntDomain> = spans
                    .into_iter()
                    .filter_map(|sp| IntDomain::reduce(sp.to_interval(), Congruence::top(), None))
                    .collect();
                if pos.is_empty() {
                    Vec::new()
                } else {
                    vec![IntClause {
                        pos,
                        neg: Vec::new(),
                    }]
                }
            }
            Self::General(clauses) => clauses,
        }
    }
}

fn merge_into_clauses(dst: &mut Vec<IntClause>, mut src: Vec<IntClause>) {
    if dst.len() == 1 && src.len() == 1 && dst[0].neg.is_empty() && src[0].neg.is_empty() {
        dst[0].pos.append(&mut src[0].pos);
    } else {
        dst.append(&mut src);
    }
}

fn float_full_key_range(kind: FloatKind) -> (u64, u64) {
    match kind {
        FloatKind::F16 => (
            f16_to_key(CanonF16::from_bits(0xfc00)),
            f16_to_key(CanonF16::from_bits(0x7c00)),
        ),
        FloatKind::Bf16 => (
            bf16_to_key(CanonBf16::from_bits(0xff80)),
            bf16_to_key(CanonBf16::from_bits(0x7f80)),
        ),
        FloatKind::F32 => (
            f32_to_key(CanonF32::new(f32::NEG_INFINITY)),
            f32_to_key(CanonF32::new(f32::INFINITY)),
        ),
        FloatKind::F64 => (
            f64_to_key(CanonF64::new(f64::NEG_INFINITY)),
            f64_to_key(CanonF64::new(f64::INFINITY)),
        ),
    }
}

fn intersect_int_clauses(a: &[IntClause], b: &[IntClause]) -> Result<IntSet, TypeRefusal> {
    if a.len() > 1 && b.len() > 1 {
        return Err(TypeRefusal::compound_dnf_cross_product(
            "intersecting multi-clause integer congruence formulas would expand exponentially",
        ));
    }
    let mut out = Vec::new();
    for ca in a {
        for cb in b {
            let pos = if cb.pos.len() == 1 && is_int_top(&cb.pos[0]) {
                ca.pos.clone()
            } else if ca.pos.len() == 1 && is_int_top(&ca.pos[0]) {
                cb.pos.clone()
            } else {
                meet_domain_lists_sweep(&ca.pos, &cb.pos)?
            };
            if pos.is_empty() {
                continue;
            }
            let mut neg = ca.neg.clone();
            neg.extend(cb.neg.iter().cloned());
            out.push(IntClause { pos, neg });
        }
    }
    Ok(IntSet::General(out))
}

/// Output-sensitive sorted interval sweep intersecting two [`IntDomain`] lists.
///
/// Rule 4 complexity: sorting by interval lower bound and maintaining active
/// non-expired domains takes `O((|a| + |b|) log(|a| + |b|) + K)` time, where
/// `K` is the exact number of interval-overlapping pairs (each non-overlapping
/// pair is skipped without invoking `IntDomain::meet`; every element popped by
/// `retain` is evicted once in amortized `O(1)`).
fn meet_domain_lists_sweep(
    a: &[IntDomain],
    b: &[IntDomain],
) -> Result<Vec<IntDomain>, TypeRefusal> {
    if a.len() <= 1 || b.len() <= 1 {
        let mut acc = Vec::new();
        for pa in a {
            for pb in b {
                if let Some(m) = pa.meet(pb, DEFAULT_CRT_MAX_BITS)? {
                    acc.push(m);
                }
            }
        }
        return Ok(acc);
    }
    let mut a_ord: Vec<&IntDomain> = a.iter().filter(|d| !d.interval().is_empty()).collect();
    let mut b_ord: Vec<&IntDomain> = b.iter().filter(|d| !d.interval().is_empty()).collect();
    a_ord.sort_by(|x, y| x.interval().lo().cmp(&y.interval().lo()));
    b_ord.sort_by(|x, y| x.interval().lo().cmp(&y.interval().lo()));
    let mut active_a: Vec<&IntDomain> = Vec::new();
    let mut active_b: Vec<&IntDomain> = Vec::new();
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a_ord.len() || j < b_ord.len() {
        let take_a = match (a_ord.get(i), b_ord.get(j)) {
            (Some(pa), Some(pb)) => pa.interval().lo() <= pb.interval().lo(),
            (Some(_), None) => true,
            (None, _) => false,
        };
        if take_a {
            let pa = a_ord[i];
            i += 1;
            let pa_lo = pa.interval().lo();
            active_b.retain(|pb| pb.interval().hi() >= pa_lo);
            for &pb in &active_b {
                if let Some(m) = pa.meet(pb, DEFAULT_CRT_MAX_BITS)? {
                    out.push(m);
                }
            }
            active_a.push(pa);
        } else {
            let pb = b_ord[j];
            j += 1;
            let pb_lo = pb.interval().lo();
            active_a.retain(|pa| pa.interval().hi() >= pb_lo);
            for &pa in &active_a {
                if let Some(m) = pa.meet(pb, DEFAULT_CRT_MAX_BITS)? {
                    out.push(m);
                }
            }
            active_b.push(pb);
        }
    }
    Ok(out)
}
