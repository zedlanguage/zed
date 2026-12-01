//! Join-based bulk operations, transformations, scans, and canonical float
//! reductions for [`PamTree`].
//!
//! All bulk algorithms run iteratively using explicit work-stacks (zero native
//! recursion) and maintain exact `WB(3, 2)` balance and monoid summaries:
//! - [`PamTree::from_sorted`]: `O(n)` bottom-up exact-balanced checked construction
//! - [`PamTree::union_with`], [`PamTree::intersect_with`], [`PamTree::difference`],
//!   [`PamTree::sym_diff`]: `O(m log(n/m + 1))` set/relational algebra
//! - [`PamTree::join3`]: `O(m log(n/m + 1))` structural work when unused regions are `Drop`,
//!   plus `O(k_emit)` callback/materialization work for `Keep` entries on heterogeneous outputs
//! - [`PamTree::filter`], [`PamTree::map_values`], [`PamTree::map_reduce`]: `O(n)` passes
//! - [`PamTree::prefix_scan_inclusive`], [`PamTree::prefix_scan_exclusive`]: `O(n)` scans
//! - [`PamTree::canonical_f64_sum`], [`PamTree::range_canonical_f64_sum`],
//!   [`PamTree::canonical_f64_prefix_scan_inclusive`],
//!   [`PamTree::canonical_f64_prefix_scan_exclusive`]: `design/03-03 §3.4` exact parity.

use crate::pam::PamTree;
use crate::pam_bulk::{difference_raw, map_entries_raw, sym_diff_raw, union_with_raw};
use crate::pam_join3::{intersect_with_raw, join3_raw};
use crate::pam_monoid::{AugMonoid, CanonicalF64Sum, SizeOnly};
use crate::pam_scan::{
    filter_raw, from_sorted_checked_raw, from_sorted_raw, map_reduce_raw, prefix_scan_raw,
    range_canonical_f64_raw,
};
use crate::pam_types::{Join3Policy, PamBudget, PamError, PamOrder, StdOrd};

impl<K, V, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Builds an exact minimum-height `WB(3, 2)` PAM tree bottom-up in `O(n)` time
    /// after verifying strictly ascending key order under [`Ord`].
    pub fn from_sorted<I>(entries: I) -> Result<Self, PamError>
    where
        K: Ord,
        I: IntoIterator<Item = (K, V)>,
        I::IntoIter: ExactSizeIterator,
    {
        Self::from_sorted_budgeted(entries, &mut None)
    }

    /// Budget-tracked [`Self::from_sorted`].
    pub fn from_sorted_budgeted<I>(
        entries: I,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError>
    where
        K: Ord,
        I: IntoIterator<Item = (K, V)>,
        I::IntoIter: ExactSizeIterator,
    {
        Self::from_sorted_checked_by_budgeted(&StdOrd, entries, budget)
    }

    /// Builds an exact minimum-height `WB(3, 2)` PAM tree in `O(n)` time after
    /// verifying that all adjacent keys are strictly ascending under `ord`.
    pub fn from_sorted_checked_by<O, I>(ord: &O, entries: I) -> Result<Self, PamError>
    where
        O: PamOrder<K>,
        I: IntoIterator<Item = (K, V)>,
        I::IntoIter: ExactSizeIterator,
    {
        Self::from_sorted_checked_by_budgeted(ord, entries, &mut None)
    }

    /// Budget-tracked [`Self::from_sorted_checked_by`].
    pub fn from_sorted_checked_by_budgeted<O, I>(
        ord: &O,
        entries: I,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError>
    where
        O: PamOrder<K>,
        I: IntoIterator<Item = (K, V)>,
        I::IntoIter: ExactSizeIterator,
    {
        let mut iter = entries.into_iter();
        from_sorted_checked_raw(ord, &mut iter, budget).map(Self::from_raw)
    }

    /// Builds a validated `WB(3, 2)` PAM tree in `O(n)` time under `K: Ord`.
    pub fn from_sorted_checked<I>(entries: I) -> Result<Self, PamError>
    where
        K: Ord,
        I: IntoIterator<Item = (K, V)>,
        I::IntoIter: ExactSizeIterator,
    {
        Self::from_sorted_checked_by(&StdOrd, entries)
    }

    /// Iterative post-order tree reduction in `O(n)` time and `O(log n)` stack
    /// with zero node allocations.
    pub fn map_reduce<R>(
        &self,
        mut map_fn: impl FnMut(&K, &V) -> R,
        identity: R,
        mut combine: impl FnMut(R, R) -> R,
    ) -> R {
        map_reduce_raw(self.root, &mut map_fn, identity, &mut combine)
    }

    /// Computes the exact `design/03-03 §3.4` right-to-left binary-decomposition
    /// `f64` sum across all entries in canonical key order (`O(n)`, 0 heap allocs).
    pub fn canonical_f64_sum(&self, mut extract: impl FnMut(&K, &V) -> f64) -> f64 {
        let mut acc = CanonicalF64Sum::new();
        for (k, v) in self.iter() {
            acc.push(extract(k, v));
        }
        acc.finish()
    }

    /// Computes the exact `design/03-03 §3.4` right-to-left binary-decomposition
    /// `f64` sum over entries with `lo <= key <= hi` under `ord` (`O(log n + k)`).
    pub fn range_canonical_f64_sum_by<O: PamOrder<K>>(
        &self,
        ord: &O,
        lo: &K,
        hi: &K,
        mut extract: impl FnMut(&K, &V) -> f64,
    ) -> Result<f64, PamError> {
        range_canonical_f64_raw(self.root, ord, lo, hi, &mut extract)
    }
}

impl<K: Clone, V, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Transforms every entry value in `O(n)` time, preserving exact `WB(3, 2)` topology.
    pub fn map_values<V2, M2>(
        &self,
        f: impl FnMut(&K, &V) -> V2,
    ) -> Result<PamTree<K, V2, M2>, PamError>
    where
        M2: AugMonoid<K, V2>,
    {
        self.map_values_budgeted(f, &mut None)
    }

    /// Budget-tracked [`Self::map_values`].
    pub fn map_values_budgeted<V2, M2>(
        &self,
        f: impl FnMut(&K, &V) -> V2,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<PamTree<K, V2, M2>, PamError>
    where
        M2: AugMonoid<K, V2>,
    {
        map_entries_raw(self.root, f, budget).map(PamTree::from_raw)
    }

    /// Computes an **inclusive** running monoid prefix scan in `O(n)` time,
    /// returning a PAM tree mapping each key `k_i` to `combine(s_0, ..., s_i)`.
    pub fn prefix_scan_inclusive<M2>(&self) -> Result<PamTree<K, M::Summary, M2>, PamError>
    where
        M2: AugMonoid<K, M::Summary>,
    {
        self.prefix_scan_budgeted(true, &mut None)
    }

    /// Computes an **exclusive** running monoid prefix scan in `O(n)` time,
    /// returning a PAM tree mapping each key `k_i` to `combine(s_0, ..., s_{i-1})`
    /// (with `M::identity()` at `i = 0`).
    pub fn prefix_scan_exclusive<M2>(&self) -> Result<PamTree<K, M::Summary, M2>, PamError>
    where
        M2: AugMonoid<K, M::Summary>,
    {
        self.prefix_scan_budgeted(false, &mut None)
    }

    /// Budget-tracked `O(n)` iterative inclusive or exclusive monoid prefix scan.
    pub fn prefix_scan_budgeted<M2>(
        &self,
        inclusive: bool,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<PamTree<K, M::Summary, M2>, PamError>
    where
        M2: AugMonoid<K, M::Summary>,
    {
        prefix_scan_raw(self.root, inclusive, budget).map(PamTree::from_raw)
    }

    /// Computes an inclusive canonical `design/03-03 §3.4` `f64` prefix scan
    /// returning a PAM tree of exact running canonical-tree sums.
    pub fn canonical_f64_prefix_scan_inclusive(
        &self,
        mut extract: impl FnMut(&K, &V) -> f64,
    ) -> Result<PamTree<K, f64, SizeOnly>, PamError> {
        let mut acc = CanonicalF64Sum::new();
        let mut entries = Vec::with_capacity(usize::try_from(self.len()).unwrap_or(0));
        for (k, v) in self.iter() {
            acc.push(extract(k, v));
            entries.push((k.clone(), acc.finish()));
        }
        let mut iter = entries.into_iter();
        from_sorted_raw(&mut iter, &mut None).map(PamTree::from_raw)
    }

    /// Computes an exclusive canonical `design/03-03 §3.4` `f64` prefix scan
    /// returning a PAM tree of exact running canonical-tree sums (`-0.0` at rank 0).
    pub fn canonical_f64_prefix_scan_exclusive(
        &self,
        mut extract: impl FnMut(&K, &V) -> f64,
    ) -> Result<PamTree<K, f64, SizeOnly>, PamError> {
        let mut acc = CanonicalF64Sum::new();
        let mut entries = Vec::with_capacity(usize::try_from(self.len()).unwrap_or(0));
        for (k, v) in self.iter() {
            entries.push((k.clone(), acc.finish()));
            acc.push(extract(k, v));
        }
        let mut iter = entries.into_iter();
        from_sorted_raw(&mut iter, &mut None).map(PamTree::from_raw)
    }
}

impl<K: Clone, V: Clone, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Iterative join-based filter in `O(n)` time and `O(log n)` stack space.
    pub fn filter(&self, pred: impl FnMut(&K, &V) -> bool) -> Result<Self, PamError> {
        self.filter_budgeted(pred, &mut None)
    }

    /// Budget-tracked [`Self::filter`].
    pub fn filter_budgeted(
        &self,
        mut pred: impl FnMut(&K, &V) -> bool,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        filter_raw(self.root, &mut pred, budget).map(Self::from_raw)
    }

    /// Joins two trees via `union_with` under comparator `ord` in `O(m log(n/m + 1))`.
    pub fn union_with_by<O: PamOrder<K>>(
        a: &Self,
        b: &Self,
        ord: &O,
        combine: impl FnMut(&K, &V, &V) -> V,
    ) -> Result<Self, PamError> {
        Self::union_with_by_budgeted(a, b, ord, combine, &mut None)
    }

    /// Budget-tracked [`Self::union_with_by`].
    pub fn union_with_by_budgeted<O: PamOrder<K>>(
        a: &Self,
        b: &Self,
        ord: &O,
        combine: impl FnMut(&K, &V, &V) -> V,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        union_with_raw(a.root, b.root, ord, combine, budget).map(Self::from_raw)
    }

    /// Computes symmetric difference `(a \ b) ∪ (b \ a)` under `ord` in `O(m log(n/m + 1))`.
    pub fn sym_diff_by<O: PamOrder<K>>(a: &Self, b: &Self, ord: &O) -> Result<Self, PamError> {
        Self::sym_diff_by_budgeted(a, b, ord, &mut None)
    }

    /// Budget-tracked [`Self::sym_diff_by`].
    pub fn sym_diff_by_budgeted<O: PamOrder<K>>(
        a: &Self,
        b: &Self,
        ord: &O,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        sym_diff_raw(a.root, b.root, ord, budget).map(Self::from_raw)
    }

    /// Computes difference `a \ b` under `ord` in `O(m log(n/m + 1))`.
    pub fn difference_by<V2: Clone, M2: AugMonoid<K, V2>, O: PamOrder<K>>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        ord: &O,
    ) -> Result<Self, PamError> {
        Self::difference_by_budgeted(a, b, ord, &mut None)
    }

    /// Budget-tracked [`Self::difference_by`].
    pub fn difference_by_budgeted<V2: Clone, M2: AugMonoid<K, V2>, O: PamOrder<K>>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        ord: &O,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        difference_raw(a.root, b.root, ord, budget).map(Self::from_raw)
    }

    /// Computes heterogeneous intersection under `ord` in `O(m log(n/m + 1))`.
    pub fn intersect_with_by<V2, M2, V3, M3, O>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        ord: &O,
        combine: impl FnMut(&K, &V, &V2) -> V3,
    ) -> Result<PamTree<K, V3, M3>, PamError>
    where
        V2: Clone,
        V3: Clone,
        M2: AugMonoid<K, V2>,
        M3: AugMonoid<K, V3>,
        O: PamOrder<K>,
    {
        Self::intersect_with_by_budgeted(a, b, ord, combine, &mut None)
    }

    /// Budget-tracked [`Self::intersect_with_by`].
    pub fn intersect_with_by_budgeted<V2, M2, V3, M3, O>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        ord: &O,
        mut combine: impl FnMut(&K, &V, &V2) -> V3,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<PamTree<K, V3, M3>, PamError>
    where
        V2: Clone,
        V3: Clone,
        M2: AugMonoid<K, V2>,
        M3: AugMonoid<K, V3>,
        O: PamOrder<K>,
    {
        intersect_with_raw(a.root, b.root, ord, &mut combine, budget).map(PamTree::from_raw)
    }

    /// Executes a general three-region relational join (`design/03-03 §3.5`) under `ord`.
    pub fn join3_by<V2, M2, V3, M3, O>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        ord: &O,
        policy: Join3Policy,
        on_left: impl FnMut(&K, &V) -> V3,
        on_both: impl FnMut(&K, &V, &V2) -> V3,
        on_right: impl FnMut(&K, &V2) -> V3,
    ) -> Result<PamTree<K, V3, M3>, PamError>
    where
        V2: Clone,
        V3: Clone,
        M2: AugMonoid<K, V2>,
        M3: AugMonoid<K, V3>,
        O: PamOrder<K>,
    {
        Self::join3_by_budgeted(a, b, ord, policy, on_left, on_both, on_right, &mut None)
    }

    /// Budget-tracked [`Self::join3_by`].
    #[expect(
        clippy::too_many_arguments,
        reason = "three-region join requires two inputs, comparator, policy, three callbacks, and budget"
    )]
    pub fn join3_by_budgeted<V2, M2, V3, M3, O>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        ord: &O,
        policy: Join3Policy,
        mut on_left: impl FnMut(&K, &V) -> V3,
        mut on_both: impl FnMut(&K, &V, &V2) -> V3,
        mut on_right: impl FnMut(&K, &V2) -> V3,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<PamTree<K, V3, M3>, PamError>
    where
        V2: Clone,
        V3: Clone,
        M2: AugMonoid<K, V2>,
        M3: AugMonoid<K, V3>,
        O: PamOrder<K>,
    {
        join3_raw(
            a.root,
            b.root,
            ord,
            policy,
            &mut on_left,
            &mut on_both,
            &mut on_right,
            budget,
        )
        .map(PamTree::from_raw)
    }
}

impl<K: Ord, V, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Computes the exact `design/03-03 §3.4` right-to-left binary-decomposition
    /// `f64` sum over `[lo, hi]` under [`Ord`].
    pub fn range_canonical_f64_sum(
        &self,
        lo: &K,
        hi: &K,
        extract: impl FnMut(&K, &V) -> f64,
    ) -> f64 {
        self.range_canonical_f64_sum_by(&StdOrd, lo, hi, extract)
            .unwrap_or(-0.0)
    }
}

impl<K: Ord + Clone, V: Clone, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Union of two trees under [`Ord`] in `O(m log(n/m + 1))`.
    pub fn union_with(
        a: &Self,
        b: &Self,
        combine: impl FnMut(&K, &V, &V) -> V,
    ) -> Result<Self, PamError> {
        Self::union_with_by(a, b, &StdOrd, combine)
    }

    /// Intersection of two trees under [`Ord`] in `O(m log(n/m + 1))`.
    pub fn intersect_with<V2, M2, V3, M3>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        combine: impl FnMut(&K, &V, &V2) -> V3,
    ) -> Result<PamTree<K, V3, M3>, PamError>
    where
        V2: Clone,
        V3: Clone,
        M2: AugMonoid<K, V2>,
        M3: AugMonoid<K, V3>,
    {
        Self::intersect_with_by(a, b, &StdOrd, combine)
    }

    /// Difference `a \ b` under [`Ord`] in `O(m log(n/m + 1))`.
    pub fn difference<V2: Clone, M2: AugMonoid<K, V2>>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
    ) -> Result<Self, PamError> {
        Self::difference_by(a, b, &StdOrd)
    }

    /// Symmetric difference `(a \ b) ∪ (b \ a)` under [`Ord`] in `O(m log(n/m + 1))`.
    pub fn sym_diff(a: &Self, b: &Self) -> Result<Self, PamError> {
        Self::sym_diff_by(a, b, &StdOrd)
    }

    /// Three-region relational join (`design/03-03 §3.5`) under [`Ord`].
    pub fn join3<V2, M2, V3, M3>(
        a: &Self,
        b: &PamTree<K, V2, M2>,
        policy: Join3Policy,
        on_left: impl FnMut(&K, &V) -> V3,
        on_both: impl FnMut(&K, &V, &V2) -> V3,
        on_right: impl FnMut(&K, &V2) -> V3,
    ) -> Result<PamTree<K, V3, M3>, PamError>
    where
        V2: Clone,
        V3: Clone,
        M2: AugMonoid<K, V2>,
        M3: AugMonoid<K, V3>,
    {
        Self::join3_by(a, b, &StdOrd, policy, on_left, on_both, on_right)
    }
}
