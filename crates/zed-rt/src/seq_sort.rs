//! Sort-pruning execution fast paths and deterministic iterative bottom-up
//! natural-run stable merge sort for [`Seq`].
//!
//! Honors the Sort Stability Theorem (`design/03-03 §3.3`):
//! - [`SortStrategy::ElideNoOp`]: `O(1)` zero-copy, zero-allocation no-op when
//!   proven already compatible with the target [`OrderTag`].
//! - [`SortStrategy::ReverseStrict`]: `O(n)` zero-comparison reversal with
//!   Perceus `rc == 1` in-place child swap reuse (`0` heap node allocations
//!   when uniquely owned; safe copy-on-write when shared).
//! - [`SortStrategy::ReverseStableRuns`]: `O(n)` reversal that reverses equal-key
//!   runs back to preserve exact original relative order on ties.
//! - [`SortStrategy::StableMergeSort`]: `O(n log n)` worst-case iterative
//!   bottom-up natural-run stable merge sort (zero native recursion).

use std::cmp::Ordering;

use crate::pam_monoid::AugMonoid;
use crate::pam_scan::from_sorted_raw;
use crate::pam_types::{PamBudget, PamOrder, StdOrd};
use crate::seq::Seq;
use crate::seq_order::{OrderTag, SeqError, SortStrategy, decide_sort_strategy};
use crate::seq_rev::{drain_into_vec, orient_cmp, reverse_preserving_runs};

type FallibleCmp<'a, T> = &'a mut dyn FnMut(&T, &T) -> Result<Ordering, SeqError>;

/// Detects maximal natural runs in `elems` (reversing only strictly descending
/// runs to guarantee exact stability) and merges pairs bottom-up iteratively
/// in `O(n log n)` worst-case time.
///
/// Returns `(sorted_indices, had_ties)`.
fn stable_sort_indices<T>(
    elems: &[T],
    ascending: bool,
    cmp: FallibleCmp<'_, T>,
) -> Result<(Vec<usize>, bool), SeqError> {
    let n = elems.len();
    let mut idx: Vec<usize> = (0..n).collect();
    let mut runs = detect_natural_runs(elems, &mut idx, ascending, cmp)?;
    let mut scratch = vec![0usize; n];
    let mut next_runs = Vec::with_capacity(runs.len().div_ceil(2));
    while runs.len() > 1 {
        next_runs.clear();
        let mut r = 0usize;
        while r + 1 < runs.len() {
            let (s1, e1) = runs[r];
            let (s2, e2) = runs[r + 1];
            merge_index_runs(
                elems,
                &idx[s1..e1],
                &idx[s2..e2],
                &mut scratch[s1..e2],
                ascending,
                cmp,
            )?;
            next_runs.push((s1, e2));
            r += 2;
        }
        if r < runs.len() {
            let (s, e) = runs[r];
            scratch[s..e].copy_from_slice(&idx[s..e]);
            next_runs.push((s, e));
        }
        std::mem::swap(&mut idx, &mut scratch);
        std::mem::swap(&mut runs, &mut next_runs);
    }
    let mut had_ties = false;
    for i in 1..n {
        if orient_cmp(cmp(&elems[idx[i - 1]], &elems[idx[i]])?, ascending) == Ordering::Equal {
            had_ties = true;
            break;
        }
    }
    Ok((idx, had_ties))
}

fn detect_natural_runs<T>(
    elems: &[T],
    idx: &mut [usize],
    ascending: bool,
    cmp: FallibleCmp<'_, T>,
) -> Result<Vec<(usize, usize)>, SeqError> {
    let n = idx.len();
    let mut runs = Vec::new();
    let mut start = 0usize;
    while start < n {
        if start + 1 == n {
            runs.push((start, n));
            break;
        }
        let mut end = start + 2;
        let first_ord = orient_cmp(cmp(&elems[idx[start]], &elems[idx[start + 1]])?, ascending);
        if first_ord == Ordering::Greater {
            // Strictly descending run only (`>`): reversing preserves exact stability.
            while end < n
                && orient_cmp(cmp(&elems[idx[end - 1]], &elems[idx[end]])?, ascending)
                    == Ordering::Greater
            {
                end += 1;
            }
            idx[start..end].reverse();
        } else {
            while end < n
                && orient_cmp(cmp(&elems[idx[end - 1]], &elems[idx[end]])?, ascending)
                    != Ordering::Greater
            {
                end += 1;
            }
        }
        runs.push((start, end));
        start = end;
    }
    Ok(runs)
}

fn merge_index_runs<T>(
    elems: &[T],
    left: &[usize],
    right: &[usize],
    dst: &mut [usize],
    ascending: bool,
    cmp: FallibleCmp<'_, T>,
) -> Result<(), SeqError> {
    let (mut li, mut ri, mut di) = (0usize, 0usize, 0usize);
    while li < left.len() && ri < right.len() {
        let ord = orient_cmp(cmp(&elems[left[li]], &elems[right[ri]])?, ascending);
        if ord != Ordering::Greater {
            dst[di] = left[li];
            li += 1;
        } else {
            dst[di] = right[ri];
            ri += 1;
        }
        di += 1;
    }
    if li < left.len() {
        let rem = left.len() - li;
        dst[di..di + rem].copy_from_slice(&left[li..]);
    } else {
        let rem = right.len() - ri;
        dst[di..di + rem].copy_from_slice(&right[ri..]);
    }
    Ok(())
}

struct PermutedIter<V> {
    slots: Vec<Option<V>>,
    order: std::vec::IntoIter<usize>,
}

impl<V> Iterator for PermutedIter<V> {
    type Item = ((), V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let idx = self.order.next()?;
        let val = self.slots.get_mut(idx)?.take()?;
        Some(((), val))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.order.size_hint()
    }
}

impl<V> ExactSizeIterator for PermutedIter<V> {}

fn build_permuted_seq<V, M>(
    elems: Vec<V>,
    order_idx: Vec<usize>,
    tag: OrderTag,
    budget: &mut Option<&mut PamBudget>,
) -> Result<Seq<V, M>, SeqError>
where
    M: AugMonoid<(), V>,
{
    let slots = elems.into_iter().map(Some).collect();
    let mut iter = PermutedIter {
        slots,
        order: order_idx.into_iter(),
    };
    let root = from_sorted_raw(&mut iter, budget)?;
    Ok(Seq::from_raw(root, tag))
}

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Sort-pruning execution fast path returning both the sorted sequence and
    /// the [`SortStrategy`] chosen.
    ///
    /// - [`SortStrategy::ElideNoOp`]: `O(1)` zero-copy, zero-allocation no-op.
    /// - [`SortStrategy::ReverseStrict`]: `O(n)` zero-comparison reverse.
    /// - [`SortStrategy::ReverseStableRuns`]: `O(n)` stable run-preserving reverse.
    /// - [`SortStrategy::StableMergeSort`]: `O(n log n)` iterative stable merge sort.
    pub fn sort_with_known_order_report<F>(
        self,
        target: OrderTag,
        mut cmp: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, SortStrategy), SeqError>
    where
        F: FnMut(&V, &V) -> Result<Ordering, SeqError>,
    {
        self.sort_with_known_order_dyn(target, &mut cmp, budget)
    }

    fn sort_with_known_order_dyn(
        mut self,
        target: OrderTag,
        cmp: FallibleCmp<'_, V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, SortStrategy), SeqError> {
        let strategy = decide_sort_strategy(self.order, target, self.len());
        match strategy {
            SortStrategy::ElideNoOp => {
                if self.len() <= 1 && !self.order.is_compatible_with(target) && target.is_ordered()
                {
                    self.order = target;
                }
                Ok((self, strategy))
            }
            SortStrategy::ReverseStrict => self.reverse_budgeted(budget).map(|out| (out, strategy)),
            SortStrategy::ReverseStableRuns => {
                let ascending = target.is_ascending().unwrap_or(true);
                let len = self.len();
                let (root, _) = self.into_raw();
                let mut elems = drain_into_vec(root, len, budget);
                let had_ties = reverse_preserving_runs(&mut elems, ascending, cmp)?;
                let out_order = target.with_strict(!had_ties);
                Self::from_vec_with_trusted_order_budgeted(elems, out_order, budget)
                    .map(|seq| (seq, strategy))
            }
            SortStrategy::StableMergeSort => {
                let ascending = target.is_ascending().unwrap_or(true);
                let len = self.len();
                let (root, _) = self.into_raw();
                let elems = drain_into_vec(root, len, budget);
                let (order_idx, had_ties) = stable_sort_indices(&elems, ascending, cmp)?;
                let out_order = target.with_strict(!had_ties);
                build_permuted_seq(elems, order_idx, out_order, budget).map(|seq| (seq, strategy))
            }
        }
    }

    /// Sort-pruning execution fast path with an infallible comparator.
    pub fn sort_with_known_order<F>(self, target: OrderTag, mut cmp: F) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &V) -> Ordering,
    {
        self.sort_with_known_order_dyn(target, &mut |a, b| Ok(cmp(a, b)), &mut None)
            .map(|(seq, _)| seq)
    }

    /// Budget-tracked sort-pruning execution fast path with an infallible comparator.
    pub fn sort_with_known_order_budgeted<F>(
        self,
        target: OrderTag,
        mut cmp: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &V) -> Ordering,
    {
        self.sort_with_known_order_dyn(target, &mut |a, b| Ok(cmp(a, b)), budget)
            .map(|(seq, _)| seq)
    }

    /// Sort-pruning sort using any [`PamOrder`] comparator (including [`StdOrd`]
    /// and [`WordOrder`](crate::WordOrder)).
    pub fn sort_by_order<O: PamOrder<V>>(
        self,
        ord: &O,
        target: OrderTag,
    ) -> Result<Self, SeqError> {
        self.sort_by_order_budgeted(ord, target, &mut None)
    }

    /// Budget-tracked [`Self::sort_by_order`].
    pub fn sort_by_order_budgeted<O: PamOrder<V>>(
        self,
        ord: &O,
        target: OrderTag,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        self.sort_with_known_order_dyn(target, &mut |a, b| Ok(ord.cmp_keys(a, b)?), budget)
            .map(|(seq, _)| seq)
    }

    /// Deterministic stable sort under an unkeyed comparator closure.
    ///
    /// Because an arbitrary closure has no canonical [`OrderTag`] identity, the
    /// output is conservatively tagged [`OrderTag::Unordered`].
    pub fn sort_by<F>(self, cmp: F) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &V) -> Ordering,
    {
        self.sort_by_budgeted(cmp, &mut None)
    }

    /// Budget-tracked [`Self::sort_by`].
    pub fn sort_by_budgeted<F>(
        self,
        mut cmp: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &V) -> Ordering,
    {
        self.sort_by_dyn(&mut cmp, budget)
    }

    fn sort_by_dyn(
        self,
        cmp: &mut dyn FnMut(&V, &V) -> Ordering,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        if self.len() <= 1 {
            return Ok(self);
        }
        let len = self.len();
        let (root, _) = self.into_raw();
        let elems = drain_into_vec(root, len, budget);
        let (order_idx, _) = stable_sort_indices(&elems, true, &mut |a, b| Ok(cmp(a, b)))?;
        build_permuted_seq(elems, order_idx, OrderTag::Unordered, budget)
    }

    /// Sort-pruning stable sort by projected key `key_fn`, tagged with
    /// [`OrderTag::KeyOrdered`] for `key_id`.
    ///
    /// Executes in `O(1)` zero-copy when already compatible with `key_id` and
    /// `ascending`, `O(n)` reversal when opposite, and `O(n log n)` stable merge
    /// sort (calling `key_fn` exactly once per element) otherwise.
    pub fn sort_by_key<K, F>(
        self,
        key_id: u64,
        ascending: bool,
        key_fn: F,
    ) -> Result<Self, SeqError>
    where
        K: Ord,
        F: FnMut(&V) -> K,
    {
        self.sort_by_key_report(key_id, ascending, key_fn, &mut None)
            .map(|(seq, _)| seq)
    }

    /// Budget-tracked [`Self::sort_by_key`] returning the chosen [`SortStrategy`].
    pub fn sort_by_key_report<K, F>(
        self,
        key_id: u64,
        ascending: bool,
        mut key_fn: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, SortStrategy), SeqError>
    where
        K: Ord,
        F: FnMut(&V) -> K,
    {
        self.sort_by_key_dyn(key_id, ascending, &mut key_fn, budget)
    }

    fn sort_by_key_dyn<K: Ord>(
        mut self,
        key_id: u64,
        ascending: bool,
        key_fn: &mut dyn FnMut(&V) -> K,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, SortStrategy), SeqError> {
        let target = OrderTag::KeyOrdered {
            key_id,
            ascending,
            strict: false,
        };
        let strategy = decide_sort_strategy(self.order, target, self.len());
        match strategy {
            SortStrategy::ElideNoOp => {
                if self.len() <= 1 && !self.order.is_compatible_with(target) {
                    self.order = OrderTag::KeyOrdered {
                        key_id,
                        ascending,
                        strict: true,
                    };
                }
                Ok((self, strategy))
            }
            SortStrategy::ReverseStrict => self.reverse_budgeted(budget).map(|out| (out, strategy)),
            SortStrategy::ReverseStableRuns => {
                let len = self.len();
                let (root, _) = self.into_raw();
                let elems = drain_into_vec(root, len, budget);
                let mut keyed: Vec<(K, V)> = elems.into_iter().map(|v| (key_fn(&v), v)).collect();
                let had_ties =
                    reverse_preserving_runs(&mut keyed, ascending, &mut |a, b| Ok(a.0.cmp(&b.0)))?;
                let values: Vec<V> = keyed.into_iter().map(|(_, v)| v).collect();
                let out_order = target.with_strict(!had_ties);
                Self::from_vec_with_trusted_order_budgeted(values, out_order, budget)
                    .map(|seq| (seq, strategy))
            }
            SortStrategy::StableMergeSort => {
                let len = self.len();
                let (root, _) = self.into_raw();
                let elems = drain_into_vec(root, len, budget);
                let keys: Vec<K> = elems.iter().map(key_fn).collect();
                let (order_idx, had_ties) =
                    stable_sort_indices(&keys, ascending, &mut |a, b| Ok(a.cmp(b)))?;
                let out_order = target.with_strict(!had_ties);
                build_permuted_seq(elems, order_idx, out_order, budget).map(|seq| (seq, strategy))
            }
        }
    }
}

impl<V: Ord + Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Sorts in ascending [`Ord`] order with full sort-pruning fast paths.
    pub fn sort_asc(self) -> Result<Self, SeqError> {
        self.sort_by_order(&StdOrd, OrderTag::Ascending)
    }

    /// Sorts in descending [`Ord`] order with full sort-pruning fast paths.
    pub fn sort_desc(self) -> Result<Self, SeqError> {
        self.sort_by_order(&StdOrd, OrderTag::Descending)
    }
}
