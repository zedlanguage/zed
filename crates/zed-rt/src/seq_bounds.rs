//! `O(log n)` binary-search rank queries and key-bounded persistent range-slice
//! views over ordered [`Seq`] collections.
//!
//! All key-bounded slicing validates the carried [`OrderTag`] first (rejecting
//! [`OrderTag::Unordered`] or mismatched `key_id` with
//! [`SeqError::IncompatibleOrder`]), locates exact `[start_rank, end_rank)` via
//! zero-allocation `WB(3, 2)` tree descent, and delegates to `O(log n)`
//! structural-sharing rank slicing.

use std::cmp::Ordering;
use std::ops::Bound;

use crate::pam_monoid::AugMonoid;
use crate::pam_node::{OptNode, node_ref, node_size, release_opt};
use crate::pam_types::{PamBudget, PamOrder, StdOrd};
use crate::seq::Seq;
use crate::seq_order::{OrderTag, SeqError};

type ElemCmp<'a, V, K> = &'a mut dyn FnMut(&V, &K) -> Result<Ordering, SeqError>;

/// Evaluates one bound (`lo` or `hi`) via iterative `O(log n)` `WB(3, 2)` tree
/// descent using dynamic dispatch to avoid closure monomorphization bloat.
fn bound_rank<V, K, M>(
    root: OptNode<(), V, M>,
    bound: Bound<&K>,
    unbounded_rank: u64,
    keep_ord: Ordering,
    include_eq_on_included: bool,
    cmp_elem_to_key: ElemCmp<'_, V, K>,
) -> Result<u64, SeqError>
where
    M: AugMonoid<(), V>,
{
    let (target, accept_eq) = match bound {
        Bound::Unbounded => return Ok(unbounded_rank),
        Bound::Included(k) => (k, include_eq_on_included),
        Bound::Excluded(k) => (k, !include_eq_on_included),
    };
    let mut rank = 0u64;
    let mut cur = root;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let ord = cmp_elem_to_key(&n.val, target)?;
        if ord == keep_ord || (accept_eq && ord == Ordering::Equal) {
            rank += node_size(n.left) + 1;
            cur = n.right;
        } else {
            cur = n.left;
        }
    }
    Ok(rank)
}

/// Computes the exact half-open rank interval `[start, end)` of elements whose
/// key falls within `(lo, hi)` under an ascending or descending ordering.
fn key_bounds_rank_range<V, K, M>(
    root: OptNode<(), V, M>,
    len: u64,
    ascending: bool,
    lo: Bound<&K>,
    hi: Bound<&K>,
    cmp_elem_to_key: ElemCmp<'_, V, K>,
) -> Result<(u64, u64), SeqError>
where
    M: AugMonoid<(), V>,
{
    if ascending {
        let start = bound_rank(root, lo, 0, Ordering::Less, false, cmp_elem_to_key)?;
        let end = bound_rank(root, hi, len, Ordering::Less, true, cmp_elem_to_key)?;
        Ok((start, end))
    } else {
        // Descending order: larger keys precede smaller keys, so elements in
        // `[lo, hi]` still form a single contiguous rank window `[start, end)`.
        let start = bound_rank(root, hi, 0, Ordering::Greater, false, cmp_elem_to_key)?;
        let end = bound_rank(root, lo, len, Ordering::Greater, true, cmp_elem_to_key)?;
        Ok((start, end))
    }
}

fn require_element_order(actual: OrderTag) -> Result<bool, SeqError> {
    if actual.is_element_ordered()
        && let Some(asc) = actual.is_ascending()
    {
        return Ok(asc);
    }
    Err(SeqError::IncompatibleOrder {
        actual,
        expected: OrderTag::Ascending,
    })
}

fn require_key_order(actual: OrderTag, key_id: u64) -> Result<bool, SeqError> {
    match actual {
        OrderTag::KeyOrdered {
            key_id: actual_id,
            ascending,
            ..
        } if actual_id == key_id => Ok(ascending),
        _ => Err(SeqError::IncompatibleOrder {
            actual,
            expected: OrderTag::KeyOrdered {
                key_id,
                ascending: true,
                strict: false,
            },
        }),
    }
}

impl<V, M: AugMonoid<(), V>> Seq<V, M> {
    /// Returns the first rank where `pred(&val)` becomes `false` in `O(log n)`
    /// time and zero allocations (caller must ensure `pred` is monotone).
    pub fn partition_point(&self, mut pred: impl FnMut(&V) -> bool) -> u64 {
        let mut rank = 0u64;
        let mut cur = self.tree.root;
        while let Some(ptr) = cur {
            let n = node_ref(ptr);
            if pred(&n.val) {
                rank += node_size(n.left) + 1;
                cur = n.right;
            } else {
                cur = n.left;
            }
        }
        rank
    }

    /// Returns the lower-bound rank for `target` in an element-ordered sequence
    /// in `O(log n)` time and zero allocations.
    ///
    /// For ascending sequences this is the first rank with `elem >= target`;
    /// for descending sequences this is the first rank with `elem <= target`.
    pub fn lower_bound_by<O: PamOrder<V>>(&self, ord: &O, target: &V) -> Result<u64, SeqError> {
        self.element_bound_dyn(ord, target, false)
    }

    /// Returns the upper-bound rank for `target` in an element-ordered sequence
    /// in `O(log n)` time and zero allocations.
    ///
    /// For ascending sequences this is the first rank with `elem > target`;
    /// for descending sequences this is the first rank with `elem < target`.
    pub fn upper_bound_by<O: PamOrder<V>>(&self, ord: &O, target: &V) -> Result<u64, SeqError> {
        self.element_bound_dyn(ord, target, true)
    }

    fn element_bound_dyn(
        &self,
        ord: &dyn PamOrder<V>,
        target: &V,
        include_eq: bool,
    ) -> Result<u64, SeqError> {
        let asc = require_element_order(self.order)?;
        let keep = if asc {
            Ordering::Less
        } else {
            Ordering::Greater
        };
        let mut cmp = |v: &V, k: &V| Ok(ord.cmp_keys(v, k)?);
        bound_rank(
            self.tree.root,
            Bound::Included(target),
            self.len(),
            keep,
            include_eq,
            &mut cmp,
        )
    }
}

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Returns a persistent `O(log n)` view of all elements within value bounds
    /// `(lo, hi)` under `ord` on an element-ordered sequence (`Ascending`,
    /// `Descending`, `StrictlyAscending`, or `StrictlyDescending`).
    pub fn slice_by_bounds_by<O: PamOrder<V>>(
        &self,
        ord: &O,
        lo: Bound<&V>,
        hi: Bound<&V>,
    ) -> Result<Self, SeqError> {
        self.slice_by_bounds_by_dyn(ord, lo, hi, &mut None)
    }

    /// Budget-tracked [`Self::slice_by_bounds_by`].
    pub fn slice_by_bounds_by_budgeted<O: PamOrder<V>>(
        &self,
        ord: &O,
        lo: Bound<&V>,
        hi: Bound<&V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        self.slice_by_bounds_by_dyn(ord, lo, hi, budget)
    }

    fn slice_by_bounds_by_dyn(
        &self,
        ord: &dyn PamOrder<V>,
        lo: Bound<&V>,
        hi: Bound<&V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let asc = require_element_order(self.order)?;
        let mut cmp = |v: &V, k: &V| Ok(ord.cmp_keys(v, k)?);
        let (start, end) =
            key_bounds_rank_range(self.tree.root, self.len(), asc, lo, hi, &mut cmp)?;
        self.range_slice_budgeted(start, end, budget)
    }

    /// Consuming [`Self::slice_by_bounds_by_budgeted`] with Perceus `rc == 1` reuse.
    pub fn into_slice_by_bounds_by_budgeted<O: PamOrder<V>>(
        self,
        ord: &O,
        lo: Bound<&V>,
        hi: Bound<&V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        self.into_slice_by_bounds_by_dyn(ord, lo, hi, budget)
    }

    fn into_slice_by_bounds_by_dyn(
        self,
        ord: &dyn PamOrder<V>,
        lo: Bound<&V>,
        hi: Bound<&V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let mut cmp = |v: &V, k: &V| Ok(ord.cmp_keys(v, k)?);
        let asc_res = require_element_order(self.order);
        self.into_bounded_slice_dyn(asc_res, lo, hi, &mut cmp, budget)
    }

    /// Returns a persistent `O(log n)` view of all elements whose projected key
    /// (identified by `key_id`) falls within `(lo, hi)`.
    ///
    /// Requires `self.order()` to be [`OrderTag::KeyOrdered`] with matching
    /// `key_id`; supports both ascending and descending key orders.
    pub fn slice_by_key_bounds<K, F>(
        &self,
        key_id: u64,
        lo: Bound<&K>,
        hi: Bound<&K>,
        mut cmp_elem_to_key: F,
    ) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &K) -> Result<Ordering, SeqError>,
    {
        self.slice_by_key_bounds_dyn(key_id, lo, hi, &mut cmp_elem_to_key, &mut None)
    }

    /// Budget-tracked [`Self::slice_by_key_bounds`].
    pub fn slice_by_key_bounds_budgeted<K, F>(
        &self,
        key_id: u64,
        lo: Bound<&K>,
        hi: Bound<&K>,
        mut cmp_elem_to_key: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &K) -> Result<Ordering, SeqError>,
    {
        self.slice_by_key_bounds_dyn(key_id, lo, hi, &mut cmp_elem_to_key, budget)
    }

    fn slice_by_key_bounds_dyn<K>(
        &self,
        key_id: u64,
        lo: Bound<&K>,
        hi: Bound<&K>,
        cmp_elem_to_key: ElemCmp<'_, V, K>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let asc = require_key_order(self.order, key_id)?;
        let (start, end) =
            key_bounds_rank_range(self.tree.root, self.len(), asc, lo, hi, cmp_elem_to_key)?;
        self.range_slice_budgeted(start, end, budget)
    }

    /// Consuming [`Self::slice_by_key_bounds_budgeted`] with Perceus `rc == 1` reuse.
    pub fn into_slice_by_key_bounds_budgeted<K, F>(
        self,
        key_id: u64,
        lo: Bound<&K>,
        hi: Bound<&K>,
        mut cmp_elem_to_key: F,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError>
    where
        F: FnMut(&V, &K) -> Result<Ordering, SeqError>,
    {
        let asc_res = require_key_order(self.order, key_id);
        self.into_bounded_slice_dyn(asc_res, lo, hi, &mut cmp_elem_to_key, budget)
    }

    fn into_bounded_slice_dyn<K>(
        self,
        asc_res: Result<bool, SeqError>,
        lo: Bound<&K>,
        hi: Bound<&K>,
        cmp_elem_to_key: ElemCmp<'_, V, K>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let range = asc_res.and_then(|asc| {
            key_bounds_rank_range(self.tree.root, self.len(), asc, lo, hi, cmp_elem_to_key)
        });
        match range {
            Ok((start, end)) => self.into_range_slice_budgeted(start, end, budget),
            Err(err) => {
                let (root, _) = self.into_raw();
                release_opt(root, budget);
                Err(err)
            }
        }
    }
}

impl<V: Ord + Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Returns a persistent `O(log n)` view of all elements within value bounds
    /// `(lo, hi)` under [`Ord`].
    pub fn slice_by_bounds(&self, lo: Bound<&V>, hi: Bound<&V>) -> Result<Self, SeqError> {
        self.slice_by_bounds_by(&StdOrd, lo, hi)
    }
}
