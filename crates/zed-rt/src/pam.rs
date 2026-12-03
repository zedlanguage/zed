//! Persistent Weight-Balanced Augmented Trees (PAM — Blelloch/Ferizovic/Sun).
//!
//! Provides a canonical persistent `WB(3, 2)` augmented binary search tree
//! [`PamTree<K, V, M>`] with:
//! - Exact subtree cardinality plus arbitrary associative [`AugMonoid`] summaries,
//! - Join-based primitives (`join`, `join2`, `split`, `insert`, `remove`, `lookup`,
//!   `nth`, `rank`, `range`, `range_summary`, `prefix_summary`),
//! - Perceus `rc == 1` in-place mutation reuse (`0` heap allocations on unique
//!   updates and unique single-key mutations) with full persistence when shared,
//! - Iterative `O(1)`-stack deallocation and traversal (zero native recursion),
//! - Support for both standard `Ord` keys ([`StdOrd`]) and canonical Zed runtime
//!   [`Word`](crate::Word) keys ([`WordOrder`]).

use std::cmp::Ordering;
use std::marker::PhantomData;

pub use crate::pam_iter::PamIter;
use crate::pam_iter::verify_tree_invariants;
use crate::pam_join::{check_join_order, join_owned, join2_owned};
use crate::pam_monoid::{AugMonoid, SizeOnly};
use crate::pam_mutate::{insert_owned, remove_owned};
use crate::pam_node::{
    OptNode, OwnedNodePairGuard, alloc_node, is_unique_ptr, node_key_ref, node_rc, node_ref,
    node_size, node_val_ref, release_opt, retain_opt,
};
use crate::pam_split::{
    prefix_summary_raw, range_summary_raw, split_kv_borrowed, split_kv_owned, split_owned,
};
pub use crate::pam_types::{
    Join3Policy, JoinRegion, PamBudget, PamError, PamOrder, PamStats, RegionPolicy, StdOrd,
    WB_DELTA, WB_GAMMA, WordOrder, is_wb_balanced,
};

/// Persistent weight-balanced (`WB(3, 2)`) augmented tree (PAM).
pub struct PamTree<K, V, M: AugMonoid<K, V> = SizeOnly> {
    pub(crate) root: OptNode<K, V, M>,
    _marker: PhantomData<(K, V, M)>,
}

impl<K, V, M: AugMonoid<K, V>> Default for PamTree<K, V, M> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V, M: AugMonoid<K, V>> Drop for PamTree<K, V, M> {
    fn drop(&mut self) {
        let root = self.root.take();
        release_opt(root, &mut None);
    }
}

impl<K, V, M: AugMonoid<K, V>> PamTree<K, V, M> {
    #[inline]
    pub(crate) const fn from_raw(root: OptNode<K, V, M>) -> Self {
        Self {
            root,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn into_raw(mut self) -> OptNode<K, V, M> {
        self.root.take()
    }

    /// Creates an empty PAM tree with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self::from_raw(None)
    }

    /// Allocates a single-entry PAM tree.
    pub fn singleton(key: K, val: V) -> Result<Self, PamError> {
        Self::singleton_budgeted(key, val, &mut None)
    }

    /// Allocates a single-entry PAM tree tracked against an optional [`PamBudget`].
    pub fn singleton_budgeted(
        key: K,
        val: V,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        alloc_node(key, val, None, None, budget).map(|p| Self::from_raw(Some(p)))
    }

    /// Creates an `O(1)` persistent snapshot handle sharing the underlying root node.
    pub fn share(&self) -> Result<Self, PamError> {
        retain_opt(self.root).map(Self::from_raw)
    }

    /// Iteratively frees this tree. Every freed node credits the [`PamBudget`]
    /// that originally allocated it; passing an unrelated `budget` never deducts
    /// from `budget`.
    pub fn drop_budgeted(mut self, budget: &mut PamBudget) {
        let root = self.root.take();
        release_opt(root, &mut Some(budget));
    }

    /// Returns the number of entries stored in this tree in `O(1)`.
    #[inline]
    #[must_use]
    pub fn len(&self) -> u64 {
        node_size(self.root)
    }

    /// Returns `true` iff the tree contains zero entries.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    /// Returns the root node's exact reference count (`0` when empty).
    #[inline]
    #[must_use]
    pub fn root_refcount(&self) -> u64 {
        match self.root {
            Some(ptr) => node_rc(ptr),
            None => 0,
        }
    }

    /// Returns `true` iff this tree is empty or its root has `rc == 1`.
    #[inline]
    #[must_use]
    pub fn is_unique(&self) -> bool {
        match self.root {
            Some(ptr) => is_unique_ptr(ptr),
            None => true,
        }
    }

    /// Returns the root associative monoid summary in `O(1)` (`M::identity()` when empty).
    #[must_use]
    pub fn summary(&self) -> M::Summary {
        match self.root {
            Some(ptr) => node_ref(ptr).summary.clone(),
            None => M::identity(),
        }
    }

    /// Returns the `rank`-th `(key, val)` entry in ascending key order in `O(log n)`.
    pub fn nth(&self, mut rank: u64) -> Result<(&K, &V), PamError> {
        let total = self.len();
        if rank >= total {
            return Err(PamError::OutOfBounds { rank, len: total });
        }
        let mut cur = self.root;
        while let Some(ptr) = cur {
            let n = node_ref(ptr);
            let left_sz = node_size(n.left);
            if rank < left_sz {
                cur = n.left;
            } else if rank == left_sz {
                return Ok((node_key_ref(ptr), node_val_ref(ptr)));
            } else {
                rank -= left_sz + 1;
                cur = n.right;
            }
        }
        Err(PamError::OutOfBounds { rank, len: total })
    }

    /// Looks up `key` using explicit comparator `ord` in `O(log n)` with zero allocations.
    pub fn lookup_by<O: PamOrder<K>>(&self, ord: &O, key: &K) -> Result<Option<&V>, PamError> {
        let mut cur = self.root;
        while let Some(ptr) = cur {
            let n = node_ref(ptr);
            match ord.cmp_keys(key, &n.key)? {
                Ordering::Equal => return Ok(Some(node_val_ref(ptr))),
                Ordering::Less => cur = n.left,
                Ordering::Greater => cur = n.right,
            }
        }
        Ok(None)
    }

    /// Returns the number of entries strictly less than `key` under `ord` in `O(log n)`.
    pub fn rank_by<O: PamOrder<K>>(&self, ord: &O, key: &K) -> Result<u64, PamError> {
        let mut count = 0u64;
        let mut cur = self.root;
        while let Some(ptr) = cur {
            let n = node_ref(ptr);
            match ord.cmp_keys(key, &n.key)? {
                Ordering::Less => cur = n.left,
                Ordering::Equal => return Ok(count + node_size(n.left)),
                Ordering::Greater => {
                    count += node_size(n.left) + 1;
                    cur = n.right;
                }
            }
        }
        Ok(count)
    }

    /// Computes the exact associative monoid summary over all keys in `[lo, hi]`
    /// under `ord` in `O(log n)` time and **zero heap allocations**.
    pub fn range_summary_by<O: PamOrder<K>>(
        &self,
        ord: &O,
        lo: &K,
        hi: &K,
    ) -> Result<M::Summary, PamError> {
        range_summary_raw(self.root, ord, lo, hi)
    }

    /// Computes the exact associative monoid summary over all keys `<= hi`
    /// under `ord` in `O(log n)` time and **zero heap allocations**.
    pub fn prefix_summary_by<O: PamOrder<K>>(
        &self,
        ord: &O,
        hi: &K,
    ) -> Result<M::Summary, PamError> {
        prefix_summary_raw(self.root, ord, hi)
    }

    /// Returns an iterative zero-allocation in-order cursor over `(&K, &V)` entries.
    #[must_use]
    pub fn iter(&self) -> PamIter<'_, K, V, M> {
        PamIter::new(self.root)
    }

    /// Iteratively verifies every `WB(3, 2)` balance, size, summary, and strict
    /// ascending key-order invariant across the entire tree.
    pub fn check_invariants_by<O: PamOrder<K>>(&self, ord: &O) -> Result<(), &'static str>
    where
        M::Summary: PartialEq,
    {
        verify_tree_invariants(self, ord)
    }
}

impl<K: Clone, V: Clone, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Joins two owned trees `left` and `right` around `(key, val)` after verifying
    /// `keys(left) < key < keys(right)` under `ord` in `O(log n)` time.
    pub fn join_by<O: PamOrder<K>>(
        left: Self,
        ord: &O,
        key: K,
        val: V,
        right: Self,
    ) -> Result<Self, PamError> {
        Self::join_by_budgeted(left, ord, key, val, right, &mut None)
    }

    /// Budget-tracked [`Self::join_by`].
    pub fn join_by_budgeted<O: PamOrder<K>>(
        left: Self,
        ord: &O,
        key: K,
        val: V,
        right: Self,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        let mut guard = OwnedNodePairGuard {
            a: left.into_raw(),
            b: right.into_raw(),
            budget,
        };
        check_join_order(guard.a, Some(&key), guard.b, ord)?;
        join_owned(guard.a.take(), key, val, guard.b.take(), guard.budget)
            .map(|p| Self::from_raw(Some(p)))
    }

    /// Joins two owned trees `left` and `right` after verifying `keys(left) < keys(right)`
    /// under `ord` in `O(log n)` time.
    pub fn join2_by<O: PamOrder<K>>(left: Self, ord: &O, right: Self) -> Result<Self, PamError> {
        Self::join2_by_budgeted(left, ord, right, &mut None)
    }

    /// Budget-tracked [`Self::join2_by`].
    pub fn join2_by_budgeted<O: PamOrder<K>>(
        left: Self,
        ord: &O,
        right: Self,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        let mut guard = OwnedNodePairGuard {
            a: left.into_raw(),
            b: right.into_raw(),
            budget,
        };
        check_join_order(guard.a, None, guard.b, ord)?;
        join2_owned(guard.a.take(), guard.b.take(), guard.budget).map(Self::from_raw)
    }

    /// Splits this owned tree around `key` under `ord`, returning `(less, Option<val>, greater)`.
    pub fn split_by<O: PamOrder<K>>(
        self,
        ord: &O,
        key: &K,
    ) -> Result<(Self, Option<V>, Self), PamError> {
        self.split_by_budgeted(ord, key, &mut None)
    }

    /// Budget-tracked [`Self::split_by`].
    pub fn split_by_budgeted<O: PamOrder<K>>(
        self,
        ord: &O,
        key: &K,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, Option<V>, Self), PamError> {
        let (l, v, r) = split_owned(self.into_raw(), ord, key, budget)?;
        Ok((Self::from_raw(l), v, Self::from_raw(r)))
    }

    /// Inserts or updates `(key, val)` under `ord`, reusing uniquely owned (`rc == 1`) nodes in place.
    pub fn insert_by<O: PamOrder<K>>(self, ord: &O, key: K, val: V) -> Result<Self, PamError> {
        self.insert_by_budgeted(ord, key, val, &mut None)
    }

    /// Budget-tracked [`Self::insert_by`].
    pub fn insert_by_budgeted<O: PamOrder<K>>(
        self,
        ord: &O,
        key: K,
        val: V,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        insert_owned(self.into_raw(), ord, key, val, budget).map(|p| Self::from_raw(Some(p)))
    }

    /// Removes `key` under `ord`, returning `(new_tree, Option<removed_val>)`.
    pub fn remove_by<O: PamOrder<K>>(
        self,
        ord: &O,
        key: &K,
    ) -> Result<(Self, Option<V>), PamError> {
        self.remove_by_budgeted(ord, key, &mut None)
    }

    /// Budget-tracked [`Self::remove_by`].
    pub fn remove_by_budgeted<O: PamOrder<K>>(
        self,
        ord: &O,
        key: &K,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, Option<V>), PamError> {
        let (root, val) = remove_owned(self.into_raw(), ord, key, budget)?;
        Ok((Self::from_raw(root), val))
    }

    /// Extracts the persistent sub-tree containing all entries with `lo <= key <= hi`
    /// under `ord` in `O(log n)` time via two splits.
    pub fn range_by<O: PamOrder<K>>(&self, ord: &O, lo: &K, hi: &K) -> Result<Self, PamError> {
        self.range_by_budgeted(ord, lo, hi, &mut None)
    }

    /// Budget-tracked [`Self::range_by`], preserving exact stored boundary keys.
    pub fn range_by_budgeted<O: PamOrder<K>>(
        &self,
        ord: &O,
        lo: &K,
        hi: &K,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        if ord.cmp_keys(lo, hi)? == Ordering::Greater {
            return Ok(Self::new());
        }
        let (lt_lo, lo_kv, ge_lo_gt) = split_kv_borrowed(self.root, ord, lo, budget)?;
        release_opt(lt_lo, budget);
        let ge_lo = match lo_kv {
            Some((k, v)) => Some(join_owned(None, k, v, ge_lo_gt, budget)?),
            None => ge_lo_gt,
        };
        let (in_range, hi_kv, gt_hi) = split_kv_owned(ge_lo, ord, hi, budget)?;
        release_opt(gt_hi, budget);
        let final_root = match hi_kv {
            Some((k, v)) => Some(join_owned(in_range, k, v, None, budget)?),
            None => in_range,
        };
        Ok(Self::from_raw(final_root))
    }
}

impl<K: Ord, V, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Looks up `key` under standard [`Ord`] in `O(log n)`.
    #[must_use]
    pub fn lookup(&self, key: &K) -> Option<&V> {
        self.lookup_by(&StdOrd, key).ok().flatten()
    }

    /// Returns the number of entries strictly less than `key` under [`Ord`] in `O(log n)`.
    #[must_use]
    pub fn rank(&self, key: &K) -> u64 {
        self.rank_by(&StdOrd, key).unwrap_or(0)
    }

    /// Computes the exact associative monoid summary over `[lo, hi]` in `O(log n)` (0 allocs).
    #[must_use]
    pub fn range_summary(&self, lo: &K, hi: &K) -> M::Summary {
        match self.range_summary_by(&StdOrd, lo, hi) {
            Ok(s) => s,
            Err(_) => M::identity(),
        }
    }

    /// Computes the exact associative monoid summary over keys `<= hi` in `O(log n)` (0 allocs).
    #[must_use]
    pub fn prefix_summary(&self, hi: &K) -> M::Summary {
        match self.prefix_summary_by(&StdOrd, hi) {
            Ok(s) => s,
            Err(_) => M::identity(),
        }
    }

    /// Iteratively verifies all `WB(3, 2)` balance, size, summary, and key-order invariants.
    pub fn check_invariants(&self) -> Result<(), &'static str>
    where
        M::Summary: PartialEq,
    {
        self.check_invariants_by(&StdOrd)
    }
}

impl<K: Ord + Clone, V: Clone, M: AugMonoid<K, V>> PamTree<K, V, M> {
    /// Joins two owned trees `left` and `right` around `(key, val)` after verifying
    /// `keys(left) < key < keys(right)` under [`Ord`].
    pub fn join(left: Self, key: K, val: V, right: Self) -> Result<Self, PamError> {
        Self::join_by(left, &StdOrd, key, val, right)
    }

    /// Budget-tracked [`Self::join`].
    pub fn join_budgeted(
        left: Self,
        key: K,
        val: V,
        right: Self,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        Self::join_by_budgeted(left, &StdOrd, key, val, right, budget)
    }

    /// Joins two owned trees `left` and `right` after verifying `keys(left) < keys(right)`.
    pub fn join2(left: Self, right: Self) -> Result<Self, PamError> {
        Self::join2_by(left, &StdOrd, right)
    }

    /// Budget-tracked [`Self::join2`].
    pub fn join2_budgeted(
        left: Self,
        right: Self,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PamError> {
        Self::join2_by_budgeted(left, &StdOrd, right, budget)
    }

    /// Splits this tree around `key` under [`Ord`].
    pub fn split(self, key: &K) -> Result<(Self, Option<V>, Self), PamError> {
        self.split_by(&StdOrd, key)
    }

    /// Inserts or updates `(key, val)` under [`Ord`], reusing unique (`rc == 1`) nodes in place.
    pub fn insert(self, key: K, val: V) -> Result<Self, PamError> {
        self.insert_by(&StdOrd, key, val)
    }

    /// Budget-tracked [`Self::insert`].
    pub fn insert_budgeted(self, key: K, val: V, budget: &mut PamBudget) -> Result<Self, PamError> {
        self.insert_by_budgeted(&StdOrd, key, val, &mut Some(budget))
    }

    /// Removes `key` under [`Ord`], returning `(new_tree, Option<removed_val>)`.
    pub fn remove(self, key: &K) -> Result<(Self, Option<V>), PamError> {
        self.remove_by(&StdOrd, key)
    }

    /// Budget-tracked [`Self::remove`].
    pub fn remove_budgeted(
        self,
        key: &K,
        budget: &mut PamBudget,
    ) -> Result<(Self, Option<V>), PamError> {
        self.remove_by_budgeted(&StdOrd, key, &mut Some(budget))
    }

    /// Extracts the persistent sub-tree over `[lo, hi]` under [`Ord`] in `O(log n)`.
    pub fn range(&self, lo: &K, hi: &K) -> Result<Self, PamError> {
        self.range_by(&StdOrd, lo, hi)
    }
}
