//! Persistent order-aware sequence (`Seq`) backed by `WB(3, 2)` PAM trees.
//!
//! `Seq<V, M>` wraps `PamTree<(), V, M>` (zero-sized key) with an exact
//! [`OrderTag`] proof lattice, inheriting:
//! - Exact `WB(3, 2)` balance, `O(log n)` indexing (`nth`), and arbitrary
//!   associative [`AugMonoid`] summaries,
//! - `O(log n)` persistent structural-sharing slicing (`take`, `drop_prefix`,
//!   `split_at`, `range_slice`, `slice_by_bounds`, `slice_by_key_bounds`) and
//!   zero-allocation `O(log n)` `range_summary`,
//! - Sort-pruning execution (`O(1)` zero-copy no-op when proven compatible,
//!   `O(n)` Perceus-reusing reversal when strictly opposite, `O(n)` stable
//!   run-preserving reversal when non-strict opposite, and iterative bottom-up
//!   natural-run stable merge sort otherwise),
//! - Stable-key `chunk_by` / `into_chunk_by` in `O(r log(n/r + 1)) <= O(n)`
//!   with exact source-rank tracking and Perceus `rc == 1` subtree reuse,
//! - Iterative `O(1)`-stack deallocation and traversal (zero native recursion).

use crate::pam::PamTree;
use crate::pam_monoid::{AugMonoid, SizeOnly};
use crate::pam_node::{OptNode, node_ref, node_val_ref};
use crate::pam_scan::from_sorted_raw;
use crate::pam_types::{PamBudget, PamOrder, StdOrd};

pub use crate::seq_chunk::SeqChunk;
use crate::seq_iter::verify_seq_invariants;
pub use crate::seq_iter::{SeqIter, SeqRevIter};
pub use crate::seq_order::{OrderTag, SeqError, SortStrategy, decide_sort_strategy};

/// Persistent order-aware sequence backed by a weight-balanced `WB(3, 2)` PAM tree.
pub struct Seq<V, M: AugMonoid<(), V> = SizeOnly> {
    pub(crate) tree: PamTree<(), V, M>,
    pub(crate) order: OrderTag,
}

impl<V, M: AugMonoid<(), V>> Default for Seq<V, M> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<V, M: AugMonoid<(), V>> Seq<V, M> {
    #[inline]
    pub(crate) const fn from_raw(root: OptNode<(), V, M>, order: OrderTag) -> Self {
        Self {
            tree: PamTree::from_raw(root),
            order,
        }
    }

    #[inline]
    pub(crate) fn into_raw(self) -> (OptNode<(), V, M>, OrderTag) {
        (self.tree.into_raw(), self.order)
    }

    /// Creates an empty sequence with [`OrderTag::Unordered`] and zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self::new_with_order(OrderTag::Unordered)
    }

    /// Creates an empty sequence carrying `order` with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new_with_order(order: OrderTag) -> Self {
        Self {
            tree: PamTree::new(),
            order,
        }
    }

    /// Allocates a single-element sequence tagged [`OrderTag::Unordered`].
    pub fn singleton(val: V) -> Result<Self, SeqError> {
        Self::singleton_budgeted(val, OrderTag::Unordered, &mut None)
    }

    /// Allocates a single-element sequence carrying `order`.
    pub fn singleton_with_order(val: V, order: OrderTag) -> Result<Self, SeqError> {
        Self::singleton_budgeted(val, order, &mut None)
    }

    /// Budget-tracked single-element sequence constructor.
    pub fn singleton_budgeted(
        val: V,
        order: OrderTag,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let tree = PamTree::singleton_budgeted((), val, budget)?;
        Ok(Self { tree, order })
    }

    /// Builds a balanced `WB(3, 2)` sequence from `values` in `O(n)` time,
    /// tagged [`OrderTag::Unordered`].
    pub fn from_vec(values: Vec<V>) -> Result<Self, SeqError> {
        Self::from_vec_budgeted(values, &mut None)
    }

    /// Budget-tracked [`Self::from_vec`].
    pub fn from_vec_budgeted(
        values: Vec<V>,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        Self::from_vec_with_trusted_order_budgeted(values, OrderTag::Unordered, budget)
    }

    /// Builds a balanced `WB(3, 2)` sequence from `values` in `O(n)` time,
    /// attaching a statically proven `order` tag without re-checking elements.
    pub fn from_vec_with_trusted_order(values: Vec<V>, order: OrderTag) -> Result<Self, SeqError> {
        Self::from_vec_with_trusted_order_budgeted(values, order, &mut None)
    }

    /// Budget-tracked [`Self::from_vec_with_trusted_order`].
    pub fn from_vec_with_trusted_order_budgeted(
        values: Vec<V>,
        order: OrderTag,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        Self::from_iter_with_trusted_order_budgeted(values, order, budget)
    }

    /// Builds a balanced `WB(3, 2)` sequence from an exact-size iterator in
    /// `O(n)` time with a statically proven `order` tag.
    pub fn from_iter_with_trusted_order_budgeted<I>(
        values: I,
        order: OrderTag,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError>
    where
        I: IntoIterator<Item = V>,
        I::IntoIter: ExactSizeIterator,
    {
        let mut iter = values.into_iter().map(|v| ((), v));
        let root = from_sorted_raw(&mut iter, budget)?;
        Ok(Self::from_raw(root, order))
    }

    /// Builds a sequence in `O(n)` time after verifying that all adjacent
    /// elements satisfy `order` under `ord`.
    pub fn from_vec_checked_by<O: PamOrder<V>>(
        values: Vec<V>,
        order: OrderTag,
        ord: &O,
    ) -> Result<Self, SeqError> {
        Self::from_vec_checked_by_budgeted(values, order, ord, &mut None)
    }

    /// Budget-tracked [`Self::from_vec_checked_by`].
    pub fn from_vec_checked_by_budgeted<O: PamOrder<V>>(
        values: Vec<V>,
        order: OrderTag,
        ord: &O,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        if order.is_ordered() {
            for idx in 1..values.len() {
                let cmp = ord.cmp_keys(&values[idx - 1], &values[idx])?;
                if !order.satisfies_pair(cmp) {
                    return Err(SeqError::OrderViolation {
                        order,
                        rank: idx as u64,
                    });
                }
            }
        }
        Self::from_vec_with_trusted_order_budgeted(values, order, budget)
    }

    /// Creates an `O(1)` persistent snapshot sharing the underlying tree root
    /// and order tag.
    pub fn share(&self) -> Result<Self, SeqError> {
        Ok(Self {
            tree: self.tree.share()?,
            order: self.order,
        })
    }

    /// Iteratively releases this sequence while accounting frees against `budget`.
    pub fn drop_budgeted(self, budget: &mut PamBudget) {
        self.tree.drop_budgeted(budget);
    }

    /// Returns the number of elements in `O(1)`.
    #[inline]
    #[must_use]
    pub fn len(&self) -> u64 {
        self.tree.len()
    }

    /// Returns `true` iff this sequence contains zero elements.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.tree.is_empty()
    }

    /// Returns the proven [`OrderTag`] carried by this sequence.
    #[inline]
    #[must_use]
    pub const fn order(&self) -> OrderTag {
        self.order
    }

    /// Returns the total associative [`AugMonoid`] summary in `O(1)`.
    #[inline]
    #[must_use]
    pub fn summary(&self) -> M::Summary {
        self.tree.summary()
    }

    /// Returns `true` iff the sequence is empty or its root node has `rc == 1`.
    #[inline]
    #[must_use]
    pub fn is_unique(&self) -> bool {
        self.tree.is_unique()
    }

    /// Returns the root node reference count (`0` when empty).
    #[inline]
    #[must_use]
    pub fn root_refcount(&self) -> u64 {
        self.tree.root_refcount()
    }

    /// Returns the element at 0-based `rank` in `O(log n)` time and zero allocs.
    pub fn nth(&self, rank: u64) -> Result<&V, SeqError> {
        let (_, val) = self.tree.nth(rank)?;
        Ok(val)
    }

    /// Returns the first element (rank `0`) in `O(log n)` time, or `None` if empty.
    #[must_use]
    pub fn first(&self) -> Option<&V> {
        let mut cur = self.tree.root?;
        while let Some(left) = node_ref(cur).left {
            cur = left;
        }
        Some(node_val_ref(cur))
    }

    /// Returns the last element (rank `len - 1`) in `O(log n)` time, or `None` if empty.
    #[must_use]
    pub fn last(&self) -> Option<&V> {
        let mut cur = self.tree.root?;
        while let Some(right) = node_ref(cur).right {
            cur = right;
        }
        Some(node_val_ref(cur))
    }

    /// Returns a zero-allocation iterative forward iterator over all elements.
    #[must_use]
    pub fn iter(&self) -> SeqIter<'_, V, M> {
        SeqIter::new(self.tree.iter(), self.len())
    }

    /// Returns a zero-allocation iterative reverse iterator over all elements.
    #[must_use]
    pub fn rev_iter(&self) -> SeqRevIter<'_, V, M> {
        SeqRevIter::new(self.tree.root, self.len())
    }

    /// Verifies in `O(n)` time and zero allocations that all adjacent elements
    /// satisfy `order` under `ord`.
    pub fn verify_order_by<O: PamOrder<V>>(
        &self,
        order: OrderTag,
        ord: &O,
    ) -> Result<(), SeqError> {
        if !order.is_ordered() {
            return Ok(());
        }
        let mut prev: Option<&V> = None;
        for (rank, val) in self.iter().enumerate() {
            if let Some(p) = prev {
                let cmp = ord.cmp_keys(p, val)?;
                if !order.satisfies_pair(cmp) {
                    return Err(SeqError::OrderViolation {
                        order,
                        rank: rank as u64,
                    });
                }
            }
            prev = Some(val);
        }
        Ok(())
    }

    /// Verifies `order` under `ord` and returns this sequence updated with `order`.
    pub fn with_verified_order_by<O: PamOrder<V>>(
        mut self,
        order: OrderTag,
        ord: &O,
    ) -> Result<Self, SeqError> {
        self.verify_order_by(order, ord)?;
        self.order = order;
        Ok(self)
    }

    /// Verifies all `WB(3, 2)` balance, subtree size, refcount, and monoid
    /// summary invariants iteratively across every node in the sequence.
    pub fn check_invariants(&self) -> Result<(), &'static str>
    where
        M::Summary: PartialEq,
    {
        verify_seq_invariants(self.tree.root)
    }

    /// Verifies both structural invariants and the carried [`OrderTag`] under `ord`.
    pub fn check_invariants_with_order<O: PamOrder<V>>(&self, ord: &O) -> Result<(), &'static str>
    where
        M::Summary: PartialEq,
    {
        self.check_invariants()?;
        self.verify_order_by(self.order, ord)
            .map_err(|_| "Seq carried OrderTag invariant violated")
    }
}

impl<V: Ord, M: AugMonoid<(), V>> Seq<V, M> {
    /// Builds a sequence in `O(n)` time after verifying `order` under [`Ord`].
    pub fn from_vec_checked(values: Vec<V>, order: OrderTag) -> Result<Self, SeqError> {
        Self::from_vec_checked_by(values, order, &StdOrd)
    }

    /// Verifies `order` under [`Ord`] in `O(n)` time and zero allocations.
    pub fn verify_order(&self, order: OrderTag) -> Result<(), SeqError> {
        self.verify_order_by(order, &StdOrd)
    }
}

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Materializes all elements into a freshly allocated `Vec<V>` in `O(n)`.
    #[must_use]
    pub fn to_vec(&self) -> Vec<V> {
        let mut out = Vec::with_capacity(usize::try_from(self.len()).unwrap_or(0));
        for v in self.iter() {
            out.push(v.clone());
        }
        out
    }
}

impl<V: PartialEq, M: AugMonoid<(), V>> PartialEq for Seq<V, M> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl<V: Eq, M: AugMonoid<(), V>> Eq for Seq<V, M> {}

impl<V: std::fmt::Debug, M: AugMonoid<(), V>> std::fmt::Debug for Seq<V, M> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Seq")
            .field("len", &self.len())
            .field("order", &self.order)
            .finish()
    }
}
