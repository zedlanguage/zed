//! Public `O(log n)` persistent range-slice views (`take`, `drop_prefix`,
//! `split_at`, `range_slice`) and zero-allocation `O(log n)` rank-range monoid
//! summaries for [`Seq`].

use crate::pam_monoid::AugMonoid;
use crate::pam_node::{OptNode, PamBody, node_ref, node_size, node_summary_ref, release_opt};
use crate::pam_types::PamBudget;
use crate::seq::Seq;
use crate::seq_order::SeqError;
use crate::seq_slice::{
    drop_borrowed_raw, drop_owned_raw, split_at_rank_borrowed_raw, split_at_rank_owned_raw,
    take_borrowed_raw, take_owned_raw,
};

#[inline]
fn entry_with_right<V, M: AugMonoid<(), V>>(n: &PamBody<(), V, M>) -> M::Summary {
    let mid = M::from_entry(&(), &n.val);
    match node_summary_ref(n.right) {
        Some(r) => M::combine(&mid, r),
        None => mid,
    }
}

#[inline]
fn left_with_entry<V, M: AugMonoid<(), V>>(n: &PamBody<(), V, M>) -> M::Summary {
    let mid = M::from_entry(&(), &n.val);
    match node_summary_ref(n.left) {
        Some(l) => M::combine(l, &mid),
        None => mid,
    }
}

fn suffix_from_rank<V, M: AugMonoid<(), V>>(
    mut cur: OptNode<(), V, M>,
    mut lo_rel: u64,
) -> Option<M::Summary> {
    let mut acc: Option<M::Summary> = None;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        if lo_rel == 0 {
            acc = Some(match acc {
                Some(prev) => M::combine(&n.summary, &prev),
                None => n.summary.clone(),
            });
            break;
        }
        let ls = node_size(n.left);
        if lo_rel > ls {
            lo_rel -= ls + 1;
            cur = n.right;
        } else {
            let piece = entry_with_right(n);
            acc = Some(match acc {
                Some(prev) => M::combine(&piece, &prev),
                None => piece,
            });
            if lo_rel == ls {
                break;
            }
            cur = n.left;
        }
    }
    acc
}

fn prefix_to_rank<V, M: AugMonoid<(), V>>(
    mut cur: OptNode<(), V, M>,
    mut hi_rel: u64,
) -> Option<M::Summary> {
    let mut acc: Option<M::Summary> = None;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        if hi_rel + 1 >= n.size {
            acc = Some(match acc {
                Some(prev) => M::combine(&prev, &n.summary),
                None => n.summary.clone(),
            });
            break;
        }
        let ls = node_size(n.left);
        if hi_rel < ls {
            cur = n.left;
        } else {
            let piece = left_with_entry(n);
            acc = Some(match acc {
                Some(prev) => M::combine(&prev, &piece),
                None => piece,
            });
            if hi_rel == ls {
                break;
            }
            hi_rel -= ls + 1;
            cur = n.right;
        }
    }
    acc
}

/// Computes the exact left-to-right associative monoid summary over half-open
/// rank range `[lo, hi)` in `O(log n)` time and zero heap allocations.
fn range_summary_rank_raw<V, M: AugMonoid<(), V>>(
    root: OptNode<(), V, M>,
    lo: u64,
    hi: u64,
) -> M::Summary {
    let Some(first) = root else {
        return M::identity();
    };
    let total = node_ref(first).size;
    let end = hi.min(total);
    if lo >= end {
        return M::identity();
    }
    if lo == 0 && end == total {
        return node_ref(first).summary.clone();
    }
    let mut lo_rel = lo;
    let mut hi_rel = end - 1;
    let mut cur = Some(first);
    let mut lca = first;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let ls = node_size(n.left);
        if hi_rel < ls {
            cur = n.left;
        } else if lo_rel > ls {
            lo_rel -= ls + 1;
            hi_rel -= ls + 1;
            cur = n.right;
        } else {
            lca = ptr;
            break;
        }
    }
    let n = node_ref(lca);
    let ls = node_size(n.left);
    let left_acc = if lo_rel < ls {
        suffix_from_rank(n.left, lo_rel)
    } else {
        None
    };
    let mid = M::from_entry(&(), &n.val);
    let right_acc = if hi_rel > ls {
        prefix_to_rank(n.right, hi_rel - (ls + 1))
    } else {
        None
    };
    let with_left = match left_acc {
        Some(l) => M::combine(&l, &mid),
        None => mid,
    };
    match right_acc {
        Some(r) => M::combine(&with_left, &r),
        None => with_left,
    }
}

impl<V, M: AugMonoid<(), V>> Seq<V, M> {
    /// Computes the exact associative monoid summary over half-open rank range
    /// `[lo, hi)` in `O(log n)` time and **zero heap allocations**.
    #[must_use]
    pub fn range_summary(&self, lo: u64, hi: u64) -> M::Summary {
        range_summary_rank_raw(self.tree.root, lo, hi)
    }
}

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Returns a persistent prefix view `self[0..min(count, len)]` in `O(log n)`
    /// time with structural sharing, preserving `self.order()`.
    pub fn take(&self, count: u64) -> Result<Self, SeqError> {
        self.take_budgeted(count, &mut None)
    }

    /// Budget-tracked [`Self::take`].
    pub fn take_budgeted(
        &self,
        count: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let root = take_borrowed_raw(self.tree.root, count, budget)?;
        Ok(Self::from_raw(root, self.order.after_slice()))
    }

    /// Consuming `take` in `O(log n)` with Perceus `rc == 1` spine reuse.
    pub fn into_take(self, count: u64) -> Result<Self, SeqError> {
        self.into_take_budgeted(count, &mut None)
    }

    /// Budget-tracked [`Self::into_take`].
    pub fn into_take_budgeted(
        self,
        count: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let (root, order) = self.into_raw();
        let out = take_owned_raw(root, count, budget)?;
        Ok(Self::from_raw(out, order.after_slice()))
    }

    /// Returns a persistent suffix view `self[min(count, len)..len]` in
    /// `O(log n)` time with structural sharing, preserving `self.order()`.
    pub fn drop_prefix(&self, count: u64) -> Result<Self, SeqError> {
        self.drop_prefix_budgeted(count, &mut None)
    }

    /// Budget-tracked [`Self::drop_prefix`].
    pub fn drop_prefix_budgeted(
        &self,
        count: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let root = drop_borrowed_raw(self.tree.root, count, budget)?;
        Ok(Self::from_raw(root, self.order.after_slice()))
    }

    /// Consuming `drop_prefix` in `O(log n)` with Perceus `rc == 1` spine reuse.
    pub fn into_drop_prefix(self, count: u64) -> Result<Self, SeqError> {
        self.into_drop_prefix_budgeted(count, &mut None)
    }

    /// Budget-tracked [`Self::into_drop_prefix`].
    pub fn into_drop_prefix_budgeted(
        self,
        count: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let (root, order) = self.into_raw();
        let out = drop_owned_raw(root, count, budget)?;
        Ok(Self::from_raw(out, order.after_slice()))
    }

    /// Splits a borrowed sequence at `rank` into `(self[0..rank], self[rank..])`
    /// in `O(log n)` time, preserving `self.order()` on both halves.
    pub fn split_at(&self, rank: u64) -> Result<(Self, Self), SeqError> {
        self.split_at_budgeted(rank, &mut None)
    }

    /// Budget-tracked [`Self::split_at`].
    pub fn split_at_budgeted(
        &self,
        rank: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, Self), SeqError> {
        let (l, r) = split_at_rank_borrowed_raw(self.tree.root, rank, budget)?;
        let tag = self.order.after_slice();
        Ok((Self::from_raw(l, tag), Self::from_raw(r, tag)))
    }

    /// Consuming `split_at` in `O(log n)` with Perceus `rc == 1` reuse.
    pub fn into_split_at(self, rank: u64) -> Result<(Self, Self), SeqError> {
        self.into_split_at_budgeted(rank, &mut None)
    }

    /// Budget-tracked [`Self::into_split_at`].
    pub fn into_split_at_budgeted(
        self,
        rank: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<(Self, Self), SeqError> {
        let (root, order) = self.into_raw();
        let (l, r) = split_at_rank_owned_raw(root, rank, budget)?;
        let tag = order.after_slice();
        Ok((Self::from_raw(l, tag), Self::from_raw(r, tag)))
    }

    /// Returns a persistent range-slice view `self[lo..hi]` (half-open, clamped
    /// to `[0, len]`) in `O(log n)` time with structural sharing (zero full-copy).
    pub fn range_slice(&self, lo: u64, hi: u64) -> Result<Self, SeqError> {
        self.range_slice_budgeted(lo, hi, &mut None)
    }

    /// Budget-tracked [`Self::range_slice`].
    pub fn range_slice_budgeted(
        &self,
        lo: u64,
        hi: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let total = self.len();
        let end = hi.min(total);
        if lo >= end {
            return Ok(Self::new_with_order(self.order.after_slice()));
        }
        if lo == 0 && end == total {
            return self.share();
        }
        let prefix = self.take_budgeted(end, budget)?;
        prefix.into_drop_prefix_budgeted(lo, budget)
    }

    /// Consuming `range_slice` in `O(log n)` with Perceus `rc == 1` spine reuse.
    pub fn into_range_slice(self, lo: u64, hi: u64) -> Result<Self, SeqError> {
        self.into_range_slice_budgeted(lo, hi, &mut None)
    }

    /// Budget-tracked [`Self::into_range_slice`].
    pub fn into_range_slice_budgeted(
        self,
        lo: u64,
        hi: u64,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let total = self.len();
        let end = hi.min(total);
        let tag = self.order.after_slice();
        if lo >= end {
            let (root, _) = self.into_raw();
            release_opt(root, budget);
            return Ok(Self::new_with_order(tag));
        }
        if lo == 0 && end == total {
            return Ok(self);
        }
        let prefix = self.into_take_budgeted(end, budget)?;
        prefix.into_drop_prefix_budgeted(lo, budget)
    }
}
