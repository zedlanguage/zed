//! Iterative binary-decomposition segment forest (`CanonForest`) backing
//! [`crate::ZFloatTree`] for `O(log n)` bit-identical canonical-tree and
//! Neumaier compensated `f64` reductions (`design/03-03 §3.4` + `design/03-05 §5.3`).

#![forbid(unsafe_code)]

use crate::par_fold::{F64ReduceOp, NeumaierPair};
use crate::zset::CanonF64;

/// Sentinel child index identifying a leaf node inside [`CanonForest::arena`].
const LEAF_SENTINEL: usize = usize::MAX;

#[derive(Clone, Copy, Debug)]
pub(crate) struct SegSummary {
    add: f64,
    mul: f64,
    min: f64,
    max: f64,
    neumaier: NeumaierPair,
}

impl SegSummary {
    #[inline]
    pub(crate) fn from_canon(val: CanonF64) -> Self {
        let x = val.to_f64();
        Self {
            add: x,
            mul: x,
            min: x,
            max: x,
            neumaier: NeumaierPair::from_f64(x),
        }
    }

    #[inline]
    pub(crate) fn combine(left: Self, right: Self) -> Self {
        Self {
            add: F64ReduceOp::Add.apply(left.add, right.add),
            mul: F64ReduceOp::Mul.apply(left.mul, right.mul),
            min: F64ReduceOp::Min.apply(left.min, right.min),
            max: F64ReduceOp::Max.apply(left.max, right.max),
            neumaier: left.neumaier.combine(right.neumaier),
        }
    }

    #[inline]
    pub(crate) const fn reduce_op(self, op: F64ReduceOp) -> f64 {
        match op {
            F64ReduceOp::Add => self.add,
            F64ReduceOp::Mul => self.mul,
            F64ReduceOp::Min => self.min,
            F64ReduceOp::Max => self.max,
        }
    }

    #[inline]
    pub(crate) fn finish_compensated(self) -> f64 {
        self.neumaier.finish()
    }
}

#[derive(Clone, Copy, Debug)]
struct CanonNode {
    summary: SegSummary,
    left: usize,
    right: usize,
}

impl CanonNode {
    #[inline]
    const fn leaf(summary: SegSummary) -> Self {
        Self {
            summary,
            left: LEAF_SENTINEL,
            right: LEAF_SENTINEL,
        }
    }

    #[inline]
    const fn branch(summary: SegSummary, left: usize, right: usize) -> Self {
        Self {
            summary,
            left,
            right,
        }
    }
}

/// Iterative power-of-two forest matching `reduce_tree(x[0..n])`
/// with `O(log n)` worst-case rank updates, tail appends, and tail pops.
///
/// Invariant: bit `h` of `self.len` is `1` iff `self.roots[h]` holds a live
/// complete binary tree of height `h` (`2^h` leaves).
#[derive(Clone, Debug)]
pub(crate) struct CanonForest {
    len: usize,
    roots: [usize; 64],
    arena: Vec<CanonNode>,
    free_list: Vec<usize>,
}

impl CanonForest {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            len: 0,
            roots: [0; 64],
            arena: Vec::new(),
            free_list: Vec::new(),
        }
    }

    #[inline]
    pub(crate) const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn alloc_node(&mut self, node: CanonNode) -> usize {
        if let Some(idx) = self.free_list.pop() {
            self.arena[idx] = node;
            idx
        } else {
            let idx = self.arena.len();
            self.arena.push(node);
            idx
        }
    }

    pub(crate) fn push_tail(&mut self, val: CanonF64) {
        let mut cur = self.alloc_node(CanonNode::leaf(SegSummary::from_canon(val)));
        let mut h = 0usize;
        while ((self.len >> h) & 1) != 0 {
            let left_idx = self.roots[h];
            let summary =
                SegSummary::combine(self.arena[left_idx].summary, self.arena[cur].summary);
            cur = self.alloc_node(CanonNode::branch(summary, left_idx, cur));
            h += 1;
        }
        self.roots[h] = cur;
        self.len += 1;
    }

    pub(crate) fn pop_tail(&mut self) {
        let low = self.len.trailing_zeros() as usize;
        let mut cur = self.roots[low];
        for h in (0..low).rev() {
            let node = self.arena[cur];
            self.free_list.push(cur);
            self.roots[h] = node.left;
            cur = node.right;
        }
        self.free_list.push(cur);
        self.len -= 1;
    }

    pub(crate) fn update_rank(&mut self, rank: usize, val: CanonF64) {
        let h = (usize::BITS - 1 - (rank ^ self.len).leading_zeros()) as usize;
        let mut cur = self.roots[h];
        let offset = rank & ((1usize << h) - 1);
        let mut path = [0usize; 64];
        for (step, slot) in path.iter_mut().enumerate().take(h) {
            *slot = cur;
            let bit = (offset >> (h - 1 - step)) & 1;
            let node = self.arena[cur];
            cur = if bit == 0 { node.left } else { node.right };
        }
        self.arena[cur].summary = SegSummary::from_canon(val);
        for &idx in path[..h].iter().rev() {
            let node = self.arena[idx];
            self.arena[idx].summary = SegSummary::combine(
                self.arena[node.left].summary,
                self.arena[node.right].summary,
            );
        }
    }

    /// Computes the number of complete power-of-two prefix leaves strictly below
    /// `min_rank` that will be preserved by [`Self::truncate_before`] without
    /// mutating the forest.
    pub(crate) fn kept_prefix_len(&self, min_rank: usize) -> usize {
        let mut kept = 0usize;
        let mut mask = self.len;
        while mask != 0 {
            let h = (usize::BITS - 1 - mask.leading_zeros()) as usize;
            mask &= !(1usize << h);
            let span = 1usize << h;
            if kept + span <= min_rank {
                kept += span;
            } else {
                break;
            }
        }
        kept
    }

    pub(crate) fn truncate_before(&mut self, min_rank: usize) -> usize {
        let mut kept = 0usize;
        let mut truncating = false;
        let mut mask = self.len;
        while mask != 0 {
            let h = (usize::BITS - 1 - mask.leading_zeros()) as usize;
            mask &= !(1usize << h);
            let span = 1usize << h;
            if !truncating && kept + span <= min_rank {
                kept += span;
            } else {
                truncating = true;
                self.free_subtree(self.roots[h]);
            }
        }
        self.len = kept;
        kept
    }

    fn free_subtree(&mut self, root: usize) {
        let mut scan = self.free_list.len();
        self.free_list.push(root);
        while scan < self.free_list.len() {
            let idx = self.free_list[scan];
            scan += 1;
            let node = self.arena[idx];
            if node.left != LEAF_SENTINEL {
                self.free_list.push(node.left);
                self.free_list.push(node.right);
            }
        }
    }

    pub(crate) fn query_summary(&self) -> Option<SegSummary> {
        if self.len == 0 {
            return None;
        }
        let mut mask = self.len;
        let low = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let mut acc = self.arena[self.roots[low]].summary;
        while mask != 0 {
            let h = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            acc = SegSummary::combine(self.arena[self.roots[h]].summary, acc);
        }
        Some(acc)
    }
}
