//! Linear-emission `O(nl + nr log nr + K)` / pruned `O(nr log nl + nr log nr + K)`
//! left-major interval overlap sweep with `BinaryHeap` expiry and intrusive
//! doubly-linked list iteration (zero output comparison sorting, 100% safe Rust).

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::pam_node::{node_ref, node_summary_ref};

use super::{
    IntervalKey, IntervalTree, MaxEnd, OverlapKind, OverlapMatch, is_nonempty_interval,
    make_overlap_match,
};

const LIST_NONE: usize = usize::MAX;

#[inline]
fn endpoint_overlaps<K: Ord>(lo: &K, hi: &K, kind: OverlapKind) -> bool {
    match kind {
        OverlapKind::Closed => lo <= hi,
        OverlapKind::HalfOpen => lo < hi,
    }
}

/// Active right-side sweep state using an intrusive doubly-linked list for
/// exact ascending `right_key` iteration plus a min-heap for `O(log m)` expiry.
struct ActiveRightSweep<'a, K, V2> {
    items: Vec<(&'a IntervalKey<K>, &'a V2)>,
    prefix_max_hi: Vec<&'a K>,
    prev: Vec<usize>,
    next: Vec<usize>,
    head: usize,
    tail: usize,
    cursor: usize,
    expiry: BinaryHeap<Reverse<(&'a K, usize)>>,
    kind: OverlapKind,
}

impl<'a, K: Ord + Clone, V2: Clone> ActiveRightSweep<'a, K, V2> {
    fn new(right: &'a IntervalTree<K, V2>, kind: OverlapKind) -> Self {
        let items: Vec<_> = right
            .iter()
            .filter(|(rk, _)| is_nonempty_interval(&rk.lo, &rk.hi, kind))
            .collect();
        let mut prefix_max_hi = Vec::with_capacity(items.len());
        let mut cur_max: Option<&'a K> = None;
        for &(rk, _) in &items {
            let next_max = match cur_max {
                Some(prev_hi) if prev_hi >= &rk.hi => prev_hi,
                _ => &rk.hi,
            };
            cur_max = Some(next_max);
            prefix_max_hi.push(next_max);
        }
        let m = items.len();
        Self {
            items,
            prefix_max_hi,
            prev: vec![LIST_NONE; m],
            next: vec![LIST_NONE; m],
            head: LIST_NONE,
            tail: LIST_NONE,
            cursor: 0,
            expiry: BinaryHeap::new(),
            kind,
        }
    }

    fn subtree_can_overlap(&self, sub_max_hi: &K, lo_bound: Option<&K>) -> bool {
        let hi_idx = self
            .items
            .partition_point(|(rk, _)| endpoint_overlaps(&rk.lo, sub_max_hi, self.kind));
        if hi_idx == 0 {
            return false;
        }
        lo_bound.is_none_or(|lb| endpoint_overlaps(lb, self.prefix_max_hi[hi_idx - 1], self.kind))
    }

    fn push_back(&mut self, idx: usize) {
        self.prev[idx] = self.tail;
        self.next[idx] = LIST_NONE;
        if self.tail != LIST_NONE {
            self.next[self.tail] = idx;
        } else {
            self.head = idx;
        }
        self.tail = idx;
    }

    fn unlink(&mut self, idx: usize) {
        let p = self.prev[idx];
        let n = self.next[idx];
        if p != LIST_NONE {
            self.next[p] = n;
        } else {
            self.head = n;
        }
        if n != LIST_NONE {
            self.prev[n] = p;
        } else {
            self.tail = p;
        }
    }

    fn emit_for_left<V1: Clone>(
        &mut self,
        lk: &IntervalKey<K>,
        lv: &V1,
        out: &mut Vec<OverlapMatch<K, V1, V2>>,
    ) {
        while self.cursor < self.items.len() && self.items[self.cursor].0.lo <= lk.lo {
            let idx = self.cursor;
            self.cursor += 1;
            let rk = self.items[idx].0;
            if endpoint_overlaps(&lk.lo, &rk.hi, self.kind) {
                self.push_back(idx);
                self.expiry.push(Reverse((&rk.hi, idx)));
            }
        }
        while let Some(&Reverse((hi, idx))) = self.expiry.peek() {
            if endpoint_overlaps(&lk.lo, hi, self.kind) {
                break;
            }
            let _ = self.expiry.pop();
            self.unlink(idx);
        }
        let mut cur = self.head;
        while cur != LIST_NONE {
            let (rk, rv) = self.items[cur];
            out.push(make_overlap_match(lk, lv, rk, rv));
            cur = self.next[cur];
        }
        for &(rk, rv) in &self.items[self.cursor..] {
            if !endpoint_overlaps(&rk.lo, &lk.hi, self.kind) {
                break;
            }
            out.push(make_overlap_match(lk, lv, rk, rv));
        }
    }
}

/// Linear-emission left-major sweep emitting directly in canonical `(left_key, right_key)`
/// order without sorting output pairs (`O(nl + nr log nr + K)` or pruned `O(nr log nl + nr log nr + K)`).
pub(super) fn sweep_overlap_join<K, V1, V2>(
    left: &IntervalTree<K, V1>,
    right: &IntervalTree<K, V2>,
    kind: OverlapKind,
    prune_left: bool,
) -> Vec<OverlapMatch<K, V1, V2>>
where
    K: Ord + Clone,
    V1: Clone,
    V2: Clone,
{
    let mut sweep = ActiveRightSweep::new(right, kind);
    if sweep.items.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    if !prune_left {
        for (lk, lv) in left.iter() {
            if is_nonempty_interval(&lk.lo, &lk.hi, kind) {
                sweep.emit_for_left(lk, lv, &mut out);
            }
        }
        return out;
    }
    let Some(root) = left.root else {
        return out;
    };
    let mut stack: Vec<(_, Option<&K>, bool)> = vec![(root, None, false)];
    while let Some((ptr, lo_bound, emit_self)) = stack.pop() {
        let n = node_ref(ptr);
        if emit_self {
            if is_nonempty_interval(&n.key.lo, &n.key.hi, kind) {
                sweep.emit_for_left(&n.key, &n.val, &mut out);
            }
            continue;
        }
        let Some(Some(sub_max_hi)) = node_summary_ref::<IntervalKey<K>, V1, MaxEnd<K>>(Some(ptr))
        else {
            continue;
        };
        if !sweep.subtree_can_overlap(sub_max_hi, lo_bound) {
            continue;
        }
        if let Some(r) = n.right {
            stack.push((r, Some(&n.key.lo), false));
        }
        stack.push((ptr, lo_bound, true));
        if let Some(l) = n.left {
            stack.push((l, lo_bound, false));
        }
    }
    out
}
