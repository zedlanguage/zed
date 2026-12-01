//! N-way Veldhuizen Leapfrog Join over persistent [`PamTree`] and sorted [`Seq`]
//! relations using zero-allocation `O(log d)` finger-search cursors (100% safe Rust).

use std::cmp::Ordering;
use std::marker::PhantomData;

use crate::pam::PamTree;
use crate::pam_monoid::{AugMonoid, SizeOnly};
use crate::pam_node::{NodePtr, OptNode, node_key_ref, node_ref, node_val_ref};
use crate::pam_scan::from_sorted_raw;
use crate::pam_types::{MAX_WB_DEPTH, PamBudget, PamError, PamOrder, StdOrd};
use crate::seq::Seq;
use crate::seq_order::{OrderTag, SeqError};

/// Zero-allocation iterative `WB(3, 2)` finger-search cursor over a [`PamTree`].
///
/// Maintains the exact ancestor spine on a fixed `[OptNode; MAX_WB_DEPTH]` array
/// so `next_entry()` runs in `O(1)` amortized and `seek_by(target)` gallops up
/// and descends to the least key `>= target` in `O(log d)` time.
pub struct PamCursor<'a, K, V, M: AugMonoid<K, V>> {
    stack: [OptNode<K, V, M>; MAX_WB_DEPTH],
    sp: usize,
    _marker: PhantomData<&'a PamTree<K, V, M>>,
}

impl<'a, K, V, M: AugMonoid<K, V>> PamCursor<'a, K, V, M> {
    /// Creates a cursor positioned at the minimum key of `tree`.
    #[must_use]
    pub fn new(tree: &'a PamTree<K, V, M>) -> Self {
        let mut cursor = Self {
            stack: [None; MAX_WB_DEPTH],
            sp: 0,
            _marker: PhantomData,
        };
        cursor.push_left_spine(tree.root);
        cursor
    }

    /// Returns `true` when the cursor has moved past the last entry.
    #[inline]
    #[must_use]
    pub const fn at_end(&self) -> bool {
        self.sp == 0
    }

    /// Returns the current `(&K, &V)` entry, or `None` when at end.
    #[inline]
    #[must_use]
    pub fn current(&self) -> Option<(&'a K, &'a V)> {
        self.peek_top()
            .map(|ptr| (node_key_ref(ptr), node_val_ref(ptr)))
    }

    /// Advances the cursor to the next strictly greater key in `O(1)` amortized.
    pub fn next_entry(&mut self) {
        if let Some(ptr) = self.pop_top() {
            self.push_left_spine(node_ref(ptr).right);
        }
    }

    /// Advances to the least entry with `key >= target` under `ord` in `O(log d)`
    /// finger-search time and zero heap allocations.
    pub fn seek_by<O: PamOrder<K>>(&mut self, ord: &O, target: &K) -> Result<(), PamError> {
        let Some((cur_k, _)) = self.current() else {
            return Ok(());
        };
        if ord.cmp_keys(cur_k, target)? != Ordering::Less {
            return Ok(());
        }
        // Gallop up the ancestor stack while top < target.
        let mut last_lt: Option<NodePtr<K, V, M>> = None;
        while let Some(top) = self.peek_top() {
            if ord.cmp_keys(node_key_ref(top), target)? == Ordering::Less {
                last_lt = Some(top);
                self.sp -= 1;
            } else {
                break;
            }
        }
        // Every remaining candidate `< old_top` and `>= target` lies in `last_lt.right`.
        let mut cur = last_lt.and_then(|p| node_ref(p).right);
        while let Some(ptr) = cur {
            let n = node_ref(ptr);
            match ord.cmp_keys(&n.key, target)? {
                Ordering::Less => cur = n.right,
                Ordering::Equal => {
                    self.stack[self.sp] = Some(ptr);
                    self.sp += 1;
                    break;
                }
                Ordering::Greater => {
                    self.stack[self.sp] = Some(ptr);
                    self.sp += 1;
                    cur = n.left;
                }
            }
        }
        Ok(())
    }

    #[inline]
    fn peek_top(&self) -> OptNode<K, V, M> {
        if self.sp == 0 {
            None
        } else {
            self.stack[self.sp - 1]
        }
    }

    #[inline]
    fn pop_top(&mut self) -> OptNode<K, V, M> {
        if self.sp == 0 {
            None
        } else {
            self.sp -= 1;
            self.stack[self.sp]
        }
    }

    #[inline]
    fn push_left_spine(&mut self, mut cur: OptNode<K, V, M>) {
        while let Some(ptr) = cur {
            self.stack[self.sp] = Some(ptr);
            self.sp += 1;
            cur = node_ref(ptr).left;
        }
    }
}

/// Zero-allocation iterative `WB(3, 2)` finger-search cursor over an ascending [`Seq`].
pub struct SeqCursor<'a, V, M: AugMonoid<(), V>> {
    stack: [OptNode<(), V, M>; MAX_WB_DEPTH],
    sp: usize,
    _marker: PhantomData<&'a Seq<V, M>>,
}

impl<'a, V, M: AugMonoid<(), V>> SeqCursor<'a, V, M> {
    /// Creates a cursor positioned at rank 0 of an ascending `seq`.
    ///
    /// Rejects unordered or descending sequences with [`SeqError::IncompatibleOrder`].
    pub fn new(seq: &'a Seq<V, M>) -> Result<Self, SeqError> {
        if seq.order().is_ascending() != Some(true) {
            return Err(SeqError::IncompatibleOrder {
                actual: seq.order(),
                expected: OrderTag::Ascending,
            });
        }
        let mut cursor = Self {
            stack: [None; MAX_WB_DEPTH],
            sp: 0,
            _marker: PhantomData,
        };
        cursor.push_left_spine(seq.tree.root);
        Ok(cursor)
    }

    /// Returns the current element reference, or `None` when at end.
    #[inline]
    #[must_use]
    pub fn current(&self) -> Option<&'a V> {
        self.peek_top().map(node_val_ref)
    }

    /// Advances to the next element in `O(1)` amortized.
    pub fn next_elem(&mut self) {
        if let Some(ptr) = self.pop_top() {
            self.push_left_spine(node_ref(ptr).right);
        }
    }

    /// Advances to the first element `>= target` under `ord` in `O(log d)` finger-search time.
    pub fn seek_by<O: PamOrder<V>>(&mut self, ord: &O, target: &V) -> Result<(), SeqError> {
        let Some(cur_v) = self.current() else {
            return Ok(());
        };
        if ord.cmp_keys(cur_v, target)? != Ordering::Less {
            return Ok(());
        }
        let mut last_lt: Option<NodePtr<(), V, M>> = None;
        while let Some(top) = self.peek_top() {
            if ord.cmp_keys(node_val_ref(top), target)? == Ordering::Less {
                last_lt = Some(top);
                self.sp -= 1;
            } else {
                break;
            }
        }
        let mut cur = last_lt.and_then(|p| node_ref(p).right);
        while let Some(ptr) = cur {
            let n = node_ref(ptr);
            match ord.cmp_keys(&n.val, target)? {
                Ordering::Less => cur = n.right,
                Ordering::Equal | Ordering::Greater => {
                    // For non-strict ascending Seq (duplicates), keep descending left on Equal
                    // so we land on the FIRST occurrence of `target`.
                    self.stack[self.sp] = Some(ptr);
                    self.sp += 1;
                    cur = n.left;
                }
            }
        }
        Ok(())
    }

    #[inline]
    fn peek_top(&self) -> OptNode<(), V, M> {
        if self.sp == 0 {
            None
        } else {
            self.stack[self.sp - 1]
        }
    }

    #[inline]
    fn pop_top(&mut self) -> OptNode<(), V, M> {
        if self.sp == 0 {
            None
        } else {
            self.sp -= 1;
            self.stack[self.sp]
        }
    }

    #[inline]
    fn push_left_spine(&mut self, mut cur: OptNode<(), V, M>) {
        while let Some(ptr) = cur {
            self.stack[self.sp] = Some(ptr);
            self.sp += 1;
            cur = node_ref(ptr).left;
        }
    }
}

/// N-way Veldhuizen Leapfrog Join intersecting `k` [`PamTree`] relations under `ord`.
///
/// Runs in `O(k · N_min · log(N_max / N_min + 1))` worst-case optimal time.
/// On every common key `key`, invokes `combine(key, vals)` with `vals[i]`
/// aligned to the original input order `relations[i]`.
pub fn leapfrog_join_pam_by_budgeted<K, V, M, VOut, MOut, O>(
    relations: &[&PamTree<K, V, M>],
    ord: &O,
    mut combine: impl FnMut(&K, &[&V]) -> VOut,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<K, VOut, MOut>, PamError>
where
    K: Clone,
    M: AugMonoid<K, V>,
    MOut: AugMonoid<K, VOut>,
    O: PamOrder<K>,
{
    let k = relations.len();
    if k == 0 || relations.iter().any(|r| r.is_empty()) {
        return Ok(PamTree::new());
    }
    let mut entries: Vec<(usize, PamCursor<'_, K, V, M>)> = relations
        .iter()
        .enumerate()
        .map(|(idx, rel)| (idx, PamCursor::new(rel)))
        .collect();
    sort_pam_cursors(&mut entries, ord)?;
    let mut vals_buf: Vec<&V> = Vec::with_capacity(k);
    let mut matched: Vec<(K, VOut)> = Vec::new();
    let mut p = 0usize;
    while let (Some((min_key, min_val)), Some((max_key, _))) =
        (entries[p].1.current(), entries[(p + k - 1) % k].1.current())
    {
        if ord.cmp_keys(min_key, max_key)? == Ordering::Equal {
            collect_aligned_pam_vals(&entries, k, min_val, &mut vals_buf);
            let out_v = combine(min_key, &vals_buf);
            matched.push((min_key.clone(), out_v));
            entries[p].1.next_entry();
        } else {
            entries[p].1.seek_by(ord, max_key)?;
        }
        p = (p + 1) % k;
    }
    let mut iter = matched.into_iter();
    from_sorted_raw(&mut iter, budget).map(PamTree::from_raw)
}

/// N-way Veldhuizen Leapfrog Join intersecting `k` [`PamTree`] relations under [`StdOrd`].
pub fn leapfrog_join_pam<K, V, M, VOut>(
    relations: &[&PamTree<K, V, M>],
    combine: impl FnMut(&K, &[&V]) -> VOut,
) -> Result<PamTree<K, VOut, SizeOnly>, PamError>
where
    K: Ord + Clone,
    M: AugMonoid<K, V>,
{
    leapfrog_join_pam_by_budgeted(relations, &StdOrd, combine, &mut None)
}

/// N-way Veldhuizen Leapfrog intersection over `k` ascending [`Seq`] relations under `ord`.
///
/// Emits each common element once (preserving strict ascending order) in
/// `O(k · N_min · log(N_max / N_min + 1))` time. Rejects unordered or descending
/// sequences with [`SeqError::IncompatibleOrder`].
pub fn leapfrog_intersect_seq_by_budgeted<V, M, O>(
    relations: &[&Seq<V, M>],
    ord: &O,
    budget: &mut Option<&mut PamBudget>,
) -> Result<Seq<V, SizeOnly>, SeqError>
where
    V: Clone,
    M: AugMonoid<(), V>,
    O: PamOrder<V>,
{
    let k = relations.len();
    let mut cursors: Vec<SeqCursor<'_, V, M>> = Vec::with_capacity(k);
    for rel in relations {
        cursors.push(SeqCursor::new(rel)?);
    }
    if k == 0 || relations.iter().any(|r| r.is_empty()) {
        return Ok(Seq::new_with_order(OrderTag::StrictlyAscending));
    }
    sort_seq_cursors(&mut cursors, ord)?;
    let mut matched: Vec<V> = Vec::new();
    let mut p = 0usize;
    while let (Some(min_val), Some(max_val)) =
        (cursors[p].current(), cursors[(p + k - 1) % k].current())
    {
        if ord.cmp_keys(min_val, max_val)? == Ordering::Equal {
            matched.push(min_val.clone());
            // Advance cursor `p` past any equal-key duplicates in this run.
            let hit = min_val;
            while let Some(cur) = cursors[p].current() {
                if ord.cmp_keys(cur, hit)? == Ordering::Equal {
                    cursors[p].next_elem();
                } else {
                    break;
                }
            }
        } else {
            cursors[p].seek_by(ord, max_val)?;
        }
        p = (p + 1) % k;
    }
    Seq::from_vec_with_trusted_order_budgeted(matched, OrderTag::StrictlyAscending, budget)
}

/// N-way Leapfrog intersection over `k` ascending [`Seq`] relations under [`StdOrd`].
pub fn leapfrog_intersect_seq<V, M>(relations: &[&Seq<V, M>]) -> Result<Seq<V, SizeOnly>, SeqError>
where
    V: Ord + Clone,
    M: AugMonoid<(), V>,
{
    leapfrog_intersect_seq_by_budgeted(relations, &StdOrd, &mut None)
}

fn collect_aligned_pam_vals<'a, K, V, M: AugMonoid<K, V>>(
    entries: &[(usize, PamCursor<'a, K, V, M>)],
    k: usize,
    fallback: &'a V,
    buf: &mut Vec<&'a V>,
) {
    buf.clear();
    buf.resize(k, fallback);
    for (orig_idx, cur) in entries {
        buf[*orig_idx] = cur.current().map_or(fallback, |(_, v)| v);
    }
}

/// Insertion-sorts `k` cursors by initial key (fallible comparator safe).
fn sort_pam_cursors<K, V, M: AugMonoid<K, V>, O: PamOrder<K>>(
    entries: &mut [(usize, PamCursor<'_, K, V, M>)],
    ord: &O,
) -> Result<(), PamError> {
    for i in 1..entries.len() {
        let mut j = i;
        while j > 0 {
            if let (Some((ka, _)), Some((kb, _))) =
                (entries[j - 1].1.current(), entries[j].1.current())
                && ord.cmp_keys(ka, kb)? == Ordering::Greater
            {
                entries.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
    Ok(())
}

fn sort_seq_cursors<V, M: AugMonoid<(), V>, O: PamOrder<V>>(
    cursors: &mut [SeqCursor<'_, V, M>],
    ord: &O,
) -> Result<(), SeqError> {
    for i in 1..cursors.len() {
        let mut j = i;
        while j > 0 {
            if let (Some(va), Some(vb)) = (cursors[j - 1].current(), cursors[j].current())
                && ord.cmp_keys(va, vb)? == Ordering::Greater
            {
                cursors.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
    Ok(())
}
