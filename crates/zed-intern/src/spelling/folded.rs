//! Flat-arena iterative AVL-ordered buckets for case-and-underscore folded keys.
//!
//! Each folded key `(folded_len, folded_hash)` maps to an AVL tree of [`SymId`]
//! nodes stored in a single flat `Vec<FoldNode>`, ordered strictly by
//! `(interner.resolve_or_empty(sym), sym)`.
//!
//! Complexity:
//! - [`FoldedIndex::insert`]: `O(L * log k)` worst case (`O(1)` when bucket size
//!   is 1, the common case), zero recursion, zero per-bucket heap allocations.
//! - [`FoldedIndex::iter_bucket`]: `O(log k)` start, `O(1)` amortized per yielded
//!   symbol in strictly ascending lexicographic order using a fixed stack cursor
//!   (zero heap allocation; AVL height for `<= 2^32` nodes is strictly `< 46`).

use std::cmp::Ordering;
use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;

use crate::interner::{StringInterner, SymId};
use crate::rolling::matches_folded;
use crate::spelling::{MatchKind, Suggestion};
use crate::sym_set::SymSet;

const NONE: u32 = u32::MAX;
const MAX_AVL_HEIGHT: usize = 48;

#[derive(Clone, Copy, Debug)]
struct FoldNode {
    sym: SymId,
    left: u32,
    right: u32,
    height: u8,
}

#[derive(Clone, Copy, Debug)]
struct FoldedHead {
    len: u32,
    hash: u64,
    root: u32,
    count: u32,
}

/// Folded-key bucket table keeping every bucket sorted in an iterative AVL tree.
#[derive(Clone, Debug, Default)]
pub(crate) struct FoldedIndex {
    buckets: HashTable<FoldedHead>,
    nodes: Vec<FoldNode>,
}

impl FoldedIndex {
    pub(crate) fn with_capacity(symbols: usize) -> Self {
        Self {
            buckets: HashTable::with_capacity(symbols),
            nodes: Vec::with_capacity(symbols),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.buckets.clear();
        self.nodes.clear();
    }

    /// Inserts `sym` into the AVL-ordered bucket for `(folded_len, folded_hash)`.
    pub(crate) fn insert(
        &mut self,
        interner: &StringInterner,
        folded_len: u32,
        folded_hash: u64,
        sym: SymId,
    ) {
        let h = hash_folded_key(folded_len, folded_hash);
        if let Some(entry) = self
            .buckets
            .find(h, |e| e.len == folded_len && e.hash == folded_hash)
            .copied()
        {
            let (new_root, inserted) = self.avl_insert(interner, entry.root, sym);
            if let Some(slot) = self
                .buckets
                .find_mut(h, |e| e.len == folded_len && e.hash == folded_hash)
            {
                slot.root = new_root;
                if inserted {
                    slot.count = slot.count.saturating_add(1);
                }
            }
        } else {
            let Ok(idx) = u32::try_from(self.nodes.len()) else {
                return;
            };
            if idx == NONE {
                return;
            }
            self.nodes.push(FoldNode {
                sym,
                left: NONE,
                right: NONE,
                height: 1,
            });
            self.buckets.insert_unique(
                h,
                FoldedHead {
                    len: folded_len,
                    hash: folded_hash,
                    root: idx,
                    count: 1,
                },
                |e| hash_folded_key(e.len, e.hash),
            );
        }
    }

    /// Returns `(bucket_count, in_order_iter)` for `(folded_len, folded_hash)`.
    pub(crate) fn lookup(
        &self,
        folded_len: u32,
        folded_hash: u64,
    ) -> Option<(u32, FoldedIter<'_>)> {
        let h = hash_folded_key(folded_len, folded_hash);
        let entry = self
            .buckets
            .find(h, |e| e.len == folded_len && e.hash == folded_hash)?;
        Some((entry.count, FoldedIter::new(&self.nodes, entry.root)))
    }

    fn avl_insert(&mut self, interner: &StringInterner, root: u32, sym: SymId) -> (u32, bool) {
        let new_text = interner.resolve_or_empty(sym);
        let mut path = [(0u32, false); MAX_AVL_HEIGHT];
        let mut depth = 0usize;
        let mut cur = root;

        while cur != NONE {
            let node = self.nodes[cur as usize];
            let cur_text = interner.resolve_or_empty(node.sym);
            match (new_text, sym).cmp(&(cur_text, node.sym)) {
                Ordering::Equal => return (root, false),
                Ordering::Less => {
                    if depth < MAX_AVL_HEIGHT {
                        path[depth] = (cur, false);
                        depth += 1;
                    }
                    cur = node.left;
                }
                Ordering::Greater => {
                    if depth < MAX_AVL_HEIGHT {
                        path[depth] = (cur, true);
                        depth += 1;
                    }
                    cur = node.right;
                }
            }
        }

        let Ok(new_idx) = u32::try_from(self.nodes.len()) else {
            return (root, false);
        };
        if new_idx == NONE {
            return (root, false);
        }
        self.nodes.push(FoldNode {
            sym,
            left: NONE,
            right: NONE,
            height: 1,
        });

        let mut child = new_idx;
        while depth > 0 {
            depth -= 1;
            let (parent, went_right) = path[depth];
            if went_right {
                self.nodes[parent as usize].right = child;
            } else {
                self.nodes[parent as usize].left = child;
            }
            child = self.rebalance(parent);
        }
        (child, true)
    }

    #[inline]
    fn height(&self, idx: u32) -> i8 {
        if idx == NONE {
            0
        } else {
            self.nodes[idx as usize].height as i8
        }
    }

    #[inline]
    fn update_height(&mut self, idx: u32) {
        let node = self.nodes[idx as usize];
        let hl = self.height(node.left);
        let hr = self.height(node.right);
        self.nodes[idx as usize].height = (hl.max(hr) + 1) as u8;
    }

    fn rotate_left(&mut self, x: u32) -> u32 {
        let y = self.nodes[x as usize].right;
        let t2 = self.nodes[y as usize].left;
        self.nodes[y as usize].left = x;
        self.nodes[x as usize].right = t2;
        self.update_height(x);
        self.update_height(y);
        y
    }

    fn rotate_right(&mut self, y: u32) -> u32 {
        let x = self.nodes[y as usize].left;
        let t2 = self.nodes[x as usize].right;
        self.nodes[x as usize].right = y;
        self.nodes[y as usize].left = t2;
        self.update_height(y);
        self.update_height(x);
        x
    }

    fn rebalance(&mut self, idx: u32) -> u32 {
        self.update_height(idx);
        let node = self.nodes[idx as usize];
        let bf = self.height(node.left) - self.height(node.right);
        if bf > 1 {
            let left = node.left;
            let lnode = self.nodes[left as usize];
            if self.height(lnode.left) < self.height(lnode.right) {
                self.nodes[idx as usize].left = self.rotate_left(left);
            }
            return self.rotate_right(idx);
        }
        if bf < -1 {
            let right = node.right;
            let rnode = self.nodes[right as usize];
            if self.height(rnode.right) < self.height(rnode.left) {
                self.nodes[idx as usize].right = self.rotate_right(right);
            }
            return self.rotate_left(idx);
        }
        idx
    }
}

/// Zero-allocation in-order cursor yielding [`SymId`]s in strictly ascending
/// `(interner.resolve_or_empty(sym), sym)` order.
pub(crate) struct FoldedIter<'a> {
    nodes: &'a [FoldNode],
    stack: [u32; MAX_AVL_HEIGHT],
    len: usize,
}

impl<'a> FoldedIter<'a> {
    fn new(nodes: &'a [FoldNode], root: u32) -> Self {
        let mut iter = Self {
            nodes,
            stack: [NONE; MAX_AVL_HEIGHT],
            len: 0,
        };
        iter.push_left_spine(root);
        iter
    }

    fn push_left_spine(&mut self, mut cur: u32) {
        while cur != NONE && self.len < MAX_AVL_HEIGHT {
            self.stack[self.len] = cur;
            self.len += 1;
            cur = self.nodes[cur as usize].left;
        }
    }
}

impl Iterator for FoldedIter<'_> {
    type Item = SymId;

    fn next(&mut self) -> Option<Self::Item> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let idx = self.stack[self.len];
        let node = self.nodes[idx as usize];
        self.push_left_spine(node.right);
        Some(node.sym)
    }
}

#[inline]
fn hash_folded_key(len: u32, hash: u64) -> u64 {
    FxBuildHasher.hash_one((len, hash))
}

#[expect(
    clippy::too_many_arguments,
    reason = "bounded merge of AVL-ordered folded bucket into already-ranked edit matches"
)]
pub(crate) fn merge_folded_bucket(
    folded: &FoldedIndex,
    indexed: &SymSet,
    folded_len: u32,
    folded_hash: u64,
    interner: &StringInterner,
    query: &str,
    visible: Option<&SymSet>,
    max_results: usize,
    edit_ranked: &mut Vec<Suggestion>,
) {
    let Some((bucket_count, iter)) = folded.lookup(folded_len, folded_hash) else {
        return;
    };

    // When a small `visible` filter is much smaller than the folded bucket,
    // scan `visible` directly (`O(|visible| * L)`) rather than walking all
    // invisible symbols in the bucket.
    if let Some(vis) = visible
        && vis.len() < bucket_count as usize
    {
        merge_folded_via_visible(indexed, interner, query, vis, max_results, edit_ranked);
        return;
    }

    // `edit_ranked` is sorted by `(distance, text, sym)` and `iter` yields
    // symbols in strictly ascending `(text, sym)`. Stop as soon as the merged
    // prefix reaches `max_results` (worst case `O(log k + max_results * L)`).
    let mut edit_idx = 0usize;
    let mut folded_accepted: Vec<Suggestion> = Vec::new();
    for sym in iter {
        if visible.is_some_and(|set| !set.contains(sym)) {
            continue;
        }
        let Some(cand) = interner.resolve(sym) else {
            continue;
        };
        if cand == query {
            continue;
        }
        while edit_idx < edit_ranked.len()
            && cmp_suggestion_to_dist1(interner, edit_ranked[edit_idx], cand, sym) == Ordering::Less
        {
            edit_idx += 1;
        }
        if edit_idx + folded_accepted.len() >= max_results {
            break;
        }
        if edit_idx < edit_ranked.len() && edit_ranked[edit_idx].sym == sym {
            continue;
        }
        if !matches_folded(query, cand) {
            continue;
        }
        folded_accepted.push(Suggestion {
            sym,
            distance: 1,
            kind: MatchKind::CaseFolded,
        });
        if edit_idx + folded_accepted.len() >= max_results {
            break;
        }
    }

    if !folded_accepted.is_empty() {
        if edit_ranked.is_empty() {
            *edit_ranked = folded_accepted;
        } else {
            merge_sorted_top(interner, edit_ranked, &folded_accepted, max_results);
        }
    }
}

fn merge_folded_via_visible(
    indexed: &SymSet,
    interner: &StringInterner,
    query: &str,
    visible: &SymSet,
    max_results: usize,
    edit_ranked: &mut Vec<Suggestion>,
) {
    let mut extra = Vec::new();
    for sym in visible.iter() {
        if !indexed.contains(sym) {
            continue;
        }
        let Some(cand) = interner.resolve(sym) else {
            continue;
        };
        if cand == query || !matches_folded(query, cand) {
            continue;
        }
        extra.push(Suggestion {
            sym,
            distance: 1,
            kind: MatchKind::CaseFolded,
        });
    }
    if !extra.is_empty() {
        edit_ranked.extend(extra);
        dedup_and_rank(interner, edit_ranked);
        edit_ranked.truncate(max_results);
    }
}

#[inline]
fn cmp_suggestion_to_dist1(
    interner: &StringInterner,
    existing: Suggestion,
    cand_text: &str,
    cand_sym: SymId,
) -> Ordering {
    (
        existing.distance,
        interner.resolve_or_empty(existing.sym),
        existing.sym,
    )
        .cmp(&(1, cand_text, cand_sym))
}

fn merge_sorted_top(
    interner: &StringInterner,
    edit_ranked: &mut Vec<Suggestion>,
    folded: &[Suggestion],
    max_results: usize,
) {
    let total = (edit_ranked.len() + folded.len()).min(max_results);
    let mut merged = Vec::with_capacity(total);
    let (mut i, mut j) = (0usize, 0usize);
    while merged.len() < total && i < edit_ranked.len() && j < folded.len() {
        let a = edit_ranked[i];
        let b = folded[j];
        let key_a = (a.distance, interner.resolve_or_empty(a.sym), a.sym);
        let key_b = (b.distance, interner.resolve_or_empty(b.sym), b.sym);
        if key_a <= key_b {
            merged.push(a);
            i += 1;
        } else {
            merged.push(b);
            j += 1;
        }
    }
    while merged.len() < total && i < edit_ranked.len() {
        merged.push(edit_ranked[i]);
        i += 1;
    }
    while merged.len() < total && j < folded.len() {
        merged.push(folded[j]);
        j += 1;
    }
    *edit_ranked = merged;
}

pub(crate) fn dedup_and_rank(interner: &StringInterner, out: &mut Vec<Suggestion>) {
    if out.len() <= 1 {
        return;
    }
    out.sort_unstable_by_key(|s| (s.sym, s.distance, s.kind));
    out.dedup_by_key(|s| s.sym);
    out.sort_unstable_by(|a, b| {
        let ka = (a.distance, interner.resolve_or_empty(a.sym), a.sym);
        let kb = (b.distance, interner.resolve_or_empty(b.sym), b.sym);
        ka.cmp(&kb)
    });
}
