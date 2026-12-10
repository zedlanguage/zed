//! Flat-arena iterative AVL-ordered buckets shared by every [`SpellingKey`] kind.
//!
//! Every spelling bucket (`Exact`, `Del`, `DelAt`, and `Folded`) stores its
//! symbols in a single flat `Vec<AvlNode>` ordered strictly by
//! `(interner.resolve_or_empty(sym), sym)`.
//!
//! Complexity:
//! - [`OrderedBuckets::insert`] / [`OrderedBuckets::remove`]: `O(L * log k)`
//!   worst case (`O(1)` when bucket size is `1`), strictly iterative with
//!   zero recursion and zero per-bucket heap allocations.
//! - [`OrderedBuckets::lookup`]: `O(log k)` start, `O(1)` amortized per yielded
//!   symbol via a fixed stack cursor (zero heap allocation; AVL height for
//!   `<= u32::MAX` nodes is strictly `< 46`).

use std::cmp::Ordering;
use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;

use crate::interner::{StringInterner, SymId};

const NONE: u32 = u32::MAX;
const MAX_AVL_HEIGHT: usize = 48;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub(crate) enum KeyKind {
    Exact = 0,
    Del = 1,
    DelAt = 2,
    Folded = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct SpellingKey {
    kind: KeyKind,
    len: u32,
    pos: u32,
    hash: u64,
}

impl SpellingKey {
    pub(crate) const fn exact(len: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::Exact,
            len,
            pos: 0,
            hash,
        }
    }

    pub(crate) const fn del(len: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::Del,
            len,
            pos: 0,
            hash,
        }
    }

    pub(crate) const fn del_at(len: u32, pos: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::DelAt,
            len,
            pos,
            hash,
        }
    }

    pub(crate) const fn folded(len: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::Folded,
            len,
            pos: 0,
            hash,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct AvlNode {
    sym: SymId,
    sub_min: SymId,
    sub_max: SymId,
    left: u32,
    right: u32,
    height: u8,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct BucketHead {
    key: SpellingKey,
    root: u32,
    pub(crate) count: u32,
    pub(crate) min_sym: SymId,
    pub(crate) max_sym: SymId,
}

/// Pure capacity check verifying that inserting one symbol of `char_len`
/// Unicode scalars will not exhaust the `u32::MAX` addressable AVL node space.
#[must_use]
pub(crate) fn checked_node_budget(
    current_nodes: usize,
    free_nodes: usize,
    char_len: usize,
    has_folded: bool,
) -> bool {
    let Ok(len_u32) = u32::try_from(char_len) else {
        return false;
    };
    if len_u32 == u32::MAX {
        return false;
    }
    let needed = u64::from(len_u32) * 2 + 1 + u64::from(has_folded);
    let net_growth = needed.saturating_sub(free_nodes as u64);
    (current_nodes as u64)
        .checked_add(net_growth)
        .is_some_and(|total| total <= u64::from(u32::MAX))
}

/// Flat-arena iterative AVL forest keyed by [`SpellingKey`].
#[derive(Clone, Debug)]
pub(crate) struct OrderedBuckets {
    buckets: HashTable<BucketHead>,
    nodes: Vec<AvlNode>,
    free_head: u32,
    free_count: usize,
}

impl Default for OrderedBuckets {
    fn default() -> Self {
        Self {
            buckets: HashTable::new(),
            nodes: Vec::new(),
            free_head: NONE,
            free_count: 0,
        }
    }
}

impl OrderedBuckets {
    pub(crate) fn with_capacity(est_postings: usize) -> Self {
        Self {
            buckets: HashTable::with_capacity(est_postings),
            nodes: Vec::with_capacity(est_postings),
            free_head: NONE,
            free_count: 0,
        }
    }

    pub(crate) fn clear(&mut self) {
        self.buckets.clear();
        self.nodes.clear();
        self.free_head = NONE;
        self.free_count = 0;
    }

    pub(crate) fn has_capacity_for(&self, char_len: usize, has_folded: bool) -> bool {
        checked_node_budget(self.nodes.len(), self.free_count, char_len, has_folded)
    }

    pub(crate) fn head(&self, key: SpellingKey) -> Option<BucketHead> {
        let h = hash_key(key);
        self.buckets.find(h, |e| e.key == key).copied()
    }

    pub(crate) fn iter_from(&self, head: BucketHead) -> BucketIter<'_> {
        BucketIter::new(&self.nodes, head.root)
    }

    pub(crate) fn lookup(&self, key: SpellingKey) -> Option<(BucketHead, BucketIter<'_>)> {
        let head = self.head(key)?;
        Some((head, self.iter_from(head)))
    }

    /// Inserts `sym` into the AVL bucket for `key`.
    pub(crate) fn insert(&mut self, interner: &StringInterner, key: SpellingKey, sym: SymId) {
        let h = hash_key(key);
        if let Some(entry) = self.buckets.find(h, |e| e.key == key).copied() {
            let (new_root, inserted) = self.avl_insert(interner, entry.root, sym);
            let root_node = self.nodes[new_root as usize];
            if let Some(slot) = self.buckets.find_mut(h, |e| e.key == key) {
                slot.root = new_root;
                if inserted {
                    slot.count = slot.count.saturating_add(1);
                    slot.min_sym = root_node.sub_min;
                    slot.max_sym = root_node.sub_max;
                }
            }
        } else if let Some(idx) = self.alloc_node(sym) {
            self.buckets.insert_unique(
                h,
                BucketHead {
                    key,
                    root: idx,
                    count: 1,
                    min_sym: sym,
                    max_sym: sym,
                },
                |e| hash_key(e.key),
            );
        }
    }

    /// Removes `sym` from the AVL bucket for `key`, freeing its node slot for reuse.
    pub(crate) fn remove(&mut self, interner: &StringInterner, key: SpellingKey, sym: SymId) {
        let h = hash_key(key);
        let Some(entry) = self.buckets.find(h, |e| e.key == key).copied() else {
            return;
        };
        let (new_root, removed) = self.avl_remove(interner, entry.root, sym);
        if !removed {
            return;
        }
        if let Ok(mut occupied) = self.buckets.find_entry(h, |e| e.key == key) {
            if new_root == NONE {
                let _ = occupied.remove();
            } else {
                let root_node = self.nodes[new_root as usize];
                let slot = occupied.get_mut();
                slot.root = new_root;
                slot.count = slot.count.saturating_sub(1);
                slot.min_sym = root_node.sub_min;
                slot.max_sym = root_node.sub_max;
            }
        }
    }

    fn alloc_node(&mut self, sym: SymId) -> Option<u32> {
        let fresh = AvlNode {
            sym,
            sub_min: sym,
            sub_max: sym,
            left: NONE,
            right: NONE,
            height: 1,
        };
        if self.free_head != NONE {
            let idx = self.free_head;
            self.free_head = self.nodes[idx as usize].left;
            self.free_count -= 1;
            self.nodes[idx as usize] = fresh;
            return Some(idx);
        }
        let idx = u32::try_from(self.nodes.len())
            .ok()
            .filter(|&i| i != NONE)?;
        self.nodes.push(fresh);
        Some(idx)
    }

    fn free_node(&mut self, idx: u32) {
        self.nodes[idx as usize] = AvlNode {
            sym: SymId(NONE),
            sub_min: SymId(NONE),
            sub_max: SymId(NONE),
            left: self.free_head,
            right: NONE,
            height: 0,
        };
        self.free_head = idx;
        self.free_count += 1;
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
                    path[depth] = (cur, false);
                    depth += 1;
                    cur = node.left;
                }
                Ordering::Greater => {
                    path[depth] = (cur, true);
                    depth += 1;
                    cur = node.right;
                }
            }
        }

        let Some(new_idx) = self.alloc_node(sym) else {
            return (root, false);
        };
        (self.rebalance_path(&path[..depth], new_idx), true)
    }

    fn avl_remove(&mut self, interner: &StringInterner, root: u32, sym: SymId) -> (u32, bool) {
        let target_text = interner.resolve_or_empty(sym);
        let mut path = [(0u32, false); MAX_AVL_HEIGHT];
        let mut depth = 0usize;
        let mut cur = root;

        while cur != NONE {
            let node = self.nodes[cur as usize];
            let cur_text = interner.resolve_or_empty(node.sym);
            match (target_text, sym).cmp(&(cur_text, node.sym)) {
                Ordering::Equal => break,
                Ordering::Less => {
                    path[depth] = (cur, false);
                    depth += 1;
                    cur = node.left;
                }
                Ordering::Greater => {
                    path[depth] = (cur, true);
                    depth += 1;
                    cur = node.right;
                }
            }
        }
        if cur == NONE {
            return (root, false);
        }

        let target = cur;
        let target_node = self.nodes[target as usize];
        let replacement = if target_node.left == NONE || target_node.right == NONE {
            let child = if target_node.left != NONE {
                target_node.left
            } else {
                target_node.right
            };
            self.free_node(target);
            child
        } else {
            path[depth] = (target, true);
            depth += 1;
            let mut succ = target_node.right;
            while self.nodes[succ as usize].left != NONE {
                path[depth] = (succ, false);
                depth += 1;
                succ = self.nodes[succ as usize].left;
            }
            let succ_node = self.nodes[succ as usize];
            self.nodes[target as usize].sym = succ_node.sym;
            self.free_node(succ);
            succ_node.right
        };
        (self.rebalance_path(&path[..depth], replacement), true)
    }

    fn rebalance_path(&mut self, path: &[(u32, bool)], mut child: u32) -> u32 {
        for &(parent, went_right) in path.iter().rev() {
            if went_right {
                self.nodes[parent as usize].right = child;
            } else {
                self.nodes[parent as usize].left = child;
            }
            child = self.rebalance(parent);
        }
        child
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
    fn update_meta(&mut self, idx: u32) {
        let node = self.nodes[idx as usize];
        let (mut min_s, mut max_s) = (node.sym, node.sym);
        let hl = if node.left == NONE {
            0
        } else {
            let l = self.nodes[node.left as usize];
            min_s = min_s.min(l.sub_min);
            max_s = max_s.max(l.sub_max);
            l.height as i8
        };
        let hr = if node.right == NONE {
            0
        } else {
            let r = self.nodes[node.right as usize];
            min_s = min_s.min(r.sub_min);
            max_s = max_s.max(r.sub_max);
            r.height as i8
        };
        let slot = &mut self.nodes[idx as usize];
        slot.height = (hl.max(hr) + 1) as u8;
        slot.sub_min = min_s;
        slot.sub_max = max_s;
    }

    fn rotate_left(&mut self, x: u32) -> u32 {
        let y = self.nodes[x as usize].right;
        let t2 = self.nodes[y as usize].left;
        self.nodes[y as usize].left = x;
        self.nodes[x as usize].right = t2;
        self.update_meta(x);
        self.update_meta(y);
        y
    }

    fn rotate_right(&mut self, y: u32) -> u32 {
        let x = self.nodes[y as usize].left;
        let t2 = self.nodes[x as usize].right;
        self.nodes[x as usize].right = y;
        self.nodes[y as usize].left = t2;
        self.update_meta(y);
        self.update_meta(x);
        x
    }

    fn rebalance(&mut self, idx: u32) -> u32 {
        self.update_meta(idx);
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
pub(crate) struct BucketIter<'a> {
    nodes: &'a [AvlNode],
    stack: [u32; MAX_AVL_HEIGHT],
    len: usize,
}

impl<'a> BucketIter<'a> {
    fn new(nodes: &'a [AvlNode], root: u32) -> Self {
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

impl Iterator for BucketIter<'_> {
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
fn hash_key(key: SpellingKey) -> u64 {
    FxBuildHasher.hash_one(key)
}
