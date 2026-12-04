//! Arena-backed persistent AVL row map for `O(1)` snapshot-isolated [`crate::store::StoreTxn`]
//! reads (`F-20`, `design/03-05 §5.2`, `design/06-04 §4.3 #27`).
//!
//! Uses flat index-addressed nodes (`#![forbid(unsafe_code)]`, pure arena indices)
//! ordered by `(fnv1a64(key), key)` so non-matching hops compare an inline `u64` without
//! chasing heap string pointers. When concurrent snapshots are active (`in_place == false`),
//! commits path-copy `O(log N)` new immutable nodes so every open [`SnapshotRoot`] stays
//! bit-exact immutable with zero read-skew. When no other active snapshot exists
//! (`in_place == true`), mutations update in place with `O(1)` early-exit height propagation.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::store_schema::StoreRow;

/// Sentinel index denoting an absent child or empty tree root.
pub(crate) const EMPTY_NODE: usize = usize::MAX;

/// Maximum AVL search-path depth supported on a 64-bit address space
/// (`Fib(98) - 1 > 1.35 * 10^20` nodes).
const MAX_AVL_DEPTH: usize = 96;

/// Opaque `O(1)` copyable handle to an immutable snapshot root inside [`PersistentRowMap`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SnapshotRoot(pub(crate) usize);

/// Versioned row slot stored in [`PersistentRowMap`] (`None` = deleted tombstone).
#[derive(Clone, Debug)]
pub(crate) struct RowEntry {
    pub(crate) row: Option<StoreRow>,
    pub(crate) write_gen: u64,
}

/// Recorded root-to-key search path avoiding duplicate `O(log N)` traversals on single-key commits.
pub(crate) struct SearchPath {
    steps: [(usize, bool); MAX_AVL_DEPTH],
    depth: usize,
    pub(crate) found: usize,
    key_hash: u64,
}

#[derive(Clone, Debug)]
struct SnapNode {
    key_hash: u64,
    key: String,
    entry: RowEntry,
    height: u8,
    left: usize,
    right: usize,
}

fn hash_key(key: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in key.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

#[inline]
fn cmp_key(key_hash: u64, key: &str, node: &SnapNode) -> Ordering {
    key_hash
        .cmp(&node.key_hash)
        .then_with(|| key.cmp(node.key.as_str()))
}

/// Persistent arena-backed AVL map storing committed store rows and generation tombstones.
#[derive(Clone, Debug)]
pub(crate) struct PersistentRowMap {
    nodes: Vec<SnapNode>,
    root: usize,
}

impl PersistentRowMap {
    /// Creates an empty persistent row map.
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            root: EMPTY_NODE,
        }
    }

    /// Returns the current committed [`SnapshotRoot`] in `O(1)` time with zero allocation.
    #[must_use]
    pub(crate) const fn current_root(&self) -> SnapshotRoot {
        SnapshotRoot(self.root)
    }

    /// Total arena node slots allocated across live and historical pinned snapshots.
    #[must_use]
    pub(crate) fn arena_node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Borrows the entry at a valid arena node index `idx`.
    #[must_use]
    pub(crate) fn entry_at(&self, idx: usize) -> &RowEntry {
        &self.nodes[idx].entry
    }

    /// Looks up `key` in the latest committed root in `O(log N)` time with zero allocation.
    #[must_use]
    pub(crate) fn get_latest(&self, key: &str) -> Option<&RowEntry> {
        self.get_at(SnapshotRoot(self.root), key)
    }

    /// Looks up `key` strictly inside the immutable snapshot rooted at `root` in `O(log N)` time.
    #[must_use]
    pub(crate) fn get_at(&self, root: SnapshotRoot, key: &str) -> Option<&RowEntry> {
        let kh = hash_key(key);
        let mut cur = root.0;
        while let Some(node) = self.nodes.get(cur) {
            match cmp_key(kh, key, node) {
                Ordering::Less => cur = node.left,
                Ordering::Greater => cur = node.right,
                Ordering::Equal => return Some(&node.entry),
            }
        }
        None
    }

    /// Walks the latest root to `key`, capturing the exact insertion/update path in one traversal.
    #[must_use]
    pub(crate) fn search_latest(&self, key: &str) -> SearchPath {
        let key_hash = hash_key(key);
        let mut steps = [(0usize, false); MAX_AVL_DEPTH];
        let mut depth = 0usize;
        let mut cur = self.root;
        let mut found = EMPTY_NODE;
        while cur != EMPTY_NODE {
            let node = &self.nodes[cur];
            match cmp_key(key_hash, key, node) {
                Ordering::Less => {
                    steps[depth] = (cur, true);
                    depth += 1;
                    cur = node.left;
                }
                Ordering::Greater => {
                    steps[depth] = (cur, false);
                    depth += 1;
                    cur = node.right;
                }
                Ordering::Equal => {
                    found = cur;
                    break;
                }
            }
        }
        SearchPath {
            steps,
            depth,
            found,
            key_hash,
        }
    }

    /// Inserts or updates `(key, row, write_gen)` and advances `self.root`.
    pub(crate) fn upsert(
        &mut self,
        key: String,
        row: Option<StoreRow>,
        write_gen: u64,
        in_place: bool,
    ) {
        let path = self.search_latest(&key);
        self.apply_at_path(path, key, row, write_gen, in_place);
    }

    /// Applies an insert or update along a precomputed [`SearchPath`].
    ///
    /// When `in_place == false` (concurrent snapshots active), no pre-existing node is
    /// mutated. When `in_place == true`, stops walking ancestors as soon as subtree height
    /// is unchanged (`O(1)` amortized rebalance).
    pub(crate) fn apply_at_path(
        &mut self,
        path: SearchPath,
        key: String,
        row: Option<StoreRow>,
        write_gen: u64,
        in_place: bool,
    ) {
        if path.found != EMPTY_NODE && in_place {
            self.nodes[path.found].entry = RowEntry { row, write_gen };
            return;
        }
        let mut child = if path.found != EMPTY_NODE {
            let dst = self.clone_node(path.found);
            self.nodes[dst].entry = RowEntry { row, write_gen };
            dst
        } else {
            self.push_node(SnapNode {
                key_hash: path.key_hash,
                key,
                entry: RowEntry { row, write_gen },
                height: 1,
                left: EMPTY_NODE,
                right: EMPTY_NODE,
            })
        };
        let mut depth = path.depth;
        while depth > 0 {
            depth -= 1;
            let (anc, went_left) = path.steps[depth];
            let dst = self.clone_or_reuse(anc, in_place);
            let old_h = self.nodes[dst].height;
            if went_left {
                self.nodes[dst].left = child;
            } else {
                self.nodes[dst].right = child;
            }
            let new_sub = self.rebalance(dst, in_place);
            if in_place && new_sub == dst && self.nodes[dst].height == old_h {
                return;
            }
            child = new_sub;
        }
        self.root = child;
    }

    fn push_node(&mut self, node: SnapNode) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(node);
        idx
    }

    fn clone_node(&mut self, idx: usize) -> usize {
        let copy = self.nodes[idx].clone();
        self.push_node(copy)
    }

    fn clone_or_reuse(&mut self, idx: usize, in_place: bool) -> usize {
        if in_place { idx } else { self.clone_node(idx) }
    }

    fn height_of(&self, idx: usize) -> u8 {
        if idx == EMPTY_NODE {
            0
        } else {
            self.nodes[idx].height
        }
    }

    fn balance_factor(&self, idx: usize) -> i16 {
        let node = &self.nodes[idx];
        i16::from(self.height_of(node.left)) - i16::from(self.height_of(node.right))
    }

    fn refresh_height(&mut self, idx: usize) {
        let (left, right) = (self.nodes[idx].left, self.nodes[idx].right);
        let h = self
            .height_of(left)
            .max(self.height_of(right))
            .saturating_add(1);
        self.nodes[idx].height = h;
    }

    fn rotate_left(&mut self, root: usize, in_place: bool) -> usize {
        let pivot = self.nodes[root].right;
        let new_left = self.clone_or_reuse(root, in_place);
        let new_pivot = self.clone_or_reuse(pivot, in_place);
        self.nodes[new_left].right = self.nodes[new_pivot].left;
        self.refresh_height(new_left);
        self.nodes[new_pivot].left = new_left;
        self.refresh_height(new_pivot);
        new_pivot
    }

    fn rotate_right(&mut self, root: usize, in_place: bool) -> usize {
        let pivot = self.nodes[root].left;
        let new_right = self.clone_or_reuse(root, in_place);
        let new_pivot = self.clone_or_reuse(pivot, in_place);
        self.nodes[new_right].left = self.nodes[new_pivot].right;
        self.refresh_height(new_right);
        self.nodes[new_pivot].right = new_right;
        self.refresh_height(new_pivot);
        new_pivot
    }

    fn rebalance(&mut self, idx: usize, in_place: bool) -> usize {
        self.refresh_height(idx);
        let bf = self.balance_factor(idx);
        if bf > 1 {
            let left = self.nodes[idx].left;
            if self.balance_factor(left) < 0 {
                let new_left = self.rotate_left(left, in_place);
                self.nodes[idx].left = new_left;
            }
            return self.rotate_right(idx, in_place);
        }
        if bf < -1 {
            let right = self.nodes[idx].right;
            if self.balance_factor(right) > 0 {
                let new_right = self.rotate_right(right, in_place);
                self.nodes[idx].right = new_right;
            }
            return self.rotate_left(idx, in_place);
        }
        idx
    }
}
