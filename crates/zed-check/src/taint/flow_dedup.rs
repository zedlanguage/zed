//! `O(K)` hash-indexed [`FlowItem`] deduplication, persistent [`IndexedFlowVec`]
//! buckets, `O(N log N)` excluded-path lattice helpers, and sound
//! [`MAX_FLOW_PATH_DEPTH`] k-limiting for interprocedural taint flow analysis.

#![forbid(unsafe_code)]

use std::hash::{Hash, Hasher};

use zed_hash::{DetHasher, FastHashMap};

use super::env_arena::ClosureBinding;
use super::flow_relevance::merge_excluded;
use super::param_flow::{FnParamRetFlow, ParamFlowRef};

/// Sound k-limiting depth cap for interprocedural field-flow access paths
/// (`dst_path` and `src_path`). Deeper paths collapse soundly into their
/// depth-`MAX_FLOW_PATH_DEPTH` wildcard prefix with `excluded_paths` cleared so
/// recursive/self-updating compiler state structs always reach a rapid fixed
/// point without losing any taint flow.
pub(super) const MAX_FLOW_PATH_DEPTH: usize = 4;

// Equal-output performance crossover (`RUST_STANDARDS.md §4`):
// Let `items: Vec<T>` have pairwise-distinct merge keys `k_0, ..., k_{n-1}`.
// Every `T: FlowItem` satisfies `a.try_merge_into(b).is_some() ==> a.merge_key_hash() == b.merge_key_hash()`.
// Whenever `index == Some(map)`, `map` partitions `{ 0..items.len() }` by
// `items[i].merge_key_hash()` in insertion order. Therefore linear scan
// (`n < FLOW_DEDUP_THRESHOLD`) and hash-bucket lookup (`n >= FLOW_DEDUP_THRESHOLD`)
// locate the exact same slot (if any), execute the exact same `try_merge_into`,
// append new items in identical order, and return the identical `bool`.
pub(super) const FLOW_DEDUP_THRESHOLD: usize = 8;

/// Lattice-mergeable item stored in taint flow vectors and [`super::path_map::IndexedPathMap`].
pub(super) trait FlowItem: PartialEq + Clone {
    /// Deterministic 64-bit hash of the item's exact merge key.
    fn merge_key_hash(&self) -> u64;

    /// Merges `incoming` into `self` when both share the same merge key,
    /// returning `Some(changed)` on match or `None` on distinct keys.
    fn try_merge_into(&mut self, incoming: &Self) -> Option<bool> {
        if self == incoming { Some(false) } else { None }
    }

    /// Soundly over-approximates this item when its enclosing destination path
    /// exceeds [`MAX_FLOW_PATH_DEPTH`] (clears `excluded_paths` on param refs).
    fn collapse_for_k_limit(&mut self) {}
}

#[inline]
fn det_hash<H: Hash + ?Sized>(val: &H) -> u64 {
    let mut h = DetHasher::default();
    val.hash(&mut h);
    h.finish()
}

impl FlowItem for String {
    #[inline]
    fn merge_key_hash(&self) -> u64 {
        det_hash(self.as_str())
    }
}

impl FlowItem for u32 {
    #[inline]
    fn merge_key_hash(&self) -> u64 {
        det_hash(self)
    }
}

impl FlowItem for ClosureBinding {
    #[inline]
    fn merge_key_hash(&self) -> u64 {
        det_hash(self)
    }
}

impl FlowItem for ParamFlowRef {
    fn merge_key_hash(&self) -> u64 {
        let mut h = DetHasher::default();
        self.owner_nid.hash(&mut h);
        self.param_idx.hash(&mut h);
        self.src_path.hash(&mut h);
        h.finish()
    }

    fn try_merge_into(&mut self, incoming: &Self) -> Option<bool> {
        let same = self.owner_nid == incoming.owner_nid
            && self.param_idx == incoming.param_idx
            && self.src_path == incoming.src_path;
        same.then(|| {
            let mut changed = false;
            if incoming.src_wild && !self.src_wild {
                self.src_wild = true;
                self.excluded_paths.clear();
                changed = true;
            } else if !self.src_wild {
                changed |= merge_excluded(&mut self.excluded_paths, &incoming.excluded_paths);
            }
            changed
        })
    }

    fn collapse_for_k_limit(&mut self) {
        self.excluded_paths.clear();
    }
}

impl FlowItem for FnParamRetFlow {
    fn merge_key_hash(&self) -> u64 {
        let mut h = DetHasher::default();
        self.dst_path.hash(&mut h);
        self.param_idx.hash(&mut h);
        self.src_path.hash(&mut h);
        h.finish()
    }

    fn try_merge_into(&mut self, incoming: &Self) -> Option<bool> {
        let same = self.dst_path == incoming.dst_path
            && self.param_idx == incoming.param_idx
            && self.src_path == incoming.src_path;
        same.then(|| {
            let mut changed = false;
            if incoming.dst_collapsed && !self.dst_collapsed {
                self.dst_collapsed = true;
                self.excluded_paths.clear();
                changed = true;
            }
            if incoming.src_wild && !self.src_wild {
                self.src_wild = true;
                self.excluded_paths.clear();
                changed = true;
            }
            if !self.dst_collapsed && !self.src_wild {
                changed |= merge_excluded(&mut self.excluded_paths, &incoming.excluded_paths);
            }
            changed
        })
    }

    fn collapse_for_k_limit(&mut self) {
        self.dst_collapsed = true;
        self.excluded_paths.clear();
    }
}

#[derive(Clone, Debug)]
enum HashBucket {
    Single(usize),
    Multi(Vec<usize>),
}

impl HashBucket {
    fn insert_slot(map: &mut FastHashMap<u64, Self>, hash: u64, slot: usize) {
        map.entry(hash)
            .and_modify(|b| match b {
                Self::Single(first) => *b = Self::Multi(vec![*first, slot]),
                Self::Multi(slots) => slots.push(slot),
            })
            .or_insert(Self::Single(slot));
    }

    fn try_merge<T: FlowItem>(&self, items: &mut [T], incoming: &T) -> Option<bool> {
        match self {
            Self::Single(slot) => items[*slot].try_merge_into(incoming),
            Self::Multi(slots) => slots
                .iter()
                .find_map(|&slot| items[slot].try_merge_into(incoming)),
        }
    }
}

/// Deterministic insertion-ordered deduplicated `FlowItem` vector with lazy
/// `u64`-hash bucket indexing once length reaches [`FLOW_DEDUP_THRESHOLD`],
/// guaranteeing `O(1)` amortized merges even across repeated single-item updates.
#[derive(Clone, Debug)]
pub(super) struct IndexedFlowVec<T> {
    items: Vec<T>,
    index: Option<FastHashMap<u64, HashBucket>>,
}

impl<T> Default for IndexedFlowVec<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            index: None,
        }
    }
}

impl<T: PartialEq> PartialEq for IndexedFlowVec<T> {
    fn eq(&self, other: &Self) -> bool {
        self.items == other.items
    }
}

impl<T: Eq> Eq for IndexedFlowVec<T> {}

impl<T: Hash> Hash for IndexedFlowVec<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.items.hash(state);
    }
}

impl<T> IndexedFlowVec<T> {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    pub(super) fn as_slice(&self) -> &[T] {
        &self.items
    }

    #[inline]
    pub(super) fn iter(&self) -> std::slice::Iter<'_, T> {
        self.items.iter()
    }

    #[inline]
    pub(super) fn into_vec(self) -> Vec<T> {
        self.items
    }
}

impl<T: FlowItem> IndexedFlowVec<T> {
    pub(super) fn from_vec(items: Vec<T>) -> Self {
        let index = if items.len() >= FLOW_DEDUP_THRESHOLD {
            Some(build_hash_index(&items))
        } else {
            None
        };
        Self { items, index }
    }

    /// Merges `src` into `self` in `O(|src|)` amortized time, collapsing incoming
    /// items when `collapse == true`.
    pub(super) fn merge_slice(&mut self, src: &[T], collapse: bool) -> bool {
        if src.is_empty() {
            return false;
        }
        let mut changed = false;
        if self.index.is_none()
            && self.items.len().saturating_add(src.len()) >= FLOW_DEDUP_THRESHOLD
        {
            self.index = Some(build_hash_index(&self.items));
        }
        if let Some(map) = &mut self.index {
            for raw in src {
                let mut item;
                let incoming = if collapse {
                    item = raw.clone();
                    item.collapse_for_k_limit();
                    &item
                } else {
                    raw
                };
                let h = incoming.merge_key_hash();
                if let Some(c) = map
                    .get(&h)
                    .and_then(|b| b.try_merge(&mut self.items, incoming))
                {
                    changed |= c;
                } else {
                    let slot = self.items.len();
                    self.items.push(incoming.clone());
                    HashBucket::insert_slot(map, h, slot);
                    changed = true;
                }
            }
            return changed;
        }
        for raw in src {
            let mut item;
            let incoming = if collapse {
                item = raw.clone();
                item.collapse_for_k_limit();
                &item
            } else {
                raw
            };
            if let Some(c) = self
                .items
                .iter_mut()
                .find_map(|cur| cur.try_merge_into(incoming))
            {
                changed |= c;
            } else {
                self.items.push(incoming.clone());
                changed = true;
            }
        }
        if self.items.len() >= FLOW_DEDUP_THRESHOLD {
            self.index = Some(build_hash_index(&self.items));
        }
        changed
    }

    /// Applies [`FlowItem::collapse_for_k_limit`] to every stored item.
    pub(super) fn collapse_all(&mut self) {
        for item in &mut self.items {
            item.collapse_for_k_limit();
        }
    }
}

fn build_hash_index<T: FlowItem>(items: &[T]) -> FastHashMap<u64, HashBucket> {
    let mut map = FastHashMap::with_capacity_and_hasher(items.len(), Default::default());
    for (slot, item) in items.iter().enumerate() {
        HashBucket::insert_slot(&mut map, item.merge_key_hash(), slot);
    }
    map
}

/// Merges `src` into `dst` preserving insertion order and lattice deduplication
/// in `O(|dst| + |src|)` above [`FLOW_DEDUP_THRESHOLD`] (zero allocation below).
pub(super) fn merge_unique<T: FlowItem>(dst: &mut Vec<T>, src: &[T]) -> bool {
    if src.is_empty() {
        return false;
    }
    if dst.len().saturating_add(src.len()) < FLOW_DEDUP_THRESHOLD {
        let mut changed = false;
        for item in src {
            if let Some(c) = dst.iter_mut().find_map(|cur| cur.try_merge_into(item)) {
                changed |= c;
            } else {
                dst.push(item.clone());
                changed = true;
            }
        }
        return changed;
    }
    let mut map = build_hash_index(dst);
    let mut changed = false;
    for item in src {
        let h = item.merge_key_hash();
        if let Some(c) = map.get(&h).and_then(|b| b.try_merge(dst, item)) {
            changed |= c;
        } else {
            let slot = dst.len();
            dst.push(item.clone());
            HashBucket::insert_slot(&mut map, h, slot);
            changed = true;
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct CollideItem(u32);

    impl FlowItem for CollideItem {
        fn merge_key_hash(&self) -> u64 {
            // Intentional constant hash to exercise `HashBucket::Multi` collision chain.
            0xDEAD_BEEF
        }
    }

    #[test]
    fn merge_unique_and_indexed_vec_equal_output_across_crossover() {
        for n in [7usize, 8, 9, 24] {
            let src: Vec<u32> = (0..n as u32).chain(0..n as u32).collect();
            let mut plain = Vec::new();
            assert!(merge_unique(&mut plain, &src));
            assert!(!merge_unique(&mut plain, &src));
            let mut iv = IndexedFlowVec::default();
            assert!(iv.merge_slice(&src, false));
            assert!(!iv.merge_slice(&src, false));
            assert_eq!(plain, iv.as_slice());
            assert_eq!(plain.len(), n);
        }
        // Single-item increments crossing threshold + multi-slot hash collision chain.
        let mut coll = IndexedFlowVec::default();
        for i in 0..12u32 {
            assert!(coll.merge_slice(&[CollideItem(i)], false));
            assert!(!coll.merge_slice(&[CollideItem(i)], false));
        }
        assert_eq!(coll.as_slice().len(), 12);
        let mut dst_coll: Vec<CollideItem> = (0..10).map(CollideItem).collect();
        assert!(merge_unique(
            &mut dst_coll,
            &[CollideItem(5), CollideItem(10)]
        ));
        assert_eq!(dst_coll.len(), 11);
        assert!(!coll.merge_slice(&[], false));
    }

    #[test]
    fn flow_item_hashes_wild_collapse_and_indexed_vec_from_vec_cover_all_types() {
        use super::super::closure_env_map::SlotSetId;
        use zed_intern::SymId;

        let mut strs: Vec<String> = (0..10).map(|i| format!("s{i}")).collect();
        assert!(merge_unique(
            &mut strs,
            &["s3".to_owned(), "s99".to_owned()]
        ));
        assert_eq!(strs.len(), 11);

        let mut cbs: Vec<ClosureBinding> = (0..10)
            .map(|i| ClosureBinding {
                owner: i,
                slots: SlotSetId(i),
                has_params: false,
            })
            .collect();
        let first_cb = cbs[0];
        assert!(!merge_unique(&mut cbs, &[first_cb]));
        let iv_from = IndexedFlowVec::from_vec(cbs);
        assert_eq!(iv_from.as_slice().len(), 10);

        let mk_pr = |idx: usize, wild: bool, ex: Vec<Vec<SymId>>| ParamFlowRef {
            owner_nid: 1,
            param_idx: idx,
            src_path: vec![SymId(1)],
            excluded_paths: ex,
            src_wild: wild,
        };
        let mut prs = IndexedFlowVec::default();
        for i in 0..8 {
            assert!(prs.merge_slice(&[mk_pr(i, false, vec![vec![SymId(9)]])], false));
        }
        // Upgrade existing entry to src_wild=true and also test collapse=true above threshold.
        assert!(prs.merge_slice(&[mk_pr(0, true, Vec::new())], false));
        assert!(!prs.merge_slice(&[mk_pr(0, false, vec![vec![SymId(9)]])], false));
        assert!(prs.merge_slice(&[mk_pr(99, false, vec![vec![SymId(7)]])], true));
        prs.collapse_all();
        assert!(prs.as_slice().iter().all(|p| p.excluded_paths.is_empty()));

        let mk_fr = |idx: usize, dc: bool, sw: bool, ex: Vec<Vec<SymId>>| FnParamRetFlow {
            dst_path: vec![SymId(idx as u32)],
            dst_collapsed: dc,
            param_idx: idx,
            src_path: vec![SymId(2)],
            src_wild: sw,
            excluded_paths: ex,
        };
        let mut frs = IndexedFlowVec::default();
        for i in 0..9 {
            assert!(frs.merge_slice(&[mk_fr(i, false, false, vec![vec![SymId(8)]])], false));
        }
        assert!(frs.merge_slice(&[mk_fr(0, true, false, Vec::new())], false));
        assert!(frs.merge_slice(&[mk_fr(0, true, true, Vec::new())], false));
        assert!(!frs.merge_slice(&[mk_fr(0, false, false, vec![vec![SymId(8)]])], false));
        frs.collapse_all();
        assert!(
            frs.as_slice()
                .iter()
                .all(|f| f.dst_collapsed && f.excluded_paths.is_empty())
        );
    }
}
