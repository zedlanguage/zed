//! Canonical deterministic persistent ordered map (`ObjTag::PMap` + `ObjTag::PMapNode`).
//!
//! Backed by an AVL-balanced binary search tree ordered by [`RtHeap::cmp_words`],
//! guaranteeing canonical iteration order independent of insertion history, `O(1)`
//! cardinality, `O(log N)` lookup/insert/remove/rank, Perceus refcount-1 in-place
//! reuse (zero heap allocations on unique updates), and zero native recursion.

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PMapNodeBody;
use crate::word::Word;

/// Maximum AVL height for `<= 2^64` elements (`< 92`, padded to 96).
pub(crate) const MAX_AVL_DEPTH: usize = 96;

#[derive(Clone, Copy)]
pub(crate) struct PathStep {
    pub(crate) ptr: NonNull<RcHeader>,
    pub(crate) went_left: bool,
}

impl RtHeap {
    /// Allocates an empty canonical persistent map (`ObjTag::PMap`).
    pub fn alloc_pmap_empty(&mut self) -> Result<Word, RtError> {
        self.alloc_tree_wrapper(ObjTag::PMap, Word::unit())
    }

    /// Allocates a canonical persistent map populated from `(key, val)` pairs
    /// (last value wins on duplicate keys).
    pub(crate) fn alloc_pmap_inner(&mut self, entries: &[(Word, Word)]) -> Result<Word, RtError> {
        let mut map = self.alloc_pmap_empty()?;
        for &(k, v) in entries {
            match self.pmap_insert_inner(map, k, v) {
                Ok(next) => map = next,
                Err(err) => {
                    self.release_live(map);
                    return Err(err);
                }
            }
        }
        Ok(map)
    }

    pub(crate) fn alloc_tree_wrapper(
        &mut self,
        tag: ObjTag,
        owned_root: Word,
    ) -> Result<Word, RtError> {
        let ptr = match self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag,
            aux: 0,
            flags: 0,
            len: 1,
            cap: 1,
            reserved: 0,
        }) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(owned_root);
                return Err(err);
            }
        };
        Self::write_words_at(ptr, &[owned_root]);
        Ok(Self::word_from_ptr(ptr))
    }

    pub(crate) fn tree_wrapper_root(
        &self,
        word: Word,
        expected: ObjTag,
    ) -> Result<(NonNull<RcHeader>, Word), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != expected {
            return Err(RtError::TagMismatch {
                expected,
                actual: hdr.tag,
            });
        }
        Ok((ptr, self.words_slice_raw(ptr, 1)[0]))
    }

    #[inline]
    pub(crate) fn pmap_node_meta(&self, node: Word) -> (u64, u32) {
        match Self::opt_ptr(node) {
            Some(ptr) => {
                let b = self.pmap_node_ref(ptr);
                (b.size, b.height)
            }
            None => (0, 0),
        }
    }

    /// Allocates a `PMapNode` taking ownership of `(key, val, left, right)`.
    /// Releases all four arguments on allocation failure so callers never leak.
    pub(crate) fn alloc_pmap_node_ptr_owned(
        &mut self,
        key: Word,
        val: Word,
        left: Word,
        right: Word,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let (ls, lh) = self.pmap_node_meta(left);
        let (rs, rh) = self.pmap_node_meta(right);
        let ptr = match self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PMapNode,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        }) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(key);
                self.release_live(val);
                self.release_live(left);
                self.release_live(right);
                return Err(err);
            }
        };
        Self::write_pmap_node_at(
            ptr,
            PMapNodeBody {
                key,
                val,
                left,
                right,
                size: 1 + ls + rs,
                height: 1 + lh.max(rh),
                pad: 0,
            },
        );
        Ok(ptr)
    }

    #[inline]
    pub(crate) fn alloc_pmap_node_owned(
        &mut self,
        key: Word,
        val: Word,
        left: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        self.alloc_pmap_node_ptr_owned(key, val, left, right)
            .map(Self::word_from_ptr)
    }

    /// Updates a uniquely owned `PMapNode`'s metadata (`size` and `height`) in place
    /// and returns its AVL balance factor (`left_height - right_height`).
    #[inline]
    pub(crate) fn refresh_pmap_node_meta(&mut self, ptr: NonNull<RcHeader>) -> i32 {
        let (left, right) = {
            let b = self.pmap_node_ref(ptr);
            (b.left, b.right)
        };
        let (ls, lh) = self.pmap_node_meta(left);
        let (rs, rh) = self.pmap_node_meta(right);
        let b = self.pmap_node_mut(ptr);
        b.size = 1 + ls + rs;
        b.height = 1 + lh.max(rh);
        lh as i32 - rh as i32
    }

    /// Returns the number of entries in `map` (`PMap` or `FlatMap`) in `O(1)`.
    pub(crate) fn pmap_len_inner(&self, map: Word) -> Result<u64, RtError> {
        if self.is_flat_map_word(map) {
            return self.flat_map_len_inner(map);
        }
        let (_, root) = self.tree_wrapper_root(map, ObjTag::PMap)?;
        Ok(self.pmap_node_meta(root).0)
    }

    /// Looks up `key` in `map` (`O(1)` on `FlatMap`, `O(log N)` on `PMap`) under
    /// canonical [`Self::cmp_words`].
    pub(crate) fn pmap_get_inner(&self, map: Word, key: Word) -> Result<Option<Word>, RtError> {
        if self.is_flat_map_word(map) {
            return self.flat_map_get_inner(map, key);
        }
        let (_, root) = self.tree_wrapper_root(map, ObjTag::PMap)?;
        self.tree_find(root, key)
    }

    /// Returns `true` iff `map` contains `key` in `O(log N)`.
    pub(crate) fn pmap_contains_inner(&self, map: Word, key: Word) -> Result<bool, RtError> {
        Ok(self.pmap_get_inner(map, key)?.is_some())
    }

    pub(crate) fn tree_find(&self, mut node: Word, key: Word) -> Result<Option<Word>, RtError> {
        self.validate_orderable_key(key)?;
        while let Some(ptr) = Self::opt_ptr(node) {
            let b = self.pmap_node_ref(ptr);
            let ord = if let (Some(kx), Some(ky)) = (key.as_int(), b.key.as_int()) {
                kx.cmp(&ky)
            } else {
                self.cmp_words_inner(key, b.key)?
            };
            match ord {
                Ordering::Equal => return Ok(Some(b.val)),
                Ordering::Less => node = b.left,
                Ordering::Greater => node = b.right,
            }
        }
        Ok(None)
    }

    /// Returns the `rank`-th `(key, val)` pair in canonical ascending key order.
    pub(crate) fn pmap_kth_inner(&self, map: Word, rank: u64) -> Result<(Word, Word), RtError> {
        if self.is_flat_map_word(map) {
            return self.flat_map_kth_inner(map, rank);
        }
        let (_, root) = self.tree_wrapper_root(map, ObjTag::PMap)?;
        self.tree_kth(root, rank)
    }

    pub(crate) fn tree_kth(&self, mut node: Word, mut rank: u64) -> Result<(Word, Word), RtError> {
        let total = self.pmap_node_meta(node).0;
        if rank >= total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(rank).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        while let Some(ptr) = Self::opt_ptr(node) {
            let b = *self.pmap_node_ref(ptr);
            let left_sz = self.pmap_node_meta(b.left).0;
            if rank < left_sz {
                node = b.left;
            } else if rank == left_sz {
                return Ok((b.key, b.val));
            } else {
                rank -= left_sz + 1;
                node = b.right;
            }
        }
        Err(RtError::OutOfBounds {
            index: usize::try_from(rank).unwrap_or(usize::MAX),
            len: 0,
        })
    }

    /// Collects all `(key, val)` entries of `map` (`PMap` or `FlatMap`) in canonical ascending key order.
    pub(crate) fn pmap_entries_inner(&self, map: Word) -> Result<Vec<(Word, Word)>, RtError> {
        if self.is_flat_map_word(map) {
            return self.flat_map_entries_sorted_inner(map);
        }
        let (_, root) = self.tree_wrapper_root(map, ObjTag::PMap)?;
        let total = usize::try_from(self.pmap_node_meta(root).0).unwrap_or(0);
        let mut out = Vec::with_capacity(total);
        let mut stack = Vec::new();
        self.push_left_spine(root, &mut stack);
        while let Some(ptr) = stack.pop() {
            let b = *self.pmap_node_ref(ptr);
            out.push((b.key, b.val));
            self.push_left_spine(b.right, &mut stack);
        }
        Ok(out)
    }

    /// Inserts or updates `(key, val)` in `old` (`O(1)` amortized on unique `FlatMap`,
    /// `O(log N)` on `PMap`).
    ///
    /// Consumes one ownership reference to `old` on `Ok` and retains `key` and `val`.
    pub(crate) fn pmap_insert_inner(
        &mut self,
        old: Word,
        key: Word,
        val: Word,
    ) -> Result<Word, RtError> {
        if self.is_flat_map_word(old) {
            return self.flat_map_insert_inner(old, key, val);
        }
        self.tree_wrapper_insert(old, ObjTag::PMap, key, val)
    }

    pub(crate) fn tree_wrapper_insert(
        &mut self,
        old: Word,
        tag: ObjTag,
        key: Word,
        val: Word,
    ) -> Result<Word, RtError> {
        let (wrapper_ptr, root) = self.tree_wrapper_root(old, tag)?;
        self.validate_orderable_key(key)?;
        if !val.is_scalar() {
            self.header_inner(val)?;
        }
        // Retain key & val before checking `is_unique_ptr` so self-insertion triggers copy.
        self.retain_live(key);
        self.retain_live(val);
        let wrapper_unique = self.is_unique_ptr(wrapper_ptr);
        let new_root = self.tree_insert_owned(wrapper_ptr, root, key, val, wrapper_unique)?;
        if wrapper_unique {
            let old_root = self.words_slice_raw(wrapper_ptr, 1)[0];
            if old_root != new_root {
                self.words_slice_mut_raw(wrapper_ptr, 1)[0] = new_root;
                self.bump_reuse_count();
                self.release_live(old_root);
            }
            return Ok(old);
        }
        let fresh = self.alloc_tree_wrapper(tag, new_root)?;
        self.release_live(old);
        Ok(fresh)
    }

    /// Walks down `root` searching for `key`, recording ancestors into `path`
    /// and counting the longest prefix of uniquely-owned ancestors when `wrapper_unique`.
    pub(crate) fn find_avl_path(
        &self,
        root: Word,
        key: Word,
        wrapper_unique: bool,
        path: &mut [PathStep; MAX_AVL_DEPTH],
    ) -> Result<(usize, usize, Option<NonNull<RcHeader>>), RtError> {
        let mut depth = 0usize;
        let mut unique_prefix = 0usize;
        let mut still_unique = wrapper_unique;
        let mut cur = root;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let b = self.pmap_node_ref(ptr);
            let ord = if let (Some(kx), Some(ky)) = (key.as_int(), b.key.as_int()) {
                kx.cmp(&ky)
            } else {
                self.cmp_words_inner(key, b.key)?
            };
            if ord == Ordering::Equal {
                return Ok((depth, unique_prefix, Some(ptr)));
            }
            if still_unique {
                if self.is_unique_ptr(ptr) {
                    unique_prefix += 1;
                } else {
                    still_unique = false;
                }
            }
            let went_left = ord == Ordering::Less;
            path[depth] = PathStep { ptr, went_left };
            depth += 1;
            cur = if went_left { b.left } else { b.right };
        }
        Ok((depth, unique_prefix, None))
    }

    /// Inserts owned `(key, val)` into `root`. Always consumes `key` and `val` (even on `Err`).
    fn tree_insert_owned(
        &mut self,
        wrapper_ptr: NonNull<RcHeader>,
        root: Word,
        key: Word,
        val: Word,
        wrapper_unique: bool,
    ) -> Result<Word, RtError> {
        let mut path = [PathStep {
            ptr: wrapper_ptr,
            went_left: false,
        }; MAX_AVL_DEPTH];
        let (depth, unique_prefix, found_ptr) =
            match self.find_avl_path(root, key, wrapper_unique, &mut path) {
                Ok(res) => res,
                Err(err) => {
                    self.release_live(key);
                    self.release_live(val);
                    return Err(err);
                }
            };
        let (child, size_delta) = match found_ptr {
            Some(ptr) => {
                if wrapper_unique && unique_prefix == depth && self.is_unique_ptr(ptr) {
                    let old_val = {
                        let b = self.pmap_node_mut(ptr);
                        let ov = b.val;
                        b.val = val;
                        ov
                    };
                    self.bump_reuse_count();
                    self.release_live(key);
                    self.release_live(old_val);
                    return Ok(root);
                }
                let b = *self.pmap_node_ref(ptr);
                self.release_live(key);
                self.retain_live(b.key);
                self.retain_live(b.left);
                self.retain_live(b.right);
                let node = self.alloc_pmap_node_owned(b.key, val, b.left, b.right)?;
                (node, 0i64)
            }
            None => {
                let node = self.alloc_pmap_node_owned(key, val, Word::unit(), Word::unit())?;
                (node, 1i64)
            }
        };
        self.rebuild_path_up(
            wrapper_ptr,
            &path[..depth],
            unique_prefix,
            child,
            size_delta,
        )
    }

    /// Rebuilds the AVL spine from bottom to top, taking exclusive ownership of `child`
    /// (and detaching each uniquely-owned ancestor before rebalancing so every node has
    /// exactly one owner at every instant).
    pub(crate) fn rebuild_path_up(
        &mut self,
        wrapper_ptr: NonNull<RcHeader>,
        path: &[PathStep],
        unique_prefix: usize,
        mut child: Word,
        size_delta: i64,
    ) -> Result<Word, RtError> {
        let rebalance = size_delta != 0;
        let mut ptr_changed = true;
        let mut height_changed = rebalance;
        let mut d = path.len();
        while d > 0 {
            d -= 1;
            let step = path[d];
            if d < unique_prefix {
                let step_word = Self::word_from_ptr(step.ptr);
                if !ptr_changed && !height_changed {
                    if size_delta == 0 {
                        return Ok(Self::word_from_ptr(path[0].ptr));
                    }
                    let b = self.pmap_node_mut(step.ptr);
                    b.size = b.size.wrapping_add_signed(size_delta);
                    child = step_word;
                    continue;
                }
                let old_h = self.pmap_node_ref(step.ptr).height;
                if ptr_changed {
                    let prev = {
                        let b = self.pmap_node_mut(step.ptr);
                        if step.went_left {
                            let p = b.left;
                            b.left = child;
                            p
                        } else {
                            let p = b.right;
                            b.right = child;
                            p
                        }
                    };
                    if prev != child {
                        self.release_live(prev);
                    }
                }
                let bf = self.refresh_pmap_node_meta(step.ptr);
                self.bump_reuse_count();
                if height_changed && !(-1..=1).contains(&bf) {
                    self.detach_unique_slot(wrapper_ptr, path, d);
                    let balanced = self.avl_balance_owned(step.ptr)?;
                    ptr_changed = balanced != step_word;
                    height_changed = self.pmap_node_meta(balanced).1 != old_h;
                    child = balanced;
                } else {
                    let new_h = self.pmap_node_ref(step.ptr).height;
                    ptr_changed = false;
                    height_changed = height_changed && (new_h != old_h);
                    child = step_word;
                }
            } else {
                child = self.rebuild_shared_step(step, child, rebalance)?;
                ptr_changed = true;
            }
        }
        Ok(child)
    }

    fn rebuild_shared_step(
        &mut self,
        step: PathStep,
        child: Word,
        rebalance: bool,
    ) -> Result<Word, RtError> {
        let b = *self.pmap_node_ref(step.ptr);
        let (l, r) = if step.went_left {
            self.retain_live(b.right);
            (child, b.right)
        } else {
            self.retain_live(b.left);
            (b.left, child)
        };
        self.retain_live(b.key);
        self.retain_live(b.val);
        let updated = self.alloc_pmap_node_ptr_owned(b.key, b.val, l, r)?;
        if rebalance {
            self.avl_balance_owned(updated)
        } else {
            Ok(Self::word_from_ptr(updated))
        }
    }
}
