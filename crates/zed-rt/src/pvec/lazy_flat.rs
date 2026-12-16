//! Lazy radix-32 persistent vector overlay (`PVEC_MODE_LAZY_FLAT`, `body.pad == 2`)
//! backed by an immutable shared `FlatI64`/`FlatF64` array stored in `body.tail`.
//!
//! Unmaterialized internal slots hold `Word::unit()`, so reads fall straight through to
//! `body.tail` in `O(log_32 N)`, single-element edits materialize only one 32-element leaf
//! along the `O(log_32 N)` spine (constant depth 1 for `33..=1024`, depth 2 for
//! `1025..=32768`), and unique (`rc == 1`) sequential updates mutate materialized leaves
//! and attach new leaves into unique parents in place.

#![forbid(unsafe_code)]

use std::ptr::NonNull;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::{MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, PVEC_MASK};
use crate::word::Word;

/// `PVecRootBody.pad` tag for lazy radix-32 overlay backed by a flat array in `body.tail`.
pub(crate) const PVEC_MODE_LAZY_FLAT: u32 = 2;

/// Smallest radix-32 root shift whose capacity `(32 << shift)` covers `len`.
#[inline]
pub(crate) const fn lazy_flat_shift(len: u64) -> u32 {
    let mut shift = 0u32;
    while ((PVEC_BRANCH as u64) << shift) < len {
        shift += PVEC_BITS;
    }
    shift
}

impl RtHeap {
    /// Reads element `idx < body.len` from a `PVEC_MODE_LAZY_FLAT` vector in `O(log_32 N)`.
    pub(crate) fn pvec_get_lazy_flat(&self, body: PVecRootBody, idx: u64) -> Word {
        let mut node = body.root;
        let mut level = body.shift;
        while let Some(ptr) = Self::opt_ptr(node) {
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            let words = self.pvec_node_words(ptr);
            if level == 0 {
                return words[slot];
            }
            node = words[slot];
            level -= PVEC_BITS;
        }
        let Some(flat_ptr) = Self::opt_ptr(body.tail) else {
            return Word::unit();
        };
        self.flat_get_ptr(flat_ptr, idx as usize)
    }

    /// Visits every element of a `PVEC_MODE_LAZY_FLAT` vector in left-to-right order.
    pub(crate) fn pvec_for_each_lazy_flat(&self, body: PVecRootBody, mut visit: impl FnMut(Word)) {
        for i in 0..body.len {
            visit(self.pvec_get_lazy_flat(body, i));
        }
    }

    /// Allocates a materialized leaf for the 32-element block containing `idx`, reading
    /// untouched slots from `flat` (up to `valid_len`) and placing an already-retained `val`
    /// at `idx & 31` (or appending `val` at `idx == valid_len` for `push`).
    pub(super) fn alloc_lazy_leaf_with(
        &mut self,
        flat: Word,
        valid_len: u64,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        let block_start = (idx as usize) & !(PVEC_BRANCH - 1);
        let eff_len = (valid_len as usize).max((idx as usize) + 1);
        let block_end = (block_start + PVEC_BRANCH).min(eff_len);
        let block_len = block_end - block_start;
        let flat_ptr = Self::ptr_of(flat)?;
        let flat_len = Self::header_len_raw(flat_ptr) as usize;
        let mut buf = [Word::unit(); PVEC_BRANCH];
        for (k, slot) in buf[..block_len].iter_mut().enumerate() {
            let pos = block_start + k;
            if pos < flat_len {
                *slot = self.flat_get_ptr(flat_ptr, pos);
            }
        }
        buf[(idx as usize) - block_start] = val;
        self.alloc_pvec_node(&buf[..block_len])
    }

    /// Wraps `child` (owned, at `child_shift`) in fresh 32-slot internal nodes up to
    /// `target_shift` along `idx`. On error, releases `child` and all partial parents.
    pub(super) fn wrap_lazy_chain(
        &mut self,
        mut child: Word,
        mut cur_shift: u32,
        target_shift: u32,
        idx: u64,
    ) -> Result<Word, RtError> {
        while cur_shift < target_shift {
            cur_shift += PVEC_BITS;
            let mut slots = [Word::unit(); PVEC_BRANCH];
            slots[((idx >> cur_shift) & PVEC_MASK) as usize] = child;
            match self.alloc_pvec_node(&slots) {
                Ok(parent) => child = parent,
                Err(err) => {
                    self.release_live(child);
                    return Err(err);
                }
            }
        }
        Ok(child)
    }

    /// Zero-copy `O(log_32 N)` shared `set` on a `FlatI64`/`FlatF64` array.
    /// Consumes `old` and retains `val` on `Ok`.
    pub(crate) fn flat_shared_set_lazy(
        &mut self,
        old: Word,
        len: usize,
        idx: usize,
        val: Word,
    ) -> Result<Word, RtError> {
        let shift = lazy_flat_shift(len as u64);
        self.retain_live(val);
        let leaf = match self.alloc_lazy_leaf_with(old, len as u64, idx as u64, val) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(val);
                return Err(err);
            }
        };
        let root = self.wrap_lazy_chain(leaf, 0, shift, idx as u64)?;
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: len as u64,
            root,
            tail: old,
            shift,
            pad: PVEC_MODE_LAZY_FLAT,
        }) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(root);
                return Err(err);
            }
        };
        Ok(fresh)
    }

    /// Updates element `idx < body.len` on a `PVEC_MODE_LAZY_FLAT` vector in `O(log_32 N)`.
    /// Mutates in place when the root and touched path are uniquely owned (`rc == 1`).
    pub(crate) fn pvec_set_lazy_flat(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        self.retain_live(val);
        if self.is_unique_ptr(old_ptr)
            && let Some(reused) = self.lazy_flat_set_in_place(old, old_ptr, body, idx, val)?
        {
            return Ok(reused);
        }
        let new_root = self.lazy_flat_set_copy(body, idx, val)?;
        self.retain_live(body.tail);
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: body.len,
            root: new_root,
            tail: body.tail,
            shift: body.shift,
            pad: PVEC_MODE_LAZY_FLAT,
        }) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(new_root);
                self.release_live(body.tail);
                return Err(err);
            }
        };
        self.release_live(old);
        Ok(fresh)
    }

    /// In-place `set` on a uniquely owned `PVEC_MODE_LAZY_FLAT` vector. Expects `val` already
    /// retained; consumes `val` on `Ok(Some(_))` or `Err(_)`, leaves it retained on `Ok(None)`.
    fn lazy_flat_set_in_place(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        idx: u64,
        val: Word,
    ) -> Result<Option<Word>, RtError> {
        let _ = old_ptr;
        let mut cur = body.root;
        let mut level = body.shift;
        while let Some(ptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(ptr) {
                return Ok(None);
            }
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                self.replace_node_slot_in_place(ptr, slot, val);
                return Ok(Some(old));
            }
            let next = self.pvec_node_words(ptr)[slot];
            if Self::opt_ptr(next).is_none() {
                let leaf = match self.alloc_lazy_leaf_with(body.tail, body.len, idx, val) {
                    Ok(w) => w,
                    Err(err) => {
                        self.release_live(val);
                        return Err(err);
                    }
                };
                let sub = self.wrap_lazy_chain(leaf, 0, level - PVEC_BITS, idx)?;
                Self::write_word_at(ptr, slot, sub);
                self.bump_reuse_count();
                return Ok(Some(old));
            }
            cur = next;
            level -= PVEC_BITS;
        }
        Ok(None)
    }

    /// Persistent path-copy `set` on `PVEC_MODE_LAZY_FLAT`. Expects `val` already retained;
    /// consumes `val` on both `Ok(_)` and `Err(_)`.
    fn lazy_flat_set_copy(
        &mut self,
        body: PVecRootBody,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        let mut nodes = [NonNull::dangling(); MAX_PVEC_DEPTH];
        let mut slots = [0usize; MAX_PVEC_DEPTH];
        let mut depth = 0usize;
        let mut cur = body.root;
        let mut level = body.shift;
        let mut child = loop {
            let Some(ptr) = Self::opt_ptr(cur) else {
                let leaf = match self.alloc_lazy_leaf_with(body.tail, body.len, idx, val) {
                    Ok(w) => w,
                    Err(err) => {
                        self.release_live(val);
                        return Err(err);
                    }
                };
                break self.wrap_lazy_chain(leaf, 0, level, idx)?;
            };
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                match self.clone_node_with_slot(ptr, slot, val) {
                    Ok(w) => break w,
                    Err(err) => {
                        self.release_live(val);
                        return Err(err);
                    }
                }
            }
            nodes[depth] = ptr;
            slots[depth] = slot;
            depth += 1;
            cur = self.pvec_node_words(ptr)[slot];
            level -= PVEC_BITS;
        };
        for d in (0..depth).rev() {
            match self.clone_node_with_slot(nodes[d], slots[d], child) {
                Ok(parent) => child = parent,
                Err(err) => {
                    self.release_live(child);
                    return Err(err);
                }
            }
        }
        Ok(child)
    }

    /// Slices `[start..end]` from a `PVEC_MODE_LAZY_FLAT` vector.
    pub(crate) fn pvec_slice_lazy_flat(
        &mut self,
        body: PVecRootBody,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        let mut items = Vec::with_capacity((end - start) as usize);
        for i in start..end {
            items.push(self.pvec_get_lazy_flat(body, i));
        }
        self.alloc_pvec_inner(&items)
    }

    /// Converts a `PVEC_MODE_LAZY_FLAT` vector into an owned chunk-tree root (used by `concat`).
    pub(crate) fn lazy_flat_to_chunk_tree_root(
        &mut self,
        body: PVecRootBody,
    ) -> Result<Word, RtError> {
        let mut items = Vec::with_capacity(body.len as usize);
        for i in 0..body.len {
            items.push(self.pvec_get_lazy_flat(body, i));
        }
        self.chunk_tree_from_slice(&items)
    }
}

#[cfg(test)]
mod unit_tests {
    use crate::heap::RtHeap;
    use crate::word::Word;

    #[test]
    fn lazy_flat_to_chunk_tree_root_preserves_elements() {
        let mut heap = RtHeap::new();
        let items: Vec<i64> = (0..100).collect();
        let base = heap.alloc_flat_i64(&items, 100).unwrap();
        heap.retain_live(base);
        let v = heap.flat_set_inner(base, 5, Word::int(555)).unwrap();
        let (_, body) = heap.pvec_root_body(v).unwrap();
        let tree = heap.lazy_flat_to_chunk_tree_root(body).unwrap();
        assert_eq!(heap.chunk_tree_get(tree, 5), Word::int(555));
        assert_eq!(heap.chunk_tree_get(tree, 99), Word::int(99));
        heap.release_live(tree);
        heap.release_live(v);
        heap.release_live(base);
        assert_eq!(heap.live_objects(), 0);
    }
}
