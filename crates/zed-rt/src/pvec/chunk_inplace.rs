//! Perceus refcount-1 in-place fast paths for `PVEC_MODE_CHUNK_TREE` (`push` and `set`),
//! zero-allocation on leaf fills and `O(1)` amortized on radix-32 rightmost chunk growth
//! (`design/03-04 §4.5`), 100% safe (delegates raw slot writes to existing [`RtHeap`] helpers).

#![forbid(unsafe_code)]

use std::ptr::NonNull;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::chunk_tree::{
    CHUNK_SLOT_ELEMS, CHUNK_SLOT_LEN, CHUNK_SLOT_NODE, CHUNK_SLOT_SHIFT, CHUNK_TUPLE_LEN,
    ChunkPayload, MAX_CHUNK_DEPTH,
};
use crate::pvec::{MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, PVEC_MASK};
use crate::word::Word;

/// Zero-copy borrowed leaf view of a persistent vector for direct parallel reduction.
pub(crate) enum PVecView<'a> {
    Empty,
    Single(&'a [Word]),
    Leaves(usize, Vec<&'a [Word]>),
    ChunkTree,
}

const MAX_CHUNK_RADIX_SHIFT: u32 = ((MAX_PVEC_DEPTH as u32) - 1) * PVEC_BITS;

impl RtHeap {
    /// Appends an already-retained `val` into the rightmost chunk of a uniquely owned
    /// `PVEC_MODE_CHUNK_TREE` vector in `O(1)` amortized time and allocation.
    ///
    /// Callers MUST retain `val` before invoking this helper so self-insertion
    /// (`val == old` or aliasing any spine/radix node) bumps `rc >= 2` and falls back
    /// cleanly to the persistent copy path with zero reference cycles. On `Ok(None)` or
    /// `Err(_)`, caller's retained reference to `val` remains intact and `old` is untouched.
    pub(crate) fn chunk_push_in_place(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        val: Word,
    ) -> Result<Option<Word>, RtError> {
        if !self.is_unique_ptr(old_ptr) {
            return Ok(None);
        }
        let mut spine = [old_ptr; MAX_CHUNK_DEPTH];
        let mut depth = 0usize;
        let mut cur = body.root;
        while let Some(ptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(ptr) {
                return Ok(None);
            }
            spine[depth] = ptr;
            depth += 1;
            cur = self.read_chunk_node(ptr).right;
        }
        if depth == 0 {
            return Ok(None);
        }
        let last_ptr = spine[depth - 1];
        let last = self.read_chunk_node(last_ptr);
        let Some(updated_root) = self.chunk_radix_push_in_place(last.chunk, val)? else {
            return Ok(None);
        };
        for &anc_ptr in &spine[..depth - 1] {
            let words = self.words_slice_mut_raw(anc_ptr, CHUNK_TUPLE_LEN);
            let next_elems = words[CHUNK_SLOT_ELEMS]
                .as_int()
                .unwrap_or(0)
                .saturating_add(1);
            words[CHUNK_SLOT_ELEMS] = Word::int(next_elems);
        }
        {
            let words = self.words_slice_mut_raw(last_ptr, CHUNK_TUPLE_LEN);
            let next_elems = words[CHUNK_SLOT_ELEMS]
                .as_int()
                .unwrap_or(0)
                .saturating_add(1);
            let next_len = words[CHUNK_SLOT_LEN]
                .as_int()
                .unwrap_or(0)
                .saturating_add(1);
            words[CHUNK_SLOT_ELEMS] = Word::int(next_elems);
            words[CHUNK_SLOT_LEN] = Word::int(next_len);
            if let Some((new_root, new_shift)) = updated_root {
                words[CHUNK_SLOT_NODE] = new_root;
                words[CHUNK_SLOT_SHIFT] = Word::int(i64::from(new_shift));
            }
        }
        self.pvec_root_mut(old_ptr).len = body.len + 1;
        self.bump_reuse_count();
        Ok(Some(old))
    }

    /// Appends `val` into `chunk`'s left-packed radix-32 subtree in place, returning:
    /// - `Ok(Some(None))` when mutated strictly inside existing `chunk.node` / `chunk.shift`,
    /// - `Ok(Some(Some((new_root, new_shift))))` when a full chunk grew one radix level,
    /// - `Ok(None)` when a shared radix node prevents in-place append (state untouched).
    fn chunk_radix_push_in_place(
        &mut self,
        chunk: ChunkPayload,
        val: Word,
    ) -> Result<Option<Option<(Word, u32)>>, RtError> {
        let cap_at_shift = (PVEC_BRANCH as u64) << chunk.shift;
        if chunk.len == cap_at_shift {
            if chunk.shift + PVEC_BITS > MAX_CHUNK_RADIX_SHIFT {
                return Ok(None);
            }
            let branch = self.alloc_radix_tail_chain(chunk.shift, val)?;
            let new_root = match self.alloc_pvec_node(&[chunk.node, branch]) {
                Ok(w) => w,
                Err(err) => {
                    self.retain_live(val);
                    self.release_live(branch);
                    return Err(err);
                }
            };
            return Ok(Some(Some((new_root, chunk.shift + PVEC_BITS))));
        }
        let idx = chunk.len;
        let mut cur = chunk.node;
        let mut level = chunk.shift;
        while let Some(ptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(ptr) {
                return Ok(None);
            }
            let hdr = self.header_ref(ptr);
            let nlen = hdr.len as usize;
            let ncap = (hdr.cap as usize).min(PVEC_BRANCH);
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                if nlen >= ncap || slot != nlen {
                    return Ok(None);
                }
                Self::write_word_at(ptr, nlen, val);
                self.set_header_len(ptr, (nlen + 1) as u32);
                return Ok(Some(None));
            }
            if slot < nlen {
                cur = self.pvec_node_words(ptr)[slot];
                level -= PVEC_BITS;
            } else {
                if nlen >= ncap || slot != nlen {
                    return Ok(None);
                }
                let branch = self.alloc_radix_tail_chain(level - PVEC_BITS, val)?;
                Self::write_word_at(ptr, nlen, branch);
                self.set_header_len(ptr, (nlen + 1) as u32);
                return Ok(Some(None));
            }
        }
        Ok(None)
    }

    /// Allocates a single-element radix-32 chain of height `shift / PVEC_BITS` holding `val`.
    /// On `Err(_)`, restores caller's retained reference to `val` and frees all partial nodes.
    fn alloc_radix_tail_chain(&mut self, shift: u32, val: Word) -> Result<Word, RtError> {
        let mut child = self.alloc_pvec_node(&[val])?;
        let mut cur_shift = 0u32;
        while cur_shift < shift {
            match self.alloc_pvec_node(&[child]) {
                Ok(parent) => child = parent,
                Err(err) => {
                    self.retain_live(val);
                    self.release_live(child);
                    return Err(err);
                }
            }
            cur_shift += PVEC_BITS;
        }
        Ok(child)
    }

    /// Replaces element `idx` with an already-retained `val` in place on a uniquely
    /// owned `PVEC_MODE_CHUNK_TREE` vector with zero heap allocations.
    ///
    /// Callers MUST retain `val` before invoking this helper (and release `val` if it
    /// returns `None`) so self-insertion (`val == old`) sees `rc >= 2` and falls back
    /// cleanly to the persistent copy path with zero reference cycles.
    pub(crate) fn chunk_set_in_place(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        mut idx: u64,
        val: Word,
    ) -> Option<Word> {
        if !self.is_unique_ptr(old_ptr) {
            return None;
        }
        let mut cur = body.root;
        while let Some(ptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(ptr) {
                return None;
            }
            let cn = self.read_chunk_node(ptr);
            if idx < cn.left_elems {
                cur = cn.left;
            } else if idx < cn.left_elems + cn.chunk.len {
                return self.chunk_radix_set_in_place(old, cn.chunk, idx - cn.left_elems, val);
            } else {
                idx -= cn.left_elems + cn.chunk.len;
                cur = cn.right;
            }
        }
        None
    }

    fn chunk_radix_set_in_place(
        &mut self,
        old: Word,
        chunk: ChunkPayload,
        local_idx: u64,
        val: Word,
    ) -> Option<Word> {
        let mut cur = chunk.node;
        let mut level = chunk.shift;
        while let Some(nptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(nptr) {
                return None;
            }
            let slot = ((local_idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                self.replace_node_slot_in_place(nptr, slot, val);
                return Some(old);
            }
            cur = self.pvec_node_words(nptr)[slot];
            level -= PVEC_BITS;
        }
        None
    }

    /// Borrows a zero-copy leaf view of a `PVecRoot` for direct parallel reduction.
    ///
    /// For standard radix-32 vectors, every leaf except possibly the last holds
    /// exactly `32 = 2^5` elements, so canonical tree splitting over the leaf
    /// headers is bit-identical to splitting over all elements directly.
    pub(crate) fn pvec_view_inner(&self, word: Word) -> Result<PVecView<'_>, RtError> {
        let (_, body) = self.pvec_root_body(word)?;
        if body.len == 0 {
            return Ok(PVecView::Empty);
        }
        if body.pad != 0 {
            return Ok(PVecView::ChunkTree);
        }
        let tail = self.pvec_node_words_opt(body.tail);
        let Some(root_ptr) = Self::opt_ptr(body.root) else {
            return Ok(PVecView::Single(tail));
        };
        let len = usize::try_from(body.len).unwrap_or(0);
        let mut leaves = Vec::with_capacity(len.div_ceil(PVEC_BRANCH));
        let mut stack = vec![(root_ptr, body.shift)];
        while let Some((ptr, level)) = stack.pop() {
            let items = self.pvec_node_words(ptr);
            if level == 0 {
                leaves.push(items);
            } else {
                for &child in items.iter().rev() {
                    if let Some(child_ptr) = Self::opt_ptr(child) {
                        stack.push((child_ptr, level - PVEC_BITS));
                    }
                }
            }
        }
        if !tail.is_empty() {
            leaves.push(tail);
        }
        Ok(PVecView::Leaves(len, leaves))
    }
}

#[cfg(test)]
mod inplace_guard_tests {
    use crate::pvec::{PVEC_MODE_CHUNK_TREE, PVecRootBody};
    use crate::{RtHeap, Word};

    #[test]
    fn chunk_push_in_place_returns_none_on_empty_chunk_tree_root() {
        let mut heap = RtHeap::new();
        let body = PVecRootBody {
            len: 0,
            shift: PVEC_MODE_CHUNK_TREE,
            pad: 0,
            root: Word::unit(),
            tail: Word::unit(),
        };
        let empty = heap.alloc_pvec_root_raw(body).expect("root");
        let ptr = RtHeap::ptr_of(empty).expect("ptr");
        let res = heap
            .chunk_push_in_place(empty, ptr, body, Word::int(7))
            .expect("guard");
        assert!(res.is_none());
        heap.release_live(empty);
        assert_eq!(heap.live_objects(), 0);
    }
}
