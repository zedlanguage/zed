//! Persistent radix-32 balanced vector (`ObjTag::PVecRoot` + `ObjTag::PVecNode`).
//!
//! Provides `O(1)` length and tail indexing, `O(log_32 N)` (<= 6 hops for `10^9` items)
//! random lookup and persistent functional update, Perceus refcount-1 in-place reuse
//! (zero allocations on unique updates), iterative `O(1)`-stack traversal, and zero
//! native recursion.

pub(crate) mod chunk_inplace;
pub(crate) mod chunk_ops;
pub(crate) mod chunk_split;
pub(crate) mod chunk_tree;

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::chunk_tree::PVEC_MODE_CHUNK_TREE;
use crate::word::Word;

pub(crate) const PVEC_BITS: u32 = 5;
pub(crate) const PVEC_BRANCH: usize = 1 << PVEC_BITS;
pub(crate) const PVEC_MASK: u64 = (PVEC_BRANCH as u64) - 1;
pub(crate) const MAX_PVEC_DEPTH: usize = 8;

#[derive(Clone, Copy)]
pub(crate) struct PVecTarget {
    pub(crate) old: Word,
    pub(crate) ptr: NonNull<RcHeader>,
    pub(crate) body: PVecRootBody,
    pub(crate) unique: bool,
}

struct TrieFinishCtx {
    target: PVecTarget,
    copy_top: usize,
    rebuilt: Word,
    val: Word,
}

/// Returns the starting index of `tail` (always a multiple of 32).
#[inline]
pub(crate) const fn pvec_tail_offset(len: u64) -> u64 {
    if len <= PVEC_BRANCH as u64 {
        0
    } else {
        ((len - 1) >> PVEC_BITS) << PVEC_BITS
    }
}

impl RtHeap {
    /// Allocates an empty persistent vector (`len = 0`).
    pub fn alloc_pvec_empty(&mut self) -> Result<Word, RtError> {
        self.alloc_pvec_root_raw(PVecRootBody {
            len: 0,
            root: Word::unit(),
            tail: Word::unit(),
            shift: 0,
            pad: 0,
        })
    }

    /// Allocates a persistent vector populated with `items` in `O(N)` time via
    /// bottom-up 32-wide leaf chunk packing, retaining every heap element.
    pub(crate) fn alloc_pvec_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        for &w in items {
            if !w.is_scalar() {
                self.header_inner(w)?;
            }
        }
        if items.is_empty() {
            return self.alloc_pvec_empty();
        }
        self.build_pvec_from_slice(items)
    }

    pub(crate) fn alloc_pvec_root_raw(&mut self, body: PVecRootBody) -> Result<Word, RtError> {
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PVecRoot,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        })?;
        Self::write_pvec_root_at(ptr, body);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates a [`ObjTag::PVecNode`] with capacity `PVEC_BRANCH` (32) holding
    /// `items` whose ownership is transferred by the caller.
    pub(crate) fn alloc_pvec_node(&mut self, items: &[Word]) -> Result<Word, RtError> {
        let len_u32 = items.len() as u32;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PVecNode,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: PVEC_BRANCH as u32,
            reserved: 0,
        })?;
        Self::write_words_at(ptr, items);
        Ok(Self::word_from_ptr(ptr))
    }

    pub(crate) fn pvec_root_body(
        &self,
        word: Word,
    ) -> Result<(NonNull<RcHeader>, PVecRootBody), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::PVecRoot {
            return Err(RtError::TagMismatch {
                expected: ObjTag::PVecRoot,
                actual: hdr.tag,
            });
        }
        Ok((ptr, *self.pvec_root_ref(ptr)))
    }

    /// Reads element `idx < body.len` directly from an already-validated [`PVecRootBody`].
    pub(crate) fn pvec_get_from_body(&self, body: PVecRootBody, idx: u64) -> Word {
        if body.pad == PVEC_MODE_CHUNK_TREE {
            return self.chunk_tree_get(body.root, idx);
        }
        let tail_off = pvec_tail_offset(body.len);
        if idx >= tail_off {
            return self.pvec_node_words_opt(body.tail)[(idx - tail_off) as usize];
        }
        let mut node = body.root;
        let mut level = body.shift;
        loop {
            let items = self.pvec_node_words_opt(node);
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                return items[slot];
            }
            node = items[slot];
            level -= PVEC_BITS;
        }
    }

    /// Returns the logical element count of a persistent vector (or flat array) in `O(1)`.
    pub(crate) fn pvec_len_inner(&self, word: Word) -> Result<u64, RtError> {
        if let Ok(v) = self.flat_view(word) {
            return Ok(v.len as u64);
        }
        Ok(self.pvec_root_body(word)?.1.len)
    }

    /// Reads element `idx` of a persistent vector (or flat array).
    pub(crate) fn pvec_get_inner(&self, word: Word, idx: u64) -> Result<Word, RtError> {
        if self.flat_view(word).is_ok() {
            return self.flat_get_inner(word, idx);
        }
        let (_, body) = self.pvec_root_body(word)?;
        if idx >= body.len {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(idx).unwrap_or(usize::MAX),
                len: usize::try_from(body.len).unwrap_or(usize::MAX),
            });
        }
        Ok(self.pvec_get_from_body(body, idx))
    }

    /// Updates element `idx` of a persistent vector to `val`.
    ///
    /// Uses Perceus refcount-1 in-place reuse: when `old` and the nodes along the
    /// path to `idx` are uniquely owned (`refcount == 1`), updates in place with
    /// **zero heap allocations**. When shared, path-copies only shared nodes (`O(log_32 N)`).
    ///
    /// Consumes one ownership reference to `old` on `Ok` and retains `val` on `Ok`.
    pub(crate) fn pvec_set_inner(
        &mut self,
        old: Word,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        let (old_ptr, body) = self.pvec_root_body(old)?;
        if idx >= body.len {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(idx).unwrap_or(usize::MAX),
                len: usize::try_from(body.len).unwrap_or(usize::MAX),
            });
        }
        if !val.is_scalar() {
            self.header_inner(val)?;
        }
        if body.pad == PVEC_MODE_CHUNK_TREE {
            return self.pvec_set_chunk_tree(old, old_ptr, body, idx, val);
        }
        let Some(tail_ptr) = Self::opt_ptr(body.tail) else {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(idx).unwrap_or(usize::MAX),
                len: 0,
            });
        };
        // Retain `val` before checking uniqueness so `val == old` automatically triggers copy.
        self.retain_live(val);
        let target = PVecTarget {
            old,
            ptr: old_ptr,
            body,
            unique: self.is_unique_ptr(old_ptr),
        };
        let tail_off = pvec_tail_offset(body.len);
        let res = if idx >= tail_off {
            self.pvec_set_in_tail(target, tail_ptr, (idx - tail_off) as usize, val)
        } else {
            self.pvec_set_in_trie(target, idx, val)
        };
        if res.is_err() {
            self.release_live(val);
        }
        res
    }

    pub(crate) fn replace_node_slot_in_place(
        &mut self,
        ptr: NonNull<RcHeader>,
        slot: usize,
        val: Word,
    ) {
        let len = self.header_ref(ptr).len as usize;
        let prev = {
            let slice = self.words_slice_mut_raw(ptr, len);
            let prev = slice[slot];
            slice[slot] = val;
            prev
        };
        self.bump_reuse_count();
        self.release_live(prev);
    }

    fn pvec_set_in_tail(
        &mut self,
        target: PVecTarget,
        tail_ptr: NonNull<RcHeader>,
        tail_idx: usize,
        val: Word,
    ) -> Result<Word, RtError> {
        if target.unique && self.is_unique_ptr(tail_ptr) {
            self.replace_node_slot_in_place(tail_ptr, tail_idx, val);
            return Ok(target.old);
        }
        let new_tail = self.clone_node_with_slot(tail_ptr, tail_idx, val)?;
        if target.unique {
            let old_tail = target.body.tail;
            self.pvec_root_mut(target.ptr).tail = new_tail;
            self.bump_reuse_count();
            self.release_live(old_tail);
            return Ok(target.old);
        }
        let new_body = PVecRootBody {
            tail: new_tail,
            ..target.body
        };
        let fresh = match self.alloc_pvec_root_raw(new_body) {
            Ok(w) => w,
            Err(err) => {
                // `new_tail` owns `val`, so releasing `new_tail` releases `val` too;
                // retain `val` once so caller's error handler stays balanced.
                self.retain_live(val);
                self.release_live(new_tail);
                return Err(err);
            }
        };
        self.retain_live(target.body.root);
        self.release_live(target.old);
        Ok(fresh)
    }

    fn pvec_set_in_trie(
        &mut self,
        target: PVecTarget,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        let mut nodes = [target.ptr; MAX_PVEC_DEPTH];
        let mut slots = [0usize; MAX_PVEC_DEPTH];
        let mut depth = 0usize;
        let mut cur = target.body.root;
        let mut level = target.body.shift;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            nodes[depth] = ptr;
            slots[depth] = slot;
            depth += 1;
            if level == 0 {
                cur = Word::unit();
            } else {
                cur = self.pvec_node_words(ptr)[slot];
                level -= PVEC_BITS;
            }
        }
        let mut all_unique = target.unique;
        let mut highest_shared: Option<usize> = None;
        for (d, &ptr) in nodes[..depth].iter().enumerate() {
            if !all_unique || !self.is_unique_ptr(ptr) {
                all_unique = false;
                if highest_shared.is_none() {
                    highest_shared = Some(d);
                }
            }
        }
        if all_unique {
            self.replace_node_slot_in_place(nodes[depth - 1], slots[depth - 1], val);
            return Ok(target.old);
        }
        let copy_top = highest_shared.unwrap_or(0);
        let mut rebuilt = self.clone_node_with_slot(nodes[depth - 1], slots[depth - 1], val)?;
        for d in (copy_top..depth - 1).rev() {
            match self.clone_node_with_slot(nodes[d], slots[d], rebuilt) {
                Ok(parent) => rebuilt = parent,
                Err(err) => {
                    self.retain_live(val);
                    self.release_live(rebuilt);
                    return Err(err);
                }
            }
        }
        let ctx = TrieFinishCtx {
            target,
            copy_top,
            rebuilt,
            val,
        };
        self.finish_trie_update(ctx, &nodes, &slots)
    }

    fn finish_trie_update(
        &mut self,
        ctx: TrieFinishCtx,
        nodes: &[NonNull<RcHeader>; MAX_PVEC_DEPTH],
        slots: &[usize; MAX_PVEC_DEPTH],
    ) -> Result<Word, RtError> {
        if ctx.copy_top > 0 {
            self.replace_node_slot_in_place(
                nodes[ctx.copy_top - 1],
                slots[ctx.copy_top - 1],
                ctx.rebuilt,
            );
            return Ok(ctx.target.old);
        }
        if ctx.target.unique {
            let old_root = ctx.target.body.root;
            self.pvec_root_mut(ctx.target.ptr).root = ctx.rebuilt;
            self.bump_reuse_count();
            self.release_live(old_root);
            return Ok(ctx.target.old);
        }
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            root: ctx.rebuilt,
            ..ctx.target.body
        }) {
            Ok(w) => w,
            Err(err) => {
                self.retain_live(ctx.val);
                self.release_live(ctx.rebuilt);
                return Err(err);
            }
        };
        self.retain_live(ctx.target.body.tail);
        self.release_live(ctx.target.old);
        Ok(fresh)
    }

    /// Clones a `PVecNode` replacing `slot` with `new_owned_child` (transfers ownership
    /// of `new_owned_child` into the new node and retains all other copied slots).
    pub(crate) fn clone_node_with_slot(
        &mut self,
        src_ptr: NonNull<RcHeader>,
        slot: usize,
        new_owned_child: Word,
    ) -> Result<Word, RtError> {
        let len = self.header_ref(src_ptr).len as usize;
        let fresh = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PVecNode,
            aux: 0,
            flags: 0,
            len: len as u32,
            cap: PVEC_BRANCH as u32,
            reserved: 0,
        })?;
        for i in 0..len {
            let item = if i == slot {
                new_owned_child
            } else {
                let existing = self.words_slice_raw(src_ptr, len)[i];
                self.retain_live(existing);
                existing
            };
            Self::write_word_at(fresh, i, item);
        }
        Ok(Self::word_from_ptr(fresh))
    }

    fn pvec_for_each_body(&self, body: PVecRootBody, mut visit: impl FnMut(Word)) {
        if body.pad == PVEC_MODE_CHUNK_TREE {
            self.pvec_for_each_chunk_tree(body.root, visit);
            return;
        }
        if let Some(root_ptr) = Self::opt_ptr(body.root) {
            let mut stack = vec![(root_ptr, body.shift)];
            while let Some((ptr, level)) = stack.pop() {
                let items = self.pvec_node_words(ptr);
                if level == 0 {
                    for &w in items {
                        visit(w);
                    }
                } else {
                    for &child in items.iter().rev() {
                        if let Some(child_ptr) = Self::opt_ptr(child) {
                            stack.push((child_ptr, level - PVEC_BITS));
                        }
                    }
                }
            }
        }
        for &w in self.pvec_node_words_opt(body.tail) {
            visit(w);
        }
    }

    /// Visits every element of a persistent vector (or flat array) left-to-right in `O(N)`.
    pub(crate) fn pvec_for_each_inner(
        &self,
        word: Word,
        visit: impl FnMut(Word),
    ) -> Result<(), RtError> {
        if self.flat_view(word).is_ok() {
            return self.flat_for_each_inner(word, visit);
        }
        let (_, body) = self.pvec_root_body(word)?;
        self.pvec_for_each_body(body, visit);
        Ok(())
    }

    /// Materializes a persistent vector (or flat array) into a Rust `Vec<Word>` in `O(N)`.
    pub(crate) fn pvec_to_vec_inner(&self, word: Word) -> Result<Vec<Word>, RtError> {
        if self.flat_view(word).is_ok() {
            return self.flat_to_words_inner(word);
        }
        let (_, body) = self.pvec_root_body(word)?;
        let cap = usize::try_from(body.len).unwrap_or(0);
        let mut out = Vec::with_capacity(cap);
        self.pvec_for_each_body(body, |w| out.push(w));
        Ok(out)
    }

    /// Slices `vec[start..end]` into a persistent vector retaining sliced items.
    ///
    /// Full-range slices (`0..len`) return a retained handle to `word` in `O(1)`
    /// with zero allocations; wide partial slices (`> 2 * PVEC_BRANCH`) promote
    /// to a chunk-tree root in `O(1)` and slice structurally in `O(log n)` with
    /// zero interior leaf copies; narrow slices pack compact leaves directly.
    pub(crate) fn pvec_slice_inner(
        &mut self,
        word: Word,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        let (_, body) = self.pvec_root_body(word)?;
        if start > end || end > body.len {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(end.max(start)).unwrap_or(usize::MAX),
                len: usize::try_from(body.len).unwrap_or(usize::MAX),
            });
        }
        if start == 0 && end == body.len {
            self.retain_live(word);
            return Ok(word);
        }
        if start == end {
            return self.alloc_pvec_empty();
        }
        if body.pad == PVEC_MODE_CHUNK_TREE {
            return self.pvec_slice_chunk_tree(body, start, end);
        }
        if end - start > (2 * PVEC_BRANCH) as u64 {
            let tree = self.pvec_to_chunk_tree_root(body)?;
            let res = self.pvec_slice_chunk_tree(
                PVecRootBody {
                    len: body.len,
                    root: tree,
                    tail: Word::unit(),
                    shift: 0,
                    pad: PVEC_MODE_CHUNK_TREE,
                },
                start,
                end,
            );
            self.release_live(tree);
            return res;
        }
        self.build_pvec_from_range(body, start, end)
    }
}
