//! Persistent radix-32 vector `pop` operation with Perceus refcount-1 in-place
//! tail and trie-spine reuse (`O(1)` amortized pop, zero native recursion).

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::chunk_tree::PVEC_MODE_CHUNK_TREE;
use crate::pvec::{MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, PVEC_MASK, PVecTarget};
use crate::word::Word;

impl RtHeap {
    /// Pops the last element from persistent vector `old`, returning `(new_vec, popped_val)`.
    ///
    /// Consumes one ownership reference to `old` on `Ok`; both returned words are owned
    /// by the caller. Uses Perceus in-place reuse when uniquely owned.
    #[inline]
    pub(crate) fn pvec_pop_inner(&mut self, old: Word) -> Result<(Word, Word), RtError> {
        let (old_ptr, body) = self.pvec_root_body(old)?;
        if body.len == 0 {
            return Err(RtError::OutOfBounds { index: 0, len: 0 });
        }
        if body.pad != 0 {
            return if body.pad == PVEC_MODE_CHUNK_TREE {
                self.pvec_pop_chunk_tree(old, body)
            } else {
                self.pvec_pop_lazy_flat(old, old_ptr, body)
            };
        }
        let Some(tail_ptr) = Self::opt_ptr(body.tail) else {
            return Err(RtError::OutOfBounds { index: 0, len: 0 });
        };
        let unique = self.is_unique_ptr(old_ptr);
        let tail_len = self.header_ref(tail_ptr).len as usize;
        if tail_len > 1 && unique && self.is_unique_ptr(tail_ptr) {
            let popped = self.pvec_node_words(tail_ptr)[tail_len - 1];
            self.set_header_len(tail_ptr, (tail_len - 1) as u32);
            self.pvec_root_mut(old_ptr).len = body.len - 1;
            self.bump_reuse_count();
            return Ok((old, popped));
        }
        let target = PVecTarget {
            old,
            ptr: old_ptr,
            body,
            unique,
        };
        if body.len == 1 {
            return self.pvec_pop_singleton(target, tail_ptr);
        }
        if tail_len > 1 {
            return self.pvec_pop_in_tail(target, tail_ptr, tail_len);
        }
        self.pvec_pop_underflow_tail(target, tail_ptr)
    }

    /// Pops the last element from `old` and returns an owned 2-tuple `(new_vec, popped)`.
    ///
    /// Pre-allocates the 2-tuple before mutating or consuming `old` so that `old` remains
    /// strictly untouched and unconsumed on every `Err` (including `OutOfMemory`).
    pub(crate) fn pvec_pop_tuple(&mut self, old: Word) -> Result<Word, RtError> {
        let len = self.pvec_len_inner(old)?;
        if len == 0 {
            return Err(RtError::OutOfBounds { index: 0, len: 0 });
        }
        let tup_ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 2,
            cap: 2,
            reserved: 0,
        })?;
        Self::write_words_at(tup_ptr, &[Word::unit(), Word::unit()]);
        let tup = Self::word_from_ptr(tup_ptr);
        match self.pvec_pop_inner(old) {
            Ok((new_vec, popped)) => {
                Self::write_words_at(tup_ptr, &[new_vec, popped]);
                Ok(tup)
            }
            Err(err) => {
                self.release_live(tup);
                Err(err)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn pvec_pop_singleton(
        &mut self,
        target: PVecTarget,
        tail_ptr: NonNull<RcHeader>,
    ) -> Result<(Word, Word), RtError> {
        let popped = self.pvec_node_words(tail_ptr)[0];
        self.retain_live(popped);
        if target.unique {
            let old_tail = target.body.tail;
            *self.pvec_root_mut(target.ptr) = PVecRootBody {
                len: 0,
                root: Word::unit(),
                tail: Word::unit(),
                shift: 0,
                pad: 0,
            };
            self.bump_reuse_count();
            self.release_live(old_tail);
            return Ok((target.old, popped));
        }
        let empty = match self.alloc_pvec_empty() {
            Ok(w) => w,
            Err(err) => {
                self.release_live(popped);
                return Err(err);
            }
        };
        self.release_live(target.old);
        Ok((empty, popped))
    }

    #[cold]
    #[inline(never)]
    fn pvec_pop_in_tail(
        &mut self,
        target: PVecTarget,
        tail_ptr: NonNull<RcHeader>,
        tail_len: usize,
    ) -> Result<(Word, Word), RtError> {
        let popped = self.pvec_node_words(tail_ptr)[tail_len - 1];
        let new_tail = self.clone_node_truncate(tail_ptr, tail_len - 1)?;
        self.retain_live(popped);
        if target.unique {
            let old_tail = target.body.tail;
            let r = self.pvec_root_mut(target.ptr);
            r.tail = new_tail;
            r.len = target.body.len - 1;
            self.bump_reuse_count();
            self.release_live(old_tail);
            return Ok((target.old, popped));
        }
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: target.body.len - 1,
            tail: new_tail,
            ..target.body
        }) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(popped);
                self.release_live(new_tail);
                return Err(err);
            }
        };
        self.retain_live(target.body.root);
        self.release_live(target.old);
        Ok((fresh, popped))
    }

    #[cold]
    #[inline(never)]
    fn pvec_pop_underflow_tail(
        &mut self,
        target: PVecTarget,
        tail_ptr: NonNull<RcHeader>,
    ) -> Result<(Word, Word), RtError> {
        let body = target.body;
        let popped = self.pvec_node_words(tail_ptr)[0];
        let leaf_idx = body.len - 2;
        let new_tail = self.pvec_leaf_for(body.root, body.shift, leaf_idx);
        self.retain_live(new_tail);
        self.retain_live(popped);
        let (mut new_root, mut new_shift) = match self.pvec_pop_trie_leaf(
            target.ptr,
            body.root,
            body.shift,
            leaf_idx,
            target.unique,
        ) {
            Ok(r) => (r, body.shift),
            Err(err) => {
                self.release_live(new_tail);
                self.release_live(popped);
                return Err(err);
            }
        };
        if new_root.is_unit() {
            new_shift = 0;
        } else if new_shift > 0 {
            let root_items = self.pvec_node_words_opt(new_root);
            if root_items.len() == 1 {
                let sole = root_items[0];
                self.retain_live(sole);
                if new_root != body.root {
                    self.release_live(new_root);
                }
                new_root = sole;
                new_shift -= PVEC_BITS;
            }
        }
        if target.unique {
            let old_root = body.root;
            let old_tail = body.tail;
            *self.pvec_root_mut(target.ptr) = PVecRootBody {
                len: body.len - 1,
                root: new_root,
                tail: new_tail,
                shift: new_shift,
                pad: 0,
            };
            self.bump_reuse_count();
            if old_root != new_root {
                self.release_live(old_root);
            }
            self.release_live(old_tail);
            return Ok((target.old, popped));
        }
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: body.len - 1,
            root: new_root,
            tail: new_tail,
            shift: new_shift,
            pad: 0,
        }) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(new_root);
                self.release_live(new_tail);
                self.release_live(popped);
                return Err(err);
            }
        };
        self.release_live(target.old);
        Ok((fresh, popped))
    }

    fn pvec_leaf_for(&self, mut node: Word, mut level: u32, idx: u64) -> Word {
        while level > 0 {
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            node = self.pvec_node_words_opt(node)[slot];
            level -= PVEC_BITS;
        }
        node
    }

    fn pvec_pop_trie_leaf(
        &mut self,
        sentinel: NonNull<RcHeader>,
        root: Word,
        shift: u32,
        idx: u64,
        root_unique: bool,
    ) -> Result<Word, RtError> {
        if shift == 0 {
            return Ok(Word::unit());
        }
        let mut path = [sentinel; MAX_PVEC_DEPTH];
        let mut slots = [0usize; MAX_PVEC_DEPTH];
        let mut depth = 0usize;
        let mut cur = root;
        let mut level = shift;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            path[depth] = ptr;
            slots[depth] = slot;
            depth += 1;
            if level == PVEC_BITS {
                cur = Word::unit();
            } else {
                cur = self.pvec_node_words(ptr)[slot];
                level -= PVEC_BITS;
            }
        }
        let unique_prefix = self.pvec_unique_prefix(root_unique, &path[..depth]);
        let mut child = Word::unit();
        let mut d = depth;
        while d > unique_prefix {
            d -= 1;
            if child.is_unit() {
                if slots[d] == 0 {
                    continue;
                }
                child = self.clone_node_truncate(path[d], slots[d])?;
            } else {
                match self.clone_node_with_slot(path[d], slots[d], child) {
                    Ok(parent) => child = parent,
                    Err(err) => {
                        self.release_live(child);
                        return Err(err);
                    }
                }
            }
        }
        if unique_prefix == 0 {
            return Ok(child);
        }
        let mut u = unique_prefix;
        while child.is_unit() && u > 0 {
            u -= 1;
            if slots[u] > 0 {
                let t_ptr = path[u];
                let removed = self.pvec_node_words(t_ptr)[slots[u]];
                self.set_header_len(t_ptr, slots[u] as u32);
                self.bump_reuse_count();
                self.release_live(removed);
                return Ok(root);
            }
        }
        if child.is_unit() {
            return Ok(Word::unit());
        }
        self.replace_node_slot_in_place(path[u - 1], slots[u - 1], child);
        Ok(root)
    }

    fn clone_node_truncate(
        &mut self,
        src_ptr: NonNull<RcHeader>,
        new_len: usize,
    ) -> Result<Word, RtError> {
        let fresh = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PVecNode,
            aux: 0,
            flags: 0,
            len: new_len as u32,
            cap: PVEC_BRANCH as u32,
            reserved: 0,
        })?;
        for i in 0..new_len {
            let existing = self.words_slice_raw(src_ptr, new_len)[i];
            self.retain_live(existing);
            Self::write_word_at(fresh, i, existing);
        }
        Ok(Self::word_from_ptr(fresh))
    }

    pub(crate) fn pvec_unique_prefix(
        &self,
        root_unique: bool,
        path: &[NonNull<RcHeader>],
    ) -> usize {
        if !root_unique {
            return 0;
        }
        let mut count = 0usize;
        for &ptr in path {
            if self.is_unique_ptr(ptr) {
                count += 1;
            } else {
                break;
            }
        }
        count
    }

    pub(crate) fn pack_pvec_levels(
        &mut self,
        mut level: Vec<Word>,
        tail: Word,
        total: u64,
    ) -> Result<Word, RtError> {
        let mut shift = 0u32;
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(PVEC_BRANCH));
            let mut consumed = 0usize;
            for chunk in level.chunks(PVEC_BRANCH) {
                match self.alloc_pvec_node(chunk) {
                    Ok(parent) => {
                        next.push(parent);
                        consumed += chunk.len();
                    }
                    Err(err) => {
                        self.release_pvec_words(&next);
                        self.release_pvec_words(&level[consumed..]);
                        self.release_live(tail);
                        return Err(err);
                    }
                }
            }
            level = next;
            shift += PVEC_BITS;
        }
        let root = level.pop().unwrap_or_else(Word::unit);
        match self.alloc_pvec_root_raw(PVecRootBody {
            len: total,
            root,
            tail,
            shift,
            pad: 0,
        }) {
            Ok(w) => Ok(w),
            Err(err) => {
                self.release_live(root);
                self.release_live(tail);
                Err(err)
            }
        }
    }

    pub(crate) fn release_pvec_words(&mut self, words: &[Word]) {
        for &w in words {
            self.release_live(w);
        }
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
}
