//! Persistent radix-32 vector `push` operation with Perceus refcount-1 in-place
//! tail and internal-node reuse (`O(1)` amortized push, zero native recursion).

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::chunk_tree::PVEC_MODE_CHUNK_TREE;
use crate::pvec::{
    MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, PVEC_MASK, PVecTarget, pvec_tail_offset,
};
use crate::word::Word;

impl RtHeap {
    /// Appends `val` to the end of persistent vector `old` in `O(1)` amortized time
    /// on standard radix-32 vectors (and `O(log n)` chunk-tree spine / amortized
    /// 31-of-32 zero-allocation in-place leaf fills on unique chunk-tree vectors).
    ///
    /// When `old` and its tail/rightmost leaf buffer are uniquely owned (`refcount == 1`)
    /// with spare capacity (`< 32`), appends directly in place with zero heap allocation.
    /// Consumes one ownership reference to `old` on `Ok` and retains `val` on `Ok`.
    #[inline]
    pub(crate) fn pvec_push_inner(&mut self, old: Word, val: Word) -> Result<Word, RtError> {
        let (old_ptr, body) = self.pvec_root_body(old)?;
        let val_heap = !val.is_scalar();
        if val_heap {
            self.header_inner(val)?;
        }
        if body.pad != 0 {
            return if body.pad == PVEC_MODE_CHUNK_TREE {
                self.pvec_push_chunk_tree(old, old_ptr, body, val)
            } else {
                self.pvec_push_lazy_flat(old, old_ptr, body, val)
            };
        }
        if val_heap {
            self.retain_live(val);
        }
        let unique = self.is_unique_ptr(old_ptr);
        if let Some(tail_ptr) = Self::opt_ptr(body.tail) {
            let tail_len = self.header_ref(tail_ptr).len as usize;
            if tail_len < PVEC_BRANCH && unique && self.is_unique_ptr(tail_ptr) {
                Self::write_word_at(tail_ptr, tail_len, val);
                self.set_header_len(tail_ptr, (tail_len + 1) as u32);
                self.pvec_root_mut(old_ptr).len = body.len + 1;
                self.bump_reuse_count();
                return Ok(old);
            }
            let target = PVecTarget {
                old,
                ptr: old_ptr,
                body,
                unique,
            };
            let res = if tail_len < PVEC_BRANCH {
                self.pvec_push_in_tail(target, tail_ptr, val)
            } else {
                self.pvec_push_overflow_tail(target, val)
            };
            if res.is_err() && val_heap {
                self.release_live(val);
            }
            return res;
        }
        let target = PVecTarget {
            old,
            ptr: old_ptr,
            body,
            unique,
        };
        let res = self.pvec_push_empty(target, val);
        if res.is_err() && val_heap {
            self.release_live(val);
        }
        res
    }

    #[cold]
    #[inline(never)]
    fn pvec_push_empty(&mut self, target: PVecTarget, val: Word) -> Result<Word, RtError> {
        let new_tail = self.alloc_pvec_node(&[val])?;
        let new_body = PVecRootBody {
            len: 1,
            root: Word::unit(),
            tail: new_tail,
            shift: 0,
            pad: 0,
        };
        if target.unique {
            *self.pvec_root_mut(target.ptr) = new_body;
            self.bump_reuse_count();
            return Ok(target.old);
        }
        match self.alloc_pvec_root_raw(new_body) {
            Ok(fresh) => {
                self.release_live(target.old);
                Ok(fresh)
            }
            Err(err) => {
                self.retain_live(val);
                self.release_live(new_tail);
                Err(err)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn pvec_push_in_tail(
        &mut self,
        target: PVecTarget,
        tail_ptr: NonNull<RcHeader>,
        val: Word,
    ) -> Result<Word, RtError> {
        let new_tail = self.clone_node_append(tail_ptr, val)?;
        if target.unique {
            let old_tail = target.body.tail;
            let r = self.pvec_root_mut(target.ptr);
            r.tail = new_tail;
            r.len = target.body.len + 1;
            self.bump_reuse_count();
            self.release_live(old_tail);
            return Ok(target.old);
        }
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: target.body.len + 1,
            tail: new_tail,
            ..target.body
        }) {
            Ok(w) => w,
            Err(err) => {
                self.retain_live(val);
                self.release_live(new_tail);
                return Err(err);
            }
        };
        self.retain_live(target.body.root);
        self.release_live(target.old);
        Ok(fresh)
    }

    #[cold]
    #[inline(never)]
    fn pvec_push_overflow_tail(&mut self, target: PVecTarget, val: Word) -> Result<Word, RtError> {
        let new_tail = self.alloc_pvec_node(&[val])?;
        let body = target.body;
        let tail_off = pvec_tail_offset(body.len);
        self.retain_live(body.tail);
        let trie_res = if body.root.is_unit() {
            Ok((body.tail, 0u32))
        } else {
            let cap_at_shift = (PVEC_BRANCH as u64) << body.shift;
            if tail_off >= cap_at_shift {
                self.pvec_grow_root(body.root, body.shift, body.tail)
            } else {
                self.pvec_push_tail_into_trie(
                    target.ptr,
                    body.root,
                    body.shift,
                    tail_off,
                    body.tail,
                    target.unique,
                )
                .map(|r| (r, body.shift))
            }
        };
        let (new_root, new_shift) = match trie_res {
            Ok(pair) => pair,
            Err(err) => {
                self.release_live(body.tail);
                self.retain_live(val);
                self.release_live(new_tail);
                return Err(err);
            }
        };
        if target.unique {
            let old_root = body.root;
            let old_tail = body.tail;
            *self.pvec_root_mut(target.ptr) = PVecRootBody {
                len: body.len + 1,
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
            return Ok(target.old);
        }
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: body.len + 1,
            root: new_root,
            tail: new_tail,
            shift: new_shift,
            pad: 0,
        }) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(new_root);
                self.retain_live(val);
                self.release_live(new_tail);
                return Err(err);
            }
        };
        self.release_live(target.old);
        Ok(fresh)
    }

    fn pvec_grow_root(
        &mut self,
        old_root: Word,
        shift: u32,
        owned_tail: Word,
    ) -> Result<(Word, u32), RtError> {
        let right_branch = self.pvec_new_path(shift, owned_tail)?;
        self.retain_live(old_root);
        let new_root = match self.alloc_pvec_node(&[old_root, right_branch]) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(old_root);
                self.retain_live(owned_tail);
                self.release_live(right_branch);
                return Err(err);
            }
        };
        Ok((new_root, shift + PVEC_BITS))
    }

    fn pvec_new_path(&mut self, shift: u32, owned_leaf: Word) -> Result<Word, RtError> {
        let mut cur = owned_leaf;
        let mut level = 0u32;
        while level < shift {
            match self.alloc_pvec_node(&[cur]) {
                Ok(parent) => {
                    cur = parent;
                    level += PVEC_BITS;
                }
                Err(err) => {
                    self.retain_live(owned_leaf);
                    self.release_live(cur);
                    return Err(err);
                }
            }
        }
        Ok(cur)
    }

    fn pvec_push_tail_into_trie(
        &mut self,
        sentinel: NonNull<RcHeader>,
        root: Word,
        shift: u32,
        idx: u64,
        owned_tail: Word,
        root_unique: bool,
    ) -> Result<Word, RtError> {
        let mut path = [sentinel; MAX_PVEC_DEPTH];
        let mut slots = [0usize; MAX_PVEC_DEPTH];
        let mut depth = 0usize;
        let mut cur = root;
        let mut level = shift;
        let mut insert_child = owned_tail;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            let items = self.pvec_node_words(ptr);
            path[depth] = ptr;
            slots[depth] = slot;
            depth += 1;
            if level == PVEC_BITS {
                cur = Word::unit();
            } else if slot < items.len() {
                cur = items[slot];
                level -= PVEC_BITS;
            } else {
                insert_child = self.pvec_new_path(level - PVEC_BITS, owned_tail)?;
                cur = Word::unit();
            }
        }
        let unique_prefix = self.pvec_unique_prefix(root_unique, &path[..depth]);
        let mut child = insert_child;
        let mut d = depth;
        while d > unique_prefix {
            d -= 1;
            let next = if d == depth - 1 {
                self.clone_node_append(path[d], child)
            } else {
                self.clone_node_with_slot(path[d], slots[d], child)
            };
            match next {
                Ok(parent) => child = parent,
                Err(err) => {
                    self.retain_live(owned_tail);
                    self.release_live(child);
                    return Err(err);
                }
            }
        }
        if unique_prefix == 0 {
            return Ok(child);
        }
        let t_ptr = path[unique_prefix - 1];
        if unique_prefix == depth {
            let t_len = self.header_ref(t_ptr).len as usize;
            Self::write_word_at(t_ptr, t_len, child);
            self.set_header_len(t_ptr, (t_len + 1) as u32);
            self.bump_reuse_count();
        } else {
            self.replace_node_slot_in_place(t_ptr, slots[unique_prefix - 1], child);
        }
        Ok(root)
    }

    fn clone_node_append(
        &mut self,
        src_ptr: NonNull<RcHeader>,
        owned_val: Word,
    ) -> Result<Word, RtError> {
        let len = self.header_ref(src_ptr).len as usize;
        let fresh = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PVecNode,
            aux: 0,
            flags: 0,
            len: (len + 1) as u32,
            cap: PVEC_BRANCH as u32,
            reserved: 0,
        })?;
        for i in 0..len {
            let existing = self.words_slice_raw(src_ptr, len)[i];
            self.retain_live(existing);
            Self::write_word_at(fresh, i, existing);
        }
        Self::write_word_at(fresh, len, owned_val);
        Ok(Self::word_from_ptr(fresh))
    }

    pub(crate) fn build_pvec_from_slice(&mut self, items: &[Word]) -> Result<Word, RtError> {
        let total = items.len() as u64;
        let tail_off = pvec_tail_offset(total) as usize;
        let mut leaves = Vec::with_capacity(tail_off >> PVEC_BITS);
        for chunk in items[..tail_off].chunks(PVEC_BRANCH) {
            match self.alloc_pvec_node(chunk) {
                Ok(leaf) => {
                    for &w in chunk {
                        self.retain_live(w);
                    }
                    leaves.push(leaf);
                }
                Err(err) => {
                    self.release_pvec_words(&leaves);
                    return Err(err);
                }
            }
        }
        let tail_slice = &items[tail_off..];
        let tail = match self.alloc_pvec_node(tail_slice) {
            Ok(t) => {
                for &w in tail_slice {
                    self.retain_live(w);
                }
                t
            }
            Err(err) => {
                self.release_pvec_words(&leaves);
                return Err(err);
            }
        };
        self.pack_pvec_levels(leaves, tail, total)
    }

    pub(crate) fn build_pvec_from_range(
        &mut self,
        body: PVecRootBody,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        let total = end - start;
        let out_tail_off = pvec_tail_offset(total);
        let src_tail_off = pvec_tail_offset(body.len);
        let mut leaves = Vec::with_capacity((out_tail_off >> PVEC_BITS) as usize);
        let mut buf = [Word::unit(); PVEC_BRANCH];
        let mut buf_len = 0usize;
        let (mut cur, mut produced) = (start, 0u64);
        while cur < end {
            let aligned = (cur >> PVEC_BITS) << PVEC_BITS;
            let in_off = (cur - aligned) as usize;
            let avail = (end - cur).min((PVEC_BRANCH - in_off) as u64) as usize;
            if buf_len == 0
                && in_off == 0
                && avail == PVEC_BRANCH
                && aligned < src_tail_off
                && produced < out_tail_off
            {
                let (leaf_word, _) = self.pvec_leaf_slice_at(body, aligned);
                self.retain_live(leaf_word);
                leaves.push(leaf_word);
                cur += PVEC_BRANCH as u64;
                produced += PVEC_BRANCH as u64;
                continue;
            }
            let (mut remaining, mut src_pos) = (avail, in_off);
            while remaining > 0 {
                let take = remaining.min(PVEC_BRANCH - buf_len);
                self.copy_leaf_range(body, aligned, src_pos, &mut buf[buf_len..buf_len + take]);
                for &w in &buf[buf_len..buf_len + take] {
                    self.retain_live(w);
                }
                buf_len += take;
                src_pos += take;
                remaining -= take;
                cur += take as u64;
                produced += take as u64;
                if buf_len == PVEC_BRANCH && produced <= out_tail_off {
                    match self.alloc_pvec_node(&buf[..PVEC_BRANCH]) {
                        Ok(leaf) => {
                            leaves.push(leaf);
                            buf_len = 0;
                        }
                        Err(err) => {
                            self.release_pvec_words(&buf[..buf_len]);
                            self.release_pvec_words(&leaves);
                            return Err(err);
                        }
                    }
                }
            }
        }
        let tail = match self.alloc_pvec_node(&buf[..buf_len]) {
            Ok(t) => t,
            Err(err) => {
                self.release_pvec_words(&buf[..buf_len]);
                self.release_pvec_words(&leaves);
                return Err(err);
            }
        };
        self.pack_pvec_levels(leaves, tail, total)
    }

    fn copy_leaf_range(&self, body: PVecRootBody, aligned: u64, src_pos: usize, dst: &mut [Word]) {
        let (_, slice) = self.pvec_leaf_slice_at(body, aligned);
        dst.copy_from_slice(&slice[src_pos..src_pos + dst.len()]);
    }

    fn pvec_leaf_slice_at(&self, body: PVecRootBody, aligned_idx: u64) -> (Word, &[Word]) {
        if aligned_idx >= pvec_tail_offset(body.len) {
            return (body.tail, self.pvec_node_words_opt(body.tail));
        }
        let mut node = body.root;
        let mut level = body.shift;
        loop {
            let items = self.pvec_node_words_opt(node);
            if level == 0 {
                return (node, items);
            }
            let slot = ((aligned_idx >> level) & PVEC_MASK) as usize;
            node = items[slot];
            level -= PVEC_BITS;
        }
    }
}
