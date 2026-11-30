//! Persistent radix-32 vector `push` operation with Perceus refcount-1 in-place
//! tail and internal-node reuse (`O(1)` amortized push, zero native recursion).

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::{
    MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, PVEC_MASK, PVecTarget, pvec_tail_offset,
};
use crate::word::Word;

impl RtHeap {
    /// Appends `val` to the end of persistent vector `old` in `O(1)` amortized time.
    ///
    /// When `old` and its tail buffer are uniquely owned (`refcount == 1`) with spare
    /// capacity (`< 32`), appends directly in place with zero heap allocation.
    /// Consumes one ownership reference to `old` on `Ok` and retains `val` on `Ok`.
    pub fn pvec_push(&mut self, old: Word, val: Word) -> Result<Word, RtError> {
        let (old_ptr, body) = self.pvec_root_body(old)?;
        if !val.is_scalar() {
            self.header(val)?;
        }
        self.retain_live(val);
        let target = PVecTarget {
            old,
            ptr: old_ptr,
            body,
            unique: self.is_unique_ptr(old_ptr),
        };
        let res = match Self::opt_ptr(body.tail) {
            None => self.pvec_push_empty(target, val),
            Some(tail_ptr) => {
                let tail_len = self.header_ref(tail_ptr).len as usize;
                if tail_len < PVEC_BRANCH {
                    self.pvec_push_in_tail(target, tail_ptr, tail_len, val)
                } else {
                    self.pvec_push_overflow_tail(target, val)
                }
            }
        };
        if res.is_err() {
            self.release_live(val);
        }
        res
    }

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

    fn pvec_push_in_tail(
        &mut self,
        target: PVecTarget,
        tail_ptr: NonNull<RcHeader>,
        tail_len: usize,
        val: Word,
    ) -> Result<Word, RtError> {
        if target.unique && self.is_unique_ptr(tail_ptr) {
            Self::write_word_at(tail_ptr, tail_len, val);
            self.set_header_len(tail_ptr, (tail_len + 1) as u32);
            self.pvec_root_mut(target.ptr).len = target.body.len + 1;
            self.bump_reuse_count();
            return Ok(target.old);
        }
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

    fn clone_node_append(
        &mut self,
        src_ptr: NonNull<RcHeader>,
        owned_val: Word,
    ) -> Result<Word, RtError> {
        let len = self.header_ref(src_ptr).len as usize;
        let fresh = self.alloc_raw(RcHeader {
            refcount: 1,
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
}
