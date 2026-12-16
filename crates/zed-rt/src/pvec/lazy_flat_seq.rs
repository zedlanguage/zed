//! `push` and `pop` operations for `PVEC_MODE_LAZY_FLAT` (`body.pad == 2`) persistent vectors,
//! preserving `O(log_32 N)` persistent updates and Perceus `rc == 1` in-place leaf mutation.

#![forbid(unsafe_code)]

use std::ptr::NonNull;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::lazy_flat::PVEC_MODE_LAZY_FLAT;
use crate::pvec::{MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, PVEC_MASK};
use crate::word::Word;

impl RtHeap {
    /// Appends `val` to a `PVEC_MODE_LAZY_FLAT` vector in `O(log_32 N)`.
    /// Consumes `old` and retains `val` on `Ok`.
    pub(crate) fn pvec_push_lazy_flat(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        val: Word,
    ) -> Result<Word, RtError> {
        let idx = body.len;
        let new_len = idx + 1;
        let grow = new_len > ((PVEC_BRANCH as u64) << body.shift);
        let new_shift = if grow {
            body.shift + PVEC_BITS
        } else {
            body.shift
        };
        self.retain_live(val);
        if !grow
            && self.is_unique_ptr(old_ptr)
            && let Some(reused) = self.lazy_flat_push_in_place(old, old_ptr, body, idx, val)?
        {
            return Ok(reused);
        }
        let base_body = if grow {
            let mut top = [Word::unit(); PVEC_BRANCH];
            top[0] = body.root;
            self.retain_live(body.root);
            let grown_root = match self.alloc_pvec_node(&top) {
                Ok(w) => w,
                Err(err) => {
                    self.release_live(body.root);
                    self.release_live(val);
                    return Err(err);
                }
            };
            PVecRootBody {
                len: body.len,
                root: grown_root,
                tail: body.tail,
                shift: new_shift,
                pad: PVEC_MODE_LAZY_FLAT,
            }
        } else {
            body
        };
        let new_root = match self.lazy_flat_push_copy(base_body, idx, val) {
            Ok(w) => w,
            Err(err) => {
                if grow {
                    self.release_live(base_body.root);
                }
                return Err(err);
            }
        };
        if grow {
            self.release_live(base_body.root);
        }
        self.retain_live(body.tail);
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: new_len,
            root: new_root,
            tail: body.tail,
            shift: new_shift,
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

    fn lazy_flat_push_in_place(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        idx: u64,
        val: Word,
    ) -> Result<Option<Word>, RtError> {
        let mut cur = body.root;
        let mut level = body.shift;
        while let Some(ptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(ptr) {
                return Ok(None);
            }
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                let nlen = self.header_ref(ptr).len as usize;
                if slot != nlen || nlen >= PVEC_BRANCH {
                    return Ok(None);
                }
                Self::write_word_at(ptr, nlen, val);
                self.set_header_len(ptr, (nlen + 1) as u32);
                self.pvec_root_mut(old_ptr).len = idx + 1;
                self.bump_reuse_count();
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
                self.pvec_root_mut(old_ptr).len = idx + 1;
                self.bump_reuse_count();
                return Ok(Some(old));
            }
            cur = next;
            level -= PVEC_BITS;
        }
        Ok(None)
    }

    fn lazy_flat_push_copy(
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
                let items = self.pvec_node_words(ptr);
                let mut buf = [Word::unit(); PVEC_BRANCH];
                let n = items.len();
                buf[..n].copy_from_slice(items);
                buf[n] = val;
                let fresh_leaf = match self.alloc_pvec_node(&buf[..n + 1]) {
                    Ok(w) => w,
                    Err(err) => {
                        self.release_live(val);
                        return Err(err);
                    }
                };
                for &w in &buf[..n] {
                    self.retain_live(w);
                }
                break fresh_leaf;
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

    /// Pops the last element from a `PVEC_MODE_LAZY_FLAT` vector in `O(log_32 N)`.
    /// Consumes `old` on `Ok`; both returned words are owned.
    pub(crate) fn pvec_pop_lazy_flat(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
    ) -> Result<(Word, Word), RtError> {
        let last_idx = body.len - 1;
        let popped = self.pvec_get_lazy_flat(body, last_idx);
        self.retain_live(popped);
        if last_idx == 0 {
            let empty = match self.alloc_pvec_empty() {
                Ok(w) => w,
                Err(err) => {
                    self.release_live(popped);
                    return Err(err);
                }
            };
            self.release_live(old);
            return Ok((empty, popped));
        }
        if self.is_unique_ptr(old_ptr) && self.try_truncate_lazy_leaf_in_place(body, last_idx) {
            self.pvec_root_mut(old_ptr).len = last_idx;
            self.bump_reuse_count();
            return Ok((old, popped));
        }
        let new_root = match self.truncate_lazy_leaf_copy(body, last_idx) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(popped);
                return Err(err);
            }
        };
        self.retain_live(body.tail);
        let fresh = match self.alloc_pvec_root_raw(PVecRootBody {
            len: last_idx,
            root: new_root,
            tail: body.tail,
            shift: body.shift,
            pad: PVEC_MODE_LAZY_FLAT,
        }) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(new_root);
                self.release_live(body.tail);
                self.release_live(popped);
                return Err(err);
            }
        };
        self.release_live(old);
        Ok((fresh, popped))
    }

    fn try_truncate_lazy_leaf_in_place(&mut self, body: PVecRootBody, last_idx: u64) -> bool {
        let mut cur = body.root;
        let mut level = body.shift;
        while let Some(ptr) = Self::opt_ptr(cur) {
            if !self.is_unique_ptr(ptr) {
                return false;
            }
            let slot = ((last_idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                let nlen = self.header_ref(ptr).len as usize;
                if slot + 1 == nlen {
                    let old_w = self.pvec_node_words(ptr)[slot];
                    self.set_header_len(ptr, slot as u32);
                    self.release_live(old_w);
                }
                return true;
            }
            cur = self.pvec_node_words(ptr)[slot];
            level -= PVEC_BITS;
        }
        true
    }

    fn truncate_lazy_leaf_copy(
        &mut self,
        body: PVecRootBody,
        last_idx: u64,
    ) -> Result<Word, RtError> {
        let mut nodes = [NonNull::dangling(); MAX_PVEC_DEPTH];
        let mut slots = [0usize; MAX_PVEC_DEPTH];
        let mut depth = 0usize;
        let mut cur = body.root;
        let mut level = body.shift;
        let mut child = loop {
            let Some(ptr) = Self::opt_ptr(cur) else {
                self.retain_live(body.root);
                return Ok(body.root);
            };
            let slot = ((last_idx >> level) & PVEC_MASK) as usize;
            if level == 0 {
                let items = self.pvec_node_words(ptr);
                let new_n = slot.min(items.len());
                if new_n == 0 {
                    break Word::unit();
                }
                let mut buf = [Word::unit(); PVEC_BRANCH];
                buf[..new_n].copy_from_slice(&items[..new_n]);
                break self.alloc_pvec_node_retaining(&buf[..new_n])?;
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
}
