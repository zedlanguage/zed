//! `get`, `set`, `push`, `pop`, `slice`, and `for_each` operations on
//! `PVEC_MODE_CHUNK_TREE` (`body.pad == 1`), 100% iterative and OOM-safe.

use std::ptr::NonNull;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::chunk_tree::{ChunkNode, ChunkPayload, MAX_CHUNK_DEPTH, PVEC_MODE_CHUNK_TREE};
use crate::pvec::{MAX_PVEC_DEPTH, PVEC_BITS, PVEC_MASK};
use crate::word::Word;

enum ChunkWalkTask {
    Tree(Word),
    Radix(NonNull<RcHeader>, u32),
}

impl RtHeap {
    /// Wraps an owned chunk-tree root (or `Word::unit()`) as a `PVecRoot` handle.
    /// Consumes `root` on both `Ok` and `Err`.
    pub(crate) fn wrap_chunk_tree_pvec(&mut self, root: Word) -> Result<Word, RtError> {
        let elems = self.chunk_tree_meta(root).1;
        if elems == 0 {
            self.release_live(root);
            return self.alloc_pvec_empty();
        }
        match self.alloc_pvec_root_raw(PVecRootBody {
            len: elems,
            root,
            tail: Word::unit(),
            shift: 0,
            pad: PVEC_MODE_CHUNK_TREE,
        }) {
            Ok(w) => Ok(w),
            Err(err) => {
                self.release_live(root);
                Err(err)
            }
        }
    }

    /// Reads element `idx` (`idx < elems`) from a chunk-tree root in `O(log n)`.
    pub(crate) fn chunk_tree_get(&self, mut cur: Word, mut idx: u64) -> Word {
        while let Some(ptr) = Self::opt_ptr(cur) {
            let cn = self.read_chunk_node(ptr);
            if idx < cn.left_elems {
                cur = cn.left;
            } else if idx < cn.left_elems + cn.chunk.len {
                return self.chunk_node_get(cn.chunk.node, cn.chunk.shift, idx - cn.left_elems);
            } else {
                idx -= cn.left_elems + cn.chunk.len;
                cur = cn.right;
            }
        }
        Word::unit()
    }

    #[inline]
    pub(crate) fn chunk_node_get(&self, mut node: Word, mut level: u32, idx: u64) -> Word {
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

    /// Functional point update on a `PVEC_MODE_CHUNK_TREE` vector in `O(log n)`.
    ///
    /// Uses Perceus refcount-1 in-place reuse when `old`, the chunk-tree path, and the
    /// target radix path are uniquely owned (`refcount == 1`). Consumes `old` on `Ok`
    /// and retains `val` on `Ok`.
    pub(crate) fn pvec_set_chunk_tree(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        mut idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        // Retain `val` before checking uniqueness so `val == old` falls back to copy.
        self.retain_live(val);
        if let Some(reused) = self.chunk_set_in_place(old, old_ptr, body, idx, val) {
            return Ok(reused);
        }
        self.release_live(val);
        let mut path = [(
            ChunkNode {
                chunk: ChunkPayload::empty(),
                left: Word::unit(),
                right: Word::unit(),
                nodes: 0,
                elems: 0,
                left_elems: 0,
            },
            false,
        ); MAX_CHUNK_DEPTH];
        let mut depth = 0usize;
        let mut cur = body.root;
        let (target_cn, local_idx) = loop {
            let ptr = Self::ptr_of(cur)?;
            let cn = self.read_chunk_node(ptr);
            if idx < cn.left_elems {
                path[depth] = (cn, false);
                depth += 1;
                cur = cn.left;
            } else if idx < cn.left_elems + cn.chunk.len {
                break (cn, idx - cn.left_elems);
            } else {
                idx -= cn.left_elems + cn.chunk.len;
                path[depth] = (cn, true);
                depth += 1;
                cur = cn.right;
            }
        };
        let new_node =
            self.chunk_node_set(target_cn.chunk.node, target_cn.chunk.shift, local_idx, val)?;
        self.retain_live(target_cn.left);
        self.retain_live(target_cn.right);
        let mut rebuilt = self.alloc_chunk_tree_node_owned(
            ChunkPayload {
                node: new_node,
                ..target_cn.chunk
            },
            target_cn.left,
            target_cn.right,
        )?;
        for &(cn, went_right) in path[..depth].iter().rev() {
            self.retain_live(cn.chunk.node);
            let (l, r) = if went_right {
                self.retain_live(cn.left);
                (cn.left, rebuilt)
            } else {
                self.retain_live(cn.right);
                (rebuilt, cn.right)
            };
            rebuilt = self.alloc_chunk_tree_node_owned(cn.chunk, l, r)?;
        }
        let fresh = self.wrap_chunk_tree_pvec(rebuilt)?;
        self.release_live(old);
        Ok(fresh)
    }

    fn chunk_node_set(
        &mut self,
        root: Word,
        shift: u32,
        idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
        let first_ptr = Self::ptr_of(root)?;
        let mut nodes = [first_ptr; MAX_PVEC_DEPTH];
        let mut slots = [0usize; MAX_PVEC_DEPTH];
        let mut depth = 0usize;
        let mut cur = root;
        let mut level = shift;
        loop {
            let ptr = Self::ptr_of(cur)?;
            let slot = ((idx >> level) & PVEC_MASK) as usize;
            nodes[depth] = ptr;
            slots[depth] = slot;
            depth += 1;
            if level == 0 {
                break;
            }
            cur = self.pvec_node_words(ptr)[slot];
            level -= PVEC_BITS;
        }
        self.retain_live(val);
        let mut child = match self.clone_node_with_slot(nodes[depth - 1], slots[depth - 1], val) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(val);
                return Err(err);
            }
        };
        for d in (0..depth - 1).rev() {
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

    /// Appends `val` to a `PVEC_MODE_CHUNK_TREE` vector in `O(log n)`.
    ///
    /// When `old`, its rightmost chunk-tree spine, and its rightmost `shift == 0` leaf
    /// are uniquely owned with spare capacity (`< 32`), appends directly in place with
    /// zero heap allocation. Consumes `old` on `Ok` and retains `val` on `Ok`.
    pub(crate) fn pvec_push_chunk_tree(
        &mut self,
        old: Word,
        old_ptr: NonNull<RcHeader>,
        body: PVecRootBody,
        val: Word,
    ) -> Result<Word, RtError> {
        // Retain `val` before checking uniqueness so `val == old` falls back to copy.
        self.retain_live(val);
        match self.chunk_push_in_place(old, old_ptr, body, val) {
            Ok(Some(reused)) => return Ok(reused),
            Ok(None) => {}
            Err(err) => {
                self.release_live(val);
                return Err(err);
            }
        }
        let leaf = match self.alloc_pvec_node(&[val]) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(val);
                return Err(err);
            }
        };
        self.retain_live(body.root);
        let new_root = self.chunk_tree_join_owned(
            body.root,
            ChunkPayload {
                node: leaf,
                len: 1,
                shift: 0,
            },
            Word::unit(),
        )?;
        let fresh = self.wrap_chunk_tree_pvec(new_root)?;
        self.release_live(old);
        Ok(fresh)
    }

    /// Pops the last element from a `PVEC_MODE_CHUNK_TREE` vector in `O(log n)`.
    /// Consumes `old` on `Ok`; both returned words are owned.
    pub(crate) fn pvec_pop_chunk_tree(
        &mut self,
        old: Word,
        body: PVecRootBody,
    ) -> Result<(Word, Word), RtError> {
        let popped = self.chunk_tree_get(body.root, body.len - 1);
        self.retain_live(popped);
        if body.len == 1 {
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
        let (prefix, suffix) = match self.chunk_tree_split_at(body.root, body.len - 1) {
            Ok(pair) => pair,
            Err(err) => {
                self.release_live(popped);
                return Err(err);
            }
        };
        self.release_live(suffix);
        let fresh = match self.wrap_chunk_tree_pvec(prefix) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(popped);
                return Err(err);
            }
        };
        self.release_live(old);
        Ok((fresh, popped))
    }

    /// Slices `[start..end]` (`0 <= start < end <= body.len`) from a chunk-tree `PVec` in `O(log n)`.
    pub(crate) fn pvec_slice_chunk_tree(
        &mut self,
        body: PVecRootBody,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        let (prefix, tail_drop) = self.chunk_tree_split_at(body.root, end)?;
        self.release_live(tail_drop);
        let mid = if start == 0 {
            prefix
        } else {
            let res = self.chunk_tree_split_at(prefix, start);
            self.release_live(prefix);
            let (head_drop, mid) = res?;
            self.release_live(head_drop);
            mid
        };
        self.wrap_chunk_tree_pvec(mid)
    }

    /// Visits every element of a chunk-tree `PVec` in exact left-to-right order iteratively.
    pub(crate) fn pvec_for_each_chunk_tree(&self, root: Word, mut visit: impl FnMut(Word)) {
        let mut stack = vec![ChunkWalkTask::Tree(root)];
        while let Some(task) = stack.pop() {
            match task {
                ChunkWalkTask::Tree(w) => {
                    if let Some(ptr) = Self::opt_ptr(w) {
                        let cn = self.read_chunk_node(ptr);
                        stack.push(ChunkWalkTask::Tree(cn.right));
                        if let Some(cptr) = Self::opt_ptr(cn.chunk.node) {
                            stack.push(ChunkWalkTask::Radix(cptr, cn.chunk.shift));
                        }
                        stack.push(ChunkWalkTask::Tree(cn.left));
                    }
                }
                ChunkWalkTask::Radix(ptr, level) => {
                    let items = self.pvec_node_words(ptr);
                    if level == 0 {
                        for &w in items {
                            visit(w);
                        }
                    } else {
                        for &child in items.iter().rev() {
                            if let Some(cptr) = Self::opt_ptr(child) {
                                stack.push(ChunkWalkTask::Radix(cptr, level - PVEC_BITS));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pvec::chunk_tree::ChunkPayload;

    type NodeSpec = (i64, usize, usize);

    fn build_spec(h: &mut RtHeap, nodes: &[NodeSpec]) -> Result<Word, RtError> {
        let mut built = vec![Word::unit(); nodes.len() + 1];
        for (idx, &(v, l, r)) in nodes.iter().enumerate() {
            let leaf = h.alloc_pvec_node(&[Word::int(v)])?;
            let c = ChunkPayload {
                node: leaf,
                len: 1,
                shift: 0,
            };
            built[idx + 1] = h.alloc_chunk_tree_node_owned(c, built[l], built[r])?;
        }
        Ok(built[nodes.len()])
    }

    fn shrink_to(heap: &mut RtHeap, rem: usize) -> Vec<Word> {
        let mut pads = Vec::new();
        while heap.remaining_budget().unwrap_or(0) > rem {
            let Ok(w) = heap.alloc_bytes(&[0u8; 1]) else {
                break;
            };
            pads.push(w);
        }
        pads
    }

    fn rotation_case_spec(case: u8) -> (&'static [NodeSpec], i64, &'static [NodeSpec]) {
        match case {
            0 => (
                &[(1, 0, 0), (2, 0, 0), (4, 0, 0), (3, 2, 3), (0, 1, 4)],
                10,
                &[],
            ),
            1 => (
                &[(1, 0, 0), (3, 0, 0), (2, 1, 2), (4, 0, 0), (0, 3, 4)],
                10,
                &[],
            ),
            2 => (
                &[],
                0,
                &[(2, 0, 0), (4, 0, 0), (3, 1, 2), (5, 0, 0), (6, 3, 4)],
            ),
            3 => (
                &[],
                0,
                &[(2, 0, 0), (3, 0, 0), (5, 0, 0), (4, 2, 3), (6, 1, 4)],
            ),
            _ => (
                &[(0, 0, 0)],
                -1,
                &[(1, 0, 0), (2, 1, 0), (3, 2, 0), (4, 3, 0), (5, 4, 0)],
            ),
        }
    }

    #[test]
    fn chunk_tree_single_and_double_rotations_and_oom_cleanup() -> Result<(), RtError> {
        for case in 0..5u8 {
            let (l_spec, mid_v, r_spec) = rotation_case_spec(case);
            for extra in (0..512usize).step_by(16) {
                let mut h = RtHeap::with_memory_limit(16 * 1024);
                let l = build_spec(&mut h, l_spec)?;
                let r = build_spec(&mut h, r_spec)?;
                let mid = if mid_v >= 0 {
                    Some(ChunkPayload {
                        node: h.alloc_pvec_node(&[Word::int(mid_v)])?,
                        len: 1,
                        shift: 0,
                    })
                } else {
                    None
                };
                h.retain_live(l);
                h.retain_live(r);
                let pads = shrink_to(&mut h, extra);
                let res = match mid {
                    Some(c) => h.chunk_tree_balance_owned(l, c, r),
                    None => h.chunk_tree_join2_owned(l, r),
                };
                if let Ok(root) = res {
                    h.release_live(root);
                }
                h.release_live(l);
                h.release_live(r);
                for p in pads {
                    h.release_live(p);
                }
                assert_eq!(h.live_objects(), 0);
            }
        }
        Ok(())
    }

    #[test]
    fn chunk_tree_empty_wrap_and_single_pop_oom_cleanup() -> Result<(), RtError> {
        let mut h = RtHeap::new();
        assert_eq!(h.chunk_tree_get(Word::unit(), 0), Word::unit());
        let empty = h.wrap_chunk_tree_pvec(Word::unit())?;
        assert_eq!(h.pvec_len_inner(empty)?, 0);
        h.release_live(empty);
        assert_eq!(h.live_objects(), 0);

        for extra in (0..256usize).step_by(32) {
            let mut h1 = RtHeap::with_memory_limit(4 * 1024);
            let single_root = build_spec(&mut h1, &[(42, 0, 0)])?;
            let single_pv = h1.wrap_chunk_tree_pvec(single_root)?;
            let pads = shrink_to(&mut h1, extra);
            match h1.pvec_pop_inner(single_pv) {
                Ok((ev, v)) => {
                    h1.release_live(v);
                    h1.release_live(ev);
                }
                Err(_) => h1.release_live(single_pv),
            }
            for p in pads {
                h1.release_live(p);
            }
            assert_eq!(h1.live_objects(), 0);
        }
        Ok(())
    }
}
