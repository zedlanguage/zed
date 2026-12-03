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
    /// Consumes `old` on `Ok` and retains `val` on `Ok`.
    pub(crate) fn pvec_set_chunk_tree(
        &mut self,
        old: Word,
        body: PVecRootBody,
        mut idx: u64,
        val: Word,
    ) -> Result<Word, RtError> {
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
    /// Consumes `old` on `Ok` and retains `val` on `Ok`.
    pub(crate) fn pvec_push_chunk_tree(
        &mut self,
        old: Word,
        body: PVecRootBody,
        val: Word,
    ) -> Result<Word, RtError> {
        let leaf = self.alloc_pvec_node_retaining(&[val])?;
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

    fn mk_leaf(heap: &mut RtHeap, v: i64) -> ChunkPayload {
        let node = heap.alloc_pvec_node(&[Word::int(v)]).unwrap();
        ChunkPayload {
            node,
            len: 1,
            shift: 0,
        }
    }

    fn mk_node(heap: &mut RtHeap, v: i64, l: Word, r: Word) -> Word {
        let c = mk_leaf(heap, v);
        heap.alloc_chunk_tree_node_owned(c, l, r).unwrap()
    }

    fn mk_3(heap: &mut RtHeap, base: i64) -> Word {
        let l = mk_node(heap, base, Word::unit(), Word::unit());
        let r = mk_node(heap, base + 2, Word::unit(), Word::unit());
        mk_node(heap, base + 1, l, r)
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

    #[test]
    fn chunk_tree_single_and_double_rotations_and_oom_cleanup() {
        // 1. Exact LR double rotation (lw=6, rw=1, lrw=4 >= 2*llw=4) & RL double rotation,
        //    plus single right/left rotation OOM sweeps and pop_min OOM sweeps!
        //    Retain shared handles on `l` and `r` (rc >= 2) to model real persistent CoW sharing
        //    so `release_live` does not return freed bytes before child allocations!
        for case in 0..5u8 {
            for extra in (0..512usize).step_by(16) {
                let mut h = RtHeap::with_memory_limit(16 * 1024);
                let (l, mid_v, r) = match case {
                    0 => {
                        // LR double rotation: left = (ll:1, lr:3), right = unit
                        let ll = mk_node(&mut h, 1, Word::unit(), Word::unit());
                        let lr = mk_3(&mut h, 2);
                        (mk_node(&mut h, 0, ll, lr), 10, Word::unit())
                    }
                    1 => {
                        // Single right rotation: left = (ll:3, lr:1), right = unit
                        let ll = mk_3(&mut h, 1);
                        let lr = mk_node(&mut h, 4, Word::unit(), Word::unit());
                        (mk_node(&mut h, 0, ll, lr), 10, Word::unit())
                    }
                    2 => {
                        // RL double rotation: left = unit, right = (rl:3, rr:1)
                        let rl = mk_3(&mut h, 2);
                        let rr = mk_node(&mut h, 5, Word::unit(), Word::unit());
                        (Word::unit(), 0, mk_node(&mut h, 6, rl, rr))
                    }
                    3 => {
                        // Single left rotation: left = unit, right = (rl:1, rr:3)
                        let rl = mk_node(&mut h, 2, Word::unit(), Word::unit());
                        let rr = mk_3(&mut h, 3);
                        (Word::unit(), 0, mk_node(&mut h, 6, rl, rr))
                    }
                    _ => {
                        // Deep 5-node left spine on right for `chunk_tree_pop_min_owned` OOM!
                        let n1 = mk_node(&mut h, 1, Word::unit(), Word::unit());
                        let n2 = mk_node(&mut h, 2, n1, Word::unit());
                        let n3 = mk_node(&mut h, 3, n2, Word::unit());
                        let n4 = mk_node(&mut h, 4, n3, Word::unit());
                        let n5 = mk_node(&mut h, 5, n4, Word::unit());
                        let l_one = mk_node(&mut h, 0, Word::unit(), Word::unit());
                        (l_one, -1, n5)
                    }
                };
                let mid = if mid_v >= 0 {
                    Some(mk_leaf(&mut h, mid_v))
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

        // 2. Empty wrap_chunk_tree_pvec, empty chunk_tree_get, and 1-elem pop OOM!
        let mut h = RtHeap::new();
        assert_eq!(h.chunk_tree_get(Word::unit(), 0), Word::unit());
        let empty = h.wrap_chunk_tree_pvec(Word::unit()).unwrap();
        assert_eq!(h.pvec_len_inner(empty).unwrap(), 0);
        h.release_live(empty);
        assert_eq!(h.live_objects(), 0);

        for extra in (0..256usize).step_by(32) {
            let mut h1 = RtHeap::with_memory_limit(4 * 1024);
            let single_root = mk_node(&mut h1, 42, Word::unit(), Word::unit());
            let single_pv = h1.wrap_chunk_tree_pvec(single_root).unwrap();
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
    }
}
