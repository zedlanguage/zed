//! Iterative `WB(3, 2)` chunk-tree core (`alloc`, `join`, `join2`, balance/rotate)
//! backing `PVEC_MODE_CHUNK_TREE` (`body.pad == 1`) for `O(k + q log(n / q + 1))`
//! persistent `PVec` splices (`design/03-04 §4.5`).
//!
//! Each tree node is an 8-word `ObjTag::Tuple`:
//! `[chunk_node, left, right, Int(nodes), Int(elems), Int(left_elems), Int(chunk_len), Int(chunk_shift)]`.

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::pam_types::{WB_DELTA, WB_GAMMA, is_wb_balanced};
use crate::word::Word;

pub(crate) const PVEC_MODE_CHUNK_TREE: u32 = 1;

pub(crate) const CHUNK_SLOT_NODE: usize = 0;
pub(crate) const CHUNK_SLOT_LEFT: usize = 1;
pub(crate) const CHUNK_SLOT_RIGHT: usize = 2;
pub(crate) const CHUNK_SLOT_NODES: usize = 3;
pub(crate) const CHUNK_SLOT_ELEMS: usize = 4;
pub(crate) const CHUNK_SLOT_LEFT_ELEMS: usize = 5;
pub(crate) const CHUNK_SLOT_LEN: usize = 6;
pub(crate) const CHUNK_SLOT_SHIFT: usize = 7;
pub(crate) const CHUNK_TUPLE_LEN: usize = 8;
pub(crate) const MAX_CHUNK_DEPTH: usize = 160;

#[derive(Clone, Copy)]
pub(crate) struct ChunkPayload {
    pub(crate) node: Word,
    pub(crate) len: u64,
    pub(crate) shift: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct ChunkNode {
    pub(crate) chunk: ChunkPayload,
    pub(crate) left: Word,
    pub(crate) right: Word,
    pub(crate) nodes: u64,
    pub(crate) elems: u64,
    pub(crate) left_elems: u64,
}

#[derive(Clone, Copy)]
enum ChunkJoinStep {
    LinkLeft { chunk: ChunkPayload, sibling: Word },
    LinkRight { chunk: ChunkPayload, sibling: Word },
}

#[derive(Clone, Copy)]
pub(crate) struct ChunkSplitFrame {
    pub(crate) chunk: ChunkPayload,
    pub(crate) sibling: Word,
}

impl ChunkPayload {
    pub(crate) const fn empty() -> Self {
        Self {
            node: Word::unit(),
            len: 0,
            shift: 0,
        }
    }
}

impl RtHeap {
    #[inline]
    pub(crate) fn read_chunk_node(&self, ptr: NonNull<RcHeader>) -> ChunkNode {
        let s = self.words_slice_raw(ptr, CHUNK_TUPLE_LEN);
        ChunkNode {
            chunk: ChunkPayload {
                node: s[CHUNK_SLOT_NODE],
                len: s[CHUNK_SLOT_LEN].as_int().unwrap_or(0) as u64,
                shift: s[CHUNK_SLOT_SHIFT].as_int().unwrap_or(0) as u32,
            },
            left: s[CHUNK_SLOT_LEFT],
            right: s[CHUNK_SLOT_RIGHT],
            nodes: s[CHUNK_SLOT_NODES].as_int().unwrap_or(0) as u64,
            elems: s[CHUNK_SLOT_ELEMS].as_int().unwrap_or(0) as u64,
            left_elems: s[CHUNK_SLOT_LEFT_ELEMS].as_int().unwrap_or(0) as u64,
        }
    }

    #[inline]
    pub(crate) fn chunk_tree_meta(&self, node: Word) -> (u64, u64) {
        match Self::opt_ptr(node) {
            Some(ptr) => {
                let cn = self.read_chunk_node(ptr);
                (cn.nodes, cn.elems)
            }
            None => (0, 0),
        }
    }

    /// Allocates one chunk-tree node consuming owned `(chunk.node, left, right)` on both `Ok` and `Err`.
    pub(crate) fn alloc_chunk_tree_node_owned(
        &mut self,
        chunk: ChunkPayload,
        left: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        let (ln, le) = self.chunk_tree_meta(left);
        let (rn, re) = self.chunk_tree_meta(right);
        let nodes = 1 + ln + rn;
        let elems = le + chunk.len + re;
        let ptr = match self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: CHUNK_TUPLE_LEN as u32,
            cap: CHUNK_TUPLE_LEN as u32,
            reserved: 0,
        }) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(chunk.node);
                self.release_live(left);
                self.release_live(right);
                return Err(err);
            }
        };
        let words = [
            chunk.node,
            left,
            right,
            Word::int(nodes as i64),
            Word::int(elems as i64),
            Word::int(le as i64),
            Word::int(chunk.len as i64),
            Word::int(i64::from(chunk.shift)),
        ];
        Self::write_words_at(ptr, &words);
        Ok(Self::word_from_ptr(ptr))
    }

    fn release_chunk_join_steps(&mut self, steps: &[ChunkJoinStep]) {
        for &s in steps {
            let (node, sib) = match s {
                ChunkJoinStep::LinkLeft { chunk, sibling }
                | ChunkJoinStep::LinkRight { chunk, sibling } => (chunk.node, sibling),
            };
            self.release_live(node);
            self.release_live(sib);
        }
    }

    fn release_chunk_split_frames(&mut self, frames: &[ChunkSplitFrame]) {
        for &f in frames {
            self.release_live(f.chunk.node);
            self.release_live(f.sibling);
        }
    }

    fn chunk_fail_release<T>(&mut self, words: &[Word], err: RtError) -> Result<T, RtError> {
        for &w in words {
            self.release_live(w);
        }
        Err(err)
    }

    pub(crate) fn chunk_tree_join2_owned(
        &mut self,
        left: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        if Self::opt_ptr(left).is_none() {
            return Ok(right);
        }
        let Some(rp) = Self::opt_ptr(right) else {
            return Ok(left);
        };
        let (mid_chunk, rest_right) = match self.chunk_tree_pop_min_owned(right, rp) {
            Ok(pair) => pair,
            Err(err) => {
                self.release_live(left);
                return Err(err);
            }
        };
        self.chunk_tree_join_owned(left, mid_chunk, rest_right)
    }

    fn chunk_tree_pop_min_owned(
        &mut self,
        root: Word,
        first_ptr: NonNull<RcHeader>,
    ) -> Result<(ChunkPayload, Word), RtError> {
        let empty = ChunkSplitFrame {
            chunk: ChunkPayload::empty(),
            sibling: Word::unit(),
        };
        let mut frames = [empty; MAX_CHUNK_DEPTH];
        let mut len = 0usize;
        let mut ptr = first_ptr;
        let (min_chunk, mut acc) = loop {
            let cn = self.read_chunk_node(ptr);
            let Some(lp) = Self::opt_ptr(cn.left) else {
                self.retain_live(cn.chunk.node);
                self.retain_live(cn.right);
                break (cn.chunk, cn.right);
            };
            self.retain_live(cn.chunk.node);
            self.retain_live(cn.right);
            frames[len] = ChunkSplitFrame {
                chunk: cn.chunk,
                sibling: cn.right,
            };
            len += 1;
            ptr = lp;
        };
        self.release_live(root);
        for idx in (0..len).rev() {
            let f = frames[idx];
            match self.chunk_tree_join_owned(acc, f.chunk, f.sibling) {
                Ok(n) => acc = n,
                Err(err) => {
                    self.release_live(min_chunk.node);
                    self.release_chunk_split_frames(&frames[..idx]);
                    return Err(err);
                }
            }
        }
        Ok((min_chunk, acc))
    }

    pub(crate) fn chunk_tree_join_owned(
        &mut self,
        left: Word,
        chunk: ChunkPayload,
        right: Word,
    ) -> Result<Word, RtError> {
        let ln = self.chunk_tree_meta(left).0;
        let rn = self.chunk_tree_meta(right).0;
        if is_wb_balanced(ln, rn) {
            return self.alloc_chunk_tree_node_owned(chunk, left, right);
        }
        if ln > rn {
            self.chunk_tree_join_right(left, chunk, right)
        } else {
            self.chunk_tree_join_left(left, chunk, right)
        }
    }

    fn chunk_tree_join_right(
        &mut self,
        left: Word,
        chunk: ChunkPayload,
        right: Word,
    ) -> Result<Word, RtError> {
        let mut steps = [ChunkJoinStep::LinkLeft {
            chunk: ChunkPayload::empty(),
            sibling: Word::unit(),
        }; MAX_CHUNK_DEPTH];
        let mut slen = 0usize;
        let mut cur = left;
        let rn = self.chunk_tree_meta(right).0;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let cn = self.read_chunk_node(ptr);
            if is_wb_balanced(cn.nodes, rn) {
                break;
            }
            self.retain_live(cn.chunk.node);
            self.retain_live(cn.left);
            self.retain_live(cn.right);
            steps[slen] = ChunkJoinStep::LinkLeft {
                chunk: cn.chunk,
                sibling: cn.left,
            };
            slen += 1;
            self.release_live(cur);
            cur = cn.right;
        }
        let acc = match self.alloc_chunk_tree_node_owned(chunk, cur, right) {
            Ok(n) => n,
            Err(err) => {
                self.release_chunk_join_steps(&steps[..slen]);
                return Err(err);
            }
        };
        self.unwind_chunk_join(&steps[..slen], acc)
    }

    fn chunk_tree_join_left(
        &mut self,
        left: Word,
        chunk: ChunkPayload,
        right: Word,
    ) -> Result<Word, RtError> {
        let mut steps = [ChunkJoinStep::LinkRight {
            chunk: ChunkPayload::empty(),
            sibling: Word::unit(),
        }; MAX_CHUNK_DEPTH];
        let mut slen = 0usize;
        let mut cur = right;
        let ln = self.chunk_tree_meta(left).0;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let cn = self.read_chunk_node(ptr);
            if is_wb_balanced(ln, cn.nodes) {
                break;
            }
            self.retain_live(cn.chunk.node);
            self.retain_live(cn.left);
            self.retain_live(cn.right);
            steps[slen] = ChunkJoinStep::LinkRight {
                chunk: cn.chunk,
                sibling: cn.right,
            };
            slen += 1;
            self.release_live(cur);
            cur = cn.left;
        }
        let acc = match self.alloc_chunk_tree_node_owned(chunk, left, cur) {
            Ok(n) => n,
            Err(err) => {
                self.release_chunk_join_steps(&steps[..slen]);
                return Err(err);
            }
        };
        self.unwind_chunk_join(&steps[..slen], acc)
    }

    fn unwind_chunk_join(
        &mut self,
        steps: &[ChunkJoinStep],
        mut cur: Word,
    ) -> Result<Word, RtError> {
        for idx in (0..steps.len()).rev() {
            let (l, c, r) = match steps[idx] {
                ChunkJoinStep::LinkLeft { chunk, sibling } => (sibling, chunk, cur),
                ChunkJoinStep::LinkRight { chunk, sibling } => (cur, chunk, sibling),
            };
            cur = match self.chunk_tree_balance_owned(l, c, r) {
                Ok(n) => n,
                Err(err) => {
                    self.release_chunk_join_steps(&steps[..idx]);
                    return Err(err);
                }
            };
        }
        Ok(cur)
    }

    pub(crate) fn chunk_tree_balance_owned(
        &mut self,
        left: Word,
        chunk: ChunkPayload,
        right: Word,
    ) -> Result<Word, RtError> {
        let lw = self.chunk_tree_meta(left).0 + 1;
        let rw = self.chunk_tree_meta(right).0 + 1;
        if lw > rw.saturating_mul(WB_DELTA)
            && let Some(lp) = Self::opt_ptr(left)
        {
            return self.chunk_tree_rotate_right(left, lp, chunk, right);
        }
        if rw > lw.saturating_mul(WB_DELTA)
            && let Some(rp) = Self::opt_ptr(right)
        {
            return self.chunk_tree_rotate_left(left, chunk, right, rp);
        }
        self.alloc_chunk_tree_node_owned(chunk, left, right)
    }

    fn chunk_tree_rotate_right(
        &mut self,
        left: Word,
        lp: NonNull<RcHeader>,
        chunk: ChunkPayload,
        right: Word,
    ) -> Result<Word, RtError> {
        let lb = self.read_chunk_node(lp);
        let llw = self.chunk_tree_meta(lb.left).0 + 1;
        let lrw = self.chunk_tree_meta(lb.right).0 + 1;
        if lrw >= llw.saturating_mul(WB_GAMMA)
            && let Some(lrp) = Self::opt_ptr(lb.right)
        {
            let lrb = self.read_chunk_node(lrp);
            self.retain_live(lb.left);
            self.retain_live(lb.chunk.node);
            self.retain_live(lrb.left);
            self.retain_live(lrb.chunk.node);
            self.retain_live(lrb.right);
            self.release_live(left);
            let nl = match self.alloc_chunk_tree_node_owned(lb.chunk, lb.left, lrb.left) {
                Ok(n) => n,
                Err(err) => {
                    return self
                        .chunk_fail_release(&[lrb.chunk.node, lrb.right, chunk.node, right], err);
                }
            };
            let nr = match self.alloc_chunk_tree_node_owned(chunk, lrb.right, right) {
                Ok(n) => n,
                Err(err) => return self.chunk_fail_release(&[lrb.chunk.node, nl], err),
            };
            return self.alloc_chunk_tree_node_owned(lrb.chunk, nl, nr);
        }
        self.retain_live(lb.left);
        self.retain_live(lb.chunk.node);
        self.retain_live(lb.right);
        self.release_live(left);
        let nr = match self.alloc_chunk_tree_node_owned(chunk, lb.right, right) {
            Ok(n) => n,
            Err(err) => return self.chunk_fail_release(&[lb.chunk.node, lb.left], err),
        };
        self.alloc_chunk_tree_node_owned(lb.chunk, lb.left, nr)
    }

    fn chunk_tree_rotate_left(
        &mut self,
        left: Word,
        chunk: ChunkPayload,
        right: Word,
        rp: NonNull<RcHeader>,
    ) -> Result<Word, RtError> {
        let rb = self.read_chunk_node(rp);
        let rlw = self.chunk_tree_meta(rb.left).0 + 1;
        let rrw = self.chunk_tree_meta(rb.right).0 + 1;
        if rlw >= rrw.saturating_mul(WB_GAMMA)
            && let Some(rlp) = Self::opt_ptr(rb.left)
        {
            let rlb = self.read_chunk_node(rlp);
            self.retain_live(rb.chunk.node);
            self.retain_live(rb.right);
            self.retain_live(rlb.left);
            self.retain_live(rlb.chunk.node);
            self.retain_live(rlb.right);
            self.release_live(right);
            let nl = match self.alloc_chunk_tree_node_owned(chunk, left, rlb.left) {
                Ok(n) => n,
                Err(err) => {
                    return self.chunk_fail_release(
                        &[rlb.chunk.node, rlb.right, rb.chunk.node, rb.right],
                        err,
                    );
                }
            };
            let nr = match self.alloc_chunk_tree_node_owned(rb.chunk, rlb.right, rb.right) {
                Ok(n) => n,
                Err(err) => return self.chunk_fail_release(&[rlb.chunk.node, nl], err),
            };
            return self.alloc_chunk_tree_node_owned(rlb.chunk, nl, nr);
        }
        self.retain_live(rb.left);
        self.retain_live(rb.chunk.node);
        self.retain_live(rb.right);
        self.release_live(right);
        let nl = match self.alloc_chunk_tree_node_owned(chunk, left, rb.left) {
            Ok(n) => n,
            Err(err) => return self.chunk_fail_release(&[rb.chunk.node, rb.right], err),
        };
        self.alloc_chunk_tree_node_owned(rb.chunk, nl, rb.right)
    }
}
