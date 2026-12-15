//! Iterative chunk-tree split and radix-32 chunk conversion helpers for
//! `PVEC_MODE_CHUNK_TREE` (`body.pad == 1`), 100% iterative and OOM-safe.

use crate::heap::{RtError, RtHeap};
use crate::heap_coll::PVecRootBody;
use crate::pvec::chunk_tree::{
    ChunkNode, ChunkPayload, ChunkSplitFrame, MAX_CHUNK_DEPTH, PVEC_MODE_CHUNK_TREE,
};
use crate::pvec::{MAX_PVEC_DEPTH, PVEC_BITS, PVEC_BRANCH, pvec_tail_offset};
use crate::word::Word;

struct SplitCursor {
    lparts: [ChunkPayload; MAX_PVEC_DEPTH + 1],
    rparts_rev: [ChunkPayload; MAX_PVEC_DEPTH + 1],
    lcnt: usize,
    rcnt: usize,
}

impl SplitCursor {
    const fn new() -> Self {
        Self {
            lparts: [ChunkPayload::empty(); MAX_PVEC_DEPTH + 1],
            rparts_rev: [ChunkPayload::empty(); MAX_PVEC_DEPTH + 1],
            lcnt: 0,
            rcnt: 0,
        }
    }
}

impl RtHeap {
    /// Converts any `PVecRootBody` into an owned chunk-tree root in `O(1)` (`<= 2` nodes).
    pub(crate) fn pvec_to_chunk_tree_root(&mut self, body: PVecRootBody) -> Result<Word, RtError> {
        if body.len == 0 {
            return Ok(Word::unit());
        }
        if body.pad == PVEC_MODE_CHUNK_TREE {
            self.retain_live(body.root);
            return Ok(body.root);
        }
        if body.pad == crate::pvec::lazy_flat::PVEC_MODE_LAZY_FLAT {
            return self.lazy_flat_to_chunk_tree_root(body);
        }
        let tail_off = pvec_tail_offset(body.len);
        let tail_len = body.len - tail_off;
        if tail_off == 0 {
            self.retain_live(body.tail);
            return self.alloc_chunk_tree_node_owned(
                ChunkPayload {
                    node: body.tail,
                    len: tail_len,
                    shift: 0,
                },
                Word::unit(),
                Word::unit(),
            );
        }
        self.retain_live(body.root);
        let root_tree = self.alloc_chunk_tree_node_owned(
            ChunkPayload {
                node: body.root,
                len: tail_off,
                shift: body.shift,
            },
            Word::unit(),
            Word::unit(),
        )?;
        self.retain_live(body.tail);
        self.chunk_tree_join_owned(
            root_tree,
            ChunkPayload {
                node: body.tail,
                len: tail_len,
                shift: 0,
            },
            Word::unit(),
        )
    }

    /// Packs `items` into a compact chunk-tree root, retaining every word in `items`.
    pub(crate) fn chunk_tree_from_slice(&mut self, items: &[Word]) -> Result<Word, RtError> {
        if items.is_empty() {
            return Ok(Word::unit());
        }
        if items.len() <= PVEC_BRANCH {
            let leaf = self.alloc_pvec_node_retaining(items)?;
            return self.alloc_chunk_tree_node_owned(
                ChunkPayload {
                    node: leaf,
                    len: items.len() as u64,
                    shift: 0,
                },
                Word::unit(),
                Word::unit(),
            );
        }
        let tmp = self.build_pvec_from_slice(items)?;
        let (_, body) = match self.pvec_root_body(tmp) {
            Ok(pair) => pair,
            Err(err) => {
                self.release_live(tmp);
                return Err(err);
            }
        };
        let tree = self.pvec_to_chunk_tree_root(body);
        self.release_live(tmp);
        tree
    }

    pub(crate) fn alloc_pvec_node_retaining(&mut self, items: &[Word]) -> Result<Word, RtError> {
        let leaf = self.alloc_pvec_node(items)?;
        for &w in items {
            self.retain_live(w);
        }
        Ok(leaf)
    }

    /// Splits a borrowed chunk-tree root at element index `pos`, returning two owned roots.
    pub(crate) fn chunk_tree_split_at(
        &mut self,
        root: Word,
        mut pos: u64,
    ) -> Result<(Word, Word), RtError> {
        let empty = ChunkSplitFrame {
            chunk: ChunkPayload::empty(),
            sibling: Word::unit(),
        };
        let (mut lframes, mut rframes) = ([empty; MAX_CHUNK_DEPTH], [empty; MAX_CHUNK_DEPTH]);
        let (mut llen, mut rlen) = (0usize, 0usize);
        let mut cur = root;
        let (mut l_acc, mut r_acc) = loop {
            let Some(ptr) = Self::opt_ptr(cur) else {
                break (Word::unit(), Word::unit());
            };
            let cn = self.read_chunk_node(ptr);
            if pos == 0 {
                self.retain_live(cur);
                break (Word::unit(), cur);
            }
            if pos >= cn.elems {
                self.retain_live(cur);
                break (cur, Word::unit());
            }
            if pos <= cn.left_elems {
                rframes[rlen] = ChunkSplitFrame {
                    chunk: cn.chunk,
                    sibling: cn.right,
                };
                rlen += 1;
                cur = cn.left;
            } else if pos >= cn.left_elems + cn.chunk.len {
                lframes[llen] = ChunkSplitFrame {
                    chunk: cn.chunk,
                    sibling: cn.left,
                };
                llen += 1;
                pos -= cn.left_elems + cn.chunk.len;
                cur = cn.right;
            } else {
                break self.split_chunk_node_with_children(cn, pos - cn.left_elems)?;
            }
        };
        for f in lframes[..llen].iter().rev() {
            self.retain_live(f.sibling);
            self.retain_live(f.chunk.node);
            match self.chunk_tree_join_owned(f.sibling, f.chunk, l_acc) {
                Ok(n) => l_acc = n,
                Err(err) => {
                    self.release_live(r_acc);
                    return Err(err);
                }
            }
        }
        for f in rframes[..rlen].iter().rev() {
            self.retain_live(f.sibling);
            self.retain_live(f.chunk.node);
            match self.chunk_tree_join_owned(r_acc, f.chunk, f.sibling) {
                Ok(n) => r_acc = n,
                Err(err) => {
                    self.release_live(l_acc);
                    return Err(err);
                }
            }
        }
        Ok((l_acc, r_acc))
    }

    fn split_chunk_node_with_children(
        &mut self,
        cn: ChunkNode,
        local_pos: u64,
    ) -> Result<(Word, Word), RtError> {
        let (mid_l, mid_r) = self.split_chunk_payload_at(cn.chunk, local_pos)?;
        self.retain_live(cn.left);
        let l_acc = match self.chunk_tree_join2_owned(cn.left, mid_l) {
            Ok(n) => n,
            Err(err) => {
                self.release_live(mid_r);
                return Err(err);
            }
        };
        self.retain_live(cn.right);
        let r_acc = match self.chunk_tree_join2_owned(mid_r, cn.right) {
            Ok(n) => n,
            Err(err) => {
                self.release_live(l_acc);
                return Err(err);
            }
        };
        Ok((l_acc, r_acc))
    }

    fn split_chunk_payload_at(
        &mut self,
        chunk: ChunkPayload,
        pos: u64,
    ) -> Result<(Word, Word), RtError> {
        let mut st = SplitCursor::new();
        let (mut cur_node, mut cur_shift, mut cur_len, mut cur_pos) =
            (chunk.node, chunk.shift, chunk.len, pos);
        let mut buf = [Word::unit(); PVEC_BRANCH];
        loop {
            let items = self.pvec_node_words_opt(cur_node);
            let n_items = items.len();
            buf[..n_items].copy_from_slice(items);
            if cur_shift == 0 {
                self.split_leaf_into_cursor(&buf[..n_items], cur_pos, cur_len, &mut st)?;
                break;
            }
            let sub_cap = 1u64 << cur_shift;
            let cidx = (cur_pos / sub_cap) as usize;
            let rem = cur_pos % sub_cap;
            if rem == 0 {
                self.split_aligned_into_cursor(
                    &buf[..n_items],
                    cidx,
                    cur_shift,
                    cur_pos,
                    cur_len,
                    &mut st,
                )?;
                break;
            }
            if cidx > 0 {
                match self.slice_radix_chunk(&buf[..cidx], cur_shift, (cidx as u64) * sub_cap) {
                    Ok(c) => {
                        st.lparts[st.lcnt] = c;
                        st.lcnt += 1;
                    }
                    Err(e) => return self.fail_split_cursor(&st, e),
                }
            }
            if cidx + 1 < n_items {
                let rlen = cur_len - ((cidx + 1) as u64) * sub_cap;
                match self.slice_radix_chunk(&buf[cidx + 1..n_items], cur_shift, rlen) {
                    Ok(c) => {
                        st.rparts_rev[st.rcnt] = c;
                        st.rcnt += 1;
                    }
                    Err(e) => return self.fail_split_cursor(&st, e),
                }
            }
            let mid_len = if cidx + 1 < n_items {
                sub_cap
            } else {
                cur_len - (cidx as u64) * sub_cap
            };
            cur_node = buf[cidx];
            cur_shift -= PVEC_BITS;
            cur_len = mid_len;
            cur_pos = rem;
        }
        self.assemble_split_parts(&st.lparts[..st.lcnt], &st.rparts_rev[..st.rcnt])
    }

    fn split_leaf_into_cursor(
        &mut self,
        slice: &[Word],
        cur_pos: u64,
        cur_len: u64,
        st: &mut SplitCursor,
    ) -> Result<(), RtError> {
        let p = cur_pos as usize;
        let ll = match self.alloc_pvec_node_retaining(&slice[..p]) {
            Ok(w) => w,
            Err(e) => return self.fail_split_cursor(st, e),
        };
        st.lparts[st.lcnt] = ChunkPayload {
            node: ll,
            len: cur_pos,
            shift: 0,
        };
        st.lcnt += 1;
        let rl = match self.alloc_pvec_node_retaining(&slice[p..]) {
            Ok(w) => w,
            Err(e) => return self.fail_split_cursor(st, e),
        };
        st.rparts_rev[st.rcnt] = ChunkPayload {
            node: rl,
            len: cur_len - cur_pos,
            shift: 0,
        };
        st.rcnt += 1;
        Ok(())
    }

    fn split_aligned_into_cursor(
        &mut self,
        slice: &[Word],
        cidx: usize,
        cur_shift: u32,
        cur_pos: u64,
        cur_len: u64,
        st: &mut SplitCursor,
    ) -> Result<(), RtError> {
        let lc = match self.slice_radix_chunk(&slice[..cidx], cur_shift, cur_pos) {
            Ok(c) => c,
            Err(e) => return self.fail_split_cursor(st, e),
        };
        st.lparts[st.lcnt] = lc;
        st.lcnt += 1;
        let rc = match self.slice_radix_chunk(&slice[cidx..], cur_shift, cur_len - cur_pos) {
            Ok(c) => c,
            Err(e) => return self.fail_split_cursor(st, e),
        };
        st.rparts_rev[st.rcnt] = rc;
        st.rcnt += 1;
        Ok(())
    }

    fn slice_radix_chunk(
        &mut self,
        slice: &[Word],
        shift: u32,
        len: u64,
    ) -> Result<ChunkPayload, RtError> {
        if slice.len() == 1 {
            self.retain_live(slice[0]);
            return Ok(ChunkPayload {
                node: slice[0],
                len,
                shift: shift - PVEC_BITS,
            });
        }
        let node = self.alloc_pvec_node_retaining(slice)?;
        Ok(ChunkPayload { node, len, shift })
    }

    fn fail_split_cursor<T>(&mut self, st: &SplitCursor, err: RtError) -> Result<T, RtError> {
        self.fail_split_parts(&st.lparts[..st.lcnt], &st.rparts_rev[..st.rcnt], err)
    }

    fn fail_split_parts<T>(
        &mut self,
        lparts: &[ChunkPayload],
        rparts: &[ChunkPayload],
        err: RtError,
    ) -> Result<T, RtError> {
        for &p in lparts {
            self.release_live(p.node);
        }
        for &p in rparts {
            self.release_live(p.node);
        }
        Err(err)
    }

    fn assemble_split_parts(
        &mut self,
        lparts: &[ChunkPayload],
        rparts_rev: &[ChunkPayload],
    ) -> Result<(Word, Word), RtError> {
        let mut l_tree = Word::unit();
        for (i, &c) in lparts.iter().enumerate() {
            match self.chunk_tree_join_owned(l_tree, c, Word::unit()) {
                Ok(n) => l_tree = n,
                Err(err) => return self.fail_split_parts(&lparts[i + 1..], rparts_rev, err),
            }
        }
        let mut r_tree = Word::unit();
        for idx in (0..rparts_rev.len()).rev() {
            match self.chunk_tree_join_owned(r_tree, rparts_rev[idx], Word::unit()) {
                Ok(n) => r_tree = n,
                Err(err) => {
                    self.release_live(l_tree);
                    return self.fail_split_parts(&[], &rparts_rev[..idx], err);
                }
            }
        }
        Ok((l_tree, r_tree))
    }
}
