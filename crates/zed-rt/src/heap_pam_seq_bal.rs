//! Iterative `WB(3, 2)` rank-split, join, and weight-rebalancing helpers for
//! [`crate::heap_pam_seq`] on [`RtHeap`] (100% iterative, 100% safe Rust).

use std::ptr::NonNull;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::pam_types::{WB_DELTA, WB_GAMMA, is_wb_balanced};
use crate::word::Word;

const MAX_SEQ_DEPTH: usize = 160;

#[derive(Clone, Copy)]
enum JoinStep {
    LinkLeft { val: Word, sibling: Word },
    LinkRight { val: Word, sibling: Word },
}

#[derive(Clone, Copy)]
struct SplitFrame {
    val: Word,
    sibling: Word,
}

impl RtHeap {
    fn release_join_steps(&mut self, steps: &[JoinStep]) {
        for &s in steps {
            let (val, sibling) = match s {
                JoinStep::LinkLeft { val, sibling } | JoinStep::LinkRight { val, sibling } => {
                    (val, sibling)
                }
            };
            self.release_live(val);
            self.release_live(sibling);
        }
    }

    fn fail_release<T>(&mut self, words: &[Word], err: RtError) -> Result<T, RtError> {
        for &w in words {
            self.release_live(w);
        }
        Err(err)
    }

    fn release_split_frames(&mut self, frames: &[SplitFrame]) {
        for &f in frames {
            self.release_live(f.val);
            self.release_live(f.sibling);
        }
    }

    pub(crate) fn pam_seq_split_rank(
        &mut self,
        root: Word,
        mut rank: u64,
    ) -> Result<(Word, Word), RtError> {
        let empty = SplitFrame {
            val: Word::unit(),
            sibling: Word::unit(),
        };
        let (mut lframes, mut rframes) = ([empty; MAX_SEQ_DEPTH], [empty; MAX_SEQ_DEPTH]);
        let (mut llen, mut rlen) = (0usize, 0usize);
        let mut cur = root;
        let (mut l_acc, mut r_acc) = loop {
            let Some(ptr) = Self::opt_ptr(cur) else {
                break (Word::unit(), Word::unit());
            };
            let b = *self.pam_seq_node_ref(ptr);
            let ls = self.pam_seq_node_meta(b.left).0;
            if rank == 0 {
                self.retain_live(cur);
                break (Word::unit(), cur);
            }
            if rank >= b.size {
                self.retain_live(cur);
                break (cur, Word::unit());
            }
            if rank <= ls {
                rframes[rlen] = SplitFrame {
                    val: b.val,
                    sibling: b.right,
                };
                rlen += 1;
                cur = b.left;
            } else {
                lframes[llen] = SplitFrame {
                    val: b.val,
                    sibling: b.left,
                };
                llen += 1;
                rank -= ls + 1;
                cur = b.right;
            }
        };
        for f in lframes[..llen].iter().rev() {
            self.retain_live(f.sibling);
            self.retain_live(f.val);
            match self.pam_seq_join_owned(f.sibling, f.val, l_acc) {
                Ok(n) => l_acc = n,
                Err(err) => {
                    self.release_live(r_acc);
                    return Err(err);
                }
            }
        }
        for f in rframes[..rlen].iter().rev() {
            self.retain_live(f.sibling);
            self.retain_live(f.val);
            match self.pam_seq_join_owned(r_acc, f.val, f.sibling) {
                Ok(n) => r_acc = n,
                Err(err) => {
                    self.release_live(l_acc);
                    return Err(err);
                }
            }
        }
        Ok((l_acc, r_acc))
    }

    pub(crate) fn pam_seq_join2_owned(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        if Self::opt_ptr(left).is_none() {
            return Ok(right);
        }
        let Some(rp) = Self::opt_ptr(right) else {
            return Ok(left);
        };
        let (mid_val, rest_right) = match self.pam_seq_pop_min_owned(right, rp) {
            Ok(pair) => pair,
            Err(err) => {
                self.release_live(left);
                return Err(err);
            }
        };
        self.pam_seq_join_owned(left, mid_val, rest_right)
    }

    fn pam_seq_pop_min_owned(
        &mut self,
        root: Word,
        first_ptr: NonNull<RcHeader>,
    ) -> Result<(Word, Word), RtError> {
        let empty = SplitFrame {
            val: Word::unit(),
            sibling: Word::unit(),
        };
        let mut frames = [empty; MAX_SEQ_DEPTH];
        let mut len = 0usize;
        let mut ptr = first_ptr;
        let (min_val, mut acc) = loop {
            let b = *self.pam_seq_node_ref(ptr);
            let Some(lp) = Self::opt_ptr(b.left) else {
                self.retain_live(b.val);
                self.retain_live(b.right);
                break (b.val, b.right);
            };
            self.retain_live(b.val);
            self.retain_live(b.right);
            frames[len] = SplitFrame {
                val: b.val,
                sibling: b.right,
            };
            len += 1;
            ptr = lp;
        };
        self.release_live(root);
        for idx in (0..len).rev() {
            let f = frames[idx];
            match self.pam_seq_join_owned(acc, f.val, f.sibling) {
                Ok(n) => acc = n,
                Err(err) => {
                    self.release_live(min_val);
                    self.release_split_frames(&frames[..idx]);
                    return Err(err);
                }
            }
        }
        Ok((min_val, acc))
    }

    pub(crate) fn pam_seq_join_owned(
        &mut self,
        left: Word,
        val: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        let ls = self.pam_seq_node_meta(left).0;
        let rs = self.pam_seq_node_meta(right).0;
        if is_wb_balanced(ls, rs) {
            return self.alloc_pam_seq_node_owned(val, left, right);
        }
        if ls > rs {
            self.pam_seq_join_right(left, val, right)
        } else {
            self.pam_seq_join_left(left, val, right)
        }
    }

    fn pam_seq_join_right(&mut self, left: Word, val: Word, right: Word) -> Result<Word, RtError> {
        let mut steps = [JoinStep::LinkLeft {
            val: Word::unit(),
            sibling: Word::unit(),
        }; MAX_SEQ_DEPTH];
        let mut slen = 0usize;
        let mut cur = left;
        let rs = self.pam_seq_node_meta(right).0;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let b = *self.pam_seq_node_ref(ptr);
            if is_wb_balanced(b.size, rs) {
                break;
            }
            self.retain_live(b.val);
            self.retain_live(b.left);
            self.retain_live(b.right);
            steps[slen] = JoinStep::LinkLeft {
                val: b.val,
                sibling: b.left,
            };
            slen += 1;
            self.release_live(cur);
            cur = b.right;
        }
        let acc = match self.alloc_pam_seq_node_owned(val, cur, right) {
            Ok(n) => n,
            Err(err) => {
                self.release_join_steps(&steps[..slen]);
                return Err(err);
            }
        };
        self.unwind_wb_join(&steps[..slen], acc)
    }

    fn pam_seq_join_left(&mut self, left: Word, val: Word, right: Word) -> Result<Word, RtError> {
        let mut steps = [JoinStep::LinkRight {
            val: Word::unit(),
            sibling: Word::unit(),
        }; MAX_SEQ_DEPTH];
        let mut slen = 0usize;
        let mut cur = right;
        let ls = self.pam_seq_node_meta(left).0;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let b = *self.pam_seq_node_ref(ptr);
            if is_wb_balanced(ls, b.size) {
                break;
            }
            self.retain_live(b.val);
            self.retain_live(b.left);
            self.retain_live(b.right);
            steps[slen] = JoinStep::LinkRight {
                val: b.val,
                sibling: b.right,
            };
            slen += 1;
            self.release_live(cur);
            cur = b.left;
        }
        let acc = match self.alloc_pam_seq_node_owned(val, left, cur) {
            Ok(n) => n,
            Err(err) => {
                self.release_join_steps(&steps[..slen]);
                return Err(err);
            }
        };
        self.unwind_wb_join(&steps[..slen], acc)
    }

    fn unwind_wb_join(&mut self, steps: &[JoinStep], mut cur: Word) -> Result<Word, RtError> {
        for idx in (0..steps.len()).rev() {
            let (l, v, r) = match steps[idx] {
                JoinStep::LinkLeft { val, sibling } => (sibling, val, cur),
                JoinStep::LinkRight { val, sibling } => (cur, val, sibling),
            };
            cur = match self.pam_seq_balance_owned(l, v, r) {
                Ok(n) => n,
                Err(err) => {
                    self.release_join_steps(&steps[..idx]);
                    return Err(err);
                }
            };
        }
        Ok(cur)
    }

    fn pam_seq_balance_owned(
        &mut self,
        left: Word,
        val: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        let lw = self.pam_seq_node_meta(left).0 + 1;
        let rw = self.pam_seq_node_meta(right).0 + 1;
        if lw > rw.saturating_mul(WB_DELTA)
            && let Some(lp) = Self::opt_ptr(left)
        {
            return self.pam_seq_rotate_right(left, lp, val, right);
        }
        if rw > lw.saturating_mul(WB_DELTA)
            && let Some(rp) = Self::opt_ptr(right)
        {
            return self.pam_seq_rotate_left(left, val, right, rp);
        }
        self.alloc_pam_seq_node_owned(val, left, right)
    }

    fn pam_seq_rotate_right(
        &mut self,
        left: Word,
        lp: NonNull<RcHeader>,
        val: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        let lb = *self.pam_seq_node_ref(lp);
        let llw = self.pam_seq_node_meta(lb.left).0 + 1;
        let lrw = self.pam_seq_node_meta(lb.right).0 + 1;
        if lrw >= llw.saturating_mul(WB_GAMMA)
            && let Some(lrp) = Self::opt_ptr(lb.right)
        {
            let lrb = *self.pam_seq_node_ref(lrp);
            self.retain_live(lb.left);
            self.retain_live(lb.val);
            self.retain_live(lrb.left);
            self.retain_live(lrb.val);
            self.retain_live(lrb.right);
            self.release_live(left);
            let nl = match self.alloc_pam_seq_node_owned(lb.val, lb.left, lrb.left) {
                Ok(n) => n,
                Err(err) => return self.fail_release(&[lrb.val, lrb.right, val, right], err),
            };
            let nr = match self.alloc_pam_seq_node_owned(val, lrb.right, right) {
                Ok(n) => n,
                Err(err) => return self.fail_release(&[lrb.val, nl], err),
            };
            return self.alloc_pam_seq_node_owned(lrb.val, nl, nr);
        }
        self.retain_live(lb.left);
        self.retain_live(lb.val);
        self.retain_live(lb.right);
        self.release_live(left);
        let nr = match self.alloc_pam_seq_node_owned(val, lb.right, right) {
            Ok(n) => n,
            Err(err) => return self.fail_release(&[lb.val, lb.left], err),
        };
        self.alloc_pam_seq_node_owned(lb.val, lb.left, nr)
    }

    fn pam_seq_rotate_left(
        &mut self,
        left: Word,
        val: Word,
        right: Word,
        rp: NonNull<RcHeader>,
    ) -> Result<Word, RtError> {
        let rb = *self.pam_seq_node_ref(rp);
        let rlw = self.pam_seq_node_meta(rb.left).0 + 1;
        let rrw = self.pam_seq_node_meta(rb.right).0 + 1;
        if rlw >= rrw.saturating_mul(WB_GAMMA)
            && let Some(rlp) = Self::opt_ptr(rb.left)
        {
            let rlb = *self.pam_seq_node_ref(rlp);
            self.retain_live(rb.val);
            self.retain_live(rb.right);
            self.retain_live(rlb.left);
            self.retain_live(rlb.val);
            self.retain_live(rlb.right);
            self.release_live(right);
            let nl = match self.alloc_pam_seq_node_owned(val, left, rlb.left) {
                Ok(n) => n,
                Err(err) => return self.fail_release(&[rlb.val, rlb.right, rb.val, rb.right], err),
            };
            let nr = match self.alloc_pam_seq_node_owned(rb.val, rlb.right, rb.right) {
                Ok(n) => n,
                Err(err) => return self.fail_release(&[rlb.val, nl], err),
            };
            return self.alloc_pam_seq_node_owned(rlb.val, nl, nr);
        }
        self.retain_live(rb.left);
        self.retain_live(rb.val);
        self.retain_live(rb.right);
        self.release_live(right);
        let nl = match self.alloc_pam_seq_node_owned(val, left, rb.left) {
            Ok(n) => n,
            Err(err) => return self.fail_release(&[rb.val, rb.right], err),
        };
        self.alloc_pam_seq_node_owned(rb.val, nl, rb.right)
    }
}
