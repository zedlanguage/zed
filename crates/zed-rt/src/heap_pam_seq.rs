//! Persistent weight-balanced `WB(3, 2)` augmented sequence (`ObjTag::PamSeq` +
//! `ObjTag::PamSeqNode`) stored natively on [`RtHeap`] with `O(1)` length,
//! `O(log n)` indexing/slicing/concatenation/monoid range-sum queries, and exact
//! Perceus refcount accounting (100% iterative, 100% safe Rust).

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PamSeqNodeBody;
use crate::word::Word;

const MAX_SEQ_DEPTH: usize = 160;
const PAM_CARRIER_INT: u8 = 1;
const PAM_CARRIER_F64: u8 = 2;
const PAM_CARRIER_INTERNAL_PAYLOAD: u8 = 4;
const PAM_CARRIER_OTHER: u8 = 8;
const RESERVED_INTERNAL_ATOM_MIN: u32 = u32::MAX - 3;

impl RtHeap {
    /// Allocates an empty persistent `WB(3, 2)` sequence (`ObjTag::PamSeq`).
    pub fn alloc_pam_seq_empty(&mut self) -> Result<Word, RtError> {
        self.alloc_tree_wrapper(ObjTag::PamSeq, Word::unit())
    }

    #[inline]
    pub(crate) fn pam_seq_node_meta(&self, node: Word) -> (u64, i64, bool) {
        match Self::opt_ptr(node) {
            Some(ptr) => {
                let b = self.pam_seq_node_ref(ptr);
                (b.size, b.sum_i64, b.has_i64 != 0)
            }
            None => (0, 0, true),
        }
    }

    #[inline]
    fn pam_seq_node_carrier_mask(&self, node: Word) -> u8 {
        match Self::opt_ptr(node) {
            Some(ptr) => self.pam_seq_node_ref(ptr).carrier_mask,
            None => 0,
        }
    }

    fn pam_seq_word_carrier_mask(&self, word: Word) -> u8 {
        if word.as_int().is_some() {
            return PAM_CARRIER_INT;
        }
        if word.as_f64().is_some() {
            return PAM_CARRIER_F64;
        }
        if word.as_atom().is_some() {
            return 0;
        }
        if let Some(ptr) = Self::opt_ptr(word) {
            let hdr = self.header_ref(ptr);
            return match hdr.tag {
                ObjTag::BigInt => PAM_CARRIER_INT,
                ObjTag::AtomPayload => {
                    if hdr.len >= RESERVED_INTERNAL_ATOM_MIN {
                        PAM_CARRIER_INTERNAL_PAYLOAD
                    } else {
                        0
                    }
                }
                _ => PAM_CARRIER_OTHER,
            };
        }
        PAM_CARRIER_OTHER
    }

    /// Allocates one `ObjTag::PamSeqNode` taking ownership of `(val, left, right)`.
    pub(crate) fn alloc_pam_seq_node_owned(
        &mut self,
        val: Word,
        left: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        let (ls, lsum, lok) = self.pam_seq_node_meta(left);
        let (rs, rsum, rok) = self.pam_seq_node_meta(right);
        let Some(size) = 1u64
            .checked_add(ls)
            .and_then(|s| s.checked_add(rs))
            .filter(|&total| usize::try_from(total).is_ok())
        else {
            self.release_live(val);
            self.release_live(left);
            self.release_live(right);
            return Err(RtError::OutOfMemory { bytes: usize::MAX });
        };
        let (sum_i64, has_i64) = match (lok && rok, val.as_int()) {
            (true, Some(v)) => match lsum.checked_add(v).and_then(|s| s.checked_add(rsum)) {
                Some(total) => (total, 1u8),
                None => (0, 0u8),
            },
            _ => (0, 0u8),
        };
        let ptr = match self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::PamSeqNode,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        }) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(val);
                self.release_live(left);
                self.release_live(right);
                return Err(err);
            }
        };
        let carrier_mask = self.pam_seq_node_carrier_mask(left)
            | self.pam_seq_word_carrier_mask(val)
            | self.pam_seq_node_carrier_mask(right);
        Self::write_pam_seq_node_at(
            ptr,
            PamSeqNodeBody {
                val,
                left,
                right,
                size,
                sum_i64,
                has_i64,
                carrier_mask,
                pad: [0; 6],
            },
        );
        Ok(Self::word_from_ptr(ptr))
    }

    /// Builds a balanced `WB(3, 2)` sequence from borrowed `items` in `O(n)` time,
    /// retaining every stored element word.
    pub(crate) fn alloc_pam_seq_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        for &w in items {
            if !w.is_scalar() {
                self.header_inner(w)?;
            }
        }
        if items.is_empty() {
            return self.alloc_pam_seq_empty();
        }
        let root = self.build_pam_seq_balanced(items)?;
        self.alloc_tree_wrapper(ObjTag::PamSeq, root)
    }

    fn build_pam_seq_balanced(&mut self, items: &[Word]) -> Result<Word, RtError> {
        enum BuildTask {
            Split(usize, usize),
            Combine(usize),
        }
        let mut tasks = vec![BuildTask::Split(0, items.len())];
        let mut results: Vec<Word> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                BuildTask::Split(lo, hi) => {
                    if lo >= hi {
                        results.push(Word::unit());
                        continue;
                    }
                    let mid = lo + (hi - lo) / 2;
                    tasks.push(BuildTask::Combine(mid));
                    tasks.push(BuildTask::Split(mid + 1, hi));
                    tasks.push(BuildTask::Split(lo, mid));
                }
                BuildTask::Combine(mid) => {
                    let right = results.pop().unwrap_or(Word::unit());
                    let left = results.pop().unwrap_or(Word::unit());
                    let val = items[mid];
                    self.retain_live(val);
                    match self.alloc_pam_seq_node_owned(val, left, right) {
                        Ok(node) => results.push(node),
                        Err(err) => {
                            for w in results {
                                self.release_live(w);
                            }
                            return Err(err);
                        }
                    }
                }
            }
        }
        Ok(results.pop().unwrap_or(Word::unit()))
    }

    /// Returns the element count of a validated `ObjTag::PamSeq` pointer in `O(1)`.
    pub(crate) fn pam_seq_len_ptr(&self, ptr: NonNull<RcHeader>) -> u64 {
        let root = self.words_slice_raw(ptr, 1)[0];
        self.pam_seq_node_meta(root).0
    }

    /// Returns the element count of a `PamSeq` word in `O(1)`.
    pub(crate) fn pam_seq_len_inner(&self, word: Word) -> Result<u64, RtError> {
        let (_, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        Ok(self.pam_seq_node_meta(root).0)
    }

    /// Returns the internal root node word (`Word::unit()` if empty) of a `PamSeq` in `O(1)`.
    pub(crate) fn pam_seq_root_inner(&self, word: Word) -> Result<Word, RtError> {
        let (_, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        Ok(root)
    }

    /// Returns the `O(1)` non-atom carrier summary bitmask of a `PamSeq`.
    pub(crate) fn pam_seq_carrier_mask_inner(&self, word: Word) -> Result<u8, RtError> {
        let (_, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        Ok(self.pam_seq_node_carrier_mask(root))
    }

    /// Returns the leftmost non-atom element word of a `PamSeq` in `O(log n)`
    /// single-pass tree descent (`Ok(None)` in `O(1)` if empty or all-atom).
    pub(crate) fn pam_seq_first_non_atom_inner(&self, word: Word) -> Result<Option<Word>, RtError> {
        let (_, mut cur) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let b = self.pam_seq_node_ref(ptr);
            if b.carrier_mask == 0 {
                return Ok(None);
            }
            if self.pam_seq_node_carrier_mask(b.left) != 0 {
                cur = b.left;
            } else if self.pam_seq_word_carrier_mask(b.val) != 0 {
                return Ok(Some(b.val));
            } else {
                cur = b.right;
            }
        }
        Ok(None)
    }

    /// Inspects one `PamSeqNode` during a single-pass `O(log n)` tree descent,
    /// returning `(val, left, right, left_subtree_len)`.
    pub(crate) fn pam_seq_step_inner(&self, node: Word) -> Option<(Word, Word, Word, u64)> {
        let ptr = Self::opt_ptr(node)?;
        let b = *self.pam_seq_node_ref(ptr);
        let left_len = self.pam_seq_node_meta(b.left).0;
        Some((b.val, b.left, b.right, left_len))
    }

    /// Reads element `idx` from a validated `ObjTag::PamSeq` pointer in `O(log n)`.
    pub(crate) fn pam_seq_get_ptr(&self, ptr: NonNull<RcHeader>, mut idx: u64) -> Word {
        let mut cur = self.words_slice_raw(ptr, 1)[0];
        while let Some(np) = Self::opt_ptr(cur) {
            let b = self.pam_seq_node_ref(np);
            let ls = self.pam_seq_node_meta(b.left).0;
            if idx < ls {
                cur = b.left;
            } else if idx == ls {
                return b.val;
            } else {
                idx -= ls + 1;
                cur = b.right;
            }
        }
        Word::unit()
    }

    /// Reads element `idx` of a `PamSeq` word in `O(log n)` (unretained borrow).
    pub(crate) fn pam_seq_get_inner(&self, word: Word, idx: u64) -> Result<Word, RtError> {
        let (ptr, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        let len = self.pam_seq_node_meta(root).0;
        if idx >= len {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(idx).unwrap_or(usize::MAX),
                len: usize::try_from(len).unwrap_or(usize::MAX),
            });
        }
        Ok(self.pam_seq_get_ptr(ptr, idx))
    }

    /// Materializes all borrowed element words of a `PamSeq` in index order (`O(n)`).
    pub(crate) fn pam_seq_to_vec_inner(&self, word: Word) -> Result<Vec<Word>, RtError> {
        let (_, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        let len = usize::try_from(self.pam_seq_node_meta(root).0).unwrap_or(0);
        let mut out = Vec::with_capacity(len);
        self.pam_seq_for_each_root(root, |w| out.push(w));
        Ok(out)
    }

    fn pam_seq_for_each_root(&self, root: Word, mut visit: impl FnMut(Word)) {
        let mut stack: [Option<NonNull<RcHeader>>; MAX_SEQ_DEPTH] = [None; MAX_SEQ_DEPTH];
        let mut sp = 0usize;
        let mut cur = root;
        while let Some(ptr) = Self::opt_ptr(cur) {
            stack[sp] = Some(ptr);
            sp += 1;
            cur = self.pam_seq_node_ref(ptr).left;
        }
        while sp > 0 {
            sp -= 1;
            if let Some(ptr) = stack[sp] {
                let b = self.pam_seq_node_ref(ptr);
                visit(b.val);
                let mut r = b.right;
                while let Some(rp) = Self::opt_ptr(r) {
                    stack[sp] = Some(rp);
                    sp += 1;
                    r = self.pam_seq_node_ref(rp).left;
                }
            }
        }
    }

    /// Computes the exact `i64` sum over half-open index range `[lo..hi)` in `O(log n)`
    /// time with zero heap allocations (`Ok(None)` if any element overflows or is non-`i64`).
    pub(crate) fn pam_seq_range_sum_i64_inner(
        &self,
        word: Word,
        lo: u64,
        hi: u64,
    ) -> Result<Option<i64>, RtError> {
        let (_, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        let len = self.pam_seq_node_meta(root).0;
        let lo = lo.min(len);
        let hi = hi.min(len);
        if lo >= hi {
            return Ok(Some(0));
        }
        let mut total = 0i64;
        let mut stack: [(NonNull<RcHeader>, u64, u64); MAX_SEQ_DEPTH] =
            [(NonNull::dangling(), 0, 0); MAX_SEQ_DEPTH];
        let Some(root_ptr) = Self::opt_ptr(root) else {
            return Ok(Some(0));
        };
        let mut sp = 1usize;
        stack[0] = (root_ptr, lo, hi);
        while sp > 0 {
            sp -= 1;
            let (ptr, qlo, qhi) = stack[sp];
            let b = self.pam_seq_node_ref(ptr);
            if qlo == 0 && qhi == b.size {
                if b.has_i64 == 0 {
                    return Ok(None);
                }
                let Some(next) = total.checked_add(b.sum_i64) else {
                    return Ok(None);
                };
                total = next;
                continue;
            }
            let ls = self.pam_seq_node_meta(b.left).0;
            if qlo <= ls && ls < qhi {
                let Some(v) = b.val.as_int() else {
                    return Ok(None);
                };
                let Some(next) = total.checked_add(v) else {
                    return Ok(None);
                };
                total = next;
            }
            if qhi > ls + 1
                && let Some(rp) = Self::opt_ptr(b.right)
            {
                stack[sp] = (rp, qlo.saturating_sub(ls + 1), qhi - ls - 1);
                sp += 1;
            }
            if qlo < ls
                && let Some(lp) = Self::opt_ptr(b.left)
            {
                stack[sp] = (lp, qlo, qhi.min(ls));
                sp += 1;
            }
        }
        Ok(Some(total))
    }

    /// Persistent `O(log n)` `WB(3, 2)` range slice `[lo..hi)` over a borrowed `PamSeq`.
    pub(crate) fn pam_seq_slice_inner(
        &mut self,
        word: Word,
        lo: u64,
        hi: u64,
    ) -> Result<Word, RtError> {
        let (_, root) = self.tree_wrapper_root(word, ObjTag::PamSeq)?;
        let len = self.pam_seq_node_meta(root).0;
        let lo = lo.min(len);
        let hi = hi.min(len);
        if lo >= hi {
            return self.alloc_pam_seq_empty();
        }
        if lo == 0 && hi == len {
            self.retain_live(root);
            return self.alloc_tree_wrapper(ObjTag::PamSeq, root);
        }
        let (left_drop, mid_and_right) = self.pam_seq_split_rank(root, lo)?;
        self.release_live(left_drop);
        let (mid, right_drop) = match self.pam_seq_split_rank(mid_and_right, hi - lo) {
            Ok(pair) => {
                self.release_live(mid_and_right);
                pair
            }
            Err(err) => {
                self.release_live(mid_and_right);
                return Err(err);
            }
        };
        self.release_live(right_drop);
        self.alloc_tree_wrapper(ObjTag::PamSeq, mid)
    }

    /// Persistent `O(log(n + m))` `WB(3, 2)` concatenation of two borrowed `PamSeq`s.
    pub(crate) fn pam_seq_concat_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        let (_, ra) = self.tree_wrapper_root(a, ObjTag::PamSeq)?;
        let (_, rb) = self.tree_wrapper_root(b, ObjTag::PamSeq)?;
        let la = self.pam_seq_node_meta(ra).0;
        let lb = self.pam_seq_node_meta(rb).0;
        if la
            .checked_add(lb)
            .and_then(|total| usize::try_from(total).ok())
            .is_none()
        {
            return Err(RtError::OutOfMemory { bytes: usize::MAX });
        }
        self.retain_live(ra);
        self.retain_live(rb);
        let merged = self.pam_seq_join2_owned(ra, rb)?;
        self.alloc_tree_wrapper(ObjTag::PamSeq, merged)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alloc_pam_seq_node_owned_rejects_length_overflow_without_leaking() {
        let mut heap = RtHeap::new();
        let Ok(mut cur) = heap.alloc_pam_seq_inner(&[Word::int(1)]) else {
            return;
        };
        for _ in 0..63 {
            let Ok(next) = heap.pam_seq_concat_inner(cur, cur) else {
                return;
            };
            heap.release_live(cur);
            cur = next;
        }
        assert_eq!(heap.pam_seq_len_inner(cur), Ok(1u64 << 63));
        assert!(matches!(
            heap.pam_seq_concat_inner(cur, cur),
            Err(RtError::OutOfMemory { .. })
        ));
        if let Ok((_, root)) = heap.tree_wrapper_root(cur, ObjTag::PamSeq) {
            heap.retain_live(root);
            heap.retain_live(root);
            assert!(matches!(
                heap.alloc_pam_seq_node_owned(Word::int(0), root, root),
                Err(RtError::OutOfMemory { .. })
            ));
        }
        heap.release_live(cur);
        assert_eq!(heap.live_objects(), 0);
    }
}
