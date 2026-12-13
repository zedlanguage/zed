//! Iterative canonical total ordering over runtime [`Word`] values.
//!
//! Used by canonical persistent [`ObjTag::PMap`] and [`ObjTag::PSet`] trees so
//! iteration order is 100% deterministic and independent of insertion history:
//! - Inline `i64` and boxed `ObjTag::BigInt` share one exact integer order.
//! - IEEE-754 `f64` values use `f64::total_cmp` (`-Inf < -0.0 < +0.0 < +Inf < NaN`).
//! - Strings (`Rope`) compare in UTF-8 byte / Unicode code-point order without
//!   materializing temporary `String` allocations.
//! - Nested collections (`Tuple`, `Array`, `PVec`, `Record`, `PMap`, `PSet`) compare
//!   lexicographically via an explicit heap worklist (`O(1)` native stack).

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::word::Word;
use crate::word_cmp_key::{
    PtrSet, RopeStack, cmp_signed_limbs, i64_parts, norm_ptr_pair, tag_rank,
};

enum CmpTask {
    Words(Word, Word),
    MarkEqual(usize, usize),
    Seq {
        a: NonNull<RcHeader>,
        b: NonNull<RcHeader>,
        idx: usize,
        len_a: usize,
        len_b: usize,
    },
    Rec {
        a: NonNull<RcHeader>,
        b: NonNull<RcHeader>,
        idx: usize,
        len_a: usize,
        len_b: usize,
    },
    Tree {
        stack_a: Vec<NonNull<RcHeader>>,
        stack_b: Vec<NonNull<RcHeader>>,
        /// Marks which sides are `PSet` (interpreted as the partial self-map `k -> k`).
        sets: (bool, bool),
    },
}

impl RtHeap {
    /// Compares two live [`Word`] values under Zed's canonical structural total order.
    ///
    /// Iterative (`O(1)` native stack) and zero-allocation for scalars, strings, and bytes.
    pub(crate) fn cmp_words_inner(&self, a: Word, b: Word) -> Result<Ordering, RtError> {
        if a == b {
            self.validate_orderable_key(a)?;
            return Ok(Ordering::Equal);
        }
        if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
            return Ok(x.cmp(&y));
        }
        if let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) {
            return Ok(x.total_cmp(&y));
        }
        if let Some(ord) = self.try_cmp_leaf_heap(a, b)? {
            return Ok(ord);
        }
        let mut equal_memo: PtrSet<(usize, usize)> = PtrSet::default();
        let mut validated: PtrSet<usize> = PtrSet::default();
        let mut val_stack: Vec<Word> = Vec::new();
        let mut work = vec![CmpTask::Words(a, b)];
        while let Some(task) = work.pop() {
            let ord = match task {
                CmpTask::Words(x, y) => self.step_cmp_words(
                    x,
                    y,
                    &equal_memo,
                    &mut validated,
                    &mut val_stack,
                    &mut work,
                )?,
                CmpTask::MarkEqual(x, y) => {
                    equal_memo.insert((x, y));
                    Ordering::Equal
                }
                CmpTask::Seq {
                    a: sa,
                    b: sb,
                    idx,
                    len_a,
                    len_b,
                } => self.step_cmp_seq(sa, sb, idx, len_a, len_b, &mut work),
                CmpTask::Rec {
                    a: ra,
                    b: rb,
                    idx,
                    len_a,
                    len_b,
                } => self.step_cmp_rec(ra, rb, idx, len_a, len_b, &mut work),
                CmpTask::Tree {
                    mut stack_a,
                    mut stack_b,
                    sets,
                } => self.step_cmp_tree(&mut stack_a, &mut stack_b, sets, &mut work),
            };
            if ord != Ordering::Equal {
                return Ok(ord);
            }
        }
        Ok(Ordering::Equal)
    }

    /// Returns `true` iff `a` and `b` are canonically equal under [`Self::cmp_words`].
    pub(crate) fn words_eq_inner(&self, a: Word, b: Word) -> Result<bool, RtError> {
        Ok(self.cmp_words_inner(a, b)? == Ordering::Equal)
    }

    fn try_cmp_leaf_heap(&self, a: Word, b: Word) -> Result<Option<Ordering>, RtError> {
        if !a.is_heap_ptr() || !b.is_heap_ptr() {
            return Ok(None);
        }
        let (pa, ta) = (Self::ptr_of(a)?, self.header_inner(a)?.tag);
        let (pb, tb) = (Self::ptr_of(b)?, self.header_inner(b)?.tag);
        match (ta, tb) {
            (ObjTag::RopeLeaf | ObjTag::RopeConcat, ObjTag::RopeLeaf | ObjTag::RopeConcat) => {
                Ok(Some(self.cmp_ropes(pa, pb)))
            }
            (ObjTag::BytesBuf | ObjTag::BytesSlice, ObjTag::BytesBuf | ObjTag::BytesSlice) => {
                Ok(Some(
                    self.bytes_slice_from_ptr(pa)
                        .cmp(self.bytes_slice_from_ptr(pb)),
                ))
            }
            (ObjTag::FlatI64, ObjTag::FlatI64) | (ObjTag::FlatF64, ObjTag::FlatF64) => {
                Ok(Some(self.flat_cmp_same_ptr(pa, pb, ta)))
            }
            _ => Ok(None),
        }
    }

    fn inspect_heap_word(
        &self,
        word: Word,
    ) -> Result<Option<(NonNull<RcHeader>, ObjTag)>, RtError> {
        if !word.is_heap_ptr() {
            return Ok(None);
        }
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        Ok(Some((ptr, hdr.tag)))
    }

    fn step_cmp_words(
        &self,
        a: Word,
        b: Word,
        equal_memo: &PtrSet<(usize, usize)>,
        validated: &mut PtrSet<usize>,
        val_stack: &mut Vec<Word>,
        work: &mut Vec<CmpTask>,
    ) -> Result<Ordering, RtError> {
        if a == b {
            self.validate_orderable_key_into(a, validated, val_stack)?;
            return Ok(Ordering::Equal);
        }
        let ha = self.inspect_heap_word(a)?;
        let hb = self.inspect_heap_word(b)?;
        if matches!(ha, Some((_, ObjTag::Closure))) || matches!(hb, Some((_, ObjTag::Closure))) {
            return Err(RtError::TagMismatch {
                expected: ObjTag::Tuple,
                actual: ObjTag::Closure,
            });
        }
        let (ra, rb) = (tag_rank(a, ha.map(|x| x.1)), tag_rank(b, hb.map(|x| x.1)));
        if ra != rb {
            return Ok(ra.cmp(&rb));
        }
        let (pa, pb) = (ha.map(|x| x.0), hb.map(|x| x.0));
        if let (Some(xa), Some(xb)) = (pa, pb)
            && equal_memo.contains(&norm_ptr_pair(xa, xb))
        {
            return Ok(Ordering::Equal);
        }
        match (ra, pa, pb) {
            (1, _, _) => Ok(a.payload.cmp(&b.payload)),
            (2, _, _) => Ok(self.cmp_exact_ints(a, pa, b, pb)),
            (3, _, _) => Ok(f64::from_bits(a.payload).total_cmp(&f64::from_bits(b.payload))),
            (4, _, _) => Ok(self.cmp_atoms(a, pa, b, pb, work)),
            (5, Some(xa), Some(xb)) => Ok(self.cmp_ropes(xa, xb)),
            (6, Some(xa), Some(xb)) => Ok(self
                .bytes_slice_from_ptr(xa)
                .cmp(self.bytes_slice_from_ptr(xb))),
            (7 | 8, Some(xa), Some(xb)) => {
                let (px, py) = norm_ptr_pair(xa, xb);
                work.push(CmpTask::MarkEqual(px, py));
                work.push(CmpTask::Seq {
                    a: xa,
                    b: xb,
                    idx: 0,
                    len_a: self.seq_len_ptr(xa),
                    len_b: self.seq_len_ptr(xb),
                });
                Ok(Ordering::Equal)
            }
            (9, Some(xa), Some(xb)) => {
                let (px, py) = norm_ptr_pair(xa, xb);
                work.push(CmpTask::MarkEqual(px, py));
                work.push(CmpTask::Rec {
                    a: xa,
                    b: xb,
                    idx: 0,
                    len_a: self.header_ref(xa).len as usize,
                    len_b: self.header_ref(xb).len as usize,
                });
                Ok(Ordering::Equal)
            }
            (10, Some(xa), Some(xb)) => {
                let (px, py) = norm_ptr_pair(xa, xb);
                work.push(CmpTask::MarkEqual(px, py));
                let sets = (
                    matches!(ha, Some((_, ObjTag::PSet))),
                    matches!(hb, Some((_, ObjTag::PSet))),
                );
                Ok(self.enqueue_tree(xa, xb, sets, work))
            }
            (11, Some(xa), Some(xb)) => Ok(self.cmp_interval_sets(xa, xb)),
            (12, Some(xa), Some(xb)) => Ok(self.cmp_ranges(xa, xb)),
            _ => Ok(a.payload.cmp(&b.payload)),
        }
    }

    fn bigint_parts_ptr(&self, ptr: NonNull<RcHeader>) -> (i8, &[u64]) {
        let hdr = self.header_ref(ptr);
        let sign = match hdr.aux {
            0 => 0,
            1 => 1,
            _ => -1,
        };
        (sign, self.limbs_slice_raw(ptr, hdr.len as usize))
    }

    fn cmp_exact_ints(
        &self,
        a: Word,
        pa: Option<NonNull<RcHeader>>,
        b: Word,
        pb: Option<NonNull<RcHeader>>,
    ) -> Ordering {
        match (a.as_int(), pa, b.as_int(), pb) {
            (Some(x), _, Some(y), _) => x.cmp(&y),
            (Some(x), _, None, Some(p)) => {
                let (sa, la, na) = i64_parts(x);
                let (sb, lb) = self.bigint_parts_ptr(p);
                cmp_signed_limbs(sa, &la[..na], sb, lb)
            }
            (None, Some(p), Some(y), _) => {
                let (sa, la) = self.bigint_parts_ptr(p);
                let (sb, lb, nb) = i64_parts(y);
                cmp_signed_limbs(sa, la, sb, &lb[..nb])
            }
            (None, Some(xa), None, Some(xb)) => {
                let (sa, la) = self.bigint_parts_ptr(xa);
                let (sb, lb) = self.bigint_parts_ptr(xb);
                cmp_signed_limbs(sa, la, sb, lb)
            }
            _ => Ordering::Equal,
        }
    }

    fn atom_parts(&self, w: Word, ptr: Option<NonNull<RcHeader>>) -> (u32, Option<Word>) {
        match (w.as_atom(), ptr) {
            (Some(id), _) => (id, None),
            (None, Some(p)) => (self.header_ref(p).len, Some(self.words_slice_raw(p, 1)[0])),
            _ => (0, None),
        }
    }

    fn cmp_atoms(
        &self,
        a: Word,
        pa: Option<NonNull<RcHeader>>,
        b: Word,
        pb: Option<NonNull<RcHeader>>,
        work: &mut Vec<CmpTask>,
    ) -> Ordering {
        let (id_a, pay_a) = self.atom_parts(a, pa);
        let (id_b, pay_b) = self.atom_parts(b, pb);
        if id_a != id_b {
            return id_a.cmp(&id_b);
        }
        match (pay_a, pay_b) {
            (Some(xa), Some(xb)) => {
                if let (Some(p1), Some(p2)) = (pa, pb) {
                    let (px, py) = norm_ptr_pair(p1, p2);
                    work.push(CmpTask::MarkEqual(px, py));
                }
                work.push(CmpTask::Words(xa, xb));
                Ordering::Equal
            }
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
        }
    }

    fn cmp_ropes(&self, a: NonNull<RcHeader>, b: NonNull<RcHeader>) -> Ordering {
        let (ha, hb) = (self.header_ref(a), self.header_ref(b));
        if ha.tag == ObjTag::RopeLeaf && hb.tag == ObjTag::RopeLeaf {
            return self
                .bytes_slice_raw(a, ha.len as usize)
                .cmp(self.bytes_slice_raw(b, hb.len as usize));
        }
        let (mut sa, mut sb) = (RopeStack::new(a), RopeStack::new(b));
        let (mut chunk_a, mut chunk_b): (&[u8], &[u8]) = (&[], &[]);
        loop {
            if chunk_a.is_empty() {
                chunk_a = self.next_rope_chunk(&mut sa);
            }
            if chunk_b.is_empty() {
                chunk_b = self.next_rope_chunk(&mut sb);
            }
            if chunk_a.is_empty() || chunk_b.is_empty() {
                return (!chunk_a.is_empty()).cmp(&!chunk_b.is_empty());
            }
            let n = chunk_a.len().min(chunk_b.len());
            let ord = chunk_a[..n].cmp(&chunk_b[..n]);
            if ord != Ordering::Equal {
                return ord;
            }
            chunk_a = &chunk_a[n..];
            chunk_b = &chunk_b[n..];
        }
    }

    fn next_rope_chunk(&self, stack: &mut RopeStack) -> &[u8] {
        while let Some(ptr) = stack.pop() {
            let hdr = self.header_ref(ptr);
            if hdr.tag == ObjTag::RopeConcat {
                let body = self.concat_body_ref(ptr);
                if let Some(rp) = Self::opt_ptr(body.right) {
                    stack.push(rp);
                }
                if let Some(lp) = Self::opt_ptr(body.left) {
                    stack.push(lp);
                }
            } else {
                let slice = self.bytes_slice_raw(ptr, hdr.len as usize);
                if !slice.is_empty() {
                    return slice;
                }
            }
        }
        &[]
    }

    fn seq_len_ptr(&self, ptr: NonNull<RcHeader>) -> usize {
        let hdr = self.header_ref(ptr);
        match hdr.tag {
            ObjTag::PVecRoot => self.pvec_root_ref(ptr).len as usize,
            ObjTag::PamSeq => self.pam_seq_len_ptr(ptr) as usize,
            ObjTag::FlatI64 | ObjTag::FlatF64 => hdr.len as usize,
            _ => hdr.len as usize,
        }
    }

    fn seq_get_ptr(&self, ptr: NonNull<RcHeader>, idx: usize) -> Word {
        let hdr = self.header_ref(ptr);
        match hdr.tag {
            ObjTag::PVecRoot => {
                let body = *self.pvec_root_ref(ptr);
                self.pvec_get_from_body(body, idx as u64)
            }
            ObjTag::PamSeq => self.pam_seq_get_ptr(ptr, idx as u64),
            ObjTag::FlatI64 | ObjTag::FlatF64 => self.flat_get_ptr(ptr, idx),
            _ => self.words_slice_raw(ptr, hdr.len as usize)[idx],
        }
    }

    fn step_cmp_seq(
        &self,
        a: NonNull<RcHeader>,
        b: NonNull<RcHeader>,
        idx: usize,
        len_a: usize,
        len_b: usize,
        work: &mut Vec<CmpTask>,
    ) -> Ordering {
        if idx >= len_a || idx >= len_b {
            return len_a.cmp(&len_b);
        }
        let (va, vb) = (self.seq_get_ptr(a, idx), self.seq_get_ptr(b, idx));
        work.push(CmpTask::Seq {
            a,
            b,
            idx: idx + 1,
            len_a,
            len_b,
        });
        work.push(CmpTask::Words(va, vb));
        Ordering::Equal
    }

    fn step_cmp_rec(
        &self,
        a: NonNull<RcHeader>,
        b: NonNull<RcHeader>,
        idx: usize,
        len_a: usize,
        len_b: usize,
        work: &mut Vec<CmpTask>,
    ) -> Ordering {
        if idx >= len_a || idx >= len_b {
            return len_a.cmp(&len_b);
        }
        let fa = self.record_slice_raw(a, len_a)[idx];
        let fb = self.record_slice_raw(b, len_b)[idx];
        if fa.key != fb.key {
            return fa.key.cmp(&fb.key);
        }
        work.push(CmpTask::Rec {
            a,
            b,
            idx: idx + 1,
            len_a,
            len_b,
        });
        work.push(CmpTask::Words(fa.value, fb.value));
        Ordering::Equal
    }

    fn enqueue_tree(
        &self,
        a: NonNull<RcHeader>,
        b: NonNull<RcHeader>,
        sets: (bool, bool),
        work: &mut Vec<CmpTask>,
    ) -> Ordering {
        let ra = self.words_slice_raw(a, 1)[0];
        let rb = self.words_slice_raw(b, 1)[0];
        let mut stack_a = Vec::new();
        let mut stack_b = Vec::new();
        self.push_left_spine(ra, &mut stack_a);
        self.push_left_spine(rb, &mut stack_b);
        work.push(CmpTask::Tree {
            stack_a,
            stack_b,
            sets,
        });
        Ordering::Equal
    }

    fn step_cmp_tree(
        &self,
        stack_a: &mut Vec<NonNull<RcHeader>>,
        stack_b: &mut Vec<NonNull<RcHeader>>,
        sets: (bool, bool),
        work: &mut Vec<CmpTask>,
    ) -> Ordering {
        match (stack_a.pop(), stack_b.pop()) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(na), Some(nb)) => {
                let ba = *self.pmap_node_ref(na);
                let bb = *self.pmap_node_ref(nb);
                self.push_left_spine(ba.right, stack_a);
                self.push_left_spine(bb.right, stack_b);
                work.push(CmpTask::Tree {
                    stack_a: std::mem::take(stack_a),
                    stack_b: std::mem::take(stack_b),
                    sets,
                });
                if !(sets.0 && sets.1) {
                    let va = if sets.0 { ba.key } else { ba.val };
                    let vb = if sets.1 { bb.key } else { bb.val };
                    work.push(CmpTask::Words(va, vb));
                }
                work.push(CmpTask::Words(ba.key, bb.key));
                Ordering::Equal
            }
        }
    }

    pub(crate) fn push_left_spine(&self, mut node: Word, stack: &mut Vec<NonNull<RcHeader>>) {
        while let Some(ptr) = Self::opt_ptr(node) {
            stack.push(ptr);
            node = self.pmap_node_ref(ptr).left;
        }
    }

    fn cmp_ranges(&self, a: NonNull<RcHeader>, b: NonNull<RcHeader>) -> Ordering {
        let ka = crate::range::range_extensional_key(*self.range_body_ref(a));
        let kb = crate::range::range_extensional_key(*self.range_body_ref(b));
        ka.cmp(&kb)
    }
}
