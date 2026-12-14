//! Iterative post-order DAG structural hasher and zero-allocation shallow
//! compound fast paths for [`crate::map_fast_hash`].
//!
//! Proof of fast-path equivalence (`try_hash_shallow_compound_fast` == `hash_compound_dag_fast`):
//! For any depth-1 `Tuple`, `Array`, `Record`, or `AtomPayload` whose immediate
//! children are all inline scalars or leaf heap objects (`try_hash_inline_or_leaf_fast`
//! returns `Some(h_i)`), `hash_compound_dag_fast` visits children left-to-right,
//! pushes `[h_0, ..., h_{k-1}]` onto `results`, and reduces `results` with the exact
//! left-fold `mix64(fold(mix_step(seed, k), ...))`. Computing that left-fold directly
//! on the stack without allocating `BTreeMap` or `Vec` worklists yields the identical
//! 64-bit digest bit-for-bit for every input.
//!
//! Shared-DAG memoization invariant: in an acyclic RC heap, any node reachable along
//! two or more paths during a read-only traversal has `rc_count_of(raw_rc) > 1`
//! (including [`crate::heap_atomic::RC_FRAME_IMMORTAL`]). Skipping `memo` reads and
//! inserts when `rc_count_of(raw_rc) <= 1` keeps `BTreeMap::new()` completely
//! unallocated (`0` heap bytes) on uniquely owned trees while preserving linear
//! `O(V log V_shared + E)` time on shared diamond DAGs.

use std::collections::BTreeMap;

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::heap_atomic::rc_count_of;
use crate::word::Word;

use super::{H_ATOM_PAYLOAD, H_MAP, H_RECORD, H_SEQ, H_TUPLE, mix_step, mix64};

impl RtHeap {
    #[inline]
    fn try_hash_inline_or_leaf_fast(&self, word: Word) -> Option<u64> {
        if word.is_scalar() {
            return Some(self.hash_scalar_fast(word));
        }
        let ptr = Self::ptr_of(word).ok()?;
        let tag_v = self.header_ref(ptr).tag;
        self.try_hash_leaf_fast(word, ptr, tag_v).ok().flatten()
    }

    fn try_hash_shallow_seq_fast(&self, seed: u64, items: &[Word]) -> Option<u64> {
        let mut acc = mix_step(seed, items.len() as u64);
        for &item in items {
            acc = mix_step(acc, self.try_hash_inline_or_leaf_fast(item)?);
        }
        Some(mix64(acc))
    }

    /// Zero-allocation fast path for flat `Tuple`, `Array`, `Record`, and
    /// `AtomPayload` keys whose elements are scalars (including `SmallString` and
    /// `SmallBytes`) or leaf heap values. Returns `None` when nested compound
    /// children or errors require the general checked iterative DAG traversal.
    pub(crate) fn try_hash_shallow_compound_fast(&self, word: Word, tag_v: ObjTag) -> Option<u64> {
        match tag_v {
            ObjTag::Tuple => {
                self.try_hash_shallow_seq_fast(H_TUPLE, self.tuple_items_inner(word).ok()?)
            }
            ObjTag::Array => {
                self.try_hash_shallow_seq_fast(H_SEQ, self.array_items_inner(word).ok()?)
            }
            ObjTag::Record => {
                let fields = self.record_fields_inner(word).ok()?;
                let mut acc = mix_step(H_RECORD, fields.len() as u64);
                for f in fields {
                    let vh = self.try_hash_inline_or_leaf_fast(f.value)?;
                    acc = mix_step(mix_step(acc, u64::from(f.key)), vh);
                }
                Some(mix64(acc))
            }
            ObjTag::AtomPayload => {
                let (id, payload) = self.atom_payload_parts_inner(word).ok()?;
                let ph = self.try_hash_inline_or_leaf_fast(payload)?;
                Some(mix64(mix_step(mix_step(H_ATOM_PAYLOAD, u64::from(id)), ph)))
            }
            _ => None,
        }
    }

    /// General iterative post-order 64-bit structural hasher for arbitrarily nested
    /// and shared-DAG compound keys (`Tuple`, `Array`, `PVecRoot`, `PamSeq`,
    /// `Record`, `AtomPayload`, `PMap`, `FlatMap`, `PSet`).
    pub(crate) fn hash_compound_dag_fast(&self, root: Word) -> Result<u64, RtError> {
        let mut memo: BTreeMap<usize, u64> = BTreeMap::new();
        let (mut stack, mut results) = (vec![FastHashFrame::Visit(root)], Vec::with_capacity(16));
        while let Some(frame) = stack.pop() {
            match frame {
                FastHashFrame::Visit(w) if w.is_scalar() => results.push(self.hash_scalar_fast(w)),
                FastHashFrame::Visit(w) => {
                    let ptr = Self::ptr_of(w)?;
                    let shared = rc_count_of(Self::rc_load_raw(ptr)) > 1;
                    let addr = ptr.as_ptr() as usize;
                    if shared && let Some(&cached) = memo.get(&addr) {
                        results.push(cached);
                    } else {
                        let memo_addr = if shared { addr } else { 0 };
                        let tag_v = self.header_ref(ptr).tag;
                        if let Some(leaf) = self.try_hash_leaf_fast(w, ptr, tag_v)? {
                            if memo_addr != 0 {
                                memo.insert(memo_addr, leaf);
                            }
                            results.push(leaf);
                        } else {
                            self.push_compound_fast_hash(w, memo_addr, tag_v, &mut stack)?;
                        }
                    }
                }
                FastHashFrame::Finish(fin) => finish_fast_hash_frame(fin, &mut memo, &mut results),
            }
        }
        Ok(results.pop().unwrap_or(1))
    }

    fn push_compound_fast_hash(
        &self,
        word: Word,
        memo_addr: usize,
        tag_v: ObjTag,
        stack: &mut Vec<FastHashFrame>,
    ) -> Result<(), RtError> {
        match tag_v {
            ObjTag::AtomPayload => {
                let (id, payload) = self.atom_payload_parts_inner(word)?;
                stack.extend([
                    FastHashFrame::Finish(FinishFast::Atom(memo_addr, id)),
                    FastHashFrame::Visit(payload),
                ]);
            }
            ObjTag::Tuple => {
                push_fast_seq(stack, memo_addr, H_TUPLE, self.tuple_items_inner(word)?);
            }
            ObjTag::Array => {
                push_fast_seq(stack, memo_addr, H_SEQ, self.array_items_inner(word)?);
            }
            ObjTag::PVecRoot => {
                push_fast_seq(stack, memo_addr, H_SEQ, &self.pvec_to_vec_inner(word)?);
            }
            ObjTag::PamSeq => {
                push_fast_seq(stack, memo_addr, H_SEQ, &self.pam_seq_to_vec_inner(word)?);
            }
            ObjTag::Record => {
                let fields = self.record_fields_inner(word)?;
                stack.push(FastHashFrame::Finish(FinishFast::Record(
                    memo_addr,
                    fields.iter().map(|f| f.key).collect(),
                )));
                stack.extend(fields.iter().rev().map(|f| FastHashFrame::Visit(f.value)));
            }
            ObjTag::PMap | ObjTag::FlatMap => {
                let entries = self.pmap_entries_inner(word)?;
                stack.push(FastHashFrame::Finish(FinishFast::Map(
                    memo_addr,
                    entries.len(),
                    false,
                )));
                for (k, v) in entries.into_iter().rev() {
                    stack.extend([FastHashFrame::Visit(v), FastHashFrame::Visit(k)]);
                }
            }
            ObjTag::PSet => {
                let items = self.pset_to_vec_inner(word)?;
                stack.push(FastHashFrame::Finish(FinishFast::Map(
                    memo_addr,
                    items.len(),
                    true,
                )));
                stack.extend(items.into_iter().rev().map(FastHashFrame::Visit));
            }
            actual => {
                return Err(RtError::TagMismatch {
                    expected: ObjTag::Tuple,
                    actual,
                });
            }
        }
        Ok(())
    }
}

enum FastHashFrame {
    Visit(Word),
    Finish(FinishFast),
}

enum FinishFast {
    Atom(usize, u32),
    Seq(usize, u64, usize),
    Record(usize, Vec<u32>),
    Map(usize, usize, bool),
}

fn push_fast_seq(stack: &mut Vec<FastHashFrame>, memo_addr: usize, seed: u64, items: &[Word]) {
    stack.push(FastHashFrame::Finish(FinishFast::Seq(
        memo_addr,
        seed,
        items.len(),
    )));
    for &item in items.iter().rev() {
        stack.push(FastHashFrame::Visit(item));
    }
}

fn finish_fast_hash_frame(
    frame: FinishFast,
    memo: &mut BTreeMap<usize, u64>,
    results: &mut Vec<u64>,
) {
    let (memo_addr, digest) = match frame {
        FinishFast::Atom(addr, atom_id) => {
            let acc = mix_step(
                mix_step(H_ATOM_PAYLOAD, u64::from(atom_id)),
                results.pop().unwrap_or(0),
            );
            (addr, mix64(acc))
        }
        FinishFast::Seq(addr, seed, len) => {
            let start = results.len().saturating_sub(len);
            (
                addr,
                mix64(
                    results
                        .drain(start..)
                        .fold(mix_step(seed, len as u64), mix_step),
                ),
            )
        }
        FinishFast::Record(addr, keys) => {
            let start = results.len().saturating_sub(keys.len());
            let mut acc = mix_step(H_RECORD, keys.len() as u64);
            for (fid, vh) in keys.into_iter().zip(results.drain(start..)) {
                acc = mix_step(mix_step(acc, u64::from(fid)), vh);
            }
            (addr, mix64(acc))
        }
        FinishFast::Map(addr, count, is_set) => {
            let n = if is_set {
                count
            } else {
                count.saturating_mul(2)
            };
            let start = results.len().saturating_sub(n);
            let mut acc = mix_step(H_MAP, count as u64);
            for h in results.drain(start..) {
                acc = mix_step(acc, h);
                if is_set {
                    acc = mix_step(acc, h);
                }
            }
            (addr, mix64(acc))
        }
    };
    if memo_addr != 0 {
        memo.insert(memo_addr, digest);
    }
    results.push(digest);
}

#[cfg(test)]
mod dag_hash_defensive_tests {
    use super::*;

    #[test]
    fn mismatched_tags_and_bad_words_fail_closed() {
        let mut heap = RtHeap::new();
        let unit = Word::unit();
        let bad = Word {
            tag: crate::word::tag::HEAP_PTR,
            payload: 0,
        };
        assert_eq!(heap.try_hash_inline_or_leaf_fast(bad), None);
        assert!(heap.hash_compound_dag_fast(bad).is_err());
        for tag in [
            ObjTag::Tuple,
            ObjTag::Array,
            ObjTag::Record,
            ObjTag::AtomPayload,
        ] {
            assert_eq!(heap.try_hash_shallow_compound_fast(unit, tag), None);
        }
        let mut stack = Vec::new();
        for tag in [
            ObjTag::AtomPayload,
            ObjTag::Tuple,
            ObjTag::Array,
            ObjTag::PVecRoot,
            ObjTag::PamSeq,
            ObjTag::Record,
            ObjTag::PMap,
            ObjTag::PSet,
        ] {
            assert!(
                heap.push_compound_fast_hash(unit, 0, tag, &mut stack)
                    .is_err()
            );
        }
        let leaf = heap.alloc_rope_str_owned("0123456789abcdef").expect("rope");
        let arr = heap.alloc_array_owned(&[&leaf]).expect("arr");
        assert!(
            heap.try_hash_shallow_compound_fast(arr.word, ObjTag::Array)
                .is_some()
        );
    }
}
