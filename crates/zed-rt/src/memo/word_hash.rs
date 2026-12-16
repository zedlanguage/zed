//! Iterative `O(1)`-stack post-order Merkle-DAG structural [`Word`] hasher
//! (`O(V + E)` even on deep diamond DAGs and 100k-deep nested chains).

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::memo::hasher::{
    FactDomain, FactHasher, KIND_END, KIND_VARIANT, VAL_ATOM, VAL_BYTES, VAL_INTERVAL_SET, VAL_MAP,
    VAL_RANGE, VAL_RECORD, VAL_SEQ, VAL_STR, VAL_TUPLE, hash_canonical_int, hash_scalar_word,
};
use crate::memo::{FactAddr, MemoError};
use crate::range::range_extensional_key;
use crate::word::Word;

/// Lookup-only deterministic open-addressed `(ptr_addr -> FactAddr)` DAG cache
/// preventing exponential blowup on shared diamond DAGs.
struct PtrDigestTable {
    slots: Vec<(usize, FactAddr)>,
    len: usize,
}

impl PtrDigestTable {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn get(&self, addr: usize) -> Option<FactAddr> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut idx = mix_addr(addr) & mask;
        loop {
            let (k, v) = self.slots[idx];
            if k == addr {
                return Some(v);
            }
            if k == 0 {
                return None;
            }
            idx = (idx + 1) & mask;
        }
    }

    fn insert(&mut self, addr: usize, digest: FactAddr) {
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = mix_addr(addr) & mask;
        while self.slots[idx].0 != 0 {
            idx = (idx + 1) & mask;
        }
        self.slots[idx] = (addr, digest);
        self.len += 1;
    }

    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            16
        } else {
            self.slots.len() * 2
        };
        let old = std::mem::replace(&mut self.slots, vec![(0, FactAddr::ZERO); new_cap]);
        let mask = new_cap - 1;
        for (k, v) in old {
            if k != 0 {
                let mut idx = mix_addr(k) & mask;
                while self.slots[idx].0 != 0 {
                    idx = (idx + 1) & mask;
                }
                self.slots[idx] = (k, v);
            }
        }
    }
}

#[inline]
const fn mix_addr(addr: usize) -> usize {
    let x = (addr as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (x ^ (x >> 32)) as usize
}

pub(super) enum HashFrame {
    Visit(Word),
    Finish(FinishFrame),
}

pub(super) enum FinishFrame {
    Atom {
        addr: usize,
        atom_id: u32,
    },
    Seq {
        addr: usize,
        kind: u8,
        len: usize,
    },
    Record {
        addr: usize,
        keys: Vec<u32>,
    },
    Map {
        addr: usize,
        count: usize,
        is_set: bool,
    },
}

pub(crate) fn hash_heap_word_dag(heap: &RtHeap, root: Word) -> Result<FactAddr, MemoError> {
    let mut memo = PtrDigestTable::new();
    let mut stack = Vec::with_capacity(32);
    let mut results: Vec<FactAddr> = Vec::with_capacity(32);
    stack.push(HashFrame::Visit(root));

    while let Some(frame) = stack.pop() {
        match frame {
            HashFrame::Visit(word) => {
                visit_word_frame(heap, word, &mut memo, &mut stack, &mut results)?;
            }
            HashFrame::Finish(fin) => finish_hash_frame(fin, &mut memo, &mut results),
        }
    }
    Ok(results.pop().unwrap_or(FactAddr::ZERO))
}

fn finish_hash_frame(frame: FinishFrame, memo: &mut PtrDigestTable, results: &mut Vec<FactAddr>) {
    match frame {
        FinishFrame::Atom { addr, atom_id } => {
            let child = results.pop().unwrap_or(FactAddr::ZERO);
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_ATOM]);
            h.write_u32(atom_id);
            h.write_bool(true);
            h.write_addr(child);
            h.write_raw(&[KIND_END]);
            let d = h.finish();
            memo.insert(addr, d);
            results.push(d);
        }
        FinishFrame::Seq { addr, kind, len } => {
            let start = results.len().saturating_sub(len);
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, kind]);
            h.write_len(len);
            for d in results.drain(start..) {
                h.write_addr(d);
            }
            h.write_raw(&[KIND_END]);
            let d = h.finish();
            memo.insert(addr, d);
            results.push(d);
        }
        FinishFrame::Record { addr, keys } => {
            let start = results.len().saturating_sub(keys.len());
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_RECORD]);
            h.write_len(keys.len());
            for (fid, val_d) in keys.into_iter().zip(results.drain(start..)) {
                h.write_u32(fid);
                h.write_addr(val_d);
            }
            h.write_raw(&[KIND_END]);
            let d = h.finish();
            memo.insert(addr, d);
            results.push(d);
        }
        FinishFrame::Map {
            addr,
            count,
            is_set,
        } => {
            let n_items = if is_set {
                count
            } else {
                count.saturating_mul(2)
            };
            let start = results.len().saturating_sub(n_items);
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_MAP]);
            h.write_len(count);
            if is_set {
                for kd in results.drain(start..) {
                    h.write_addr(kd);
                    h.write_addr(kd);
                }
            } else {
                let mut it = results.drain(start..);
                while let (Some(kd), Some(vd)) = (it.next(), it.next()) {
                    h.write_addr(kd);
                    h.write_addr(vd);
                }
            }
            h.write_raw(&[KIND_END]);
            let d = h.finish();
            memo.insert(addr, d);
            results.push(d);
        }
    }
}

fn visit_word_frame(
    heap: &RtHeap,
    word: Word,
    memo: &mut PtrDigestTable,
    stack: &mut Vec<HashFrame>,
    results: &mut Vec<FactAddr>,
) -> Result<(), MemoError> {
    if word.is_scalar() {
        results.push(hash_scalar_word(word)?);
        return Ok(());
    }
    let Some(addr) = word.heap_addr() else {
        return Err(MemoError::Heap(RtError::NotHeapPtr { tag: word.tag() }));
    };
    if let Some(cached) = memo.get(addr) {
        results.push(cached);
        return Ok(());
    }
    let obj_tag = heap.header_inner(word)?.tag;
    if let Some(leaf_digest) = try_hash_leaf_heap_word(heap, word, obj_tag)? {
        memo.insert(addr, leaf_digest);
        results.push(leaf_digest);
        return Ok(());
    }
    push_compound_heap_word(heap, word, addr, obj_tag, stack)
}

pub(super) fn try_hash_leaf_heap_word(
    heap: &RtHeap,
    word: Word,
    obj_tag: ObjTag,
) -> Result<Option<FactAddr>, MemoError> {
    match obj_tag {
        ObjTag::Closure => Err(MemoError::ClosureNotHashable),
        ObjTag::BigInt => {
            let (sign, limbs) = heap.bigint_parts_inner(word)?;
            Ok(Some(hash_canonical_int(sign, limbs)))
        }
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            let total_bytes = heap.rope_byte_len_inner(word)?;
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_STR]);
            h.write_u64(total_bytes);
            heap.rope_for_each_chunk_inner(word, |chunk| {
                h.write_raw(chunk.as_bytes());
            })?;
            h.write_raw(&[KIND_END]);
            Ok(Some(h.finish()))
        }
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            let bytes = heap.bytes_as_slice_inner(word)?;
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_BYTES]);
            h.write_bytes(&bytes);
            h.write_raw(&[KIND_END]);
            Ok(Some(h.finish()))
        }
        ObjTag::Range => {
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_RANGE]);
            match range_extensional_key(heap.range_body_inner(word)?) {
                None => h.write_bool(false),
                Some((start, is_multi, step_key, (len_kind, len_val))) => {
                    h.write_bool(true);
                    h.write_i64(start);
                    h.write_bool(is_multi);
                    h.write_i64(step_key);
                    h.write_u8(len_kind);
                    h.write_u128(len_val);
                }
            }
            h.write_raw(&[KIND_END]);
            Ok(Some(h.finish()))
        }
        ObjTag::IntervalSet => {
            let ivs = heap.interval_set_slice_inner(word)?;
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_INTERVAL_SET]);
            h.write_len(ivs.len());
            for iv in ivs {
                h.write_i64(iv.lo);
                h.write_i64(iv.hi);
            }
            h.write_raw(&[KIND_END]);
            Ok(Some(h.finish()))
        }
        _ => Ok(None),
    }
}

fn push_seq_frame(stack: &mut Vec<HashFrame>, addr: usize, kind: u8, items: &[Word]) {
    stack.push(HashFrame::Finish(FinishFrame::Seq {
        addr,
        kind,
        len: items.len(),
    }));
    for &item in items.iter().rev() {
        stack.push(HashFrame::Visit(item));
    }
}

pub(super) fn push_compound_heap_word(
    heap: &RtHeap,
    word: Word,
    addr: usize,
    obj_tag: ObjTag,
    stack: &mut Vec<HashFrame>,
) -> Result<(), MemoError> {
    match obj_tag {
        ObjTag::AtomPayload => {
            let (atom_id, payload) = heap.atom_payload_parts_inner(word)?;
            stack.push(HashFrame::Finish(FinishFrame::Atom { addr, atom_id }));
            stack.push(HashFrame::Visit(payload));
        }
        ObjTag::Tuple => push_seq_frame(stack, addr, VAL_TUPLE, heap.tuple_items_inner(word)?),
        ObjTag::Array => push_seq_frame(stack, addr, VAL_SEQ, heap.array_items_inner(word)?),
        ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let items = heap.flat_to_words_inner(word)?;
            push_seq_frame(stack, addr, VAL_SEQ, &items);
        }
        ObjTag::PVecRoot => {
            let items = heap.pvec_to_vec_inner(word)?;
            push_seq_frame(stack, addr, VAL_SEQ, &items);
        }
        ObjTag::PamSeq => {
            let items = heap.pam_seq_to_vec_inner(word)?;
            push_seq_frame(stack, addr, VAL_SEQ, &items);
        }
        ObjTag::Record => {
            let fields = heap.record_fields_inner(word)?;
            let keys: Vec<u32> = fields.iter().map(|f| f.key).collect();
            stack.push(HashFrame::Finish(FinishFrame::Record { addr, keys }));
            for f in fields.iter().rev() {
                stack.push(HashFrame::Visit(f.value));
            }
        }
        ObjTag::PMap | ObjTag::FlatMap => {
            let entries = heap.pmap_entries_inner(word)?;
            stack.push(HashFrame::Finish(FinishFrame::Map {
                addr,
                count: entries.len(),
                is_set: false,
            }));
            for (k, v) in entries.into_iter().rev() {
                stack.push(HashFrame::Visit(v));
                stack.push(HashFrame::Visit(k));
            }
        }
        ObjTag::PSet => {
            let items = heap.pset_to_vec_inner(word)?;
            stack.push(HashFrame::Finish(FinishFrame::Map {
                addr,
                count: items.len(),
                is_set: true,
            }));
            for item in items.into_iter().rev() {
                stack.push(HashFrame::Visit(item));
            }
        }
        other => {
            return Err(MemoError::Heap(RtError::TagMismatch {
                expected: ObjTag::Tuple,
                actual: other,
            }));
        }
    }
    Ok(())
}

#[cfg(test)]
mod flat_hash_tests {
    use super::hash_heap_word_dag;
    use crate::{RtHeap, Word};

    #[test]
    fn flat_i64_and_f64_hash_parity() {
        let mut heap = RtHeap::new();
        let fi = heap.alloc_flat_i64(&[1, 2, 3], 3).ok();
        let ff = heap.alloc_flat_f64(&[1.5, 2.5], 2).ok();
        let ai = heap
            .alloc_array_inner(&[Word::int(1), Word::int(2), Word::int(3)])
            .ok();
        assert!(fi.is_some() && ff.is_some() && ai.is_some());
        if let (Some(fi), Some(ff), Some(ai)) = (fi, ff, ai) {
            assert_eq!(
                hash_heap_word_dag(&heap, fi).ok(),
                hash_heap_word_dag(&heap, ai).ok()
            );
            assert_ne!(
                hash_heap_word_dag(&heap, fi).ok(),
                hash_heap_word_dag(&heap, ff).ok()
            );
            assert!(heap.dec_rc_inner(fi).is_ok());
            assert!(heap.dec_rc_inner(ff).is_ok());
            assert!(heap.dec_rc_inner(ai).is_ok());
        }
        assert_eq!(heap.live_objects(), 0);
    }
}
