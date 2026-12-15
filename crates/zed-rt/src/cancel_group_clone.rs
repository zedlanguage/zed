//! Iterative cross-heap [`Word`] snapshot and materialization helpers used by
//! [`crate::cancel_group_abi`] so winning heap-allocated failure payloads cross
//! lane boundaries cleanly while every worker lane exits with `live_objects() == 0`.
//!
//! Never forms `&RcHeader` references over potentially shared parent objects:
//! all header fields are read through [`RtHeap`]'s raw field accessors and
//! `rc_load_raw` atomic loads.

#![forbid(unsafe_code)]

use std::ptr::NonNull;

pub(crate) use crate::cancel_group_clone_mat::materialize_word;
use crate::flat_vec::FlatKind;
use crate::heap::{ObjTag, RcHeader, RtHeap};
use crate::heap_atomic::check_rc_live;
use crate::heap_coll::{PVecRootBody, RangeBody};
use crate::interval_set::RtInterval;
use crate::pvec::PVEC_BITS;
use crate::pvec::chunk_tree::{
    CHUNK_SLOT_LEFT, CHUNK_SLOT_NODE, CHUNK_SLOT_RIGHT, CHUNK_SLOT_SHIFT, CHUNK_TUPLE_LEN,
    PVEC_MODE_CHUNK_TREE,
};
use crate::word::{Word, builtin_atom};

/// Owned, `Send` deep value snapshot transferred from a worker lane's
/// [`RtHeap`] to the parent [`RtHeap`].
pub(crate) enum ClonedWord {
    Scalar(Word),
    Rope(String),
    Bytes(Vec<u8>),
    BigInt {
        sign: i8,
        limbs: Vec<u64>,
    },
    Range(RangeBody),
    IntervalSet(Vec<RtInterval>),
    Flat(FlatKind, Vec<u64>),
    AtomPayload {
        atom_id: u32,
        payload: Box<ClonedWord>,
    },
    Closure {
        fn_ptr: usize,
        arity: u16,
        captures: Vec<ClonedWord>,
    },
    Tuple(Vec<ClonedWord>),
    Array(Vec<ClonedWord>),
    Record(Vec<(u32, ClonedWord)>),
    PVec(Vec<ClonedWord>),
    PMap(Vec<(ClonedWord, ClonedWord)>),
    PSet(Vec<ClonedWord>),
    PamSeq(Vec<ClonedWord>),
}

enum SnapStep {
    Read(Word),
    FinishAtom(u32),
    FinishClosure {
        fn_ptr: usize,
        arity: u16,
        cap_count: usize,
    },
    FinishTuple(usize),
    FinishArray(usize),
    FinishRecord(Vec<u32>),
    FinishPVec(usize),
    FinishPMap(usize),
    FinishPSet(usize),
    FinishPamSeq(usize),
}

/// Iteratively snapshots a live [`Word`] rooted in `heap` into an owned [`ClonedWord`]
/// without ever forming `&RcHeader` over shared parent objects.
pub(crate) fn snapshot_word(heap: &RtHeap, root: Word) -> ClonedWord {
    if root.is_scalar() {
        return ClonedWord::Scalar(root);
    }
    let mut work = vec![SnapStep::Read(root)];
    let mut vals: Vec<ClonedWord> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            SnapStep::Read(w) => push_snap_word(heap, w, &mut work, &mut vals),
            SnapStep::FinishAtom(atom_id) => {
                let payload = vals.pop().unwrap_or(ClonedWord::Scalar(Word::unit()));
                vals.push(ClonedWord::AtomPayload {
                    atom_id,
                    payload: Box::new(payload),
                });
            }
            SnapStep::FinishClosure {
                fn_ptr,
                arity,
                cap_count,
            } => {
                let captures = drain_tail(&mut vals, cap_count);
                vals.push(ClonedWord::Closure {
                    fn_ptr,
                    arity,
                    captures,
                });
            }
            SnapStep::FinishTuple(n) => finish_snap(&mut vals, n, ClonedWord::Tuple),
            SnapStep::FinishArray(n) => finish_snap(&mut vals, n, ClonedWord::Array),
            SnapStep::FinishRecord(keys) => {
                let fvals = drain_tail(&mut vals, keys.len());
                vals.push(ClonedWord::Record(keys.into_iter().zip(fvals).collect()));
            }
            SnapStep::FinishPVec(n) => finish_snap(&mut vals, n, ClonedWord::PVec),
            SnapStep::FinishPMap(n) => {
                let flat = drain_tail(&mut vals, n * 2);
                let mut iter = flat.into_iter();
                let mut pairs = Vec::with_capacity(n);
                while let (Some(k), Some(v)) = (iter.next(), iter.next()) {
                    pairs.push((k, v));
                }
                vals.push(ClonedWord::PMap(pairs));
            }
            SnapStep::FinishPSet(n) => finish_snap(&mut vals, n, ClonedWord::PSet),
            SnapStep::FinishPamSeq(n) => finish_snap(&mut vals, n, ClonedWord::PamSeq),
        }
    }
    vals.pop()
        .unwrap_or(ClonedWord::Scalar(Word::atom(builtin_atom::TYPE_MISMATCH)))
}

fn finish_snap(vals: &mut Vec<ClonedWord>, n: usize, wrap: fn(Vec<ClonedWord>) -> ClonedWord) {
    let items = drain_tail(vals, n);
    vals.push(wrap(items));
}

pub(crate) fn drain_tail<T>(vals: &mut Vec<T>, n: usize) -> Vec<T> {
    let start = vals.len().saturating_sub(n);
    vals.drain(start..).collect()
}

fn push_read_rev(work: &mut Vec<SnapStep>, items: &[Word]) {
    for &item in items.iter().rev() {
        work.push(SnapStep::Read(item));
    }
}

fn push_snap_word(heap: &RtHeap, w: Word, work: &mut Vec<SnapStep>, vals: &mut Vec<ClonedWord>) {
    if w.is_scalar() {
        vals.push(ClonedWord::Scalar(w));
        return;
    }
    let Ok(ptr) = RtHeap::ptr_of(w) else {
        vals.push(ClonedWord::Scalar(Word::atom(builtin_atom::TYPE_MISMATCH)));
        return;
    };
    if check_rc_live(RtHeap::rc_load_raw(ptr), "snapshot accessed freed object").is_err() {
        vals.push(ClonedWord::Scalar(Word::atom(builtin_atom::TYPE_MISMATCH)));
        return;
    }
    let tag = RtHeap::header_tag_raw(ptr);
    match tag {
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            vals.push(ClonedWord::Rope(read_rope_raw(heap, ptr)))
        }
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            vals.push(ClonedWord::Bytes(read_bytes_raw(heap, ptr, tag)));
        }
        ObjTag::BigInt => vals.push(snap_bigint_raw(heap, ptr)),
        ObjTag::Range => vals.push(ClonedWord::Range(*heap.range_body_ref(ptr))),
        ObjTag::IntervalSet => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            vals.push(ClonedWord::IntervalSet(
                heap.interval_set_slice_raw(ptr, len).to_vec(),
            ));
        }
        ObjTag::FlatI64 | ObjTag::FlatF64 => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            let kind = FlatKind::of_tag(tag).unwrap_or(FlatKind::I64);
            vals.push(ClonedWord::Flat(
                kind,
                heap.flat_bits_raw(ptr, len).to_vec(),
            ));
        }
        ObjTag::AtomPayload => {
            let atom_id = RtHeap::header_len_raw(ptr);
            work.push(SnapStep::FinishAtom(atom_id));
            work.push(SnapStep::Read(heap.words_slice_raw(ptr, 1)[0]));
        }
        ObjTag::Closure => {
            let (arity, len) = (
                RtHeap::header_flags_raw(ptr),
                RtHeap::header_len_raw(ptr) as usize,
            );
            let (fn_ptr, caps) = heap.closure_raw(ptr, len);
            work.push(SnapStep::FinishClosure {
                fn_ptr,
                arity,
                cap_count: caps.len(),
            });
            push_read_rev(work, caps);
        }
        ObjTag::Tuple | ObjTag::Array => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            let fin = if tag == ObjTag::Tuple {
                SnapStep::FinishTuple(len)
            } else {
                SnapStep::FinishArray(len)
            };
            work.push(fin);
            push_read_rev(work, heap.words_slice_raw(ptr, len));
        }
        ObjTag::Record => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            let fields = heap.record_slice_raw(ptr, len);
            let keys: Vec<u32> = fields.iter().map(|f| f.key).collect();
            work.push(SnapStep::FinishRecord(keys));
            for f in fields.iter().rev() {
                work.push(SnapStep::Read(f.value));
            }
        }
        ObjTag::PVecRoot | ObjTag::PMap | ObjTag::FlatMap | ObjTag::PSet | ObjTag::PamSeq => {
            push_snap_coll(heap, ptr, tag, work);
        }
        _ => vals.push(ClonedWord::Scalar(Word::atom(builtin_atom::TYPE_MISMATCH))),
    }
}

fn snap_bigint_raw(heap: &RtHeap, ptr: NonNull<RcHeader>) -> ClonedWord {
    let sign = match RtHeap::header_aux_raw(ptr) {
        0 => 0,
        1 => 1,
        _ => -1,
    };
    let len = RtHeap::header_len_raw(ptr) as usize;
    ClonedWord::BigInt {
        sign,
        limbs: heap.limbs_slice_raw(ptr, len).to_vec(),
    }
}

fn push_snap_coll(heap: &RtHeap, ptr: NonNull<RcHeader>, tag: ObjTag, work: &mut Vec<SnapStep>) {
    match tag {
        ObjTag::PVecRoot => {
            let elems = collect_pvec_raw(heap, *heap.pvec_root_ref(ptr));
            work.push(SnapStep::FinishPVec(elems.len()));
            push_read_rev(work, &elems);
        }
        ObjTag::PMap => {
            let pairs = collect_pmap_raw(heap, heap.words_slice_raw(ptr, 1)[0]);
            work.push(SnapStep::FinishPMap(pairs.len()));
            for (k, v) in pairs.into_iter().rev() {
                work.push(SnapStep::Read(v));
                work.push(SnapStep::Read(k));
            }
        }
        ObjTag::FlatMap => {
            let cap = RtHeap::header_cap_raw(ptr) as usize;
            let pairs: Vec<(Word, Word)> = heap
                .flat_map_slots_raw(ptr, cap)
                .iter()
                .filter(|s| s.hash != 0)
                .map(|s| (s.key, s.val))
                .collect();
            work.push(SnapStep::FinishPMap(pairs.len()));
            for (k, v) in pairs.into_iter().rev() {
                work.push(SnapStep::Read(v));
                work.push(SnapStep::Read(k));
            }
        }
        ObjTag::PSet => {
            let keys: Vec<Word> = collect_pmap_raw(heap, heap.words_slice_raw(ptr, 1)[0])
                .into_iter()
                .map(|(k, _)| k)
                .collect();
            work.push(SnapStep::FinishPSet(keys.len()));
            push_read_rev(work, &keys);
        }
        _ => {
            let elems = collect_pam_seq_raw(heap, heap.words_slice_raw(ptr, 1)[0]);
            work.push(SnapStep::FinishPamSeq(elems.len()));
            push_read_rev(work, &elems);
        }
    }
}

fn read_rope_raw(heap: &RtHeap, root: NonNull<RcHeader>) -> String {
    let mut stack = vec![root];
    let mut out = Vec::new();
    while let Some(p) = stack.pop() {
        if RtHeap::header_tag_raw(p) == ObjTag::RopeLeaf {
            let len = RtHeap::header_len_raw(p) as usize;
            out.extend_from_slice(heap.bytes_slice_raw(p, len));
        } else {
            let body = heap.concat_body_raw(p);
            if let Some(r) = RtHeap::opt_ptr(body.right) {
                stack.push(r);
            }
            if let Some(l) = RtHeap::opt_ptr(body.left) {
                stack.push(l);
            }
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

fn read_bytes_raw(heap: &RtHeap, ptr: NonNull<RcHeader>, tag: ObjTag) -> Vec<u8> {
    if tag == ObjTag::BytesBuf {
        let len = RtHeap::header_len_raw(ptr) as usize;
        return heap.bytes_slice_raw(ptr, len).to_vec();
    }
    let body = *heap.bytes_slice_body_ref(ptr);
    if body.len == 0 {
        return Vec::new();
    }
    let Some(buf_ptr) = RtHeap::opt_ptr(body.buf) else {
        return Vec::new();
    };
    let buf_len = RtHeap::header_len_raw(buf_ptr) as usize;
    let start = (body.offset as usize).min(buf_len);
    let end = start.saturating_add(body.len as usize).min(buf_len);
    heap.bytes_slice_raw(buf_ptr, buf_len)[start..end].to_vec()
}

fn collect_pvec_trie_raw(heap: &RtHeap, root: Word, shift: u32, out: &mut Vec<Word>) {
    if root.is_unit() {
        return;
    }
    let mut stack = vec![(root, shift)];
    while let Some((node, level)) = stack.pop() {
        let Some(nptr) = RtHeap::opt_ptr(node) else {
            continue;
        };
        let len = RtHeap::header_len_raw(nptr) as usize;
        let words = heap.words_slice_raw(nptr, len);
        if level == 0 {
            out.extend_from_slice(words);
        } else {
            let child_level = level - PVEC_BITS;
            for &child in words.iter().rev() {
                stack.push((child, child_level));
            }
        }
    }
}

fn collect_pvec_raw(heap: &RtHeap, body: PVecRootBody) -> Vec<Word> {
    let mut out = Vec::with_capacity(usize::try_from(body.len).unwrap_or(0));
    if body.len == 0 {
        return out;
    }
    if body.pad == crate::pvec::lazy_flat::PVEC_MODE_LAZY_FLAT {
        heap.pvec_for_each_lazy_flat(body, |w| out.push(w));
        return out;
    }
    if body.pad == PVEC_MODE_CHUNK_TREE {
        let mut stack = Vec::new();
        let mut cur = body.root;
        loop {
            while let Some(cptr) = RtHeap::opt_ptr(cur) {
                stack.push(cptr);
                cur = heap.words_slice_raw(cptr, CHUNK_TUPLE_LEN)[CHUNK_SLOT_LEFT];
            }
            let Some(cptr) = stack.pop() else {
                break;
            };
            let s = heap.words_slice_raw(cptr, CHUNK_TUPLE_LEN);
            let shift = s[CHUNK_SLOT_SHIFT].as_int().unwrap_or(0) as u32;
            collect_pvec_trie_raw(heap, s[CHUNK_SLOT_NODE], shift, &mut out);
            cur = s[CHUNK_SLOT_RIGHT];
        }
        return out;
    }
    collect_pvec_trie_raw(heap, body.root, body.shift, &mut out);
    if let Some(tptr) = RtHeap::opt_ptr(body.tail) {
        let len = RtHeap::header_len_raw(tptr) as usize;
        out.extend_from_slice(heap.words_slice_raw(tptr, len));
    }
    out
}

fn collect_pmap_raw(heap: &RtHeap, root: Word) -> Vec<(Word, Word)> {
    let mut out = Vec::new();
    let mut stack = Vec::new();
    let mut cur = root;
    loop {
        while let Some(p) = RtHeap::opt_ptr(cur) {
            stack.push(p);
            cur = heap.pmap_node_ref(p).left;
        }
        let Some(p) = stack.pop() else {
            break;
        };
        let b = *heap.pmap_node_ref(p);
        out.push((b.key, b.val));
        cur = b.right;
    }
    out
}

fn collect_pam_seq_raw(heap: &RtHeap, root: Word) -> Vec<Word> {
    let mut out = Vec::new();
    let mut stack = Vec::new();
    let mut cur = root;
    loop {
        while let Some(p) = RtHeap::opt_ptr(cur) {
            stack.push(p);
            cur = heap.pam_seq_node_ref(p).left;
        }
        let Some(p) = stack.pop() else {
            break;
        };
        let b = *heap.pam_seq_node_ref(p);
        out.push(b.val);
        cur = b.right;
    }
    out
}

#[cfg(test)]
mod cov_tests {
    use super::*;

    #[test]
    fn clone_covers_lazy_flat_flat_arrays_flat_map_and_bytes_slice() {
        let mut src = RtHeap::new();
        let mut dst = RtHeap::new();
        let fi = src
            .alloc_flat_i64(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10], 10)
            .unwrap();
        let c_fi = materialize_word(&mut dst, snapshot_word(&src, fi));
        assert_eq!(dst.pvec_len_inner(c_fi).unwrap(), 10);
        dst.release_live(c_fi);

        src.retain_live(fi);
        let lf = src.flat_set_inner(fi, 0, Word::int(99)).unwrap();
        let c_lf = materialize_word(&mut dst, snapshot_word(&src, lf));
        assert_eq!(dst.pvec_get_inner(c_lf, 0).unwrap(), Word::int(99));
        dst.release_live(c_lf);

        let fm0 = src.alloc_flat_map_empty().unwrap();
        let fm = src
            .flat_map_insert_inner(fm0, Word::int(1), Word::int(10))
            .unwrap();
        let fm = src
            .flat_map_insert_inner(fm, Word::int(2), Word::int(20))
            .unwrap();
        let c_fm = materialize_word(&mut dst, snapshot_word(&src, fm));
        assert_eq!(
            dst.pmap_get_inner(c_fm, Word::int(2)).unwrap(),
            Some(Word::int(20))
        );
        dst.release_live(c_fm);

        let buf = src.alloc_bytes(&[b'x'; 128]).unwrap();
        let sl = src.bytes_slice_inner(buf, 10, 100).unwrap();
        let c_sl = materialize_word(&mut dst, snapshot_word(&src, sl));
        assert_eq!(dst.bytes_len_inner(c_sl).unwrap(), 90);
        dst.release_live(c_sl);

        let rng = src.alloc_range(0, 5, 1, false).unwrap();
        let c_rng = materialize_word(&mut dst, snapshot_word(&src, rng));
        dst.release_live(c_rng);

        // Cover empty PVec, multi-level PVec trie, chunk-tree PVec, and empty BytesSlice.
        let emp_pv = src.alloc_pvec_empty().unwrap();
        let c_emp = materialize_word(&mut dst, snapshot_word(&src, emp_pv));
        assert_eq!(dst.pvec_len_inner(c_emp).unwrap(), 0);
        dst.release_live(c_emp);
        let mut pv1 = src.alloc_pvec_empty().unwrap();
        for i in 0..1060_i64 {
            pv1 = src.pvec_push_inner(pv1, Word::int(i)).unwrap();
        }
        let c_pv1 = materialize_word(&mut dst, snapshot_word(&src, pv1));
        assert_eq!(dst.pvec_len_inner(c_pv1).unwrap(), 1060);
        dst.release_live(c_pv1);
        let body1 = *src.pvec_root_ref(RtHeap::ptr_of(pv1).unwrap());
        let ct_root = src.pvec_to_chunk_tree_root(body1).unwrap();
        let ct = src.wrap_chunk_tree_pvec(ct_root).unwrap();
        let c_ct = materialize_word(&mut dst, snapshot_word(&src, ct));
        assert_eq!(dst.pvec_len_inner(c_ct).unwrap(), 1060);
        dst.release_live(c_ct);
        let emp_sl = src.bytes_slice_inner(buf, 5, 5).unwrap();
        let c_esl = materialize_word(&mut dst, snapshot_word(&src, emp_sl));
        assert_eq!(dst.bytes_len_inner(c_esl).unwrap(), 0);
        dst.release_live(c_esl);

        for w in [emp_sl, ct, pv1, emp_pv, rng, sl, buf, fm, lf, fi] {
            src.release_live(w);
        }
        assert_eq!(src.live_objects(), 0);
        assert_eq!(dst.live_objects(), 0);
    }
}
