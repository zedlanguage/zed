//! Iterative cross-heap [`Word`] snapshot and materialization helpers used by
//! [`crate::cancel_group_abi`] so winning heap-allocated failure payloads cross
//! lane boundaries cleanly while every worker lane exits with `live_objects() == 0`.
//!
//! Never forms `&RcHeader` references over potentially shared parent objects:
//! all header fields are read through [`RtHeap`]'s raw field accessors and
//! `rc_load_raw` atomic loads.

#![forbid(unsafe_code)]

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtHeap};
use crate::heap_atomic::check_rc_live;
use crate::heap_coll::{PVecRootBody, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RangeBody};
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
    AtomPayload {
        atom_id: u32,
        payload: Box<ClonedWord>,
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

fn drain_tail<T>(vals: &mut Vec<T>, n: usize) -> Vec<T> {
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
        ObjTag::BigInt => {
            let sign = match RtHeap::header_aux_raw(ptr) {
                0 => 0,
                1 => 1,
                _ => -1,
            };
            let len = RtHeap::header_len_raw(ptr) as usize;
            vals.push(ClonedWord::BigInt {
                sign,
                limbs: heap.limbs_slice_raw(ptr, len).to_vec(),
            });
        }
        ObjTag::Range => vals.push(ClonedWord::Range(*heap.range_body_ref(ptr))),
        ObjTag::AtomPayload => {
            let atom_id = RtHeap::header_len_raw(ptr);
            let payload = heap.words_slice_raw(ptr, 1)[0];
            work.push(SnapStep::FinishAtom(atom_id));
            work.push(SnapStep::Read(payload));
        }
        ObjTag::Tuple => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            work.push(SnapStep::FinishTuple(len));
            push_read_rev(work, heap.words_slice_raw(ptr, len));
        }
        ObjTag::Array => {
            let len = RtHeap::header_len_raw(ptr) as usize;
            work.push(SnapStep::FinishArray(len));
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
        ObjTag::PVecRoot | ObjTag::PMap | ObjTag::PSet | ObjTag::PamSeq => {
            push_snap_coll(heap, ptr, tag, work);
        }
        _ => vals.push(ClonedWord::Scalar(Word::atom(builtin_atom::TYPE_MISMATCH))),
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
    if body.pad == PVEC_MODE_CHUNK_TREE {
        let mut stack = Vec::new();
        let mut cur = body.root;
        while !cur.is_unit() || !stack.is_empty() {
            while let Some(cptr) = RtHeap::opt_ptr(cur) {
                stack.push(cptr);
                cur = heap.words_slice_raw(cptr, CHUNK_TUPLE_LEN)[CHUNK_SLOT_LEFT];
            }
            if let Some(cptr) = stack.pop() {
                let s = heap.words_slice_raw(cptr, CHUNK_TUPLE_LEN);
                let shift = s[CHUNK_SLOT_SHIFT].as_int().unwrap_or(0) as u32;
                collect_pvec_trie_raw(heap, s[CHUNK_SLOT_NODE], shift, &mut out);
                cur = s[CHUNK_SLOT_RIGHT];
            }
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
    while !cur.is_unit() || !stack.is_empty() {
        while let Some(p) = RtHeap::opt_ptr(cur) {
            stack.push(p);
            cur = heap.pmap_node_ref(p).left;
        }
        if let Some(p) = stack.pop() {
            let b = *heap.pmap_node_ref(p);
            out.push((b.key, b.val));
            cur = b.right;
        }
    }
    out
}

fn collect_pam_seq_raw(heap: &RtHeap, root: Word) -> Vec<Word> {
    let mut out = Vec::new();
    let mut stack = Vec::new();
    let mut cur = root;
    while !cur.is_unit() || !stack.is_empty() {
        while let Some(p) = RtHeap::opt_ptr(cur) {
            stack.push(p);
            cur = heap.pam_seq_node_ref(p).left;
        }
        if let Some(p) = stack.pop() {
            let b = *heap.pam_seq_node_ref(p);
            out.push(b.val);
            cur = b.right;
        }
    }
    out
}

enum MatStep {
    Emit(ClonedWord),
    BuildAtom(u32),
    BuildTuple(usize),
    BuildArray(usize),
    BuildRecord(Vec<u32>),
    BuildPVec(usize),
    BuildPMap(usize),
    BuildPSet(usize),
    BuildPamSeq(usize),
}

/// Iteratively materializes an owned [`ClonedWord`] onto `heap`, transferring
/// exact ownership (`refcount == 1`) of every allocated object.
pub(crate) fn materialize_word(heap: &mut RtHeap, root: ClonedWord) -> Word {
    if let ClonedWord::Scalar(w) = root {
        return w;
    }
    let mut work = vec![MatStep::Emit(root)];
    let mut vals: Vec<Word> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            MatStep::Emit(cw) => push_mat_word(heap, cw, &mut work, &mut vals),
            MatStep::BuildAtom(atom_id) => {
                let payload = vals.pop().unwrap_or(Word::unit());
                let built = heap
                    .alloc_atom_payload_inner(atom_id, payload)
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
                let _ = heap.dec_rc_inner(payload);
                vals.push(built);
            }
            MatStep::BuildTuple(n) => finish_seq(heap, &mut vals, n, RtHeap::alloc_tuple_inner),
            MatStep::BuildArray(n) => finish_seq(heap, &mut vals, n, RtHeap::alloc_array_inner),
            MatStep::BuildRecord(keys) => {
                let fvals = drain_tail(&mut vals, keys.len());
                let fields: Vec<(u32, Word)> =
                    keys.into_iter().zip(&fvals).map(|(k, &v)| (k, v)).collect();
                let built = heap
                    .alloc_record_inner(&fields)
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
                release_words(heap, fvals);
                vals.push(built);
            }
            MatStep::BuildPVec(n) => finish_seq(heap, &mut vals, n, RtHeap::alloc_pvec_inner),
            MatStep::BuildPMap(n) => {
                let flat = drain_tail(&mut vals, n * 2);
                let pairs: Vec<(Word, Word)> = flat
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|&[k, v]| (k, v))
                    .collect();
                let built = heap
                    .alloc_pmap_inner(&pairs)
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
                release_words(heap, flat);
                vals.push(built);
            }
            MatStep::BuildPSet(n) => finish_seq(heap, &mut vals, n, RtHeap::alloc_pset_inner),
            MatStep::BuildPamSeq(n) => finish_seq(heap, &mut vals, n, RtHeap::alloc_pam_seq_inner),
        }
    }
    vals.pop().unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED))
}

fn finish_seq(
    heap: &mut RtHeap,
    vals: &mut Vec<Word>,
    n: usize,
    ctor: fn(&mut RtHeap, &[Word]) -> Result<Word, crate::heap::RtError>,
) {
    let items = drain_tail(vals, n);
    let built = ctor(heap, &items).unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
    release_words(heap, items);
    vals.push(built);
}

fn release_words(heap: &mut RtHeap, words: Vec<Word>) {
    for w in words {
        let _ = heap.dec_rc_inner(w);
    }
}

fn push_emit_rev(work: &mut Vec<MatStep>, items: Vec<ClonedWord>) {
    for item in items.into_iter().rev() {
        work.push(MatStep::Emit(item));
    }
}

fn push_mat_word(heap: &mut RtHeap, cw: ClonedWord, work: &mut Vec<MatStep>, vals: &mut Vec<Word>) {
    match cw {
        ClonedWord::Scalar(w) => vals.push(w),
        ClonedWord::Rope(s) => vals.push(
            heap.alloc_rope_utf8(s.as_bytes())
                .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED)),
        ),
        ClonedWord::Bytes(bs) => vals.push(
            heap.alloc_bytes(&bs)
                .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED)),
        ),
        ClonedWord::BigInt { sign, limbs } => vals.push(
            heap.alloc_bigint(sign, &limbs)
                .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED)),
        ),
        ClonedWord::Range(body) => {
            let built = if (body.flags & RANGE_FLAG_OPEN) != 0 {
                heap.alloc_range_open(body.start, body.step)
            } else {
                heap.alloc_range(
                    body.start,
                    body.end,
                    body.step,
                    (body.flags & RANGE_FLAG_INCLUSIVE) != 0,
                )
            };
            vals.push(built.unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED)));
        }
        ClonedWord::AtomPayload { atom_id, payload } => {
            work.push(MatStep::BuildAtom(atom_id));
            work.push(MatStep::Emit(*payload));
        }
        ClonedWord::Tuple(items) => {
            work.push(MatStep::BuildTuple(items.len()));
            push_emit_rev(work, items);
        }
        ClonedWord::Array(items) => {
            work.push(MatStep::BuildArray(items.len()));
            push_emit_rev(work, items);
        }
        ClonedWord::Record(pairs) => {
            let mut keys = Vec::with_capacity(pairs.len());
            let mut fvals = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                keys.push(k);
                fvals.push(v);
            }
            work.push(MatStep::BuildRecord(keys));
            push_emit_rev(work, fvals);
        }
        ClonedWord::PVec(items) => {
            work.push(MatStep::BuildPVec(items.len()));
            push_emit_rev(work, items);
        }
        ClonedWord::PMap(pairs) => {
            work.push(MatStep::BuildPMap(pairs.len()));
            for (k, v) in pairs.into_iter().rev() {
                work.push(MatStep::Emit(v));
                work.push(MatStep::Emit(k));
            }
        }
        ClonedWord::PSet(items) => {
            work.push(MatStep::BuildPSet(items.len()));
            push_emit_rev(work, items);
        }
        ClonedWord::PamSeq(items) => {
            work.push(MatStep::BuildPamSeq(items.len()));
            push_emit_rev(work, items);
        }
    }
}
