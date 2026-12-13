//! Iterative cross-heap [`Word`] materialization helper paired with
//! [`crate::cancel_group_clone::snapshot_word`].

#![forbid(unsafe_code)]

use crate::cancel_group_clone::{ClonedWord, drain_tail};
use crate::heap::RtHeap;
use crate::heap_coll::{RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN};
use crate::word::{Word, builtin_atom};

enum MatStep {
    Emit(ClonedWord),
    BuildAtom(u32),
    BuildClosure {
        fn_ptr: usize,
        arity: u16,
        cap_count: usize,
    },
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
            MatStep::BuildClosure {
                fn_ptr,
                arity,
                cap_count,
            } => {
                let caps = drain_tail(&mut vals, cap_count);
                let built = heap
                    .alloc_closure_inner(fn_ptr, arity, &caps)
                    .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED));
                release_words(heap, caps);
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
        ClonedWord::IntervalSet(ivs) => vals.push(
            heap.alloc_interval_set_normalized(&ivs)
                .unwrap_or(Word::atom(builtin_atom::ALLOC_FAILED)),
        ),
        ClonedWord::Flat(kind, bits) => {
            vals.push(heap.flat_alloc_bits(kind, &bits, bits.len()).map_or(
                Word::atom(builtin_atom::ALLOC_FAILED),
                RtHeap::word_from_ptr,
            ))
        }
        compound => push_mat_compound(compound, work),
    }
}

fn push_mat_compound(cw: ClonedWord, work: &mut Vec<MatStep>) {
    match cw {
        ClonedWord::AtomPayload { atom_id, payload } => {
            work.push(MatStep::BuildAtom(atom_id));
            work.push(MatStep::Emit(*payload));
        }
        ClonedWord::Closure {
            fn_ptr,
            arity,
            captures,
        } => {
            work.push(MatStep::BuildClosure {
                fn_ptr,
                arity,
                cap_count: captures.len(),
            });
            push_emit_rev(work, captures);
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
        ClonedWord::Scalar(_)
        | ClonedWord::Rope(_)
        | ClonedWord::Bytes(_)
        | ClonedWord::BigInt { .. }
        | ClonedWord::Range(_)
        | ClonedWord::IntervalSet(_)
        | ClonedWord::Flat(..) => {}
    }
}
