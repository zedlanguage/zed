//! Strictly iterative deep clone of [`crate::cancel_group_clone::ClonedWord`]
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use crate::cancel_group_clone::ClonedWord;
use crate::word::Word;

enum DupStep<'a> {
    Visit(&'a ClonedWord),
    Atom(u32),
    Closure {
        fn_ptr: usize,
        arity: u16,
        cap_count: usize,
    },
    Tuple(usize),
    Array(usize),
    Record(Vec<u32>),
    PVec(usize),
    PMap(usize),
    PSet(usize),
    PamSeq(usize),
}

/// Strictly iterative deep clone of a [`ClonedWord`] (zero native recursion).
pub(crate) fn dup_cloned_word(root: &ClonedWord) -> ClonedWord {
    let mut stack = vec![DupStep::Visit(root)];
    let mut vals: Vec<ClonedWord> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            DupStep::Visit(w) => visit_dup_word(w, &mut stack, &mut vals),
            other => finish_dup_step(other, &mut vals),
        }
    }
    vals.pop().unwrap_or(ClonedWord::Scalar(Word::unit()))
}

fn visit_dup_word<'a>(w: &'a ClonedWord, stack: &mut Vec<DupStep<'a>>, vals: &mut Vec<ClonedWord>) {
    match w {
        ClonedWord::Scalar(s) => vals.push(ClonedWord::Scalar(*s)),
        ClonedWord::Rope(s) => vals.push(ClonedWord::Rope(s.clone())),
        ClonedWord::Bytes(b) => vals.push(ClonedWord::Bytes(b.clone())),
        ClonedWord::BigInt { sign, limbs } => vals.push(ClonedWord::BigInt {
            sign: *sign,
            limbs: limbs.clone(),
        }),
        ClonedWord::Range(r) => vals.push(ClonedWord::Range(*r)),
        ClonedWord::IntervalSet(ivs) => vals.push(ClonedWord::IntervalSet(ivs.clone())),
        ClonedWord::Flat(kind, bits) => vals.push(ClonedWord::Flat(*kind, bits.clone())),
        ClonedWord::AtomPayload { atom_id, payload } => {
            stack.push(DupStep::Atom(*atom_id));
            stack.push(DupStep::Visit(payload));
        }
        ClonedWord::Closure {
            fn_ptr,
            arity,
            captures,
        } => push_dup_seq(
            captures,
            DupStep::Closure {
                fn_ptr: *fn_ptr,
                arity: *arity,
                cap_count: captures.len(),
            },
            stack,
        ),
        ClonedWord::Tuple(xs) => push_dup_seq(xs, DupStep::Tuple(xs.len()), stack),
        ClonedWord::Array(xs) => push_dup_seq(xs, DupStep::Array(xs.len()), stack),
        ClonedWord::PVec(xs) => push_dup_seq(xs, DupStep::PVec(xs.len()), stack),
        ClonedWord::PSet(xs) => push_dup_seq(xs, DupStep::PSet(xs.len()), stack),
        ClonedWord::PamSeq(xs) => push_dup_seq(xs, DupStep::PamSeq(xs.len()), stack),
        ClonedWord::Record(fs) => {
            stack.push(DupStep::Record(fs.iter().map(|(k, _)| *k).collect()));
            for (_, v) in fs.iter().rev() {
                stack.push(DupStep::Visit(v));
            }
        }
        ClonedWord::PMap(es) => {
            stack.push(DupStep::PMap(es.len()));
            for (k, v) in es.iter().rev() {
                stack.push(DupStep::Visit(v));
                stack.push(DupStep::Visit(k));
            }
        }
    }
}

fn push_dup_seq<'a>(xs: &'a [ClonedWord], tag: DupStep<'a>, stack: &mut Vec<DupStep<'a>>) {
    stack.push(tag);
    for x in xs.iter().rev() {
        stack.push(DupStep::Visit(x));
    }
}

fn finish_dup_step(step: DupStep<'_>, vals: &mut Vec<ClonedWord>) {
    let take_n = |v: &mut Vec<ClonedWord>, n: usize| v.split_off(v.len().saturating_sub(n));
    match step {
        DupStep::Atom(atom_id) => {
            if let Some(p) = vals.pop() {
                vals.push(ClonedWord::AtomPayload {
                    atom_id,
                    payload: Box::new(p),
                });
            }
        }
        DupStep::Closure {
            fn_ptr,
            arity,
            cap_count,
        } => {
            let captures = take_n(vals, cap_count);
            vals.push(ClonedWord::Closure {
                fn_ptr,
                arity,
                captures,
            });
        }
        DupStep::Tuple(n) => {
            let items = take_n(vals, n);
            vals.push(ClonedWord::Tuple(items));
        }
        DupStep::Array(n) => {
            let items = take_n(vals, n);
            vals.push(ClonedWord::Array(items));
        }
        DupStep::Record(ks) => {
            let items = take_n(vals, ks.len());
            vals.push(ClonedWord::Record(ks.into_iter().zip(items).collect()));
        }
        DupStep::PVec(n) => {
            let items = take_n(vals, n);
            vals.push(ClonedWord::PVec(items));
        }
        DupStep::PMap(n) => {
            let start = vals.len().saturating_sub(n * 2);
            let mut pairs = Vec::with_capacity(n);
            {
                let mut iter = vals.drain(start..);
                while let (Some(k), Some(v)) = (iter.next(), iter.next()) {
                    pairs.push((k, v));
                }
            }
            vals.push(ClonedWord::PMap(pairs));
        }
        DupStep::PSet(n) => {
            let items = take_n(vals, n);
            vals.push(ClonedWord::PSet(items));
        }
        DupStep::PamSeq(n) => {
            let items = take_n(vals, n);
            vals.push(ClonedWord::PamSeq(items));
        }
        DupStep::Visit(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cancel_group_clone::materialize_word;
    use crate::heap_coll::RangeBody;

    #[test]
    fn dup_cloned_word_roundtrips_all_variants_iteratively() {
        let all = ClonedWord::Tuple(vec![
            ClonedWord::Scalar(Word::int(42)),
            ClonedWord::Rope("zed".to_owned()),
            ClonedWord::Bytes(vec![1, 2, 3]),
            ClonedWord::BigInt {
                sign: 1,
                limbs: vec![7, 8],
            },
            ClonedWord::Range(RangeBody {
                start: 1,
                end: 10,
                step: 1,
                flags: 0,
            }),
            ClonedWord::IntervalSet(vec![crate::RtInterval { lo: 0, hi: 31 }]),
            ClonedWord::AtomPayload {
                atom_id: 9,
                payload: Box::new(ClonedWord::Scalar(Word::bool(true))),
            },
            ClonedWord::Closure {
                fn_ptr: 0x1234,
                arity: 2,
                captures: vec![
                    ClonedWord::Scalar(Word::int(11)),
                    ClonedWord::Rope("cap".to_owned()),
                ],
            },
            ClonedWord::Array(vec![ClonedWord::Scalar(Word::int(5))]),
            ClonedWord::Record(vec![(1, ClonedWord::Scalar(Word::int(6)))]),
            ClonedWord::PVec(vec![ClonedWord::Scalar(Word::int(7))]),
            ClonedWord::PMap(vec![(
                ClonedWord::Scalar(Word::int(1)),
                ClonedWord::Scalar(Word::int(2)),
            )]),
            ClonedWord::PSet(vec![ClonedWord::Scalar(Word::int(3))]),
            ClonedWord::PamSeq(vec![ClonedWord::Scalar(Word::int(4))]),
        ]);
        let dup = dup_cloned_word(&all);
        let mut heap = crate::RtHeap::default();
        let w = materialize_word(&mut heap, dup);
        assert!(heap.live_objects() > 0);
        let _ = heap.dec_rc_atomic_inner(w);
        assert_eq!(heap.live_objects(), 0);
    }
}
