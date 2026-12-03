//! C-ABI runtime shim for `R3-02b2` `SeqRangeSummary` (`O(log n)` zero-alloc
//! augmented monoid range sum on `PamSeq` for `i64`, with exact `Int`, `Rat`,
//! and canonical-tree `f64` carriers and empty-slice identity parity).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::{Int, Rat};
use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_arith::{int_to_word_with_atom, rat_to_word_with_atom, word_to_int, word_to_rat};
use crate::rt_coll::propagate_borrowed_atoms;
use crate::rt_join_seq::{conv_err_word, extract_seq_words_res, resolve_pos_bounds};
use crate::rt_shims::{atoms_ref, ctx_mut, user_atom_id_of};

#[derive(Clone, Copy, PartialEq, Eq)]
enum NumCarrier {
    Int,
    F64,
    Rat,
}

/// Computes `O(log n)` augmented monoid range sum on `PamSeq` (`i64` zero-alloc fast path)
/// with exact `Int`, `Rat`, and canonical-tree `f64` carrier parity.
#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for O(log n) PamSeq rangeSummary"
)]
pub(crate) unsafe extern "C" fn zed_jit_seq_range_summary_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    a1t: u64,
    a1p: u64,
    a2t: u64,
    a2p: u64,
) -> Word {
    // SAFETY: Forwarding C-ABI arguments directly with `carrier_hint = 0` (infer).
    unsafe { zed_jit_seq_range_summary_hinted_owned(ctx, atoms, st, sp, a1t, a1p, a2t, a2p, 0) }
}

/// Computes `O(log n)` augmented monoid range sum with an explicit static scalar
/// carrier hint (`0 = infer`, `1 = int`, `2 = f64`, `3 = rat`) for empty slices.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for carrier-hinted O(log n) PamSeq rangeSummary"
)]
pub(crate) unsafe extern "C" fn zed_jit_seq_range_summary_hinted_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    a1t: u64,
    a1p: u64,
    a2t: u64,
    a2p: u64,
    carrier_hint: u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `seq`/`a1`/`a2`.
    unsafe {
        let seq = Word::from_raw_parts(st, sp);
        let a1 = Word::from_raw_parts(a1t, a1p);
        let a2 = Word::from_raw_parts(a2t, a2p);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[seq, a1, a2]) {
            return merged;
        }
        if c.heap.header(seq).is_ok_and(|h| h.tag == ObjTag::PamSeq) {
            let len = usize::try_from(c.heap.pam_seq_len(seq).unwrap_or(0)).unwrap_or(usize::MAX);
            let Some((lo, hi)) = resolve_pos_bounds(c, a1, a2, len) else {
                return Word::atom(at.out_of_bounds);
            };
            if lo >= hi {
                return empty_pam_seq_identity(c, at, seq, carrier_hint);
            }
            if let Ok(Some(sum)) = c.heap.pam_seq_range_sum_i64(seq, lo as u64, hi as u64) {
                return Word::int(sum);
            }
        }
        let xs = match extract_seq_words_res(c, seq) {
            Ok(xs) => xs,
            Err(err) => return conv_err_word(at, err),
        };
        let Some((lo, hi)) = resolve_pos_bounds(c, a1, a2, xs.len()) else {
            return Word::atom(at.out_of_bounds);
        };
        if lo >= hi {
            return empty_slice_identity(c, at, &xs, carrier_hint);
        }
        sum_slice_words(c, at, &xs[lo..hi])
    }
}

#[expect(unsafe_code, reason = "classifying numeric carrier Word in RtHeap")]
unsafe fn classify_num_carrier(c: &RtContext, w: Word) -> Option<NumCarrier> {
    // SAFETY: Caller guarantees `w` is live in `c.heap`.
    unsafe {
        if word_to_int(c, w).is_some() {
            Some(NumCarrier::Int)
        } else if w.as_f64().is_some() {
            Some(NumCarrier::F64)
        } else if word_to_rat(c, w).is_some() {
            Some(NumCarrier::Rat)
        } else {
            None
        }
    }
}

#[expect(
    unsafe_code,
    reason = "returning additive identity Word for validated numeric carrier"
)]
unsafe fn empty_identity_for_word(c: &mut RtContext, at: &AtomTable, w: Word) -> Word {
    // SAFETY: Caller guarantees `w` is live in `c.heap`.
    unsafe {
        match classify_num_carrier(c, w) {
            Some(NumCarrier::Int) => Word::int(0),
            Some(NumCarrier::F64) => Word::f64(-0.0),
            Some(NumCarrier::Rat) => rat_to_word_with_atom(c, &Rat::zero(), at.alloc_failed),
            None => Word::atom(at.type_mismatch),
        }
    }
}

fn empty_identity_from_hint(c: &mut RtContext, at: &AtomTable, carrier_hint: u8) -> Word {
    match carrier_hint {
        0 | 1 => Word::int(0),
        2 => Word::f64(-0.0),
        3 => rat_to_word_with_atom(c, &Rat::zero(), at.alloc_failed),
        _ => Word::atom(at.type_mismatch),
    }
}

#[expect(
    unsafe_code,
    reason = "O(1) summary / O(log n) single-pass carrier probe on PamSeq for empty rangeSummary"
)]
unsafe fn empty_pam_seq_identity(
    c: &mut RtContext,
    at: &AtomTable,
    seq: Word,
    carrier_hint: u8,
) -> Word {
    // SAFETY: Caller verified `seq` is a live `ObjTag::PamSeq`.
    unsafe {
        if carrier_hint != 0 {
            return empty_identity_from_hint(c, at, carrier_hint);
        }
        let Ok(mask) = c.heap.pam_seq_carrier_mask(seq) else {
            return Word::atom(at.type_mismatch);
        };
        match mask {
            0 => empty_identity_from_hint(c, at, 0),
            1 => Word::int(0),
            2 => Word::f64(-0.0),
            _ => match c.heap.pam_seq_first_non_atom(seq) {
                Ok(Some(w)) => empty_identity_for_word(c, at, w),
                Ok(None) => empty_identity_from_hint(c, at, 0),
                Err(_) => Word::atom(at.type_mismatch),
            },
        }
    }
}

#[expect(
    unsafe_code,
    reason = "carrier probe on materialized slice for empty rangeSummary"
)]
unsafe fn empty_slice_identity(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    carrier_hint: u8,
) -> Word {
    // SAFETY: Caller guarantees every word in `elems` is live in `c.heap`.
    unsafe {
        for &w in elems {
            if user_atom_id_of(c, w).is_some() {
                continue;
            }
            return empty_identity_for_word(c, at, w);
        }
        empty_identity_from_hint(c, at, carrier_hint)
    }
}

#[expect(unsafe_code, reason = "summing borrowed numeric slice Words in RtHeap")]
unsafe fn sum_slice_words(c: &mut RtContext, at: &AtomTable, slice: &[Word]) -> Word {
    // SAFETY: Caller guarantees every word in `slice` is live in `c.heap`.
    unsafe {
        let mut carrier: Option<NumCarrier> = None;
        let mut has_atom = false;
        for &w in slice {
            if user_atom_id_of(c, w).is_some() {
                has_atom = true;
                continue;
            }
            let Some(kind) = classify_num_carrier(c, w) else {
                return Word::atom(at.type_mismatch);
            };
            if let Some(prev) = carrier
                && prev != kind
            {
                return Word::atom(at.type_mismatch);
            }
            carrier = Some(kind);
        }
        if has_atom && let Some(merged) = propagate_borrowed_atoms(c, at, slice) {
            return merged;
        }
        match carrier {
            Some(NumCarrier::F64) => sum_f64_canonical_tree(slice),
            Some(NumCarrier::Int) => {
                let mut acc = Int::zero();
                for &w in slice {
                    let Some(v) = word_to_int(c, w) else {
                        return Word::atom(at.type_mismatch);
                    };
                    acc = acc.add(&v);
                }
                int_to_word_with_atom(c, &acc, at.alloc_failed)
            }
            Some(NumCarrier::Rat) => {
                let mut acc = Rat::zero();
                for &w in slice {
                    let Some(v) = word_to_rat(c, w) else {
                        return Word::atom(at.type_mismatch);
                    };
                    acc = acc.add(&v);
                }
                rat_to_word_with_atom(c, &acc, at.alloc_failed)
            }
            None => Word::int(0),
        }
    }
}

fn sum_f64_canonical_tree(slice: &[Word]) -> Word {
    let mut blocks: Vec<(u32, f64)> = Vec::new();
    for &w in slice {
        let mut cur = w.as_f64().unwrap_or(0.0);
        let mut h = 0u32;
        while let Some((_, left)) = blocks.pop_if(|(th, _)| *th == h) {
            let sum = left + cur;
            cur = sum;
            h += 1;
        }
        blocks.push((h, cur));
    }
    let mut it = blocks.into_iter().rev().map(|(_, v)| v);
    let mut acc = it.next().unwrap_or(0.0);
    for left in it {
        let sum = left + acc;
        acc = sum;
    }
    Word::f64(acc)
}
