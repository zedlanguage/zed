//! C-ABI runtime shim for `O(log n)` key-ordered range slicing (`SeqSliceByKey`)
//! across `PMap`, `PSet`, ordered `PamSeq` (identity and key-fn), and fallback sequences.
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{closure_arity, cmp_words_canon, conv_err_word, extract_seq_words_res};
use crate::rt_join_seq_ops::invoke_key_fn;
use crate::rt_shims::{atoms_ref, ctx_mut, slice_from_raw, user_atom_id_of};

const SLICE_KEY_FLAG_DESC: i64 = 1;
const SLICE_KEY_FLAG_HAS_KEY_FN: i64 = 2;
const SLICE_KEY_FLAG_RANGE_ARG: i64 = 4;
const SLICE_KEY_FLAG_INCLUSIVE_HI: i64 = 8;

/// Key-ordered range slice `(coll, flags, lo_or_range [, hi] [, key_fn])` with
/// `O(log n)` AVL split on `PMap`/`PSet` and single-pass `O(log n)` tree descent
/// on ordered `PamSeq`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for O(log n) sliceByKey")]
pub(crate) unsafe extern "C" fn zed_jit_seq_slice_by_key_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `(ptr, len)` words.
    unsafe {
        let (Some(c), at, Some(args)) = (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if args.len() < 3 || args.len() > 5 {
            return Word::atom(at.arity_mismatch);
        }
        if let Some(merged) = propagate_borrowed_atoms(c, at, args) {
            return merged;
        }
        let coll = args[0];
        let flags = args[1].as_int().unwrap_or(0);
        let rest = &args[2..];
        let desc = (flags & SLICE_KEY_FLAG_DESC) != 0;
        let has_kf = (flags & SLICE_KEY_FLAG_HAS_KEY_FN) != 0;
        let is_range = (flags & SLICE_KEY_FLAG_RANGE_ARG) != 0;
        let inc_hi = (flags & SLICE_KEY_FLAG_INCLUSIVE_HI) != 0;
        let (kf_opt, bound_slice) = if has_kf {
            let Some((&kf, bs)) = rest.split_last() else {
                return Word::atom(at.arity_mismatch);
            };
            (Some(kf), bs)
        } else {
            (None, rest)
        };
        let (lo_w, hi_opt, inclusive_hi) =
            match parse_slice_bounds(c, at, bound_slice, is_range, inc_hi) {
                Ok(bounds) => bounds,
                Err(atom) => return atom,
            };
        let Ok(hdr) = c.heap.header(coll) else {
            return Word::atom(at.type_mismatch);
        };
        if matches!(hdr.tag, ObjTag::PMap | ObjTag::PSet) && kf_opt.is_none() {
            return slice_map_or_set_by_key(c, at, coll, hdr.tag, lo_w, hi_opt, inclusive_hi);
        }
        if hdr.tag == ObjTag::PamSeq {
            return slice_pam_seq_by_key(c, at, coll, desc, kf_opt, lo_w, hi_opt, inclusive_hi);
        }
        slice_seq_scan_by_key(c, at, coll, kf_opt, lo_w, hi_opt, inclusive_hi)
    }
}

#[expect(
    unsafe_code,
    reason = "decoding Range or (lo, hi) bounds for sliceByKey"
)]
unsafe fn parse_slice_bounds(
    c: &RtContext,
    at: &AtomTable,
    bound_slice: &[Word],
    is_range: bool,
    inc_hi: bool,
) -> Result<(Word, Option<Word>, bool), Word> {
    // SAFETY: Caller guarantees `bound_slice` words are live in `c.heap`.
    unsafe {
        if is_range {
            if bound_slice.len() != 1 {
                return Err(Word::atom(at.arity_mismatch));
            }
            let Ok(b) = c.heap.range_body(bound_slice[0]) else {
                return Err(Word::atom(at.type_mismatch));
            };
            let hi = if (b.flags & RANGE_FLAG_OPEN) != 0 {
                None
            } else {
                Some(Word::int(b.end))
            };
            Ok((
                Word::int(b.start),
                hi,
                (b.flags & RANGE_FLAG_INCLUSIVE) != 0,
            ))
        } else {
            if bound_slice.len() != 2 {
                return Err(Word::atom(at.arity_mismatch));
            }
            Ok((bound_slice[0], Some(bound_slice[1]), inc_hi))
        }
    }
}

#[expect(
    unsafe_code,
    reason = "O(log n) persistent AVL key-range split on PMap/PSet"
)]
unsafe fn slice_map_or_set_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    coll: Word,
    tag: ObjTag,
    lo: Word,
    hi_opt: Option<Word>,
    inc_hi: bool,
) -> Word {
    // SAFETY: Caller verified `coll` is `PMap` or `PSet` in `c.heap`.
    unsafe {
        let res = if tag == ObjTag::PSet {
            c.heap.pset_slice_by_key(coll, lo, hi_opt, inc_hi)
        } else {
            c.heap.pmap_slice_by_key(coll, lo, hi_opt, inc_hi)
        };
        or_rt_err(at, res)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-pass O(log n) PamSeq descent requires ctx, atoms, seq, dir, optional key_fn, and bounds"
)]
#[expect(
    unsafe_code,
    reason = "single-pass O(log n) tree descent slice over ordered PamSeq"
)]
unsafe fn slice_pam_seq_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    seq: Word,
    desc: bool,
    kf_opt: Option<Word>,
    lo: Word,
    hi_opt: Option<Word>,
    inc_hi: bool,
) -> Word {
    // SAFETY: Caller verified `seq` is `ObjTag::PamSeq` in `c.heap`.
    unsafe {
        let n = c.heap.pam_seq_len(seq).unwrap_or(0);
        if n == 0 {
            return or_rt_err(at, c.heap.alloc_pam_seq(&[]));
        }
        match pam_slice_bounds(c, at, seq, n, desc, kf_opt, lo, hi_opt, inc_hi) {
            Ok((start, end)) => or_rt_err(at, c.heap.pam_seq_slice(seq, start, end)),
            Err(atom) => atom,
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes (start, end) via two single-pass O(log n) PamSeq descents"
)]
#[expect(unsafe_code, reason = "single-pass O(log n) PamSeq descent bounds")]
unsafe fn pam_slice_bounds(
    c: &mut RtContext,
    at: &AtomTable,
    seq: Word,
    n: u64,
    desc: bool,
    kf_opt: Option<Word>,
    lo: Word,
    hi_opt: Option<Word>,
    inc_hi: bool,
) -> Result<(u64, u64), Word> {
    // SAFETY: Caller guarantees `seq` and optional `kf_opt` are live in `c.heap`.
    unsafe {
        let two_arg = kf_opt.and_then(|kf| closure_arity(c, kf)) == Some(2);
        let below_hi = |ctx: &RtContext, k: Word, hi: Word| match cmp_words_canon(ctx, k, hi) {
            Ordering::Less => true,
            Ordering::Equal => inc_hi,
            Ordering::Greater => false,
        };
        if !desc {
            let s = descend_pam_partition(c, at, seq, kf_opt, two_arg, |ctx, k| {
                cmp_words_canon(ctx, k, lo) == Ordering::Less
            })?;
            let e = match hi_opt {
                None => n,
                Some(hi) => descend_pam_partition(c, at, seq, kf_opt, two_arg, |ctx, k| {
                    below_hi(ctx, k, hi)
                })?,
            };
            Ok((s, e.max(s)))
        } else {
            let s = match hi_opt {
                None => 0,
                Some(hi) => descend_pam_partition(c, at, seq, kf_opt, two_arg, |ctx, k| {
                    !below_hi(ctx, k, hi)
                })?,
            };
            let e = descend_pam_partition(c, at, seq, kf_opt, two_arg, |ctx, k| {
                cmp_words_canon(ctx, k, lo) != Ordering::Less
            })?;
            Ok((s, e.max(s)))
        }
    }
}

/// Single-pass `O(log n)` `PamSeq` tree descent finding the first index where
/// `pred_left(ctx, key)` is `false` (never restarting from the root).
#[expect(
    unsafe_code,
    reason = "single-pass O(log n) PamSeq tree descent with optional key callback"
)]
unsafe fn descend_pam_partition(
    c: &mut RtContext,
    at: &AtomTable,
    seq: Word,
    kf_opt: Option<Word>,
    two_arg: bool,
    mut pred_left: impl FnMut(&RtContext, Word) -> bool,
) -> Result<u64, Word> {
    // SAFETY: Caller guarantees `seq` is a live `PamSeq` and `kf_opt` (if any) is live in `c.heap`.
    unsafe {
        let mut cur = match c.heap.pam_seq_root(seq) {
            Ok(root) => root,
            Err(err) => return Err(or_rt_err(at, Err(err))),
        };
        let mut offset = 0u64;
        while let Some((val, left, right, left_len)) = c.heap.pam_seq_step(cur) {
            let idx = offset + left_len;
            let (key, owned) = if let Some(kf) = kf_opt {
                let k = invoke_key_fn(c, at, kf, two_arg, idx as usize, val);
                if user_atom_id_of(c, k).is_some() {
                    return Err(k);
                }
                (k, true)
            } else {
                (val, false)
            };
            let go_right = pred_left(c, key);
            if owned {
                let _ = c.heap.dec_rc(key);
            }
            if go_right {
                offset = idx + 1;
                cur = right;
            } else {
                cur = left;
            }
        }
        Ok(offset)
    }
}

#[expect(
    unsafe_code,
    reason = "scanning sequence elements with key_fn for sliceByKey"
)]
unsafe fn slice_seq_scan_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    coll: Word,
    kf_opt: Option<Word>,
    lo: Word,
    hi_opt: Option<Word>,
    inc_hi: bool,
) -> Word {
    // SAFETY: Caller guarantees `coll` and `kf_opt` are live words in `c.heap`.
    unsafe {
        let elems = match extract_seq_words_res(c, coll) {
            Ok(elems) => elems,
            Err(err) => return conv_err_word(at, err),
        };
        let two_arg = kf_opt.and_then(|kf| closure_arity(c, kf)) == Some(2);
        let mut kept = Vec::new();
        for (idx, &elem) in elems.iter().enumerate() {
            let (key, owned) = if let Some(kf) = kf_opt {
                let k = invoke_key_fn(c, at, kf, two_arg, idx, elem);
                if user_atom_id_of(c, k).is_some() {
                    return k;
                }
                (k, true)
            } else {
                (elem, false)
            };
            if key_in_bounds(c, key, lo, hi_opt, inc_hi) {
                kept.push(elem);
            }
            if owned {
                let _ = c.heap.dec_rc(key);
            }
        }
        or_rt_err(at, c.heap.alloc_pam_seq(&kept))
    }
}

#[expect(unsafe_code, reason = "checking key membership within bounds")]
unsafe fn key_in_bounds(
    c: &RtContext,
    key: Word,
    lo: Word,
    hi_opt: Option<Word>,
    inc_hi: bool,
) -> bool {
    // SAFETY: Caller guarantees `key`, `lo`, `hi_opt` are live words in `c.heap`.
    unsafe {
        if cmp_words_canon(c, key, lo) == Ordering::Less {
            return false;
        }
        match hi_opt {
            None => true,
            Some(hi) => match cmp_words_canon(c, key, hi) {
                Ordering::Less => true,
                Ordering::Equal => inc_hi,
                Ordering::Greater => false,
            },
        }
    }
}
