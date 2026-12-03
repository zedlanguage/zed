//! C-ABI runtime shims for `R3-02b2` sequence sorting/reversal (`SeqSort`),
//! contiguous run grouping (`SeqChunkBy`), `O(log n)` key-ordered slicing
//! (`SeqSliceByKey`), and `Discard`/`filter` (`zed_jit_seq_filter_owned`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{
    closure_arity, cmp_words_canon, conv_err_word, extract_seq_words_res, invoke_closure_borrowed,
};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

const SORT_FLAG_DESC: i64 = 1;
const SORT_FLAG_REVERSE_ONLY: i64 = 2;
const SORT_FLAG_HAS_KEY_FN: i64 = 4;
const SORT_FLAG_ELIDE_NOOP: i64 = 8;

const SLICE_KEY_FLAG_DESC: i64 = 1;
const SLICE_KEY_FLAG_HAS_KEY_FN: i64 = 2;
const SLICE_KEY_FLAG_RANGE_ARG: i64 = 4;
const SLICE_KEY_FLAG_INCLUSIVE_HI: i64 = 8;

/// Order-aware stable sort or reverse `(coll, flags [, key_fn])`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for stable sort and reverse")]
pub(crate) unsafe extern "C" fn zed_jit_seq_sort_owned(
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
        if args.len() < 2 || args.len() > 3 {
            return Word::atom(at.arity_mismatch);
        }
        let coll = args[0];
        let flags = args[1].as_int().unwrap_or(0);
        if (flags & SORT_FLAG_ELIDE_NOOP) != 0 || user_atom_id_of(c, coll).is_some() {
            let _ = c.heap.inc_rc(coll);
            return coll;
        }
        if let Some(&kf) = args.get(2)
            && user_atom_id_of(c, kf).is_some()
        {
            let _ = c.heap.inc_rc(kf);
            return kf;
        }
        if (flags & SORT_FLAG_REVERSE_ONLY) != 0 {
            return eval_reverse_only(c, at, coll);
        }
        let elems = match extract_seq_words_res(c, coll) {
            Ok(elems) => elems,
            Err(err) => return conv_err_word(at, err),
        };
        let kf_opt = if (flags & SORT_FLAG_HAS_KEY_FN) != 0 {
            match args.get(2).copied() {
                Some(kf) => Some(kf),
                None => return Word::atom(at.arity_mismatch),
            }
        } else {
            None
        };
        sort_elems_stable(c, at, &elems, kf_opt, (flags & SORT_FLAG_DESC) != 0)
    }
}

#[expect(
    unsafe_code,
    reason = "extracting sort keys and allocating sorted PamSeq in RtHeap"
)]
unsafe fn sort_elems_stable(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    kf_opt: Option<Word>,
    desc: bool,
) -> Word {
    // SAFETY: Caller guarantees `elems` and `kf_opt` are live words in `c.heap`.
    unsafe {
        let mut owned_keys: Vec<Word> = Vec::new();
        let mut keyed: Vec<(Word, Word)> = Vec::with_capacity(elems.len());
        if let Some(kf) = kf_opt {
            let two_arg = closure_arity(c, kf) == Some(2);
            for (idx, &elem) in elems.iter().enumerate() {
                let key = invoke_key_fn(c, at, kf, two_arg, idx, elem);
                if user_atom_id_of(c, key).is_some() {
                    release_items(c, &owned_keys);
                    return key;
                }
                owned_keys.push(key);
                keyed.push((key, elem));
            }
        } else {
            for &elem in elems {
                keyed.push((elem, elem));
            }
        }
        keyed.sort_by(|&(ka, _), &(kb, _)| {
            let ord = cmp_words_canon(c, ka, kb);
            if desc { ord.reverse() } else { ord }
        });
        let sorted: Vec<Word> = keyed.into_iter().map(|(_, e)| e).collect();
        let out = or_rt_err(at, c.heap.alloc_pam_seq(&sorted));
        release_items(c, &owned_keys);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "invoking 1-arg or 2-arg key closure on borrowed element"
)]
unsafe fn invoke_key_fn(
    c: &mut RtContext,
    at: &AtomTable,
    kf: Word,
    two_arg: bool,
    idx: usize,
    elem: Word,
) -> Word {
    // SAFETY: Caller guarantees `kf` and `elem` live in `c.heap`.
    unsafe {
        if two_arg {
            let idx_w = Word::int(i64::try_from(idx).unwrap_or(i64::MAX));
            invoke_closure_borrowed(c, at, kf, &[idx_w, elem])
        } else {
            invoke_closure_borrowed(c, at, kf, &[elem])
        }
    }
}

#[expect(
    unsafe_code,
    reason = "reversing BytesSlice or sequence Word into PamSeq"
)]
unsafe fn eval_reverse_only(c: &mut RtContext, at: &AtomTable, coll: Word) -> Word {
    // SAFETY: Caller guarantees `coll` is a live word in `c.heap`.
    unsafe {
        if c.heap
            .header(coll)
            .is_ok_and(|h| h.tag == ObjTag::BytesSlice)
        {
            let mut bs = c.heap.bytes_as_slice(coll).unwrap_or(&[]).to_vec();
            bs.reverse();
            return or_rt_err(at, c.heap.alloc_bytes(&bs));
        }
        let mut xs = match extract_seq_words_res(c, coll) {
            Ok(xs) => xs,
            Err(err) => return conv_err_word(at, err),
        };
        xs.reverse();
        or_rt_err(at, c.heap.alloc_pam_seq(&xs))
    }
}

/// Contiguous run grouping `seq.chunkBy(key_fn)` returning `PamSeq` of `PamSeq` chunks.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for contiguous chunkBy")]
pub(crate) unsafe extern "C" fn zed_jit_seq_chunk_by_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
    ft: u64,
    fp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`/`key_fn`.
    unsafe {
        let (coll, kf) = (Word::from_raw_parts(ct, cp), Word::from_raw_parts(ft, fp));
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[coll, kf]) {
            return merged;
        }
        let elems = match extract_seq_words_res(c, coll) {
            Ok(elems) => elems,
            Err(err) => return conv_err_word(at, err),
        };
        let two_arg = closure_arity(c, kf) == Some(2);
        let mut chunk_words: Vec<Word> = Vec::new();
        let mut owned_keys: Vec<Word> = Vec::new();
        let mut cur_key: Option<Word> = None;
        let mut cur_run: Vec<Word> = Vec::new();
        for (idx, &elem) in elems.iter().enumerate() {
            let key = invoke_key_fn(c, at, kf, two_arg, idx, elem);
            if user_atom_id_of(c, key).is_some() {
                release_items(c, &owned_keys);
                release_items(c, &chunk_words);
                return key;
            }
            owned_keys.push(key);
            if let Some(prev) = cur_key
                && cmp_words_canon(c, prev, key) == Ordering::Equal
            {
                cur_run.push(elem);
                continue;
            }
            if !flush_chunk_run(c, &mut cur_run, &mut chunk_words) {
                release_items(c, &owned_keys);
                release_items(c, &chunk_words);
                return Word::atom(at.alloc_failed);
            }
            cur_key = Some(key);
            cur_run.push(elem);
        }
        if !flush_chunk_run(c, &mut cur_run, &mut chunk_words) {
            release_items(c, &owned_keys);
            release_items(c, &chunk_words);
            return Word::atom(at.alloc_failed);
        }
        let out = or_rt_err(at, c.heap.alloc_pam_seq(&chunk_words));
        release_items(c, &owned_keys);
        release_items(c, &chunk_words);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "flushing current chunk run into PamSeq in RtHeap"
)]
unsafe fn flush_chunk_run(
    c: &mut RtContext,
    cur_run: &mut Vec<Word>,
    chunk_words: &mut Vec<Word>,
) -> bool {
    if cur_run.is_empty() {
        return true;
    }
    // SAFETY: Caller guarantees words in `cur_run` live in `c.heap`.
    unsafe {
        match c.heap.alloc_pam_seq(cur_run) {
            Ok(cw) => {
                chunk_words.push(cw);
                cur_run.clear();
                true
            }
            Err(_) => false,
        }
    }
}

/// Key-ordered range slice `(coll, flags, lo_or_range [, hi] [, key_fn])` with `O(log n)`
/// binary search on `PamSeq`.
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
        let coll = args[0];
        let flags = args[1].as_int().unwrap_or(0);
        let rest = &args[2..];
        let mut check_atoms = Vec::with_capacity(args.len());
        check_atoms.push(coll);
        check_atoms.extend_from_slice(rest);
        if let Some(merged) = propagate_borrowed_atoms(c, at, &check_atoms) {
            return merged;
        }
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
        let (lo_w, hi_opt, inclusive_hi) = if is_range {
            if bound_slice.len() != 1 {
                return Word::atom(at.arity_mismatch);
            }
            let Ok(b) = c.heap.range_body(bound_slice[0]) else {
                return Word::atom(at.type_mismatch);
            };
            let hi = if (b.flags & RANGE_FLAG_OPEN) != 0 {
                None
            } else {
                Some(Word::int(b.end))
            };
            (
                Word::int(b.start),
                hi,
                (b.flags & RANGE_FLAG_INCLUSIVE) != 0,
            )
        } else {
            if bound_slice.len() != 2 {
                return Word::atom(at.arity_mismatch);
            }
            (bound_slice[0], Some(bound_slice[1]), inc_hi)
        };
        let Ok(hdr) = c.heap.header(coll) else {
            return Word::atom(at.type_mismatch);
        };
        if matches!(hdr.tag, ObjTag::PMap | ObjTag::PSet) && kf_opt.is_none() {
            return slice_map_or_set_by_key(c, at, coll, hdr.tag, lo_w, hi_opt, inclusive_hi);
        }
        if hdr.tag == ObjTag::PamSeq && kf_opt.is_none() {
            return slice_pam_seq_identity_bsearch(c, at, coll, desc, lo_w, hi_opt, inclusive_hi);
        }
        slice_seq_scan_by_key(c, at, coll, kf_opt, lo_w, hi_opt, inclusive_hi)
    }
}

#[expect(unsafe_code, reason = "filtering PMap/PSet entries within key bounds")]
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
        if tag == ObjTag::PSet {
            let items = c.heap.pset_to_vec(coll).unwrap_or_default();
            let kept: Vec<Word> = items
                .into_iter()
                .filter(|&k| key_in_bounds(c, k, lo, hi_opt, inc_hi))
                .collect();
            return or_rt_err(at, c.heap.alloc_pset(&kept));
        }
        let entries = c.heap.pmap_entries(coll).unwrap_or_default();
        let kept: Vec<(Word, Word)> = entries
            .into_iter()
            .filter(|&(k, _)| key_in_bounds(c, k, lo, hi_opt, inc_hi))
            .collect();
        or_rt_err(at, c.heap.alloc_pmap(&kept))
    }
}

#[expect(
    unsafe_code,
    reason = "O(log n) binary search slice over ordered PamSeq"
)]
unsafe fn slice_pam_seq_identity_bsearch(
    c: &mut RtContext,
    at: &AtomTable,
    seq: Word,
    desc: bool,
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
        let (start, end) = if !desc {
            let s = bsearch_pam(c, seq, n, |w| cmp_words_canon(c, w, lo) == Ordering::Less);
            let e = match hi_opt {
                None => n,
                Some(hi) => bsearch_pam(c, seq, n, |w| match cmp_words_canon(c, w, hi) {
                    Ordering::Less => true,
                    Ordering::Equal => inc_hi,
                    Ordering::Greater => false,
                }),
            };
            (s, e.max(s))
        } else {
            let s = match hi_opt {
                None => 0,
                Some(hi) => bsearch_pam(c, seq, n, |w| match cmp_words_canon(c, w, hi) {
                    Ordering::Greater => true,
                    Ordering::Equal => !inc_hi,
                    Ordering::Less => false,
                }),
            };
            let e = bsearch_pam(c, seq, n, |w| cmp_words_canon(c, w, lo) != Ordering::Less);
            (s, e.max(s))
        };
        or_rt_err(at, c.heap.pam_seq_slice(seq, start, end))
    }
}

#[expect(unsafe_code, reason = "O(log n) binary search step on PamSeq")]
unsafe fn bsearch_pam(
    c: &RtContext,
    seq: Word,
    n: u64,
    mut pred_left: impl FnMut(Word) -> bool,
) -> u64 {
    // SAFETY: Caller guarantees `seq` is `PamSeq` of length `n`.
    unsafe {
        let (mut lo, mut hi) = (0u64, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let w = c.heap.pam_seq_get(seq, mid).unwrap_or(Word::unit());
            if pred_left(w) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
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
