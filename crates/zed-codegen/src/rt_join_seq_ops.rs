//! C-ABI runtime shims for `R3-02b2` sequence sorting/reversal (`SeqSort`),
//! contiguous run grouping (`SeqChunkBy`), `O(log n)` key-ordered slicing
//! (`SeqSliceByKey`), and `Discard`/`filter` (`zed_jit_seq_filter_owned`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{
    closure_arity, cmp_words_canon, conv_err_word, extract_seq_words_res, extract_sorted_kv_res,
    invoke_closure_borrowed,
};
pub(crate) use crate::rt_join_seq_slice::zed_jit_seq_slice_by_key_owned;
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

const SORT_FLAG_DESC: i64 = 1;
const SORT_FLAG_REVERSE_ONLY: i64 = 2;
const SORT_FLAG_HAS_KEY_FN: i64 = 4;
const SORT_FLAG_ELIDE_NOOP: i64 = 8;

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
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(entries) => entries,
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
        sort_elems_stable(c, at, &entries, kf_opt, (flags & SORT_FLAG_DESC) != 0)
    }
}

#[expect(
    unsafe_code,
    reason = "extracting sort keys and allocating sorted PamSeq in RtHeap"
)]
unsafe fn sort_elems_stable(
    c: &mut RtContext,
    at: &AtomTable,
    entries: &[(Word, Word)],
    kf_opt: Option<Word>,
    desc: bool,
) -> Word {
    // SAFETY: Caller guarantees `entries` and `kf_opt` are live words in `c.heap`.
    unsafe {
        let mut owned_keys: Vec<Word> = Vec::new();
        let mut keyed: Vec<(Word, Word)> = Vec::with_capacity(entries.len());
        if let Some(kf) = kf_opt {
            let two_arg = closure_arity(c, kf) == Some(2);
            for &(key_w, elem) in entries {
                let key = invoke_key_fn(c, at, kf, two_arg, key_w, elem);
                if user_atom_id_of(c, key).is_some() {
                    release_items(c, &owned_keys);
                    return key;
                }
                owned_keys.push(key);
                keyed.push((key, elem));
            }
        } else {
            for &(_, elem) in entries {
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
    reason = "invoking 1-arg or 2-arg key closure on borrowed (key, element) pair"
)]
pub(crate) unsafe fn invoke_key_fn(
    c: &mut RtContext,
    at: &AtomTable,
    kf: Word,
    two_arg: bool,
    key_w: Word,
    elem: Word,
) -> Word {
    // SAFETY: Caller guarantees `kf`, `key_w`, and `elem` live in `c.heap`.
    unsafe {
        if two_arg {
            invoke_closure_borrowed(c, at, kf, &[key_w, elem])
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
        if coll.is_small_bytes()
            || c.heap
                .header(coll)
                .is_ok_and(|h| h.tag == ObjTag::BytesSlice)
        {
            let mut bs = c
                .heap
                .bytes_as_slice(coll)
                .map(|v| v.to_vec())
                .unwrap_or_default();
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
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(entries) => entries,
            Err(err) => return conv_err_word(at, err),
        };
        let two_arg = closure_arity(c, kf) == Some(2);
        let mut chunk_words: Vec<Word> = Vec::new();
        let mut owned_keys: Vec<Word> = Vec::new();
        let mut cur_key: Option<Word> = None;
        let mut cur_run: Vec<Word> = Vec::new();
        for &(key_w, elem) in &entries {
            let key = invoke_key_fn(c, at, kf, two_arg, key_w, elem);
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

#[expect(
    unsafe_code,
    reason = "allocating clamped integer slice PamSeq in RtHeap"
)]
pub(crate) unsafe fn alloc_clamped_int_seq(
    c: &mut RtContext,
    at: &AtomTable,
    lo: i128,
    hi_excl: i128,
) -> Word {
    if hi_excl <= lo {
        return or_rt_err(at, c.heap.alloc_pam_seq_empty());
    }
    let Ok(len) = usize::try_from(hi_excl - lo) else {
        return Word::atom(at.alloc_failed);
    };
    if let Some(lim) = c.heap.memory_limit() {
        let need = (len as u64).saturating_mul(std::mem::size_of::<Word>() as u64);
        if c.heap.stats().live_bytes.saturating_add(need) > lim {
            return Word::atom(at.alloc_failed);
        }
    }
    let mut out = Vec::new();
    if out.try_reserve_exact(len).is_err() {
        return Word::atom(at.alloc_failed);
    }
    let mut cur = lo as i64;
    for _ in 0..len {
        out.push(Word::int(cur));
        cur = cur.wrapping_add(1);
    }
    // SAFETY: All words in `out` are inline scalar integers.
    unsafe { or_rt_err(at, c.heap.alloc_pam_seq(&out)) }
}
