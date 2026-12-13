//! C-ABI runtime shim for `O(log n)` key-ordered range slicing (`SeqSliceByKey`)
//! across `PMap`, `PSet`, ordered `PamSeq`, `PVecRoot`, `O(1)` finite `Range`,
//! and linear-scan fallback (including fallible `key_fn` 4-way parity).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{closure_arity, cmp_words_canon, conv_err_word, extract_sorted_kv_res};
use crate::rt_join_seq_ops::{alloc_clamped_int_seq, invoke_key_fn};
use crate::rt_shims::{atoms_ref, ctx_mut, slice_from_raw, user_atom_id_of};

const SLICE_KEY_FLAG_DESC: i64 = 1;
const SLICE_KEY_FLAG_HAS_KEY_FN: i64 = 2;
const SLICE_KEY_FLAG_RANGE_ARG: i64 = 4;
const SLICE_KEY_FLAG_INCLUSIVE_HI: i64 = 8;
const SLICE_KEY_FLAG_KEY_FN_MAY_FAIL: i64 = 16;
const SLICE_KEY_FLAG_KEY_PROJ_IDENTITY: i64 = 32;

#[derive(Clone, Copy)]
struct SliceSpec {
    desc: bool,
    kf_opt: Option<Word>,
    lo: Word,
    hi_opt: Option<Word>,
    inc_hi: bool,
}

/// Key-ordered range slice `(coll, flags, lo_or_range [, hi] [, key_fn])` with
/// `O(log n)` AVL split on `PMap`/`PSet`, single-pass `O(log n)` descent on
/// `PamSeq`, `O(log n)` binary search on `PVecRoot`, and `O(1)` endpoint
/// clamping on finite `Range`.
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
        let (coll, flags, rest) = (args[0], args[1].as_int().unwrap_or(0), &args[2..]);
        let has_kf = (flags & SLICE_KEY_FLAG_HAS_KEY_FN) != 0;
        let is_range = (flags & SLICE_KEY_FLAG_RANGE_ARG) != 0;
        let inc_hi = (flags & SLICE_KEY_FLAG_INCLUSIVE_HI) != 0;
        let kf_may_fail = (flags & SLICE_KEY_FLAG_KEY_FN_MAY_FAIL) != 0;
        let kf_id_proj = (flags & SLICE_KEY_FLAG_KEY_PROJ_IDENTITY) != 0;
        let (kf_opt, bound_slice) = if has_kf {
            let last = rest.len() - 1;
            (Some(rest[last]), &rest[..last])
        } else {
            (None, rest)
        };
        let (lo, hi_opt, inc_hi) = match parse_slice_bounds(c, at, bound_slice, is_range, inc_hi) {
            Ok(bounds) => bounds,
            Err(atom) => return atom,
        };
        let spec = SliceSpec {
            desc: (flags & SLICE_KEY_FLAG_DESC) != 0,
            kf_opt,
            lo,
            hi_opt,
            inc_hi,
        };
        let Ok(hdr) = c.heap.header(coll) else {
            return Word::atom(at.type_mismatch);
        };
        let force_scan = kf_opt.is_some() && kf_may_fail;
        match hdr.tag {
            ObjTag::PMap | ObjTag::FlatMap | ObjTag::PSet
                if kf_opt.is_none() || (kf_id_proj && !kf_may_fail) =>
            {
                slice_map_or_set_by_key(c, at, coll, hdr.tag, spec)
            }
            ObjTag::PMap | ObjTag::FlatMap | ObjTag::PSet => {
                scan_entries_by_key(c, at, coll, hdr.tag, spec)
            }
            ObjTag::PamSeq if !force_scan => slice_pam_seq_by_key(c, at, coll, spec),
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 if !force_scan => {
                slice_pvec_by_key(c, at, coll, spec)
            }
            ObjTag::Range if !force_scan => slice_range_by_key(c, at, coll, spec),
            _ => scan_entries_by_key(c, at, coll, ObjTag::PamSeq, spec),
        }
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
            let hi = ((b.flags & RANGE_FLAG_OPEN) == 0).then_some(Word::int(b.end));
            Ok((
                Word::int(b.start),
                hi,
                (b.flags & RANGE_FLAG_INCLUSIVE) != 0,
            ))
        } else if bound_slice.len() != 2 {
            Err(Word::atom(at.arity_mismatch))
        } else {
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
    spec: SliceSpec,
) -> Word {
    // SAFETY: Caller verified `coll` is `PMap` or `PSet` in `c.heap`.
    unsafe {
        let res = if tag == ObjTag::PSet {
            c.heap
                .pset_slice_by_key(coll, spec.lo, spec.hi_opt, spec.inc_hi)
        } else {
            c.heap
                .pmap_slice_by_key(coll, spec.lo, spec.hi_opt, spec.inc_hi)
        };
        or_rt_err(at, res)
    }
}

#[expect(
    unsafe_code,
    reason = "single-pass O(log n) tree descent slice over ordered PamSeq"
)]
unsafe fn slice_pam_seq_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    seq: Word,
    spec: SliceSpec,
) -> Word {
    // SAFETY: Caller verified `seq` is `ObjTag::PamSeq` in `c.heap`.
    unsafe {
        let n = c.heap.pam_seq_len(seq).unwrap_or(0);
        if n == 0 {
            return or_rt_err(at, c.heap.alloc_pam_seq_empty());
        }
        let two_arg = spec.kf_opt.and_then(|kf| closure_arity(c, kf)) == Some(2);
        let bounds = eval_order_bounds(c, u128::from(n), spec, |ctx, pred| {
            descend_pam_partition(ctx, at, seq, spec.kf_opt, two_arg, pred).map(u128::from)
        });
        match bounds {
            Ok((start, end)) => or_rt_err(
                at,
                c.heap.pam_seq_slice(
                    seq,
                    u64::try_from(start).unwrap_or(n),
                    u64::try_from(end).unwrap_or(n),
                ),
            ),
            Err(atom) => atom,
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
                let idx_w = Word::int(i64::try_from(idx).unwrap_or(i64::MAX));
                let k = invoke_key_fn(c, at, kf, two_arg, idx_w, val);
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
    reason = "O(log n) binary-search key slicing on ordered PVecRoot"
)]
unsafe fn slice_pvec_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    vec_w: Word,
    spec: SliceSpec,
) -> Word {
    // SAFETY: Caller verified `vec_w` is `ObjTag::PVecRoot` in `c.heap`.
    unsafe {
        let n = c.heap.pvec_len(vec_w).unwrap_or(0);
        if n == 0 {
            return or_rt_err(at, c.heap.alloc_pvec_empty());
        }
        let two_arg = spec.kf_opt.and_then(|kf| closure_arity(c, kf)) == Some(2);
        let get_pair = |ctx: &RtContext, idx: u128| {
            let i64_idx = u64::try_from(idx).unwrap_or(u64::MAX);
            let v = ctx.heap.pvec_get(vec_w, i64_idx).unwrap_or(Word::unit());
            (Word::int(i64::try_from(i64_idx).unwrap_or(i64::MAX)), v)
        };
        let bounds = eval_order_bounds(c, u128::from(n), spec, |ctx, pred| {
            bsearch_partition(
                ctx,
                at,
                u128::from(n),
                spec.kf_opt,
                two_arg,
                &get_pair,
                pred,
            )
        });
        match bounds {
            Ok((start, end)) => {
                let s = u64::try_from(start).unwrap_or(n);
                let e = u64::try_from(end).unwrap_or(n);
                let sliced = if c.heap.flat_kind(vec_w).is_some() {
                    c.heap.flat_slice(vec_w, s, e)
                } else {
                    c.heap.pvec_slice(vec_w, s, e)
                };
                or_rt_err(at, sliced)
            }
            Err(atom) => atom,
        }
    }
}

#[expect(
    unsafe_code,
    reason = "O(1) endpoint clamping and O(log n) binary-search slicing on finite Range"
)]
unsafe fn slice_range_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    rng_w: Word,
    spec: SliceSpec,
) -> Word {
    // SAFETY: Caller verified `rng_w` is `ObjTag::Range` in `c.heap`.
    unsafe {
        let Ok(b) = c.heap.range_body(rng_w) else {
            return Word::atom(at.type_mismatch);
        };
        if (b.flags & RANGE_FLAG_OPEN) != 0 || b.step != 1 {
            return Word::atom(at.type_mismatch);
        }
        let r_start = i128::from(b.start);
        let r_end_excl = i128::from(b.end) + i128::from((b.flags & RANGE_FLAG_INCLUSIVE) != 0);
        if r_end_excl <= r_start {
            return or_rt_err(at, c.heap.alloc_pam_seq_empty());
        }
        if !spec.desc
            && spec.kf_opt.is_none()
            && let Some(lo_i) = spec.lo.as_int()
            && spec.hi_opt.is_none_or(|h| h.as_int().is_some())
        {
            let clamped_lo = r_start.max(i128::from(lo_i));
            let clamped_hi = match spec.hi_opt.and_then(Word::as_int) {
                None => r_end_excl,
                Some(h) => r_end_excl.min(i128::from(h) + i128::from(spec.inc_hi)),
            };
            return alloc_clamped_int_seq(c, at, clamped_lo, clamped_hi);
        }
        let n = (r_end_excl - r_start).unsigned_abs();
        let two_arg = spec.kf_opt.and_then(|kf| closure_arity(c, kf)) == Some(2);
        let get_pair = |_ctx: &RtContext, idx: u128| {
            let offset = i128::try_from(idx).unwrap_or(0);
            let v = Word::int(i64::try_from(r_start + offset).unwrap_or(i64::MAX));
            (v, v)
        };
        let bounds = eval_order_bounds(c, n, spec, |ctx, pred| {
            bsearch_partition(ctx, at, n, spec.kf_opt, two_arg, &get_pair, pred)
        });
        match bounds {
            Ok((start, end)) => alloc_clamped_int_seq(
                c,
                at,
                r_start + i128::try_from(start).unwrap_or(0),
                r_start + i128::try_from(end).unwrap_or(0),
            ),
            Err(atom) => atom,
        }
    }
}

#[expect(
    unsafe_code,
    reason = "evaluating ascending or descending partition endpoints for sliceByKey"
)]
unsafe fn eval_order_bounds(
    c: &mut RtContext,
    n: u128,
    spec: SliceSpec,
    mut partition: impl FnMut(
        &mut RtContext,
        &mut dyn FnMut(&RtContext, Word) -> bool,
    ) -> Result<u128, Word>,
) -> Result<(u128, u128), Word> {
    // SAFETY: Caller guarantees `spec` words live in `c.heap`.
    unsafe {
        let below_hi = |ctx: &RtContext, k: Word, hi: Word| match cmp_words_canon(ctx, k, hi) {
            Ordering::Less => true,
            Ordering::Equal => spec.inc_hi,
            Ordering::Greater => false,
        };
        let (s, e) = if !spec.desc {
            let s = partition(c, &mut |ctx, k| {
                cmp_words_canon(ctx, k, spec.lo) == Ordering::Less
            })?;
            let e = match spec.hi_opt {
                None => n,
                Some(hi) => partition(c, &mut |ctx, k| below_hi(ctx, k, hi))?,
            };
            (s, e)
        } else {
            let s = match spec.hi_opt {
                None => 0,
                Some(hi) => partition(c, &mut |ctx, k| !below_hi(ctx, k, hi))?,
            };
            let e = partition(c, &mut |ctx, k| {
                cmp_words_canon(ctx, k, spec.lo) != Ordering::Less
            })?;
            (s, e)
        };
        Ok((s, e.max(s)))
    }
}

#[expect(
    unsafe_code,
    reason = "O(log n) binary-search partition step with optional key closure"
)]
unsafe fn bsearch_partition(
    c: &mut RtContext,
    at: &AtomTable,
    n: u128,
    kf_opt: Option<Word>,
    two_arg: bool,
    get_pair: &impl Fn(&RtContext, u128) -> (Word, Word),
    pred_left: &mut dyn FnMut(&RtContext, Word) -> bool,
) -> Result<u128, Word> {
    // SAFETY: Caller guarantees `kf_opt` and words yielded by `get_pair` live in `c.heap`.
    unsafe {
        let (mut lo, mut hi) = (0u128, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let (k_w, val) = get_pair(c, mid);
            let (key, owned) = if let Some(kf) = kf_opt {
                let k = invoke_key_fn(c, at, kf, two_arg, k_w, val);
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
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }
}

#[expect(
    unsafe_code,
    reason = "linear scan fallback for sliceByKey preserving output tag"
)]
unsafe fn scan_entries_by_key(
    c: &mut RtContext,
    at: &AtomTable,
    coll: Word,
    out_tag: ObjTag,
    spec: SliceSpec,
) -> Word {
    // SAFETY: Caller guarantees `coll` and `spec.kf_opt` are live words in `c.heap`.
    unsafe {
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let two_arg = spec.kf_opt.and_then(|kf| closure_arity(c, kf)) == Some(2);
        let mut kept: Vec<(Word, Word)> = Vec::new();
        for &(k_w, elem) in &entries {
            let (key, owned) = if let Some(kf) = spec.kf_opt {
                let k = invoke_key_fn(c, at, kf, two_arg, k_w, elem);
                if user_atom_id_of(c, k).is_some() {
                    return k;
                }
                (k, true)
            } else {
                (elem, false)
            };
            if key_in_bounds(c, key, spec) {
                kept.push((k_w, elem));
            }
            if owned {
                let _ = c.heap.dec_rc(key);
            }
        }
        match out_tag {
            ObjTag::PSet => {
                let xs: Vec<Word> = kept.into_iter().map(|(k, _)| k).collect();
                or_rt_err(at, c.heap.alloc_pset(&xs))
            }
            ObjTag::PMap | ObjTag::FlatMap => or_rt_err(at, c.heap.alloc_pmap(&kept)),
            _ => {
                let xs: Vec<Word> = kept.into_iter().map(|(_, v)| v).collect();
                or_rt_err(at, c.heap.alloc_pam_seq(&xs))
            }
        }
    }
}

#[expect(unsafe_code, reason = "checking key membership within bounds")]
unsafe fn key_in_bounds(c: &RtContext, key: Word, spec: SliceSpec) -> bool {
    // SAFETY: Caller guarantees `key`, `spec.lo`, `spec.hi_opt` are live words in `c.heap`.
    unsafe {
        if cmp_words_canon(c, key, spec.lo) == Ordering::Less {
            return false;
        }
        match spec.hi_opt {
            None => true,
            Some(hi) => match cmp_words_canon(c, key, hi) {
                Ordering::Less => true,
                Ordering::Equal => spec.inc_hi,
                Ordering::Greater => false,
            },
        }
    }
}
