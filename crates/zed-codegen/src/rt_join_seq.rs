//! C-ABI runtime shims for `R3-02b2` persistent `WB(3, 2)` `PamSeq`
//! construction, concatenation, positional slicing, `O(log n)` `rangeSummary`,
//! `orderedValues`, and shared closure/comparison helpers. Sorting, chunking,
//! key-slicing, and filtering live in [`crate::rt_join_seq_ops`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{
    ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, RtError, Word, builtin_atom,
};

use crate::abi_map::AtomTable;
use crate::rt_coll::{clamp_slice_words, or_rt_err, propagate_borrowed_atoms};
pub(crate) use crate::rt_join_seq_ops::{
    zed_jit_seq_chunk_by_owned, zed_jit_seq_slice_by_key_owned, zed_jit_seq_sort_owned,
};
#[cfg(test)]
pub(crate) use crate::rt_join_summary::zed_jit_seq_range_summary_owned;
use crate::rt_shims::{atoms_ref, ctx_mut, slice_from_raw, user_atom_id_of};

/// Error produced while extracting or converting a collection [`Word`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ConvErr {
    /// Input had an unsupported tag, open range, or non-unit step.
    TypeMismatch,
    /// Expansion exceeded heap memory limit or `Vec` capacity.
    AllocFailed,
    /// Allocation or runtime failure (such as [`RtError::OutOfMemory`]).
    Rt(RtError),
}

/// Converts a [`ConvErr`] into its corresponding runtime failure atom [`Word`].
pub(crate) fn conv_err_word(at: &AtomTable, err: ConvErr) -> Word {
    match err {
        ConvErr::TypeMismatch => Word::atom(at.type_mismatch),
        ConvErr::AllocFailed => Word::atom(at.alloc_failed),
        ConvErr::Rt(rt_err) => or_rt_err(at, Err(rt_err)),
    }
}

type ClosureTrampoline = unsafe extern "C" fn(*mut RtContext, u64, u64, *const Word, usize) -> Word;

/// Invokes a borrowed Zed closure `clo` on borrowed `args`, returning an owned `Word`.
#[expect(
    unsafe_code,
    reason = "C-ABI indirect invocation of compiled Zed closure trampoline"
)]
pub(crate) unsafe fn invoke_closure_borrowed(
    c: &mut RtContext,
    at: &AtomTable,
    clo: Word,
    args: &[Word],
) -> Word {
    // SAFETY: Caller passes valid live `c`, `clo`, and borrowed `args` in `c.heap`.
    // Compiled Zed closures store `(desc_addr | 1)` where `desc_addr` points to a
    // static align-8 `[tail_fn_ptr, c_adapter_fn_ptr]` descriptor; direct C trampolines
    // store an even `extern "C"` function pointer directly.
    unsafe {
        let Ok((raw_fn_ptr, _arity, _)) = c.heap.closure_info(clo) else {
            return Word::atom(at.type_mismatch);
        };
        if raw_fn_ptr == 0 {
            return Word::atom(at.type_mismatch);
        }
        let fn_ptr = if (raw_fn_ptr & 1) != 0 {
            let dp = (raw_fn_ptr & !1usize) as *const [usize; 2];
            if dp.is_null() || !dp.is_aligned() {
                return Word::atom(at.type_mismatch);
            }
            (*dp)[1]
        } else {
            raw_fn_ptr
        };
        if fn_ptr == 0 {
            return Word::atom(at.type_mismatch);
        }
        let mut owned = [Word::unit(); 4];
        let n = args.len().min(4);
        for (i, &w) in args.iter().take(n).enumerate() {
            let _ = c.heap.inc_rc(w);
            owned[i] = w;
        }
        let f: ClosureTrampoline = std::mem::transmute::<usize, ClosureTrampoline>(fn_ptr);
        f(
            c as *mut RtContext,
            clo.tag(),
            clo.payload_bits(),
            owned.as_ptr(),
            n,
        )
    }
}

/// Returns the parameter arity of a borrowed closure word, or `None` if not a closure.
#[expect(unsafe_code, reason = "reading closure arity on raw Word in RtHeap")]
pub(crate) unsafe fn closure_arity(c: &RtContext, clo: Word) -> Option<u16> {
    // SAFETY: Caller guarantees `clo` belongs to `c.heap`.
    unsafe { c.heap.closure_info(clo).ok().map(|(_, arity, _)| arity) }
}

/// Canonical total key comparison over two borrowed `Word`s in `c.heap`.
#[expect(unsafe_code, reason = "canonical total Word comparison on RtHeap")]
pub(crate) unsafe fn cmp_words_canon(c: &RtContext, a: Word, b: Word) -> Ordering {
    // SAFETY: Caller guarantees `a` and `b` are live words in `c.heap`.
    unsafe { c.heap.cmp_words(a, b).unwrap_or(Ordering::Equal) }
}

/// Extracts borrowed ordered element words from `PamSeq`, `PVecRoot`, `Array`,
/// `Tuple`, `PMap`, `PSet`, or finite `Range`, preserving OOM errors distinctly
/// from type mismatches.
#[expect(unsafe_code, reason = "reading live Bytes word from RtHeap")]
unsafe fn bytes_words(c: &RtContext, coll: Word) -> Result<Vec<Word>, ConvErr> {
    // SAFETY: Caller guarantees `coll` is a live small or heap Bytes word in `c.heap`.
    let v = unsafe { c.heap.bytes_as_slice(coll) }.map_err(ConvErr::Rt)?;
    Ok(v.as_slice()
        .iter()
        .map(|&b| Word::int(i64::from(b)))
        .collect())
}

#[expect(
    unsafe_code,
    reason = "extracting ordered sequence elements from raw Word on RtHeap"
)]
pub(crate) unsafe fn extract_seq_words_res(
    c: &RtContext,
    coll: Word,
) -> Result<Vec<Word>, ConvErr> {
    // SAFETY: Caller guarantees `coll` is a live word in `c.heap`.
    unsafe {
        if coll.is_small_bytes() {
            return bytes_words(c, coll);
        }
        let tag = c.heap.header(coll).map_err(|_| ConvErr::TypeMismatch)?.tag;
        match tag {
            ObjTag::FlatI64 | ObjTag::FlatF64 => c.heap.flat_to_words(coll).map_err(ConvErr::Rt),
            ObjTag::PamSeq => c.heap.pam_seq_to_vec(coll).map_err(ConvErr::Rt),
            ObjTag::PVecRoot => c.heap.pvec_to_vec(coll).map_err(ConvErr::Rt),
            ObjTag::Array => c
                .heap
                .array_items(coll)
                .map(<[Word]>::to_vec)
                .map_err(ConvErr::Rt),
            ObjTag::Tuple => c
                .heap
                .tuple_items(coll)
                .map(<[Word]>::to_vec)
                .map_err(ConvErr::Rt),
            ObjTag::PMap | ObjTag::FlatMap => c
                .heap
                .pmap_entries(coll)
                .map(|es| es.into_iter().map(|(_, v)| v).collect())
                .map_err(ConvErr::Rt),
            ObjTag::PSet => c.heap.pset_to_vec(coll).map_err(ConvErr::Rt),
            ObjTag::BytesBuf | ObjTag::BytesSlice => bytes_words(c, coll),
            ObjTag::Range => expand_finite_range_words(c, coll),
            _ => Err(ConvErr::TypeMismatch),
        }
    }
}

/// Convenience wrapper discarding [`ConvErr`] details for existing test callers.
#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "delegating ordered sequence extraction to extract_seq_words_res"
)]
pub(crate) unsafe fn extract_seq_words(c: &RtContext, coll: Word) -> Option<Vec<Word>> {
    // SAFETY: Caller guarantees `coll` is a live word in `c.heap`.
    unsafe { extract_seq_words_res(c, coll).ok() }
}

/// Extracts canonical ascending `(key, value)` pairs from any map/set/sequence/range,
/// preserving OOM errors distinctly from type mismatches.
#[expect(
    unsafe_code,
    reason = "extracting canonical (key, value) pairs from raw Word on RtHeap"
)]
pub(crate) unsafe fn extract_sorted_kv_res(
    c: &RtContext,
    coll: Word,
) -> Result<Vec<(Word, Word)>, ConvErr> {
    // SAFETY: Caller guarantees `coll` is a live word in `c.heap`.
    unsafe {
        let tag = c.heap.header(coll).map_err(|_| ConvErr::TypeMismatch)?.tag;
        match tag {
            ObjTag::PMap | ObjTag::FlatMap => c.heap.pmap_entries(coll).map_err(ConvErr::Rt),
            ObjTag::PSet => c
                .heap
                .pset_to_vec(coll)
                .map(|xs| xs.into_iter().map(|x| (x, x)).collect())
                .map_err(ConvErr::Rt),
            ObjTag::PamSeq
            | ObjTag::PVecRoot
            | ObjTag::Array
            | ObjTag::FlatI64
            | ObjTag::FlatF64
            | ObjTag::Tuple => {
                let xs = extract_seq_words_res(c, coll)?;
                Ok(xs
                    .into_iter()
                    .enumerate()
                    .map(|(i, v)| (Word::int(i64::try_from(i).unwrap_or(i64::MAX)), v))
                    .collect())
            }
            ObjTag::Range => {
                let xs = expand_finite_range_words(c, coll)?;
                Ok(xs.into_iter().map(|x| (x, x)).collect())
            }
            _ => Err(ConvErr::TypeMismatch),
        }
    }
}

/// Convenience wrapper discarding [`ConvErr`] details for existing test callers.
#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "delegating canonical (key, value) extraction to extract_sorted_kv_res"
)]
pub(crate) unsafe fn extract_sorted_kv(c: &RtContext, coll: Word) -> Option<Vec<(Word, Word)>> {
    // SAFETY: Caller guarantees `coll` is a live word in `c.heap`.
    unsafe { extract_sorted_kv_res(c, coll).ok() }
}

#[expect(unsafe_code, reason = "reading finite Range body on RtHeap")]
unsafe fn expand_finite_range_words(c: &RtContext, rng: Word) -> Result<Vec<Word>, ConvErr> {
    // SAFETY: Caller verified `rng` is `ObjTag::Range`.
    unsafe {
        let b = c.heap.range_body(rng).map_err(|_| ConvErr::TypeMismatch)?;
        if (b.flags & RANGE_FLAG_OPEN) != 0 || b.step != 1 {
            return Err(ConvErr::TypeMismatch);
        }
        let inclusive = (b.flags & RANGE_FLAG_INCLUSIVE) != 0;
        let end_excl = i128::from(b.end) + i128::from(inclusive);
        let start = i128::from(b.start);
        if end_excl <= start {
            return Ok(Vec::new());
        }
        let count_i128 = end_excl - start;
        let len = usize::try_from(count_i128).map_err(|_| ConvErr::AllocFailed)?;
        if let Some(lim) = c.heap.memory_limit() {
            let need_bytes = u64::try_from(len)
                .ok()
                .and_then(|n| n.checked_mul(std::mem::size_of::<Word>() as u64))
                .ok_or(ConvErr::AllocFailed)?;
            if c.heap.stats().live_bytes.saturating_add(need_bytes) > lim {
                return Err(ConvErr::AllocFailed);
            }
        }
        let mut out = Vec::new();
        out.try_reserve_exact(len)
            .map_err(|_| ConvErr::AllocFailed)?;
        let mut cur = b.start;
        for _ in 0..len {
            out.push(Word::int(cur));
            cur = cur.wrapping_add(1);
        }
        Ok(out)
    }
}

/// Constructs a persistent `WB(3, 2)` `PamSeq` from borrowed `(ptr, len)` words.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for PamSeq construction")]
pub(crate) unsafe extern "C" fn zed_jit_seq_make_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `(ptr, len)` words.
    unsafe {
        let (Some(c), at, Some(items)) = (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        or_rt_err(at, c.heap.alloc_pam_seq(items))
    }
}

/// Concatenates two sequences into a `PamSeq` in `O(log(n + m))` when both are `PamSeq`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for O(log(n+m)) PamSeq concat"
)]
pub(crate) unsafe extern "C" fn zed_jit_seq_concat_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    lt: u64,
    lp: u64,
    rt: u64,
    rp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `lhs`/`rhs` words.
    unsafe {
        let (lhs, rhs) = (Word::from_raw_parts(lt, lp), Word::from_raw_parts(rt, rp));
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[lhs, rhs]) {
            return merged;
        }
        let (l_seq, l_tmp) = match ensure_pam_seq(c, lhs) {
            Ok(pair) => pair,
            Err(err) => return conv_err_word(at, err),
        };
        let (r_seq, r_tmp) = match ensure_pam_seq(c, rhs) {
            Ok(pair) => pair,
            Err(err) => {
                if l_tmp {
                    let _ = c.heap.dec_rc(l_seq);
                }
                return conv_err_word(at, err);
            }
        };
        let out = or_rt_err(at, c.heap.pam_seq_concat(l_seq, r_seq));
        if l_tmp {
            let _ = c.heap.dec_rc(l_seq);
        }
        if r_tmp {
            let _ = c.heap.dec_rc(r_seq);
        }
        out
    }
}

#[expect(unsafe_code, reason = "borrow/convert sequence Word to PamSeq")]
unsafe fn ensure_pam_seq(c: &mut RtContext, w: Word) -> Result<(Word, bool), ConvErr> {
    // SAFETY: Caller guarantees `w` is a live word in `c.heap`.
    unsafe {
        if c.heap.header(w).is_ok_and(|h| h.tag == ObjTag::PamSeq) {
            return Ok((w, false));
        }
        let xs = extract_seq_words_res(c, w)?;
        let seq = c.heap.alloc_pam_seq(&xs).map_err(ConvErr::Rt)?;
        Ok((seq, true))
    }
}

#[expect(
    unsafe_code,
    reason = "resolving positional (lo, hi) or Range bounds on RtHeap"
)]
pub(crate) unsafe fn resolve_pos_bounds(
    c: &RtContext,
    a1: Word,
    a2: Word,
    len: usize,
) -> Option<(usize, usize)> {
    // SAFETY: Caller guarantees `a1` and `a2` are live words in `c.heap`.
    unsafe {
        if let Ok(b) = c.heap.range_body(a1) {
            let lo = if b.start < 0 {
                0
            } else {
                usize::try_from(b.start).map_or(len, |u| u.min(len))
            };
            let hi = if (b.flags & RANGE_FLAG_OPEN) != 0 {
                len
            } else {
                let raw_hi = if (b.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                    b.end.saturating_add(1)
                } else {
                    b.end
                };
                if raw_hi <= 0 {
                    0
                } else {
                    usize::try_from(raw_hi).map_or(len, |u| u.min(len))
                }
            };
            return Some((lo, hi.max(lo)));
        }
        clamp_slice_words(c, a1, a2, len)
    }
}

/// Slices a `PamSeq`/sequence/bytes/range in `O(log n)` on `PamSeq`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for O(log n) PamSeq slice")]
pub(crate) unsafe extern "C" fn zed_jit_seq_slice_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    a1t: u64,
    a1p: u64,
    a2t: u64,
    a2p: u64,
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
        if seq.is_small_bytes() {
            let len = seq.small_len();
            let Some((lo, hi)) = resolve_pos_bounds(c, a1, a2, len) else {
                return Word::atom(at.out_of_bounds);
            };
            return or_rt_err(at, c.heap.bytes_slice(seq, lo, hi));
        }
        let Ok(hdr) = c.heap.header(seq) else {
            return Word::atom(at.type_mismatch);
        };
        match hdr.tag {
            ObjTag::PamSeq => {
                let len =
                    usize::try_from(c.heap.pam_seq_len(seq).unwrap_or(0)).unwrap_or(usize::MAX);
                let Some((lo, hi)) = resolve_pos_bounds(c, a1, a2, len) else {
                    return Word::atom(at.out_of_bounds);
                };
                or_rt_err(at, c.heap.pam_seq_slice(seq, lo as u64, hi as u64))
            }
            ObjTag::BytesSlice => {
                let len = c.heap.bytes_len(seq).unwrap_or(0);
                let Some((lo, hi)) = resolve_pos_bounds(c, a1, a2, len) else {
                    return Word::atom(at.out_of_bounds);
                };
                or_rt_err(at, c.heap.bytes_slice(seq, lo, hi))
            }
            ObjTag::Range => {
                let (lo_w, hi_w) = if let Ok(b) = c.heap.range_body(a1) {
                    let hi = if (b.flags & RANGE_FLAG_OPEN) != 0 {
                        i64::MAX
                    } else if (b.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                        b.end.saturating_add(1)
                    } else {
                        b.end
                    };
                    (Word::int(b.start), Word::int(hi))
                } else {
                    (a1, a2)
                };
                crate::rt_coll_seq::zed_jit_range_slice_owned(
                    ctx,
                    atoms,
                    seq.tag(),
                    seq.payload_bits(),
                    lo_w.tag(),
                    lo_w.payload_bits(),
                    hi_w.tag(),
                    hi_w.payload_bits(),
                )
            }
            _ => {
                let xs = match extract_seq_words_res(c, seq) {
                    Ok(xs) => xs,
                    Err(err) => return conv_err_word(at, err),
                };
                let Some((lo, hi)) = resolve_pos_bounds(c, a1, a2, xs.len()) else {
                    return Word::atom(at.out_of_bounds);
                };
                or_rt_err(at, c.heap.alloc_pam_seq(&xs[lo..hi]))
            }
        }
    }
}

/// Extracts ordered values into a persistent `PamSeq` (`O(1)` retain if already `PamSeq`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for orderedValues into PamSeq"
)]
pub(crate) unsafe extern "C" fn zed_jit_seq_ordered_values_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`.
    unsafe {
        let coll = Word::from_raw_parts(ct, cp);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, coll).is_some() {
            let _ = c.heap.inc_rc(coll);
            return coll;
        }
        if c.heap.header(coll).is_ok_and(|h| h.tag == ObjTag::PamSeq) {
            let _ = c.heap.inc_rc(coll);
            return coll;
        }
        let xs = match extract_seq_words_res(c, coll) {
            Ok(xs) => xs,
            Err(err) => return conv_err_word(at, err),
        };
        or_rt_err(at, c.heap.alloc_pam_seq(&xs))
    }
}
