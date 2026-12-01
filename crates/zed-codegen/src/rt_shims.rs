//! Thin C-ABI runtime shims for tuples, arrays, slicing, and length queries
//! over [`zed_rt::RtContext`].

use zed_num::Int;
use zed_rt::{ObjTag, RtContext, RtError, Word, builtin_atom};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG, INTERNAL_RAT_TAG};
use crate::rt_arith::int_to_word_with_atom;
use crate::rt_coll::{clamp_slice_words, or_rt_err, propagate_borrowed_atoms};

pub(crate) fn or_alloc_failed(res: Result<Word, RtError>) -> Word {
    or_atom(res, builtin_atom::ALLOC_FAILED)
}

pub(crate) fn or_atom(res: Result<Word, RtError>, fallback: u32) -> Word {
    match res {
        Ok(w) => w,
        Err(_) => Word::atom(fallback),
    }
}

#[expect(
    unsafe_code,
    reason = "converting non-null C-ABI *mut RtContext into exclusive &mut RtContext for call duration"
)]
pub(crate) unsafe fn ctx_mut<'a>(ctx: *mut RtContext) -> Option<&'a mut RtContext> {
    // SAFETY: JIT caller passes a valid exclusively-borrowed `RtContext` pointer.
    unsafe { ctx.as_mut() }
}

#[expect(
    unsafe_code,
    reason = "converting non-null C-ABI *const RtContext into shared &RtContext for call duration"
)]
pub(crate) unsafe fn ctx_ref<'a>(ctx: *const RtContext) -> Option<&'a RtContext> {
    // SAFETY: JIT caller passes a valid live `RtContext` pointer.
    unsafe { ctx.as_ref() }
}

#[expect(
    unsafe_code,
    reason = "converting aligned non-null C-ABI *const AtomTable into &AtomTable"
)]
pub(crate) unsafe fn atoms_ref<'a>(atoms: *const AtomTable) -> &'a AtomTable {
    if atoms.is_null() || !atoms.is_aligned() {
        return &DEFAULT_ATOMS;
    }
    // SAFETY: Verified non-null and aligned to `align_of::<AtomTable>()`; JIT pins
    // `Box<AtomTable>` and AOT emits 4-byte-aligned `zed_atoms_table` in `.rodata`.
    unsafe { &*atoms }
}

static DEFAULT_ATOMS: AtomTable = AtomTable {
    div_by_zero: builtin_atom::DIV_BY_ZERO,
    int_overflow: builtin_atom::INT_OVERFLOW,
    out_of_bounds: builtin_atom::OUT_OF_BOUNDS,
    invalid: builtin_atom::TYPE_MISMATCH,
    stack_overflow: builtin_atom::STACK_OVERFLOW,
    type_mismatch: builtin_atom::TYPE_MISMATCH,
    arity_mismatch: builtin_atom::ARITY_MISMATCH,
    alloc_failed: builtin_atom::ALLOC_FAILED,
    errs: builtin_atom::TYPE_MISMATCH,
    stderr_port: u32::MAX,
    not_found: builtin_atom::NOT_FOUND,
    empty: 16,
    invalid_utf8: builtin_atom::INVALID_UTF8,
    timeout: builtin_atom::TIMEOUT,
    permission_denied: builtin_atom::PERMISSION_DENIED,
    io_error: builtin_atom::IO_ERROR,
    replay_mismatch: builtin_atom::REPLAY_MISMATCH,
    invalid_limit: builtin_atom::INVALID_LIMIT,
    stdout_port: u32::MAX,
    stdin_port: u32::MAX,
    stdio_port: u32::MAX,
    clock_port: u32::MAX,
};

#[expect(
    unsafe_code,
    reason = "borrowing C-ABI (ptr, len) slice argument after null, alignment, and size checks"
)]
pub(crate) unsafe fn slice_from_raw<'a, T>(ptr: *const T, len: usize) -> Option<&'a [T]> {
    if len == 0 {
        return Some(&[]);
    }
    let bytes = len.checked_mul(std::mem::size_of::<T>())?;
    if ptr.is_null() || !ptr.is_aligned() || bytes > isize::MAX as usize {
        return None;
    }
    // SAFETY: Caller passed a non-null aligned pointer to `len` initialized `T` values.
    Some(unsafe { std::slice::from_raw_parts(ptr, len) })
}

/// Returns `Some(atom_id)` when `word` is a user/failure atom (excluding internal
/// `Rat` and `Bytes` runtime encodings), or `None` otherwise.
///
/// # Safety
/// If `word.is_heap_ptr()`, `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word inspection on RtHeap")]
#[must_use]
pub unsafe fn user_atom_id_of(ctx: &RtContext, word: Word) -> Option<u32> {
    if let Some(id) = word.as_atom() {
        return Some(id);
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    if let Ok((id, _)) = unsafe { ctx.heap.atom_payload_parts(word) }
        && id != INTERNAL_RAT_TAG
        && id != INTERNAL_BYTES_TAG
        && id != INTERNAL_MULTI_PAYLOAD_TAG
    {
        return Some(id);
    }
    None
}

#[expect(unsafe_code, reason = "releasing raw C-ABI Word slice on RtHeap")]
pub(crate) unsafe fn release_items(ctx: &mut RtContext, items: &[Word]) {
    for &w in items {
        // SAFETY: Caller passes owned live `Word`s belonging to `ctx.heap`.
        let _ = unsafe { ctx.heap.dec_rc(w) };
    }
}

/// Allocates a tuple consuming owned references in `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for owned-move tuple allocation")]
pub(crate) unsafe extern "C" fn zed_jit_tuple_new_owned(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` owned words in `ctx.heap`.
    unsafe {
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let out = or_alloc_failed(c.heap.alloc_tuple(items));
        release_items(c, items);
        out
    }
}

/// Reuses `old` in place via Perceus for a tuple of matching arity when unique,
/// consuming `old` and owned `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus tuple reuse")]
pub(crate) unsafe extern "C" fn zed_jit_tuple_reuse_owned(
    ctx: *mut RtContext,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, live `old`, and `(ptr, len)` owned words.
    unsafe {
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let can_inplace = !items.is_empty()
            && c.heap.is_unique(old)
            && c.heap
                .tuple_items(old)
                .is_ok_and(|s| s.len() == items.len());
        let out = if can_inplace {
            reuse_slots_inplace(c, old, items, true)
        } else {
            let fresh = or_alloc_failed(c.heap.alloc_tuple(items));
            let _ = c.heap.dec_rc(old);
            fresh
        };
        release_items(c, items);
        out
    }
}

#[expect(unsafe_code, reason = "Perceus in-place slot update on raw Words")]
unsafe fn reuse_slots_inplace(
    c: &mut RtContext,
    old: Word,
    items: &[Word],
    is_tuple: bool,
) -> Word {
    // SAFETY: Caller guarantees `old` and `items` are live words belonging to `c.heap`.
    unsafe {
        let mut cur = old;
        for (idx, &val) in items.iter().enumerate() {
            let next = if is_tuple {
                c.heap.tuple_set_or_reuse(cur, idx, val)
            } else {
                c.heap.array_set_or_reuse(cur, idx, val)
            };
            if let Ok(w) = next {
                cur = w;
            } else {
                let _ = c.heap.dec_rc(cur);
                return Word::atom(builtin_atom::ALLOC_FAILED);
            }
        }
        cur
    }
}

/// Projects tuple element `idx` and retains the returned word as an owned reference.
#[expect(unsafe_code, reason = "C-ABI JIT shim for retained tuple projection")]
pub(crate) unsafe extern "C" fn zed_jit_tuple_get_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
    idx: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `word` in `ctx.heap`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, word).is_some() {
            let _ = c.heap.inc_rc(word);
            return word;
        }
        match c.heap.tuple_get(word, idx) {
            Ok(elem) => {
                let _ = c.heap.inc_rc(elem);
                elem
            }
            Err(_) => Word::atom(at.out_of_bounds),
        }
    }
}

/// Allocates a persistent radix-32 vector consuming owned references in `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for owned-move array allocation")]
pub(crate) unsafe extern "C" fn zed_jit_array_new_owned(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` owned words.
    unsafe {
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let out = or_alloc_failed(c.heap.alloc_pvec(items));
        release_items(c, items);
        out
    }
}

/// Reuses `old` in place via Perceus for a persistent vector or flat array of
/// matching length when uniquely owned.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus array reuse")]
pub(crate) unsafe extern "C" fn zed_jit_array_reuse_owned(
    ctx: *mut RtContext,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, live `old`, and `(ptr, len)` owned words.
    unsafe {
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let out = if !items.is_empty() && c.heap.is_unique(old) {
            if c.heap.pvec_len(old).ok() == Some(items.len() as u64) {
                reuse_pvec_slots_inplace(c, old, items)
            } else if c
                .heap
                .array_items(old)
                .is_ok_and(|s| s.len() == items.len())
            {
                reuse_slots_inplace(c, old, items, false)
            } else {
                let fresh = or_alloc_failed(c.heap.alloc_pvec(items));
                let _ = c.heap.dec_rc(old);
                fresh
            }
        } else {
            let fresh = or_alloc_failed(c.heap.alloc_pvec(items));
            let _ = c.heap.dec_rc(old);
            fresh
        };
        release_items(c, items);
        out
    }
}

#[expect(unsafe_code, reason = "Perceus in-place PVec slot update on raw Words")]
unsafe fn reuse_pvec_slots_inplace(c: &mut RtContext, old: Word, items: &[Word]) -> Word {
    // SAFETY: Caller guarantees `old` and `items` are live words belonging to `c.heap`.
    unsafe {
        let mut cur = old;
        for (idx, &val) in items.iter().enumerate() {
            match c.heap.pvec_set(cur, idx as u64, val) {
                Ok(w) => cur = w,
                Err(_) => {
                    let _ = c.heap.dec_rc(cur);
                    return Word::atom(builtin_atom::ALLOC_FAILED);
                }
            }
        }
        cur
    }
}

/// Indexes a persistent vector, flat array, or tuple by a [`Word`] integer index
/// and retains the result.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for retained array/tuple indexing"
)]
pub(crate) unsafe extern "C" fn zed_jit_array_get_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    c_tag: u64,
    c_payload: u64,
    i_tag: u64,
    i_payload: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `coll`/`index` words.
    unsafe {
        let coll = Word::from_raw_parts(c_tag, c_payload);
        let index = Word::from_raw_parts(i_tag, i_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[coll, index]) {
            return merged;
        }
        let Some(idx) = index.as_int().and_then(|n| usize::try_from(n).ok()) else {
            return Word::atom(at.out_of_bounds);
        };
        let elem = c
            .heap
            .pvec_get(coll, idx as u64)
            .or_else(|_| c.heap.array_get(coll, idx))
            .or_else(|_| c.heap.tuple_get(coll, idx));
        match elem {
            Ok(w) => {
                let _ = c.heap.inc_rc(w);
                w
            }
            Err(_) => Word::atom(at.out_of_bounds),
        }
    }
}

/// Fast-path array indexing when `proof-opts` proved `arr` is an `ArrayMake`
/// and `idx` is an unboxed `i64` strictly within `0..len`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT fast-path shim for proof-elided array indexing"
)]
pub(crate) unsafe extern "C" fn zed_jit_array_get_unchecked_owned(
    ctx: *mut RtContext,
    a_tag: u64,
    a_payload: u64,
    idx: i64,
) -> Word {
    // SAFETY: JIT caller provides valid live `ctx` and live `arr` word in `ctx.heap`.
    unsafe {
        let arr = Word::from_raw_parts(a_tag, a_payload);
        let Some(c) = ctx_mut(ctx) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let elem = c
            .heap
            .pvec_get(arr, idx as u64)
            .or_else(|_| c.heap.array_get(arr, idx as usize));
        let Ok(w) = elem else {
            return Word::atom(builtin_atom::OUT_OF_BOUNDS);
        };
        let _ = c.heap.inc_rc(w);
        w
    }
}

/// Slices a persistent vector or array `arr[start..end]` with clamped bounds
/// matching `zed_kernel::eval_array_slice`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for array slicing")]
pub(crate) unsafe extern "C" fn zed_jit_array_slice_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    s_tag: u64,
    s_payload: u64,
    e_tag: u64,
    e_payload: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live words in `ctx.heap`.
    unsafe {
        let arr = Word::from_raw_parts(a_tag, a_payload);
        let start = Word::from_raw_parts(s_tag, s_payload);
        let end = Word::from_raw_parts(e_tag, e_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[arr, start, end]) {
            return merged;
        }
        let Ok(hdr) = c.heap.header(arr) else {
            return Word::atom(at.type_mismatch);
        };
        match hdr.tag {
            ObjTag::PVecRoot => {
                let len = usize::try_from(c.heap.pvec_len(arr).unwrap_or(0)).unwrap_or(usize::MAX);
                let Some((lo, hi)) = clamp_slice_words(c, start, end, len) else {
                    return Word::atom(at.out_of_bounds);
                };
                or_rt_err(at, c.heap.pvec_slice(arr, lo as u64, hi as u64))
            }
            ObjTag::Array => {
                let xs = c.heap.array_items(arr).unwrap_or(&[]);
                let Some((lo, hi)) = clamp_slice_words(c, start, end, xs.len()) else {
                    return Word::atom(at.out_of_bounds);
                };
                let sub = xs[lo..hi].to_vec();
                or_rt_err(at, c.heap.alloc_pvec(&sub))
            }
            _ => Word::atom(at.type_mismatch),
        }
    }
}

/// Returns the cardinality/length of any finite collection, string, bytes, or range.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for polymorphic collection/string length"
)]
pub(crate) unsafe extern "C" fn zed_jit_len(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `word` in `ctx.heap`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, word).is_some() {
            let _ = c.heap.inc_rc(word);
            return word;
        }
        let Ok(hdr) = c.heap.header(word) else {
            return Word::atom(at.type_mismatch);
        };
        match word_len_u128(c, hdr.tag, hdr.len, word) {
            Some(n) => int_to_word_with_atom(c, &Int::from(n), at.alloc_failed),
            None => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(
    unsafe_code,
    reason = "querying container length on raw Word in RtHeap"
)]
unsafe fn word_len_u128(c: &RtContext, tag: ObjTag, hdr_len: u32, word: Word) -> Option<u128> {
    // SAFETY: Caller verified `word` belongs to `c.heap` and carries `tag`.
    unsafe {
        match tag {
            ObjTag::PVecRoot => c.heap.pvec_len(word).ok().map(u128::from),
            ObjTag::Array => c.heap.array_items(word).ok().map(|s| s.len() as u128),
            ObjTag::Tuple => c.heap.tuple_items(word).ok().map(|s| s.len() as u128),
            ObjTag::RopeLeaf | ObjTag::RopeConcat => {
                c.heap.rope_char_len(word).ok().map(|v| v as u128)
            }
            ObjTag::BytesSlice => c.heap.bytes_len(word).ok().map(|v| v as u128),
            ObjTag::PMap => c.heap.pmap_len(word).ok().map(u128::from),
            ObjTag::PSet => c.heap.pset_len(word).ok().map(u128::from),
            ObjTag::Range => c.heap.range_len(word).ok().flatten(),
            ObjTag::AtomPayload if hdr_len == INTERNAL_BYTES_TAG => c
                .heap
                .atom_payload_parts(word)
                .ok()
                .and_then(|(_, inner)| c.heap.array_items(inner).ok())
                .map(|s| s.len() as u128),
            _ => None,
        }
    }
}
