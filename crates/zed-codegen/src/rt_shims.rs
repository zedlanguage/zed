//! Thin C-ABI runtime shims for tuples, arrays, slicing, and length queries
//! over [`zed_rt::RtContext`].

use zed_rt::{ObjTag, RtContext, RtError, Word, builtin_atom};

use crate::abi_map::{
    AtomTable, INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG, INTERNAL_RAT_TAG,
    INTERNAL_RESOURCE_TAG,
};
use crate::rt_coll::{alloc_seq_best, clamp_slice_words, or_rt_err, propagate_borrowed_atoms};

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
    assert_empty: 23,
    none: 24,
    left: 25,
    right: 26,
    removed: 27,
    changed: 28,
    added: 29,
    collision: 30,
    boundary: 31,
    fuel_exhausted: 32,
    bad_encoding: 33,
    not_finite: builtin_atom::NOT_FINITE,
    ok: builtin_atom::OK,
    full: builtin_atom::FULL,
    breaker_open: builtin_atom::BREAKER_OPEN,
    contract_mismatch: builtin_atom::CONTRACT_MISMATCH,
    rate_limited: builtin_atom::RATE_LIMITED,
    log_port: u32::MAX,
    pmu_unavailable: builtin_atom::PMU_UNAVAILABLE,
    pmu_multiplexed: builtin_atom::PMU_MULTIPLEXED,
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
        return (id != zed_rt::abi::PAR_BOOL_CANCELLED_ATOM).then_some(id);
    }
    if !word.is_heap_ptr() {
        return None;
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    if let Ok((id, _)) = unsafe { ctx.heap.atom_payload_parts(word) }
        && id != INTERNAL_RAT_TAG
        && id != INTERNAL_BYTES_TAG
        && id != INTERNAL_MULTI_PAYLOAD_TAG
        && id != INTERNAL_RESOURCE_TAG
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
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned words in `ctx.heap`.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        or_atom(c.heap.alloc_tuple_moving(items), at.alloc_failed)
    }
}

/// Reuses `old` in place via Perceus for a tuple of matching arity when unique,
/// consuming `old` and owned `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus tuple reuse")]
pub(crate) unsafe extern "C" fn zed_jit_tuple_reuse_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, live `old`, and `(ptr, len)` owned words.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let can_inplace = !items.is_empty()
            && c.heap.is_unique(old)
            && c.heap
                .tuple_items(old)
                .is_ok_and(|s| s.len() == items.len());
        let out = if can_inplace {
            reuse_slots_inplace(c, old, items, true, at.alloc_failed)
        } else {
            let fresh = or_atom(c.heap.alloc_tuple(items), at.alloc_failed);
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
    alloc_failed: u32,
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
                return Word::atom(alloc_failed);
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

#[expect(unsafe_code, reason = "fresh seq allocation replacing dying old Word")]
unsafe fn alloc_seq_replacing(c: &mut RtContext, old: Word, items: &[Word], oom: u32) -> Word {
    // SAFETY: Caller guarantees `old` and `items` are live in `c.heap`.
    unsafe {
        let fresh = or_atom(alloc_seq_best(c, items), oom);
        let _ = c.heap.dec_rc(old);
        fresh
    }
}

/// Allocates a flat unboxed array (`FlatI64`/`FlatF64` when homogeneous non-empty
/// inline `int`/`f64`) or persistent vector, consuming owned references in `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for owned-move array allocation")]
pub(crate) unsafe extern "C" fn zed_jit_array_new_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned words.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = or_atom(alloc_seq_best(c, items), at.alloc_failed);
        release_items(c, items);
        out
    }
}

/// Reuses `old` in place via Perceus for a flat unboxed array, persistent vector,
/// or boxed array of compatible length when uniquely owned.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus array reuse")]
pub(crate) unsafe extern "C" fn zed_jit_array_reuse_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, live `old`, and `(ptr, len)` owned words.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = if let Ok(Some(reused)) = c.heap.flat_reuse_from_words(old, items) {
            reused
        } else if !items.is_empty() && c.heap.is_unique(old) {
            match c.heap.header(old).map(|h| h.tag) {
                Ok(ObjTag::PVecRoot) if c.heap.pvec_len(old).ok() == Some(items.len() as u64) => {
                    reuse_pvec_slots_inplace(c, old, items, at.alloc_failed)
                }
                Ok(ObjTag::Array)
                    if c.heap
                        .array_items(old)
                        .is_ok_and(|s| s.len() == items.len()) =>
                {
                    reuse_slots_inplace(c, old, items, false, at.alloc_failed)
                }
                _ => alloc_seq_replacing(c, old, items, at.alloc_failed),
            }
        } else {
            alloc_seq_replacing(c, old, items, at.alloc_failed)
        };
        release_items(c, items);
        out
    }
}

#[expect(unsafe_code, reason = "Perceus in-place PVec slot update on raw Words")]
unsafe fn reuse_pvec_slots_inplace(
    c: &mut RtContext,
    old: Word,
    items: &[Word],
    alloc_failed: u32,
) -> Word {
    // SAFETY: Caller guarantees `old` and `items` are live words belonging to `c.heap`.
    unsafe {
        let mut cur = old;
        for (idx, &val) in items.iter().enumerate() {
            match c.heap.pvec_set(cur, idx as u64, val) {
                Ok(w) => cur = w,
                Err(_) => {
                    let _ = c.heap.dec_rc(cur);
                    return Word::atom(alloc_failed);
                }
            }
        }
        cur
    }
}

#[expect(
    unsafe_code,
    reason = "raw heap element read for array/tuple/bytes shims"
)]
unsafe fn array_get_elem_raw(heap: &zed_rt::RtHeap, coll: Word, idx: usize) -> Option<Word> {
    // SAFETY: Caller passes a valid live `coll` word belonging to `heap`.
    unsafe {
        if coll.is_small_bytes() {
            return heap
                .bytes_get(coll, idx)
                .ok()
                .map(|b| Word::int(i64::from(b)));
        }
        match heap.header(coll).map(|h| h.tag) {
            Ok(ObjTag::FlatI64 | ObjTag::FlatF64) => heap.flat_get(coll, idx as u64).ok(),
            Ok(ObjTag::BytesBuf | ObjTag::BytesSlice) => heap
                .bytes_get(coll, idx)
                .ok()
                .map(|b| Word::int(i64::from(b))),
            Ok(ObjTag::PVecRoot) => heap.pvec_get(coll, idx as u64).ok(),
            Ok(ObjTag::PamSeq) => heap.pam_seq_get(coll, idx as u64).ok(),
            Ok(ObjTag::Array) => heap.array_get(coll, idx).ok(),
            Ok(ObjTag::Tuple) => heap.tuple_get(coll, idx).ok(),
            _ => None,
        }
    }
}

/// Indexes a persistent vector, flat array, tuple, or bytes by a [`Word`] integer index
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
        let Some(w) = array_get_elem_raw(&c.heap, coll, idx) else {
            return Word::atom(at.out_of_bounds);
        };
        let _ = c.heap.inc_rc(w);
        w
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
        let Some(w) = array_get_elem_raw(&c.heap, arr, idx as usize) else {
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
            ObjTag::FlatI64 | ObjTag::FlatF64 => {
                let len = usize::try_from(c.heap.flat_len(arr).unwrap_or(0)).unwrap_or(usize::MAX);
                let Some((lo, hi)) = clamp_slice_words(c, start, end, len) else {
                    return Word::atom(at.out_of_bounds);
                };
                or_rt_err(at, c.heap.flat_slice(arr, lo as u64, hi as u64))
            }
            ObjTag::PamSeq | ObjTag::PVecRoot => {
                let is_pam = hdr.tag == ObjTag::PamSeq;
                let raw = if is_pam {
                    c.heap.pam_seq_len(arr)
                } else {
                    c.heap.pvec_len(arr)
                };
                let len = usize::try_from(raw.unwrap_or(0)).unwrap_or(usize::MAX);
                let Some((lo, hi)) = clamp_slice_words(c, start, end, len) else {
                    return Word::atom(at.out_of_bounds);
                };
                or_rt_err(
                    at,
                    if is_pam {
                        c.heap.pam_seq_slice(arr, lo as u64, hi as u64)
                    } else {
                        c.heap.pvec_slice(arr, lo as u64, hi as u64)
                    },
                )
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

pub(crate) use crate::rt_atoms_hole::zed_jit_len;
