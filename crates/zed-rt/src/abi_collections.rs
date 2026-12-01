//! C-ABI (`extern "C"`) runtime entrypoints for persistent radix-32 vectors (`PVec`),
//! zero-copy refcounted `Bytes` slices, exact integer `Range`s, and canonical comparison.

use std::cmp::Ordering;

use crate::abi::{ctx_mut, ctx_ref, error_atom, slice_from_raw};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

fn ord_to_i32(ord: Ordering) -> i32 {
    match ord {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

/// Allocates an empty persistent vector (`ObjTag::PVecRoot`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI empty persistent vector constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_empty(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_pvec_empty() {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a persistent vector populated from `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` initialized [`Word`] values belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI persistent vector bulk constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_new(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: `ctx` and `(ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_pvec_inner(items) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the element count of a persistent vector, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI persistent vector length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_len(ctx: *const RtContext, vec: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .pvec_len_inner(vec)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Reads element `idx` of a persistent vector, returning an error atom on failure.
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `vec` remains live;
/// callers keeping a heap element past `vec`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `vec` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI persistent vector lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_get(ctx: *const RtContext, vec: Word, idx: u64) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pvec_get_inner(vec, idx) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Updates element `idx` of persistent vector `old` to `val` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI persistent vector Perceus update")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_set(
    ctx: *mut RtContext,
    old: Word,
    idx: u64,
    val: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pvec_set_inner(old, idx, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Appends `val` to persistent vector `old` with Perceus in-place tail reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI persistent vector Perceus push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_push(ctx: *mut RtContext, old: Word, val: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pvec_push_inner(old, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Pops the last element from persistent vector `old`, returning a 2-tuple `(new_vec, val)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI persistent vector Perceus pop")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_pop(ctx: *mut RtContext, old: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pvec_pop_tuple(old) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Slices persistent vector `vec[start..end]`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI persistent vector slice")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_slice(
    ctx: *mut RtContext,
    vec: Word,
    start: u64,
    end: u64,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pvec_slice_inner(vec, start, end) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a zero-copy refcounted `Bytes` value from `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` readable bytes.
#[expect(unsafe_code, reason = "C-ABI Bytes constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_new(ctx: *mut RtContext, ptr: *const u8, len: usize) -> Word {
    // SAFETY: `ctx` and `(ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(data)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_bytes(data) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the byte length of a `Bytes` value, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Bytes length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_len(ctx: *const RtContext, word: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .bytes_len_inner(word)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Reads byte `idx` of a `Bytes` value in `0..=255`, or `-1` on out-of-bounds/error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Bytes byte indexing")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_get(ctx: *const RtContext, word: Word, idx: usize) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap.bytes_get_inner(word, idx).map_or(-1, i32::from)
}

/// Creates an `O(1)` zero-copy sub-slice `word[start..end]` sharing `word`'s buffer.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI zero-copy Bytes slice")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_slice(
    ctx: *mut RtContext,
    word: Word,
    start: usize,
    end: usize,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.bytes_slice_inner(word, start, end) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Concatenates two `Bytes` values into a new `Bytes` slice.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes concatenation")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_concat(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.bytes_concat_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Compares two `Bytes` values lexicographically (`-1`, `0`, `1`, or `i32::MIN` on error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Bytes comparison")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_cmp(ctx: *const RtContext, a: Word, b: Word) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return i32::MIN;
    };
    c.heap.bytes_cmp_inner(a, b).map_or(i32::MIN, ord_to_i32)
}

/// Allocates a finite range (`start..<end` when `inclusive == 0`, else `start..=end`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI finite Range constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_new(
    ctx: *mut RtContext,
    start: i64,
    end: i64,
    step: i64,
    inclusive: u8,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_range(start, end, step, inclusive != 0) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates an open-ended range (`start..` with non-zero `step`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI open Range constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_open(ctx: *mut RtContext, start: i64, step: i64) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_range_open(start, step) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the finite length of a `Range` as non-negative `i64`, or `-1` if open/overflow/error.
///
/// For lossless `BigInt` lengths (`> i64::MAX`) and distinct error atoms, see
/// [`zed_rt_range_len_word`].
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Range length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_len(ctx: *const RtContext, word: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .range_len_inner(word)
        .ok()
        .flatten()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Returns the exact finite length of a `Range` as `Word::int` or boxed `BigInt`,
/// `#outOfBounds` for an unbounded open range, or `#typeMismatch`/`#allocFailed` on error.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(
    unsafe_code,
    reason = "C-ABI exact Range length query returning tagged Word"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_len_word(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.range_len_inner(word) {
        Ok(Some(n)) => match i64::try_from(n) {
            Ok(i) => Word::int(i),
            Err(_) => {
                let lo = n as u64;
                let hi = (n >> 64) as u64;
                match c.heap.alloc_bigint(1, &[lo, hi]) {
                    Ok(w) => w,
                    Err(ref err) => error_atom(err),
                }
            }
        },
        Ok(None) => Word::atom(builtin_atom::OUT_OF_BOUNDS),
        Err(ref err) => error_atom(err),
    }
}

/// Reads ordinal element `idx` of a `Range` as `Word::int(val)` or error atom.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Range element indexing")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_get(ctx: *const RtContext, word: Word, idx: u64) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.range_get_inner(word, idx) {
        Ok(v) => Word::int(v),
        Err(ref err) => error_atom(err),
    }
}

/// Tests membership of `value` in a `Range` (`1` = true, `0` = false, `-1` = error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Range membership test")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_contains(
    ctx: *const RtContext,
    word: Word,
    value: i64,
) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .range_contains_inner(word, value)
        .map_or(-1, i32::from)
}

/// Slices a `Range` over `[sub_start..sub_end]` when `has_end != 0` (or suffix if `0`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Range slicing")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_slice(
    ctx: *mut RtContext,
    word: Word,
    sub_start: u64,
    sub_end: u64,
    has_end: u8,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let end_opt = (has_end != 0).then_some(sub_end);
    match c.heap.range_slice_inner(word, sub_start, end_opt) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Compares two live [`Word`] values under Zed's canonical total order
/// (`-1`, `0`, `1`, or `i32::MIN` on error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI canonical Word total comparator")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_word_cmp(ctx: *const RtContext, a: Word, b: Word) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return i32::MIN;
    };
    c.heap.cmp_words_inner(a, b).map_or(i32::MIN, ord_to_i32)
}
