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

#[inline]
fn word_or_err(res: Result<Word, crate::heap::RtError>) -> Word {
    res.unwrap_or_else(|err| error_atom(&err))
}

#[expect(
    unsafe_code,
    reason = "centralized null-checked mutable RtContext C-ABI dispatch"
)]
#[inline]
unsafe fn with_mut_word(
    ctx: *mut RtContext,
    f: impl FnOnce(&mut RtContext) -> Result<Word, crate::heap::RtError>,
) -> Word {
    // SAFETY: Caller upholds C-ABI exclusive-context precondition on `ctx`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    word_or_err(f(c))
}

/// Allocates an empty persistent vector (`ObjTag::PVecRoot`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI empty persistent vector constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_empty(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.alloc_pvec_empty()) }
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
    word_or_err(c.heap.alloc_pvec_inner(items))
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
    word_or_err(c.heap.pvec_get_inner(vec, idx))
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
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.pvec_set_inner(old, idx, val)) }
}

/// Appends `val` to persistent vector `old` with Perceus in-place tail reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI persistent vector Perceus push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_push(ctx: *mut RtContext, old: Word, val: Word) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.pvec_push_inner(old, val)) }
}

/// Pops the last element from persistent vector `old`, returning a 2-tuple `(new_vec, val)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI persistent vector Perceus pop")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_pop(ctx: *mut RtContext, old: Word) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.pvec_pop_tuple(old)) }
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
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.pvec_slice_inner(vec, start, end)) }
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
    word_or_err(c.heap.alloc_bytes(data))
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
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.bytes_slice_inner(word, start, end)) }
}

/// Concatenates two `Bytes` values into a new `Bytes` slice.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes concatenation")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_concat(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.bytes_concat_inner(a, b)) }
}

/// Allocates empty `Bytes` with pre-reserved capacity `cap` (`0 B` heap when `cap <= 14`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes capacity pre-allocation")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_with_cap(ctx: *mut RtContext, cap: usize) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.bytes_with_cap(cap)) }
}

/// Appends one byte to owned `bytes`, reusing unique capacity in place (`0 B` alloc).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes byte push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_push_byte(
    ctx: *mut RtContext,
    bytes: Word,
    byte: u8,
) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.bytes_push_byte_inner(bytes, byte)) }
}

/// Appends a little-endian `u32` to owned `bytes`, reusing unique capacity in place.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes LE u32 push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_push_u32_le(
    ctx: *mut RtContext,
    bytes: Word,
    val: u32,
) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.bytes_push_u32_le_inner(bytes, val)) }
}

/// Appends a little-endian `u64` to owned `bytes`, reusing unique capacity in place.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes LE u64 push")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_push_u64_le(
    ctx: *mut RtContext,
    bytes: Word,
    val: u64,
) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.bytes_push_u64_le_inner(bytes, val)) }
}

/// Reads a little-endian `u32` at `offset` as `Word::int` or error atom.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI Bytes LE u32 read")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_get_u32_le(
    ctx: *const RtContext,
    word: Word,
    offset: usize,
) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    word_or_err(
        c.heap
            .bytes_get_u32_le_inner(word, offset)
            .map(|v| Word::int(i64::from(v))),
    )
}

/// Reads a little-endian `u64` at `offset` as `Word::int`/`BigInt` or error atom.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI Bytes LE u64 read")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_get_u64_le(
    ctx: *mut RtContext,
    word: Word,
    offset: usize,
) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe {
        with_mut_word(ctx, |c| {
            let v = c.heap.bytes_get_u64_le_inner(word, offset)?;
            i64::try_from(v).map_or_else(|_| c.heap.alloc_bigint(1, &[v]), |i| Ok(Word::int(i)))
        })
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
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe {
        with_mut_word(ctx, |c| {
            c.heap.alloc_range(start, end, step, inclusive != 0)
        })
    }
}

/// Allocates an open-ended range (`start..` with non-zero `step`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI open Range constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_range_open(ctx: *mut RtContext, start: i64, step: i64) -> Word {
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.alloc_range_open(start, step)) }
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
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe {
        with_mut_word(ctx, |c| match c.heap.range_len_inner(word)? {
            Some(n) => i64::try_from(n).map_or_else(
                |_| c.heap.alloc_bigint(1, &[n as u64, (n >> 64) as u64]),
                |i| Ok(Word::int(i)),
            ),
            None => Ok(Word::atom(builtin_atom::OUT_OF_BOUNDS)),
        })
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
    word_or_err(c.heap.range_get_inner(word, idx).map(Word::int))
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
    let end_opt = (has_end != 0).then_some(sub_end);
    // SAFETY: Forwarded to `with_mut_word` with caller's exclusive context precondition.
    unsafe { with_mut_word(ctx, |c| c.heap.range_slice_inner(word, sub_start, end_opt)) }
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
