//! C-ABI entrypoints for Unicode scalar construction, codepoint indexing,
//! codepoint-indexed slicing, and UTF-8 `Bytes` conversions (`R9-04/string-char-primitives`).

#![expect(
    unsafe_code,
    reason = "C-ABI string primitive entrypoints over RtContext"
)]

use crate::abi::{ctx_mut, error_atom};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Allocates a single-codepoint `Utf8String` rope from Unicode scalar `cp` in `O(1)`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_from_codepoint(ctx: *mut RtContext, cp: i64) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(raw) = u32::try_from(cp) else {
        return Word::atom(builtin_atom::INVALID_UTF8);
    };
    match c.heap.alloc_rope_from_codepoint(raw) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the single-codepoint `Utf8String` at `char_idx`, or `#outOfBounds`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_char_at(
    ctx: *mut RtContext,
    word: Word,
    char_idx: i64,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(ref err) = c.heap.rope_char_len_inner(word) {
        return error_atom(err);
    }
    let Ok(idx) = u64::try_from(char_idx) else {
        return Word::atom(builtin_atom::OUT_OF_BOUNDS);
    };
    match c.heap.rope_char_at_inner(word, idx) {
        Ok(ch) => match c.heap.alloc_rope_from_codepoint(ch as u32) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Err(ref err) => error_atom(err),
    }
}

/// Returns the clamped codepoint-indexed sub-rope `word[start..end)` in `O(log N)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_slice(
    ctx: *mut RtContext,
    word: Word,
    start: i64,
    end: i64,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let lo = u64::try_from(start).unwrap_or(0);
    let hi = u64::try_from(end).unwrap_or(0);
    match c.heap.rope_slice_chars_inner(word, lo, hi) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Converts a UTF-8 rope `word` into an immutable `Bytes` value in `O(N)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_to_bytes(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_to_bytes_inner(word) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Validates a `Bytes` value as strict UTF-8 and allocates a balanced rope in `O(N)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_from_bytes(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.bytes_to_rope_inner(word) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}
