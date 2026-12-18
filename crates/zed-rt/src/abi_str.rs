//! C-ABI entrypoints for Unicode scalar construction, codepoint indexing,
//! codepoint-indexed slicing, and UTF-8 `Bytes` conversions (`R9-04/string-char-primitives`).

#![expect(
    unsafe_code,
    reason = "C-ABI string primitive entrypoints over RtContext"
)]

use crate::abi::{ctx_mut, ctx_ref, error_atom};
use crate::heap::{RtError, RtHeap};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub mod norm;
pub mod unicode_norm;
pub(crate) mod unicode_norm_tables;

pub use norm::{zed_rt_str_nfc, zed_rt_str_nfd, zed_rt_str_nfkc, zed_rt_str_nfkd};

impl RtHeap {
    /// Materializes Unicode scalar codepoints of `word` into a persistent `PVec`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object owned by `self`.
    pub unsafe fn rope_codepoints(&mut self, word: Word) -> Result<Word, RtError> {
        self.rope_codepoints_inner(word)
    }

    /// Splits UTF-8 rope `word` by separator rope `sep` into a `PVec` of ropes.
    ///
    /// # Safety
    /// Any heap pointer in `word` or `sep` must point to a live object owned by `self`.
    pub unsafe fn rope_split(&mut self, word: Word, sep: Word) -> Result<Word, RtError> {
        self.rope_split_inner(word, sep)
    }

    /// Joins a `PVec` of `Utf8String` ropes with separator `sep` in a single `O(N)` pass.
    ///
    /// # Safety
    /// `arr` and `sep` must be scalars or live objects allocated by `self`.
    pub unsafe fn rope_join(&mut self, arr: Word, sep: Word) -> Result<Word, RtError> {
        self.rope_join_inner(arr, sep)
    }

    /// Returns the Unicode lowercase mapping of UTF-8 rope `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object owned by `self`.
    pub unsafe fn rope_lower(&mut self, word: Word) -> Result<Word, RtError> {
        self.rope_lower_inner(word)
    }

    /// Returns the Unicode uppercase mapping of UTF-8 rope `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object owned by `self`.
    pub unsafe fn rope_upper(&mut self, word: Word) -> Result<Word, RtError> {
        self.rope_upper_inner(word)
    }

    /// Trims leading and trailing Unicode whitespace from UTF-8 rope `word`.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object owned by `self`.
    pub unsafe fn rope_trim(&mut self, word: Word) -> Result<Word, RtError> {
        self.rope_trim_inner(word)
    }
}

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

/// Materializes the Unicode scalar codepoints of `word` into a `PVec` of `int`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_codepoints(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_codepoints_inner(word) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Splits UTF-8 rope `word` by separator rope `sep` into a `PVec` of ropes.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` and `sep` must live in `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_split_sep(ctx: *mut RtContext, word: Word, sep: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_split_inner(word, sep) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Joins a `PVec` of `Utf8String` ropes `arr` with separator `sep` in a single `O(N)` pass.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `arr` and `sep` must live in `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_join(ctx: *mut RtContext, arr: Word, sep: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_join_inner(arr, sep) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the Unicode lowercase mapping of UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_lower(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_lower_inner(word) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the Unicode uppercase mapping of UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_upper(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_upper_inner(word) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Trims leading and trailing Unicode whitespace from UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_trim(ctx: *mut RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_trim_inner(word) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the byte length of a rope as non-negative `i64`, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_byte_len(ctx: *const RtContext, word: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .rope_byte_len_inner(word)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Returns the Unicode scalar (`char`) length of a rope as non-negative `i64`, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_char_len(ctx: *const RtContext, word: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .rope_char_len_inner(word)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Returns byte `idx` of a rope in `0..=255`, or `-1` if out of bounds or invalid.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_byte_at(ctx: *const RtContext, word: Word, idx: usize) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .rope_byte_at_inner(word, idx as u64)
        .map_or(-1, i32::from)
}

/// Splits a rope at `byte_idx`, returning a 2-tuple `(left, right)` or error atom.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_split(
    ctx: *mut RtContext,
    word: Word,
    byte_idx: usize,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_split_byte_inner(word, byte_idx as u64) {
        Ok((left, right)) => {
            let tup = c.heap.alloc_tuple_inner(&[left, right]);
            let _ = c.heap.dec_rc_inner(left);
            let _ = c.heap.dec_rc_inner(right);
            match tup {
                Ok(w) => w,
                Err(ref err) => error_atom(err),
            }
        }
        Err(ref err) => error_atom(err),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn abi_str_ext_entrypoints_cover_null_ok_err_and_rc_zero() {
        let mut ctx = RtContext::default();
        let ctx_p: *mut RtContext = &mut ctx;
        let null: *mut RtContext = std::ptr::null_mut();
        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        let unit = Word::unit();

        // SAFETY: `ctx_p` is an exclusive valid `RtContext` pointer and `null` tests the null guard.
        unsafe {
            assert_eq!(zed_rt_str_codepoints(null, unit), tm);
            assert_eq!(zed_rt_str_split_sep(null, unit, unit), tm);
            assert_eq!(zed_rt_str_join(null, unit, unit), tm);
            assert_eq!(zed_rt_str_lower(null, unit), tm);
            assert_eq!(zed_rt_str_upper(null, unit), tm);
            assert_eq!(zed_rt_str_trim(null, unit), tm);

            assert_eq!(zed_rt_str_codepoints(ctx_p, unit), tm);
            assert_eq!(zed_rt_str_split_sep(ctx_p, unit, unit), tm);
            assert_eq!(zed_rt_str_join(ctx_p, unit, unit), tm);
            assert_eq!(zed_rt_str_lower(ctx_p, unit), tm);
            assert_eq!(zed_rt_str_upper(ctx_p, unit), tm);
            assert_eq!(zed_rt_str_trim(ctx_p, unit), tm);

            if let (Ok(s), Ok(sep)) = (
                ctx.heap.alloc_rope_str("  Ab,Cd  "),
                ctx.heap.alloc_rope_str(","),
            ) {
                let cp = zed_rt_str_codepoints(ctx_p, s);
                assert!(ctx.heap.pvec_to_vec(cp).is_ok_and(|v| v.len() == 9));
                let _ = ctx.heap.dec_rc(cp);

                let lo = zed_rt_str_lower(ctx_p, s);
                assert_eq!(ctx.heap.rope_to_string(lo), Ok("  ab,cd  ".to_owned()));
                let _ = ctx.heap.dec_rc(lo);

                let up = zed_rt_str_upper(ctx_p, s);
                assert_eq!(ctx.heap.rope_to_string(up), Ok("  AB,CD  ".to_owned()));
                let _ = ctx.heap.dec_rc(up);

                let tr = zed_rt_str_trim(ctx_p, s);
                assert_eq!(ctx.heap.rope_to_string(tr), Ok("Ab,Cd".to_owned()));
                let sp = zed_rt_str_split_sep(ctx_p, tr, sep);
                assert!(ctx.heap.pvec_to_vec(sp).is_ok_and(|v| v.len() == 2));
                let jn = zed_rt_str_join(ctx_p, sp, sep);
                assert_eq!(ctx.heap.rope_to_string(jn), Ok("Ab,Cd".to_owned()));
                let _ = ctx.heap.dec_rc(jn);
                assert!(ctx.heap.rope_join(sp, sep).is_ok_and(|w| {
                    let _ = ctx.heap.dec_rc(w);
                    true
                }));
                let _ = ctx.heap.dec_rc(sp);
                let _ = ctx.heap.dec_rc(tr);

                assert!(ctx.heap.rope_codepoints(s).is_ok_and(|w| {
                    let _ = ctx.heap.dec_rc(w);
                    true
                }));
                assert!(ctx.heap.rope_split(s, sep).is_ok_and(|w| {
                    let _ = ctx.heap.dec_rc(w);
                    true
                }));
                assert!(ctx.heap.rope_lower(s).is_ok_and(|w| {
                    let _ = ctx.heap.dec_rc(w);
                    true
                }));
                assert!(ctx.heap.rope_upper(s).is_ok_and(|w| {
                    let _ = ctx.heap.dec_rc(w);
                    true
                }));
                assert!(ctx.heap.rope_trim(s).is_ok_and(|w| {
                    let _ = ctx.heap.dec_rc(w);
                    true
                }));

                let _ = ctx.heap.dec_rc(s);
                let _ = ctx.heap.dec_rc(sep);
            }
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
