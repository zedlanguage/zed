//! C-ABI UTF-8 Unicode UAX #15 normalization entry points (`s::nfc`, `s::nfd`,
//! `s::nfkc`, `s::nfkd`) with `O(1)` zero-copy ASCII fast path (`inc_rc_inner(word)`).

#![expect(
    unsafe_code,
    reason = "C-ABI extern functions for zed-rt string normalization"
)]

use std::borrow::Cow;

use crate::abi::{ctx_mut, error_atom};
use crate::heap::{RtError, RtHeap};
use crate::stack::RtContext;
use crate::unicode_norm::{NormForm, normalize_str};
use crate::word::{Word, builtin_atom};

impl RtHeap {
    /// Normalizes a UTF-8 rope `word` into Unicode UAX #15 `form`, returning an owned
    /// handle with an `O(1)` zero-copy ASCII fast path.
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, `word` must point to a live object owned by `self`.
    pub unsafe fn rope_normalize(&mut self, word: Word, form: NormForm) -> Result<Word, RtError> {
        self.rope_normalize_inner(word, form)
    }

    pub(crate) fn rope_normalize_inner(
        &mut self,
        word: Word,
        form: NormForm,
    ) -> Result<Word, RtError> {
        let byte_len = self.rope_byte_len_inner(word)?;
        let char_len = self.rope_char_len_inner(word)?;
        // UTF-8 invariant: `byte_len == char_len` iff every scalar is ASCII (`<= 0x7F`),
        // which is already normalized under NFC, NFD, NFKC, and NFKD in O(1) with zero allocs.
        if byte_len == char_len {
            self.inc_rc_inner(word)?;
            return Ok(word);
        }
        let text = self.rope_to_string_inner(word)?;
        match normalize_str(&text, form) {
            Cow::Borrowed(_) => {
                self.inc_rc_inner(word)?;
                Ok(word)
            }
            Cow::Owned(norm) => self.alloc_rope_str(&norm),
        }
    }
}

fn normalize_rope_word(ctx: *mut RtContext, word: Word, form: NormForm) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.rope_normalize_inner(word, form) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the Unicode UAX #15 NFC normalization of UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_nfc(ctx: *mut RtContext, word: Word) -> Word {
    normalize_rope_word(ctx, word, NormForm::Nfc)
}

/// Returns the Unicode UAX #15 NFD normalization of UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_nfd(ctx: *mut RtContext, word: Word) -> Word {
    normalize_rope_word(ctx, word, NormForm::Nfd)
}

/// Returns the Unicode UAX #15 NFKC normalization of UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_nfkc(ctx: *mut RtContext, word: Word) -> Word {
    normalize_rope_word(ctx, word, NormForm::Nfkc)
}

/// Returns the Unicode UAX #15 NFKD normalization of UTF-8 rope `word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `word` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_str_nfkd(ctx: *mut RtContext, word: Word) -> Word {
    normalize_rope_word(ctx, word, NormForm::Nfkd)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{zed_rt_ctx_free_checked, zed_rt_ctx_new, zed_rt_dec_rc, zed_rt_str_new};

    #[test]
    fn abi_str_norm_null_mismatch_ascii_and_unicode() {
        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        let unit = Word::unit();
        // SAFETY: Null context returns TYPE_MISMATCH fail-closed.
        unsafe {
            assert_eq!(zed_rt_str_nfc(std::ptr::null_mut(), unit), tm);
            assert_eq!(zed_rt_str_nfd(std::ptr::null_mut(), unit), tm);
            assert_eq!(zed_rt_str_nfkc(std::ptr::null_mut(), unit), tm);
            assert_eq!(zed_rt_str_nfkd(std::ptr::null_mut(), unit), tm);
        }
        // SAFETY: Context allocated and freed cleanly within this test.
        unsafe {
            let ctx = zed_rt_ctx_new(0);
            assert_eq!(zed_rt_str_nfc(ctx, unit), tm);

            let ascii = b"hello-ascii-long-string-exceeding-small-inline";
            let w_ascii = zed_rt_str_new(ctx, ascii.as_ptr(), ascii.len());
            let before_allocs = (*ctx).heap.stats().total_allocs;
            let w_ascii_nfc = zed_rt_str_nfc(ctx, w_ascii);
            assert_eq!(w_ascii_nfc, w_ascii);
            assert_eq!((*ctx).heap.stats().total_allocs, before_allocs);
            let w_ascii_pub = (*ctx).heap.rope_normalize(w_ascii, NormForm::Nfd);
            assert_eq!(w_ascii_pub, Ok(w_ascii));
            zed_rt_dec_rc(ctx, w_ascii_pub.unwrap_or(unit));
            zed_rt_dec_rc(ctx, w_ascii_nfc);
            zed_rt_dec_rc(ctx, w_ascii);

            let src = "cafe\u{0301} \u{FB01}le \u{D55C}".as_bytes();
            let w_src = zed_rt_str_new(ctx, src.as_ptr(), src.len());
            let w_nfc = zed_rt_str_nfc(ctx, w_src);
            let w_nfd = zed_rt_str_nfd(ctx, w_src);
            let w_nfkc = zed_rt_str_nfkc(ctx, w_src);
            let w_nfkd = zed_rt_str_nfkd(ctx, w_src);
            let c = &*ctx;
            assert_eq!(
                c.heap.rope_to_string_inner(w_nfc).ok().as_deref(),
                Some("caf\u{00E9} \u{FB01}le \u{D55C}")
            );
            assert_eq!(
                c.heap.rope_to_string_inner(w_nfd).ok().as_deref(),
                Some("cafe\u{0301} \u{FB01}le \u{1112}\u{1161}\u{11AB}")
            );
            assert_eq!(
                c.heap.rope_to_string_inner(w_nfkc).ok().as_deref(),
                Some("caf\u{00E9} file \u{D55C}")
            );
            assert_eq!(
                c.heap.rope_to_string_inner(w_nfkd).ok().as_deref(),
                Some("cafe\u{0301} file \u{1112}\u{1161}\u{11AB}")
            );
            zed_rt_dec_rc(ctx, w_nfc);
            zed_rt_dec_rc(ctx, w_nfd);
            zed_rt_dec_rc(ctx, w_nfkc);
            zed_rt_dec_rc(ctx, w_nfkd);
            // Already-normalized non-ASCII UTF-8 hits Cow::Borrowed zero-alloc fast path.
            let pre_nfc = "caf\u{00E9} \u{D55C} already-normalized-heap-rope".as_bytes();
            let w_pre = zed_rt_str_new(ctx, pre_nfc.as_ptr(), pre_nfc.len());
            let allocs_before = (*ctx).heap.stats().total_allocs;
            let w_pre_nfc = zed_rt_str_nfc(ctx, w_pre);
            assert_eq!(w_pre_nfc, w_pre);
            assert_eq!((*ctx).heap.stats().total_allocs, allocs_before);
            let w_pre_nfkc = zed_rt_str_nfkc(ctx, w_pre);
            assert_eq!(w_pre_nfkc, w_pre);
            zed_rt_dec_rc(ctx, w_pre_nfkc);
            zed_rt_dec_rc(ctx, w_pre_nfc);
            zed_rt_dec_rc(ctx, w_pre);
            zed_rt_dec_rc(ctx, w_src);
            assert_eq!(zed_rt_ctx_free_checked(ctx), 0);
        }
    }
}
