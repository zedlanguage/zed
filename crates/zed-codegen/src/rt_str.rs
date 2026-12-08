//! C-ABI runtime shims for `R9-04/string-char-primitives` (`from_codepoint`,
//! `char_at`, `slice`, `byte_at`, `len`, `byte_len`, `bytes`, `str_from_bytes`)
//! over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::Int;
use zed_rt::{RtContext, RtError, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_arith::word_to_int;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms, rt_err_atom};
use crate::rt_shims::{atoms_ref, ctx_mut};

/// Allocates a single-codepoint `Utf8String` rope from a borrowed scalar int word.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrFromCodepoint")]
pub(crate) unsafe extern "C" fn zed_jit_str_from_codepoint_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `cp_w`.
    unsafe {
        let cp_w = Word::from_raw_parts(ct, cp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[cp_w]) {
            return merged;
        }
        let Some(cp_int) = word_to_int(c, cp_w) else {
            return Word::atom(tbl.type_mismatch);
        };
        let Some(raw) = cp_int.to_i64().and_then(|n| u32::try_from(n).ok()) else {
            return Word::atom(tbl.invalid);
        };
        if char::from_u32(raw).is_none() {
            return Word::atom(tbl.invalid);
        }
        or_rt_err(tbl, c.heap.alloc_rope_from_codepoint(raw))
    }
}

/// Returns the 1-codepoint `Utf8String` at `idx_w` or `#outOfBounds`, borrowing inputs.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrCharAt")]
pub(crate) unsafe extern "C" fn zed_jit_str_char_at_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    it: u64,
    ip: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`/`idx_w`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let idx_w = Word::from_raw_parts(it, ip);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s, idx_w]) {
            return merged;
        }
        if let Err(ref err) = c.heap.rope_char_len(s) {
            return rt_err_atom(tbl, err);
        }
        let Some(idx_int) = word_to_int(c, idx_w) else {
            return Word::atom(tbl.type_mismatch);
        };
        let Some(pos) = idx_int.to_i64().and_then(|n| u64::try_from(n).ok()) else {
            return Word::atom(tbl.out_of_bounds);
        };
        match c.heap.rope_char_at(s, pos) {
            Ok(ch) => or_rt_err(tbl, c.heap.alloc_rope_from_codepoint(ch as u32)),
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

#[expect(unsafe_code, reason = "decoding clamped u64 slice bounds from Words")]
unsafe fn clamp_char_slice_words(
    c: &RtContext,
    start: Word,
    end: Word,
    total: u64,
) -> Option<(u64, u64)> {
    // SAFETY: Caller guarantees `start` and `end` are live words in `c.heap`.
    let (s, e) = unsafe { (word_to_int(c, start)?, word_to_int(c, end)?) };
    let clamp = |x: &Int| -> u64 {
        if x.is_negative() {
            0
        } else {
            x.to_i64()
                .and_then(|n| u64::try_from(n).ok())
                .map_or(total, |u| u.min(total))
        }
    };
    let lo = clamp(&s);
    let hi = clamp(&e).max(lo);
    Some((lo, hi))
}

/// Clamped `O(log N)` codepoint-indexed rope slice `(s, start, end) -> Utf8String`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrSlice")]
pub(crate) unsafe extern "C" fn zed_jit_str_slice_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    lot: u64,
    lop: u64,
    hit: u64,
    hip: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`/`start`/`end`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let start = Word::from_raw_parts(lot, lop);
        let end = Word::from_raw_parts(hit, hip);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s, start, end]) {
            return merged;
        }
        let total = match c.heap.rope_char_len(s) {
            Ok(n) => n,
            Err(ref err) => return rt_err_atom(tbl, err),
        };
        let Some((lo, hi)) = clamp_char_slice_words(c, start, end, total) else {
            return Word::atom(tbl.type_mismatch);
        };
        or_rt_err(tbl, c.heap.rope_slice_chars(s, lo, hi))
    }
}

/// Returns raw UTF-8 byte `0..=255` at `idx_w` or `#outOfBounds`, borrowing inputs.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrByteAt")]
pub(crate) unsafe extern "C" fn zed_jit_str_byte_at(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    it: u64,
    ip: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`/`idx_w`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let idx_w = Word::from_raw_parts(it, ip);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s, idx_w]) {
            return merged;
        }
        if let Err(ref err) = c.heap.rope_byte_len(s) {
            return rt_err_atom(tbl, err);
        }
        let Some(idx_int) = word_to_int(c, idx_w) else {
            return Word::atom(tbl.type_mismatch);
        };
        let Some(pos) = idx_int.to_i64().and_then(|n| u64::try_from(n).ok()) else {
            return Word::atom(tbl.out_of_bounds);
        };
        match c.heap.rope_byte_at(s, pos) {
            Ok(b) => Word::int(i64::from(b)),
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

/// Returns Unicode scalar count of a borrowed `Utf8String` rope in `O(1)`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrLen")]
pub(crate) unsafe extern "C" fn zed_jit_str_len(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s]) {
            return merged;
        }
        match c.heap.rope_char_len(s) {
            Ok(n) => Word::int(i64::try_from(n).unwrap_or(i64::MAX)),
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

/// Returns UTF-8 byte count of a borrowed `Utf8String` rope in `O(1)`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrByteLen")]
pub(crate) unsafe extern "C" fn zed_jit_str_byte_len(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s]) {
            return merged;
        }
        match c.heap.rope_byte_len(s) {
            Ok(n) => Word::int(i64::try_from(n).unwrap_or(i64::MAX)),
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

/// Materializes UTF-8 bytes of a borrowed `Utf8String` rope into a `Bytes` value.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrBytes")]
pub(crate) unsafe extern "C" fn zed_jit_str_bytes_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s]) {
            return merged;
        }
        or_rt_err(tbl, c.heap.rope_to_bytes(s))
    }
}

/// Validates a borrowed `Bytes` value as strict UTF-8, returning `Utf8String` or `#badEncoding`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrFromBytes")]
pub(crate) unsafe extern "C" fn zed_jit_str_from_bytes_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    bt: u64,
    bp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `bs`.
    unsafe {
        let bs = Word::from_raw_parts(bt, bp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[bs]) {
            return merged;
        }
        match c.heap.bytes_to_rope(bs) {
            Ok(w) => w,
            Err(RtError::InvalidUtf8 { .. }) => Word::atom(tbl.bad_encoding),
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_rt::DEFAULT_STACK_LIMIT;

    fn test_atoms() -> AtomTable {
        AtomTable {
            bad_encoding: 555,
            not_finite: 556,
            out_of_bounds: 556,
            invalid: 557,
            type_mismatch: 558,
            ..AtomTable::default()
        }
    }

    #[test]
    #[expect(unsafe_code, reason = "direct unit tests of C-ABI string shims")]
    fn rt_str_shims_cover_null_ctx_and_codepoint() -> Result<(), RtError> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (c, at) = (&raw mut ctx, test_atoms());
        let a: *const AtomTable = &raw const at;
        let null_c: *mut RtContext = std::ptr::null_mut();
        let (err_w, tm) = (Word::atom(777), Word::atom(builtin_atom::TYPE_MISMATCH));
        let (et, ep) = (err_w.tag(), err_w.payload());
        let (bt, bp) = (Word::bool(true).tag(), Word::bool(true).payload());
        let (nt, np) = (Word::int(-1).tag(), Word::int(-1).payload());
        // SAFETY: Direct unit test calls on C-ABI shims with valid & null contexts.
        unsafe {
            assert_eq!(zed_jit_str_from_codepoint_owned(null_c, a, 0, 0), tm);
            assert_eq!(zed_jit_str_char_at_owned(null_c, a, 0, 0, 0, 0), tm);
            assert_eq!(zed_jit_str_slice_owned(null_c, a, 0, 0, 0, 0, 0, 0), tm);
            assert_eq!(zed_jit_str_byte_at(null_c, a, 0, 0, 0, 0), tm);
            assert_eq!(zed_jit_str_len(null_c, a, 0, 0), tm);
            assert_eq!(zed_jit_str_byte_len(null_c, a, 0, 0), tm);
            assert_eq!(zed_jit_str_bytes_owned(null_c, a, 0, 0), tm);
            assert_eq!(zed_jit_str_from_bytes_owned(null_c, a, 0, 0), tm);

            assert_eq!(zed_jit_str_from_codepoint_owned(c, a, et, ep), err_w);
            assert_eq!(
                zed_jit_str_from_codepoint_owned(c, a, bt, bp),
                Word::atom(558)
            );
            assert_eq!(
                zed_jit_str_from_codepoint_owned(c, a, nt, np),
                Word::atom(557)
            );
            let sur = Word::int(0xD800);
            assert_eq!(
                zed_jit_str_from_codepoint_owned(c, a, sur.tag(), sur.payload()),
                Word::atom(557)
            );
            let ok = Word::int(0x1F680);
            let rocket = zed_jit_str_from_codepoint_owned(c, a, ok.tag(), ok.payload());
            assert_eq!((*c).heap.rope_to_string(rocket)?, "🚀");
            (*c).heap.dec_rc(rocket)?;
            assert_eq!((*c).heap.live_objects(), 0);
        }
        Ok(())
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "direct unit tests of C-ABI char_at and slice shims"
    )]
    fn rt_str_shims_cover_char_at_and_slice() -> Result<(), RtError> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (c, at) = (&raw mut ctx, test_atoms());
        let a: *const AtomTable = &raw const at;
        let err_w = Word::atom(777);
        let (et, ep) = (err_w.tag(), err_w.payload());
        let (bt, bp) = (Word::bool(true).tag(), Word::bool(true).payload());
        let (nt, np) = (Word::int(-1).tag(), Word::int(-1).payload());
        let (i1t, i1p) = (Word::int(1).tag(), Word::int(1).payload());
        let (i9t, i9p) = (Word::int(9).tag(), Word::int(9).payload());
        // SAFETY: Direct unit test calls on C-ABI shims with valid context.
        unsafe {
            let s = (*c).heap.alloc_rope_str("aé中🚀")?;
            let (st, sp) = (s.tag(), s.payload());
            assert_eq!(zed_jit_str_char_at_owned(c, a, st, sp, et, ep), err_w);
            assert_eq!(
                zed_jit_str_char_at_owned(c, a, bt, bp, i1t, i1p),
                Word::atom(558)
            );
            assert_eq!(
                zed_jit_str_char_at_owned(c, a, st, sp, bt, bp),
                Word::atom(558)
            );
            assert_eq!(
                zed_jit_str_char_at_owned(c, a, st, sp, nt, np),
                Word::atom(556)
            );
            assert_eq!(
                zed_jit_str_char_at_owned(c, a, st, sp, i9t, i9p),
                Word::atom(556)
            );
            let ch = zed_jit_str_char_at_owned(c, a, st, sp, i1t, i1p);
            assert_eq!((*c).heap.rope_to_string(ch)?, "é");

            assert_eq!(
                zed_jit_str_slice_owned(c, a, st, sp, et, ep, i1t, i1p),
                err_w
            );
            assert_eq!(
                zed_jit_str_slice_owned(c, a, bt, bp, i1t, i1p, i9t, i9p),
                Word::atom(558)
            );
            assert_eq!(
                zed_jit_str_slice_owned(c, a, st, sp, bt, bp, i9t, i9p),
                Word::atom(558)
            );
            let sl = zed_jit_str_slice_owned(c, a, st, sp, nt, np, i1t, i1p);
            assert_eq!((*c).heap.rope_to_string(sl)?, "a");

            for w in [s, ch, sl] {
                (*c).heap.dec_rc(w)?;
            }
            assert_eq!((*c).heap.live_objects(), 0);
        }
        Ok(())
    }

    #[test]
    #[expect(
        unsafe_code,
        reason = "direct unit tests of C-ABI string byte/len shims"
    )]
    fn rt_str_shims_cover_byte_at_len_and_utf8_bytes_roundtrip() -> Result<(), RtError> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let c: *mut RtContext = &raw mut ctx;
        let at = AtomTable {
            bad_encoding: 555,
            not_finite: 556,
            out_of_bounds: 556,
            invalid: 557,
            type_mismatch: 558,
            ..AtomTable::default()
        };
        let a: *const AtomTable = &raw const at;
        let err_w = Word::atom(777);
        let parts = |w: Word| (w.tag(), w.payload());
        let (et, ep) = parts(err_w);
        let (bt_bool, bp_bool) = parts(Word::bool(true));
        let (neg_t, neg_p) = parts(Word::int(-1));
        let (i1t, i1p) = parts(Word::int(1));
        let (i99t, i99p) = parts(Word::int(99));

        // SAFETY: Direct unit test calls on C-ABI shims with valid `RtContext`.
        unsafe {
            let s = (*c).heap.alloc_rope_str("aé中🚀")?;
            let (st, sp) = parts(s);
            assert_eq!(zed_jit_str_byte_at(c, a, st, sp, et, ep), err_w);
            assert_eq!(
                zed_jit_str_byte_at(c, a, bt_bool, bp_bool, i1t, i1p),
                Word::atom(558)
            );
            assert_eq!(
                zed_jit_str_byte_at(c, a, st, sp, bt_bool, bp_bool),
                Word::atom(558)
            );
            assert_eq!(
                zed_jit_str_byte_at(c, a, st, sp, neg_t, neg_p),
                Word::atom(556)
            );
            assert_eq!(zed_jit_str_byte_at(c, a, st, sp, i1t, i1p), Word::int(0xC3));
            assert_eq!(
                zed_jit_str_byte_at(c, a, st, sp, i99t, i99p),
                Word::atom(556)
            );

            assert_eq!(zed_jit_str_len(c, a, et, ep), err_w);
            assert_eq!(zed_jit_str_len(c, a, bt_bool, bp_bool), Word::atom(558));
            assert_eq!(zed_jit_str_len(c, a, st, sp), Word::int(4));
            assert_eq!(zed_jit_str_byte_len(c, a, et, ep), err_w);
            assert_eq!(
                zed_jit_str_byte_len(c, a, bt_bool, bp_bool),
                Word::atom(558)
            );
            assert_eq!(zed_jit_str_byte_len(c, a, st, sp), Word::int(10));

            assert_eq!(zed_jit_str_bytes_owned(c, a, et, ep), err_w);
            let bs = zed_jit_str_bytes_owned(c, a, st, sp);
            let (bst, bsp) = parts(bs);
            assert_eq!(zed_jit_str_from_bytes_owned(c, a, et, ep), err_w);
            assert_eq!(
                zed_jit_str_from_bytes_owned(c, a, bt_bool, bp_bool),
                Word::atom(558)
            );
            let rt = zed_jit_str_from_bytes_owned(c, a, bst, bsp);
            assert_eq!((*c).heap.rope_to_string(rt)?, "aé中🚀");
            let bad = (*c).heap.alloc_bytes(&[0xFF, 0xFE])?;
            let (badt, badp) = parts(bad);
            assert_eq!(
                zed_jit_str_from_bytes_owned(c, a, badt, badp),
                Word::atom(555)
            );

            for w in [s, bs, rt, bad] {
                (*c).heap.dec_rc(w)?;
            }
            assert_eq!((*c).heap.live_objects(), 0);
        }
        Ok(())
    }
}
