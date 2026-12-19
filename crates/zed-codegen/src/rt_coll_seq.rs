//! C-ABI runtime shims for `R3-01` zero-copy `Bytes` slices and exact integer
//! `Range` values over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::Int;
use zed_rt::{ObjTag, RANGE_FLAG_INCLUSIVE, RANGE_FLAG_OPEN, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_arith::{int_to_word_with_atom, word_to_int};
use crate::rt_coll::{clamp_slice_words, or_rt_err, propagate_borrowed_atoms, rt_err_atom};
use crate::rt_shims::{atoms_ref, ctx_mut, slice_from_raw, user_atom_id_of};

/// Allocates a `Bytes` slice from borrowed byte-integer words `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Bytes constructor")]
pub(crate) unsafe extern "C" fn zed_jit_bytes_make_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and `(ptr, len)` live words.
    unsafe {
        let (Some(c), tbl, Some(items)) =
            (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, items) {
            return merged;
        }
        const INLINE_BYTES_CAP: usize = 64;
        if items.len() <= INLINE_BYTES_CAP {
            let mut buf = [0u8; INLINE_BYTES_CAP];
            for (dst, &w) in buf.iter_mut().zip(items.iter()) {
                let Some(byte) = w.as_int().and_then(|k| u8::try_from(k).ok()).or_else(|| {
                    word_to_int(c, w)?
                        .to_i64()
                        .and_then(|k| u8::try_from(k).ok())
                }) else {
                    return Word::atom(tbl.invalid);
                };
                *dst = byte;
            }
            return or_rt_err(tbl, c.heap.alloc_bytes(&buf[..items.len()]));
        }
        let mut buf = Vec::with_capacity(items.len());
        for &w in items {
            let Some(byte) = w.as_int().and_then(|k| u8::try_from(k).ok()).or_else(|| {
                word_to_int(c, w)?
                    .to_i64()
                    .and_then(|k| u8::try_from(k).ok())
            }) else {
                return Word::atom(tbl.invalid);
            };
            buf.push(byte);
        }
        or_rt_err(tbl, c.heap.alloc_bytes(&buf))
    }
}

/// Indexes a borrowed `Bytes` value, returning `Word::int(0..=255)` or `#outOfBounds`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Bytes indexing")]
pub(crate) unsafe extern "C" fn zed_jit_bytes_get(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    bt: u64,
    bp: u64,
    it: u64,
    ip: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `bs`/`idx_w`.
    unsafe {
        let bs = Word::from_raw_parts(bt, bp);
        let idx_w = Word::from_raw_parts(it, ip);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[bs, idx_w]) {
            return merged;
        }
        if let Err(ref err) = c.heap.bytes_len(bs) {
            return rt_err_atom(tbl, err);
        }
        let Some(idx_int) = word_to_int(c, idx_w) else {
            return Word::atom(tbl.type_mismatch);
        };
        let Some(idx) = idx_int.to_i64().and_then(|n| usize::try_from(n).ok()) else {
            return Word::atom(tbl.out_of_bounds);
        };
        match c.heap.bytes_get(bs, idx) {
            Ok(b) => Word::int(i64::from(b)),
            Err(ref err) => rt_err_atom(tbl, err),
        }
    }
}

/// Zero-copy clamped byte slicing `(bs, start, end) -> Bytes`, borrowing all inputs.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for zero-copy Bytes slice")]
pub(crate) unsafe extern "C" fn zed_jit_bytes_slice_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    bt: u64,
    bp: u64,
    st: u64,
    sp: u64,
    et: u64,
    ep: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live words in `ctx.heap`.
    unsafe {
        let bs = Word::from_raw_parts(bt, bp);
        let start = Word::from_raw_parts(st, sp);
        let end = Word::from_raw_parts(et, ep);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[bs, start, end]) {
            return merged;
        }
        let len = match c.heap.bytes_len(bs) {
            Ok(n) => n,
            Err(ref err) => return rt_err_atom(tbl, err),
        };
        let Some((lo, hi)) = clamp_slice_words(c, start, end, len) else {
            return Word::atom(tbl.type_mismatch);
        };
        or_rt_err(tbl, c.heap.bytes_slice(bs, lo, hi))
    }
}

/// Concatenates two borrowed `Bytes` values into a new owned `Bytes` slice.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Bytes concatenation")]
pub(crate) unsafe extern "C" fn zed_jit_bytes_concat_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
    bt: u64,
    bp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `a`/`b`.
    unsafe {
        let a = Word::from_raw_parts(at, ap);
        let b = Word::from_raw_parts(bt, bp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[a, b]) {
            return merged;
        }
        or_rt_err(tbl, c.heap.bytes_concat(a, b))
    }
}

/// Allocates a finite integer range `start..<end` or `start..=end` from borrowed words.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for finite Range constructor"
)]
pub(crate) unsafe extern "C" fn zed_jit_range_make_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    et: u64,
    ep: u64,
    inclusive: u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `start`/`end`.
    unsafe {
        let start = Word::from_raw_parts(st, sp);
        let end = Word::from_raw_parts(et, ep);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[start, end]) {
            return merged;
        }
        let (Some(si), Some(ei)) = (word_to_int(c, start), word_to_int(c, end)) else {
            return Word::atom(tbl.type_mismatch);
        };
        let (Some(s), Some(e)) = (si.to_i64(), ei.to_i64()) else {
            return Word::atom(tbl.int_overflow);
        };
        or_rt_err(tbl, c.heap.alloc_range(s, e, 1, inclusive != 0))
    }
}

/// Allocates an open-ended integer range `start..` from a borrowed start word.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for open Range constructor")]
pub(crate) unsafe extern "C" fn zed_jit_range_make_open_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `start`.
    unsafe {
        let start = Word::from_raw_parts(st, sp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, start).is_some() {
            let _ = c.heap.inc_rc(start);
            return start;
        }
        let Some(si) = word_to_int(c, start) else {
            return Word::atom(tbl.type_mismatch);
        };
        let Some(s) = si.to_i64() else {
            return Word::atom(tbl.int_overflow);
        };
        or_rt_err(tbl, c.heap.alloc_range_open(s, 1))
    }
}

/// Ordinal lookup `range[idx]` matching `zed_kernel::eval_range_get`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Range indexing")]
pub(crate) unsafe extern "C" fn zed_jit_range_get(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    rt: u64,
    rp: u64,
    it: u64,
    ip: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `rng`/`idx_w`.
    unsafe {
        let rng = Word::from_raw_parts(rt, rp);
        let idx_w = Word::from_raw_parts(it, ip);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(idx_i64) = idx_w.as_int()
            && let Ok(body) = c.heap.range_body(rng)
        {
            if idx_i64 < 0 {
                return Word::atom(tbl.out_of_bounds);
            }
            if body.step == 1 && (body.flags & zed_rt::RANGE_FLAG_OPEN) == 0 {
                let inc = (body.flags & zed_rt::RANGE_FLAG_INCLUSIVE) != 0;
                let span = i128::from(body.end) - i128::from(body.start) + i128::from(inc);
                if span <= 0 || i128::from(idx_i64) >= span {
                    return Word::atom(tbl.out_of_bounds);
                }
                let out_val = i128::from(body.start) + i128::from(idx_i64);
                if let Ok(v64) = i64::try_from(out_val) {
                    return Word::int(v64);
                }
            }
        }
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[rng, idx_w]) {
            return merged;
        }
        let body = match c.heap.range_body(rng) {
            Ok(b) => b,
            Err(ref err) => return rt_err_atom(tbl, err),
        };
        let Some(i) = word_to_int(c, idx_w) else {
            return Word::atom(tbl.type_mismatch);
        };
        if i.is_negative() {
            return Word::atom(tbl.out_of_bounds);
        }
        if let Ok(Some(len)) = c.heap.range_len(rng)
            && i >= Int::from(len)
        {
            return Word::atom(tbl.out_of_bounds);
        }
        let out_i = Int::from(body.start).add(&i.mul(&Int::from(body.step)));
        int_to_word_with_atom(c, &out_i, tbl.alloc_failed)
    }
}

/// Membership test `val in range` matching `zed_kernel::IntRange::contains_int`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Range membership")]
pub(crate) unsafe extern "C" fn zed_jit_range_contains(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    rt: u64,
    rp: u64,
    vt: u64,
    vp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `rng`/`val`.
    unsafe {
        let rng = Word::from_raw_parts(rt, rp);
        let val = Word::from_raw_parts(vt, vp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[rng, val]) {
            return merged;
        }
        if matches!(c.heap.header(rng), Ok(h) if h.tag == ObjTag::IntervalSet) {
            let Some(v) = word_to_int(c, val) else {
                return Word::atom(tbl.type_mismatch);
            };
            let ok = v
                .to_i64()
                .is_some_and(|x| c.heap.interval_set_contains_ct(rng, x).unwrap_or(false));
            return Word::bool(ok);
        }
        let body = match c.heap.range_body(rng) {
            Ok(b) => b,
            Err(ref err) => return rt_err_atom(tbl, err),
        };
        let Some(v) = word_to_int(c, val) else {
            return Word::atom(tbl.type_mismatch);
        };
        if body.step == 1 {
            let start = Int::from(body.start);
            if v < start {
                return Word::bool(false);
            }
            if (body.flags & RANGE_FLAG_OPEN) != 0 {
                return Word::bool(true);
            }
            let end = Int::from(body.end);
            let ok = if (body.flags & RANGE_FLAG_INCLUSIVE) != 0 {
                v <= end
            } else {
                v < end
            };
            return Word::bool(ok);
        }
        let Some(v_i64) = v.to_i64() else {
            if (body.flags & RANGE_FLAG_OPEN) == 0 {
                return Word::bool(false);
            }
            let delta = v.sub(&Int::from(body.start));
            let in_dir =
                (body.step > 0 && !delta.is_negative()) || (body.step < 0 && !delta.is_positive());
            let aligned = delta
                .mod_floor(&Int::from(body.step))
                .is_ok_and(|r| r == Int::zero());
            return Word::bool(in_dir && aligned);
        };
        Word::bool(c.heap.range_contains(rng, v_i64).unwrap_or(false))
    }
}

/// Clamped ordinal range slicing matching `zed_kernel::eval_range_slice` (half-open).
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Range slicing")]
pub(crate) unsafe extern "C" fn zed_jit_range_slice_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    rt: u64,
    rp: u64,
    st: u64,
    sp: u64,
    et: u64,
    ep: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `rng`/`start`/`end`.
    unsafe {
        let rng = Word::from_raw_parts(rt, rp);
        let start = Word::from_raw_parts(st, sp);
        let end = Word::from_raw_parts(et, ep);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[rng, start, end]) {
            return merged;
        }
        let body = match c.heap.range_body(rng) {
            Ok(b) => b,
            Err(ref err) => return rt_err_atom(tbl, err),
        };
        let (Some(s), Some(e)) = (word_to_int(c, start), word_to_int(c, end)) else {
            return Word::atom(tbl.type_mismatch);
        };
        let zero = Int::zero();
        let mut lo = if s < zero { zero } else { s };
        let mut hi = if e < lo { lo.clone() } else { e };
        if let Ok(Some(len_u)) = c.heap.range_len(rng) {
            let len_i = Int::from(len_u);
            if lo > len_i {
                lo = len_i.clone();
            }
            if hi > len_i {
                hi = len_i;
            }
        }
        let r_start = Int::from(body.start);
        let step = Int::from(body.step);
        let Some(ns) = r_start.add(&lo.mul(&step)).to_i64() else {
            return Word::atom(tbl.int_overflow);
        };
        if let Some(ne) = r_start.add(&hi.mul(&step)).to_i64() {
            return or_rt_err(tbl, c.heap.alloc_range(ns, ne, body.step, false));
        }
        if lo < hi
            && let Some(last) = r_start.add(&hi.sub(&Int::from(1i64)).mul(&step)).to_i64()
        {
            return or_rt_err(tbl, c.heap.alloc_range(ns, last, body.step, true));
        }
        Word::atom(tbl.int_overflow)
    }
}

/// Allocates an empty (`len = 0`) array of `kind` (`0` = `FlatI64`, `1` = `FlatF64`,
/// `2` = boxed `Array`) with budget-clamped capacity `max(0, cap)`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for preallocated array constructor"
)]
pub(crate) unsafe extern "C" fn zed_jit_array_with_capacity_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    kind: i64,
    cap: i64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and `atoms`.
    unsafe {
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let req = usize::try_from(cap).unwrap_or(0);
        let k = u8::try_from(kind).unwrap_or(zed_rt::ARRAY_PREALLOC_BOXED);
        or_rt_err(tbl, c.heap.alloc_array_with_capacity(k, req))
    }
}

#[cfg(test)]
mod o10_prealloc_tests {
    use super::*;
    use zed_rt::{ARRAY_PREALLOC_BOXED, ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag};

    #[test]
    #[expect(
        unsafe_code,
        reason = "exercises C-ABI zed_jit_array_with_capacity_owned shim"
    )]
    fn jit_array_with_capacity_owned_handles_null_neg_and_all_kinds() {
        let atoms = AtomTable::default();
        let atoms_ptr = &raw const atoms;
        // SAFETY: Null ctx is guarded inside `zed_jit_array_with_capacity_owned`.
        let null_w =
            unsafe { zed_jit_array_with_capacity_owned(std::ptr::null_mut(), atoms_ptr, 1, 8) };
        assert_eq!(null_w, Word::atom(builtin_atom::TYPE_MISMATCH));

        let mut ctx = RtContext::new(256);
        let ctx_ptr = &raw mut ctx;
        // SAFETY: `ctx_ptr` and `atoms_ptr` are valid.
        unsafe {
            let neg = zed_jit_array_with_capacity_owned(ctx_ptr, atoms_ptr, 0, -3);
            assert_eq!(
                ctx.heap.header(neg).map(|h| (h.tag, h.cap)),
                Ok((ObjTag::FlatI64, 0))
            );
            let _ = ctx.heap.dec_rc(neg);

            for (k, tag) in [
                (i64::from(ARRAY_PREALLOC_FLAT_I64), ObjTag::FlatI64),
                (i64::from(ARRAY_PREALLOC_FLAT_F64), ObjTag::FlatF64),
                (i64::from(ARRAY_PREALLOC_BOXED), ObjTag::Array),
            ] {
                let w = zed_jit_array_with_capacity_owned(ctx_ptr, atoms_ptr, k, 6);
                assert_eq!(
                    ctx.heap.header(w).map(|h| (h.tag, h.len, h.cap)),
                    Ok((tag, 0, 6))
                );
                let _ = ctx.heap.dec_rc(w);
            }
        }
        assert_eq!(ctx.heap.stats().live_objects, 0);
    }
}
