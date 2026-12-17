//! C-ABI runtime shims for `R9-04c` numeric/string casts (`A1`: `int(x)`,
//! `f64(x)`, `f32(x)`, `Utf8String(x)`) and string views/methods (`A4`:
//! `s::codepoints`, `s.split`, `s.lower`, `s.upper`, `s.trim`) over
//! [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::{
    CanonF32, f64_to_int_trunc, format_f32_canonical, format_f64_canonical, int_to_f32_round,
    int_to_f64_round, parse_f64_str, parse_int_str, rat_to_f32_round, rat_to_f64_round,
    rat_to_int_trunc,
};
use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_arith::{int_to_word_with_atom, word_to_int, word_to_rat};
use crate::rt_cmp::is_rope;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_shims::{atoms_ref, ctx_mut};

/// Converts a borrowed `int | f64 | f32 | rat` [`Word`] to `int | #notFinite`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for CastToInt")]
pub(crate) unsafe extern "C" fn zed_jit_cast_to_int_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    wt: u64,
    wp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `w`.
    unsafe {
        let w = Word::from_raw_parts(wt, wp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[w]) {
            return merged;
        }
        if let Some(n) = word_to_int(c, w) {
            return int_to_word_with_atom(c, &n, tbl.alloc_failed);
        }
        if let Some(f) = w.as_f64() {
            return match f64_to_int_trunc(f) {
                Some(n) => int_to_word_with_atom(c, &n, tbl.alloc_failed),
                None => Word::atom(tbl.not_finite),
            };
        }
        if let Some(r) = word_to_rat(c, w) {
            return int_to_word_with_atom(c, &rat_to_int_trunc(&r), tbl.alloc_failed);
        }
        if is_rope(c, w) {
            let Ok(text) = c.heap.rope_to_string(w) else {
                return Word::atom(tbl.invalid);
            };
            return match parse_int_str(&text) {
                Some(n) => int_to_word_with_atom(c, &n, tbl.alloc_failed),
                None => Word::atom(tbl.invalid),
            };
        }
        Word::atom(tbl.type_mismatch)
    }
}

/// Converts a borrowed `int | f64 | f32 | rat` [`Word`] to canonical IEEE `f64`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for CastToF64")]
pub(crate) unsafe extern "C" fn zed_jit_cast_to_f64(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    wt: u64,
    wp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `w`.
    unsafe {
        let w = Word::from_raw_parts(wt, wp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[w]) {
            return merged;
        }
        if let Some(f) = w.as_f64() {
            return Word::f64(f);
        }
        if let Some(n) = word_to_int(c, w) {
            return Word::f64(int_to_f64_round(&n));
        }
        if let Some(r) = word_to_rat(c, w) {
            return Word::f64(rat_to_f64_round(&r));
        }
        if is_rope(c, w) {
            let Ok(text) = c.heap.rope_to_string(w) else {
                return Word::atom(tbl.invalid);
            };
            return match parse_f64_str(&text) {
                Some(v) => Word::f64(v),
                None => Word::atom(tbl.invalid),
            };
        }
        Word::atom(tbl.type_mismatch)
    }
}

/// Converts a borrowed `int | f64 | f32 | rat` [`Word`] to canonical IEEE `f32`
/// stored losslessly widened inside `Word::f64`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for CastToF32")]
pub(crate) unsafe extern "C" fn zed_jit_cast_to_f32(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    wt: u64,
    wp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `w`.
    unsafe {
        let w = Word::from_raw_parts(wt, wp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[w]) {
            return merged;
        }
        let raw = if let Some(f) = w.as_f64() {
            f as f32
        } else if let Some(n) = word_to_int(c, w) {
            int_to_f32_round(&n)
        } else if let Some(r) = word_to_rat(c, w) {
            rat_to_f32_round(&r)
        } else {
            return Word::atom(tbl.type_mismatch);
        };
        Word::f64(f64::from(CanonF32::new(raw).get()))
    }
}

/// Converts a borrowed scalar or string [`Word`] into an owned `Utf8String` rope.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for CastToStr/CastF32ToStr")]
pub(crate) unsafe extern "C" fn zed_jit_cast_to_str_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    wt: u64,
    wp: u64,
    is_f32: u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `w`.
    unsafe {
        let w = Word::from_raw_parts(wt, wp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[w]) {
            return merged;
        }
        if is_rope(c, w) {
            let _ = c.heap.inc_rc(w);
            return w;
        }
        let text = if let Some(b) = w.as_bool() {
            if b { "true" } else { "false" }.to_owned()
        } else if let Some(n) = word_to_int(c, w) {
            n.to_string()
        } else if let Some(f) = w.as_f64() {
            if is_f32 != 0 {
                format_f32_canonical(f as f32)
            } else {
                format_f64_canonical(f)
            }
        } else if let Some(r) = word_to_rat(c, w) {
            format!("{}/{}", r.num(), r.den())
        } else {
            return Word::atom(tbl.type_mismatch);
        };
        or_rt_err(tbl, c.heap.alloc_rope_str(&text))
    }
}

/// Materializes Unicode scalar codepoints of a borrowed `Utf8String` into a `PVec`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrCodepoints")]
pub(crate) unsafe extern "C" fn zed_jit_str_codepoints_owned(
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
        or_rt_err(tbl, c.heap.rope_codepoints(s))
    }
}

/// Splits a borrowed `Utf8String` by borrowed separator `sep` into a `PVec` of ropes.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrSplit")]
pub(crate) unsafe extern "C" fn zed_jit_str_split_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    dt: u64,
    dp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `s`/`sep`.
    unsafe {
        let s = Word::from_raw_parts(st, sp);
        let sep = Word::from_raw_parts(dt, dp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[s, sep]) {
            return merged;
        }
        or_rt_err(tbl, c.heap.rope_split(s, sep))
    }
}

/// Joins a borrowed `PVec` of `Utf8String` ropes with borrowed separator `sep` in `O(N)`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrJoin")]
pub(crate) unsafe extern "C" fn zed_jit_str_join_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    at: u64,
    ap: u64,
    dt: u64,
    dp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `arr`/`sep`.
    unsafe {
        let arr = Word::from_raw_parts(at, ap);
        let sep = Word::from_raw_parts(dt, dp);
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[arr, sep]) {
            return merged;
        }
        or_rt_err(tbl, c.heap.rope_join(arr, sep))
    }
}

/// Returns Unicode lowercase rope for borrowed `s`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrLower")]
pub(crate) unsafe extern "C" fn zed_jit_str_lower_owned(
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
        or_rt_err(tbl, c.heap.rope_lower(s))
    }
}

/// Returns Unicode uppercase rope for borrowed `s`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrUpper")]
pub(crate) unsafe extern "C" fn zed_jit_str_upper_owned(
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
        or_rt_err(tbl, c.heap.rope_upper(s))
    }
}

/// Trims leading and trailing Unicode whitespace from borrowed `s`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrTrim")]
pub(crate) unsafe extern "C" fn zed_jit_str_trim_owned(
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
        or_rt_err(tbl, c.heap.rope_trim(s))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_num::{Int, Rat};

    fn test_atoms() -> AtomTable {
        AtomTable {
            not_finite: 777,
            type_mismatch: 666,
            ..AtomTable::default()
        }
    }

    #[test]
    #[expect(unsafe_code, reason = "unit testing C-ABI null-ctx guards")]
    fn cast_and_str_shims_reject_null_ctx() {
        let at = test_atoms();
        let at_p: *const AtomTable = &at;
        let unit = Word::unit();
        let null: *mut RtContext = std::ptr::null_mut();
        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        let (ut, up) = (unit.tag(), unit.payload_bits());
        // SAFETY: `at_p` points to live stack-owned `AtomTable`; `null` tests null guards.
        unsafe {
            assert_eq!(zed_jit_cast_to_int_owned(null, at_p, ut, up), tm);
            assert_eq!(zed_jit_cast_to_f64(null, at_p, ut, up), tm);
            assert_eq!(zed_jit_cast_to_f32(null, at_p, ut, up), tm);
            assert_eq!(zed_jit_cast_to_str_owned(null, at_p, ut, up, 0), tm);
            assert_eq!(zed_jit_str_codepoints_owned(null, at_p, ut, up), tm);
            assert_eq!(zed_jit_str_split_owned(null, at_p, ut, up, ut, up), tm);
            assert_eq!(zed_jit_str_join_owned(null, at_p, ut, up, ut, up), tm);
            assert_eq!(zed_jit_str_lower_owned(null, at_p, ut, up), tm);
            assert_eq!(zed_jit_str_upper_owned(null, at_p, ut, up), tm);
            assert_eq!(zed_jit_str_trim_owned(null, at_p, ut, up), tm);
        }
        for op in [
            zed_zir::PrimOp::StrFromCodepoint,
            zed_zir::PrimOp::StrCodepoints,
            zed_zir::PrimOp::StrLower,
            zed_zir::PrimOp::CastToF32,
        ] {
            assert!(crate::ssa_prim::prim_opcode(op).is_err());
        }
    }

    #[test]
    #[expect(unsafe_code, reason = "unit testing C-ABI cast shims")]
    fn cast_shims_cover_all_carriers_atoms_and_rc_zero() {
        let mut ctx = RtContext::default();
        let at = test_atoms();
        let (at_p, ctx_p): (*const AtomTable, *mut RtContext) = (&at, &mut ctx);
        let (unit, err_a) = (Word::unit(), Word::atom(901));
        // SAFETY: `ctx_p` and `at_p` point to live stack-owned values for the duration of the test.
        unsafe {
            let (i7, f_neg, f_nan) = (Word::int(7), Word::f64(-3.9), Word::f64(f64::NAN));
            let rat_w = Rat::new(Int::from(7), Int::from(2))
                .ok()
                .map(|r| crate::rt_arith::rat_to_word(&mut ctx, &r))
                .unwrap_or(unit);
            let c_int = |w: Word| zed_jit_cast_to_int_owned(ctx_p, at_p, w.tag(), w.payload_bits());
            let c_f64 = |w: Word| zed_jit_cast_to_f64(ctx_p, at_p, w.tag(), w.payload_bits());
            let c_f32 = |w: Word| zed_jit_cast_to_f32(ctx_p, at_p, w.tag(), w.payload_bits());
            assert_eq!(c_int(i7), i7);
            assert_eq!(c_int(f_neg), Word::int(-3));
            assert_eq!(c_int(f_nan), Word::atom(at.not_finite));
            assert_eq!(c_int(rat_w), Word::int(3));
            assert_eq!(c_int(err_a), err_a);
            assert_eq!(c_int(unit), Word::atom(at.type_mismatch));
            assert_eq!(c_f64(f_neg), f_neg);
            assert_eq!(c_f64(i7), Word::f64(7.0));
            assert_eq!(c_f64(rat_w), Word::f64(3.5));
            assert_eq!(c_f64(err_a), err_a);
            assert_eq!(c_f64(unit), Word::atom(at.type_mismatch));
            assert_eq!(c_f32(Word::f64(0.1)), Word::f64(f64::from(0.1_f32)));
            assert_eq!(c_f32(i7), Word::f64(7.0));
            assert_eq!(c_f32(rat_w), Word::f64(3.5));
            assert_eq!(c_f32(err_a), err_a);
            assert_eq!(c_f32(unit), Word::atom(at.type_mismatch));
            for (inp, is_f32, want) in [
                (Word::bool(true), 0u8, "true"),
                (Word::bool(false), 0, "false"),
                (i7, 0, "7"),
                (Word::f64(1.5), 0, "1.5"),
                (Word::f64(f64::from(0.1_f32)), 1, "0.1"),
                (rat_w, 0, "7/2"),
            ] {
                let s =
                    zed_jit_cast_to_str_owned(ctx_p, at_p, inp.tag(), inp.payload_bits(), is_f32);
                assert_eq!(ctx.heap.rope_to_string(s), Ok(want.to_owned()));
                let _ = ctx.heap.dec_rc(s);
            }
            assert_eq!(
                zed_jit_cast_to_str_owned(ctx_p, at_p, err_a.tag(), err_a.payload_bits(), 0),
                err_a
            );
            assert_eq!(
                zed_jit_cast_to_str_owned(ctx_p, at_p, unit.tag(), unit.payload_bits(), 0),
                Word::atom(at.type_mismatch)
            );
            let s_int = ctx.heap.alloc_rope_str("-42").unwrap_or(unit);
            let s_f64 = ctx.heap.alloc_rope_str("3.25").unwrap_or(unit);
            let s_bad = ctx.heap.alloc_rope_str("nope").unwrap_or(unit);
            assert_eq!(c_int(s_int), Word::int(-42));
            assert_eq!(c_int(s_bad), Word::atom(at.invalid));
            assert_eq!(c_f64(s_f64), Word::f64(3.25));
            assert_eq!(c_f64(s_bad), Word::atom(at.invalid));
            let _ = ctx.heap.dec_rc(s_int);
            let _ = ctx.heap.dec_rc(s_f64);
            let _ = ctx.heap.dec_rc(s_bad);
            let _ = ctx.heap.dec_rc(rat_w);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    #[test]
    #[expect(unsafe_code, reason = "unit testing C-ABI string extension shims")]
    fn str_ext_shims_cover_views_methods_atoms_and_rc_zero() {
        let mut ctx = RtContext::default();
        let at = test_atoms();
        let (at_p, ctx_p): (*const AtomTable, *mut RtContext) = (&at, &mut ctx);
        let (unit, err_a) = (Word::unit(), Word::atom(901));
        // SAFETY: `ctx_p` and `at_p` point to live stack-owned values for the duration of the test.
        unsafe {
            if let Ok(rope) = ctx.heap.alloc_rope_str("  Ab,Cd  ") {
                let id_s =
                    zed_jit_cast_to_str_owned(ctx_p, at_p, rope.tag(), rope.payload_bits(), 0);
                assert_eq!(ctx.heap.rope_to_string(id_s), Ok("  Ab,Cd  ".to_owned()));
                let _ = ctx.heap.dec_rc(id_s);
                let cps =
                    zed_jit_str_codepoints_owned(ctx_p, at_p, rope.tag(), rope.payload_bits());
                assert!(ctx.heap.pvec_to_vec(cps).is_ok_and(|v| v.len() == 9));
                let _ = ctx.heap.dec_rc(cps);
                let lo = zed_jit_str_lower_owned(ctx_p, at_p, rope.tag(), rope.payload_bits());
                assert_eq!(ctx.heap.rope_to_string(lo), Ok("  ab,cd  ".to_owned()));
                let _ = ctx.heap.dec_rc(lo);
                let up = zed_jit_str_upper_owned(ctx_p, at_p, rope.tag(), rope.payload_bits());
                assert_eq!(ctx.heap.rope_to_string(up), Ok("  AB,CD  ".to_owned()));
                let _ = ctx.heap.dec_rc(up);
                let tr = zed_jit_str_trim_owned(ctx_p, at_p, rope.tag(), rope.payload_bits());
                assert_eq!(ctx.heap.rope_to_string(tr), Ok("Ab,Cd".to_owned()));
                if let Ok(sep) = ctx.heap.alloc_rope_str(",") {
                    let sp = zed_jit_str_split_owned(
                        ctx_p,
                        at_p,
                        tr.tag(),
                        tr.payload_bits(),
                        sep.tag(),
                        sep.payload_bits(),
                    );
                    assert!(ctx.heap.pvec_to_vec(sp).is_ok_and(|v| v.len() == 2));
                    let jn = zed_jit_str_join_owned(
                        ctx_p,
                        at_p,
                        sp.tag(),
                        sp.payload_bits(),
                        sep.tag(),
                        sep.payload_bits(),
                    );
                    assert_eq!(ctx.heap.rope_to_string(jn), Ok("Ab,Cd".to_owned()));
                    let _ = ctx.heap.dec_rc(jn);
                    let _ = ctx.heap.dec_rc(sp);
                    let _ = ctx.heap.dec_rc(sep);
                }
                let _ = ctx.heap.dec_rc(tr);
                let _ = ctx.heap.dec_rc(rope);
            }
            let (ut, up, et, ep) = (
                unit.tag(),
                unit.payload_bits(),
                err_a.tag(),
                err_a.payload_bits(),
            );
            assert_eq!(zed_jit_str_codepoints_owned(ctx_p, at_p, et, ep), err_a);
            assert_eq!(zed_jit_str_split_owned(ctx_p, at_p, et, ep, ut, up), err_a);
            assert_eq!(zed_jit_str_join_owned(ctx_p, at_p, et, ep, ut, up), err_a);
            assert_eq!(zed_jit_str_lower_owned(ctx_p, at_p, et, ep), err_a);
            assert_eq!(zed_jit_str_upper_owned(ctx_p, at_p, et, ep), err_a);
            assert_eq!(zed_jit_str_trim_owned(ctx_p, at_p, et, ep), err_a);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
