//! C-ABI runtime shim for `PrimOp::CastFloatFormat` (full 15-format GPU/CPU
//! floating-point spectrum: `f128`..`f4e2m1` + `e8m0`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_num::{round_f64_by_format_tag, round_int_by_format_tag, round_rat_by_format_tag};
use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_arith::{word_to_int, word_to_rat};
use crate::rt_coll::propagate_borrowed_atoms;
use crate::rt_shims::{atoms_ref, ctx_mut};

/// Converts a borrowed `int | f64 | f32 | rat` [`Word`] into any of the 15 GPU/CPU
/// floating-point formats identified by packed `fmt_w` tag (`0..=14` | optional `0x80`).
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for CastFloatFormat")]
pub(crate) unsafe extern "C" fn zed_jit_cast_float_format(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    wt: u64,
    wp: u64,
    ft: u64,
    fp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and live `w`, `fmt_w`.
    unsafe {
        let (w, fmt_w) = (Word::from_raw_parts(wt, wp), Word::from_raw_parts(ft, fp));
        let (Some(c), tbl) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, tbl, &[w, fmt_w]) {
            return merged;
        }
        let Some(tag) = word_to_int(c, fmt_w)
            .and_then(|n| n.to_i64())
            .and_then(|v| u8::try_from(v).ok())
        else {
            return Word::atom(tbl.invalid);
        };
        let rounded = if let Some(f) = w.as_f64() {
            round_f64_by_format_tag(f, tag)
        } else if let Some(n) = word_to_int(c, w) {
            round_int_by_format_tag(&n, tag)
        } else if let Some(r) = word_to_rat(c, w) {
            round_rat_by_format_tag(&r, tag)
        } else {
            return Word::atom(tbl.type_mismatch);
        };
        rounded.map_or_else(|| Word::atom(tbl.invalid), Word::f64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_num::{FloatFormat, Int, OverflowMode, encode_format_tag};

    #[test]
    fn cast_float_format_shim_covers_all_carriers_atoms_and_guards() {
        let mut ctx = RtContext::default();
        let atoms = AtomTable::default();
        let call = |c: *mut RtContext, a: *const AtomTable, w: Word, f: Word| -> Word {
            #[expect(unsafe_code, reason = "unit testing C-ABI CastFloatFormat shim")]
            // SAFETY: Valid test ctx/atoms or intentionally null negative control.
            unsafe {
                zed_jit_cast_float_format(
                    c,
                    a,
                    w.tag(),
                    w.payload_bits(),
                    f.tag(),
                    f.payload_bits(),
                )
            }
        };
        // Null ctx guard
        assert_eq!(
            call(std::ptr::null_mut(), &atoms, Word::f64(1.0), Word::int(0)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        // Atom propagation
        let err = Word::atom(atoms.div_by_zero);
        assert_eq!(call(&mut ctx, &atoms, err, Word::int(0)), err);
        // Invalid format tag (non-int or out-of-range)
        assert_eq!(
            call(&mut ctx, &atoms, Word::f64(1.5), Word::bool(true)),
            Word::atom(atoms.invalid)
        );
        assert_eq!(
            call(&mut ctx, &atoms, Word::f64(1.5), Word::int(99)),
            Word::atom(atoms.invalid)
        );
        // Non-numeric input
        assert_eq!(
            call(&mut ctx, &atoms, Word::bool(false), Word::int(0)),
            Word::atom(atoms.type_mismatch)
        );
        // f64, int, and rat conversions into FP4 E2M1
        let fp4_tag = i64::from(encode_format_tag(
            FloatFormat::F4E2M1,
            OverflowMode::Saturate,
        ));
        assert_eq!(
            call(&mut ctx, &atoms, Word::f64(2.5), Word::int(fp4_tag)).as_f64(),
            Some(2.0)
        );
        assert_eq!(
            call(&mut ctx, &atoms, Word::int(7), Word::int(fp4_tag)).as_f64(),
            Some(6.0)
        );
        let rat_bytes = crate::rt_arith::encode_rat_blob(
            &zed_num::Rat::new(Int::from(7), Int::from(2)).unwrap_or_default(),
        );
        #[expect(unsafe_code, reason = "allocating test Rat via rt_arith")]
        // SAFETY: Valid test ctx, atoms, and rat_bytes slice.
        let rat_w = unsafe {
            crate::rt_arith::zed_jit_const_rat(
                &mut ctx,
                &atoms,
                rat_bytes.as_ptr(),
                rat_bytes.len(),
            )
        };
        assert_eq!(
            call(&mut ctx, &atoms, rat_w, Word::int(fp4_tag)).as_f64(),
            Some(4.0)
        );
        #[expect(
            unsafe_code,
            reason = "releasing test Rat Word allocated by zed_jit_const_rat"
        )]
        // SAFETY: `rat_w` is an owned live heap Word allocated from `ctx.heap` above.
        unsafe {
            let _ = ctx.heap.dec_rc(rat_w);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
