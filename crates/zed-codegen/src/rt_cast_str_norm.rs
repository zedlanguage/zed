//! Cranelift JIT/AOT C-ABI runtime shims for Unicode UAX #15 string
//! normalization facets (`StrNfc`, `StrNfd`, `StrNfkc`, `StrNfkd`).

use zed_rt::abi_str::unicode_norm::NormForm;
use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_shims::{atoms_ref, ctx_mut};

#[expect(
    unsafe_code,
    reason = "shared C-ABI helper for string normalization shims"
)]
unsafe fn norm_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
    form: NormForm,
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
        or_rt_err(tbl, c.heap.rope_normalize(s, form))
    }
}

/// Normalizes borrowed UTF-8 rope `s` to Unicode UAX #15 NFC.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrNfc")]
pub(crate) unsafe extern "C" fn zed_jit_str_nfc_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Forwarded to `norm_owned` with identical pointer contract.
    unsafe { norm_owned(ctx, atoms, st, sp, NormForm::Nfc) }
}

/// Normalizes borrowed UTF-8 rope `s` to Unicode UAX #15 NFD.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrNfd")]
pub(crate) unsafe extern "C" fn zed_jit_str_nfd_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Forwarded to `norm_owned` with identical pointer contract.
    unsafe { norm_owned(ctx, atoms, st, sp, NormForm::Nfd) }
}

/// Normalizes borrowed UTF-8 rope `s` to Unicode UAX #15 NFKC.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrNfkc")]
pub(crate) unsafe extern "C" fn zed_jit_str_nfkc_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Forwarded to `norm_owned` with identical pointer contract.
    unsafe { norm_owned(ctx, atoms, st, sp, NormForm::Nfkc) }
}

/// Normalizes borrowed UTF-8 rope `s` to Unicode UAX #15 NFKD.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for StrNfkd")]
pub(crate) unsafe extern "C" fn zed_jit_str_nfkd_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    st: u64,
    sp: u64,
) -> Word {
    // SAFETY: Forwarded to `norm_owned` with identical pointer contract.
    unsafe { norm_owned(ctx, atoms, st, sp, NormForm::Nfkd) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[expect(unsafe_code, reason = "unit testing C-ABI string normalization shims")]
    fn str_norm_shims_cover_null_atoms_ascii_and_unicode() {
        let tbl = AtomTable {
            type_mismatch: 666,
            ..AtomTable::default()
        };
        let null: *mut RtContext = std::ptr::null_mut();
        let at_p: *const AtomTable = &tbl;
        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        let u = Word::unit();
        // SAFETY: Null context fails closed with TYPE_MISMATCH.
        unsafe {
            assert_eq!(
                zed_jit_str_nfc_owned(null, at_p, u.tag(), u.payload_bits()),
                tm
            );
            assert_eq!(
                zed_jit_str_nfd_owned(null, at_p, u.tag(), u.payload_bits()),
                tm
            );
            assert_eq!(
                zed_jit_str_nfkc_owned(null, at_p, u.tag(), u.payload_bits()),
                tm
            );
            assert_eq!(
                zed_jit_str_nfkd_owned(null, at_p, u.tag(), u.payload_bits()),
                tm
            );
        }
        let mut ctx = RtContext::new(64);
        let ctx_p: *mut RtContext = &mut ctx;
        let err_a = Word::atom(99);
        // SAFETY: Valid context and live words allocated and released cleanly.
        unsafe {
            assert_eq!(
                zed_jit_str_nfc_owned(ctx_p, at_p, err_a.tag(), err_a.payload_bits()),
                err_a
            );
            let s = ctx
                .heap
                .alloc_rope_str("cafe\u{0301} \u{FB01}le")
                .unwrap_or(u);
            let nfc = zed_jit_str_nfc_owned(ctx_p, at_p, s.tag(), s.payload_bits());
            let nfd = zed_jit_str_nfd_owned(ctx_p, at_p, s.tag(), s.payload_bits());
            let nfkc = zed_jit_str_nfkc_owned(ctx_p, at_p, s.tag(), s.payload_bits());
            let nfkd = zed_jit_str_nfkd_owned(ctx_p, at_p, s.tag(), s.payload_bits());
            assert_eq!(
                ctx.heap.rope_to_string(nfc).ok().as_deref(),
                Some("caf\u{00E9} \u{FB01}le")
            );
            assert_eq!(
                ctx.heap.rope_to_string(nfd).ok().as_deref(),
                Some("cafe\u{0301} \u{FB01}le")
            );
            assert_eq!(
                ctx.heap.rope_to_string(nfkc).ok().as_deref(),
                Some("caf\u{00E9} file")
            );
            assert_eq!(
                ctx.heap.rope_to_string(nfkd).ok().as_deref(),
                Some("cafe\u{0301} file")
            );
            for w in [nfc, nfd, nfkc, nfkd, s] {
                let _ = ctx.heap.dec_rc(w);
            }
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
