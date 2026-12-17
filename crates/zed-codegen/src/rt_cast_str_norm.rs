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
#[expect(
    unsafe_code,
    reason = "unit tests invoke unsafe extern C string normalization shims"
)]
mod tests {
    use super::*;

    #[test]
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

#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "unit tests exercising internal rt_* bridge error and edge branches"
)]
mod c1_branch_closure_tests {
    use std::ptr;
    use zed_rt::{RtContext, Word, tag};

    use crate::AtomTable;

    #[test]
    fn c1_remaining_branch_closure() {
        use crate::rt_arith::{zed_jit_const_rat, zed_jit_prim_binary};
        use crate::rt_join_ops::zed_jit_join_diff_owned;
        use crate::rt_join_seq::{extract_sorted_kv_res, zed_jit_seq_slice_owned};
        use crate::rt_linalg::zed_jit_linalg_tiled_gemm_f64;
        use crate::rt_linalg_buf::write_batch_mat_f64;
        use crate::rt_owned::contains_closure;
        use crate::rt_type_test::zed_jit_type_test;
        use crate::rt_type_test_ops::matches_carrier;

        let mut ctx = RtContext::new(256);
        let at = AtomTable::default();
        // SAFETY: Valid ctx/atoms and intentional edge inputs.
        unsafe {
            // rt_arith: eq/ne, bool logic, huge shl, negative rat blob
            assert_eq!(crate::rt_arith::zed_jit_i64_div_euclid(5, 0), 0);
            let sa = ctx.heap.alloc_rope_str("ab").unwrap();
            assert_eq!(
                zed_jit_prim_binary(
                    &mut ctx,
                    9,
                    &at,
                    sa.tag(),
                    sa.payload_bits(),
                    sa.tag(),
                    sa.payload_bits()
                )
                .as_bool(),
                Some(true)
            );
            assert_eq!(
                zed_jit_prim_binary(
                    &mut ctx,
                    10,
                    &at,
                    sa.tag(),
                    sa.payload_bits(),
                    sa.tag(),
                    sa.payload_bits()
                )
                .as_bool(),
                Some(false)
            );
            let _ = ctx.heap.dec_rc(sa);
            let bt = Word::bool(true);
            let bf = Word::bool(false);
            for op in [15u32, 16, 18] {
                assert!(
                    zed_jit_prim_binary(
                        &mut ctx,
                        op,
                        &at,
                        bt.tag(),
                        bt.payload_bits(),
                        bf.tag(),
                        bf.payload_bits()
                    )
                    .as_bool()
                    .is_some()
                );
            }
            let big_sh = ctx.heap.alloc_bigint(1, &[0, 1]).unwrap();
            assert_eq!(
                zed_jit_prim_binary(
                    &mut ctx,
                    23,
                    &at,
                    tag::INT,
                    1,
                    big_sh.tag(),
                    big_sh.payload_bits()
                )
                .as_atom(),
                Some(at.int_overflow)
            );
            let neg_rat = crate::rt_arith::encode_rat_blob(
                &zed_num::Rat::new(zed_num::Int::from(-3), zed_num::Int::from(2)).unwrap(),
            );
            let rw = zed_jit_const_rat(&mut ctx, &at, neg_rat.as_ptr(), neg_rat.len());
            assert!(crate::rt_arith::word_to_rat(&ctx, rw).is_some());
            let _ = ctx.heap.dec_rc(rw);
            let _ = ctx.heap.dec_rc(big_sh);

            // rt_join_ops: join_diff modes 1, 2, 3
            let m1 = ctx
                .heap
                .alloc_pmap(&[(Word::int(1), Word::int(10))])
                .unwrap();
            let m2 = ctx
                .heap
                .alloc_pmap(&[(Word::int(2), Word::int(20))])
                .unwrap();
            for mode in [1i64, 2, 3] {
                let mw = Word::int(mode);
                let r = zed_jit_join_diff_owned(
                    &mut ctx,
                    &at,
                    m1.tag(),
                    m1.payload_bits(),
                    m2.tag(),
                    m2.payload_bits(),
                    mw.tag(),
                    mw.payload_bits(),
                );
                let _ = ctx.heap.dec_rc(r);
            }
            // rt_join_seq: extract_sorted_kv_res error + seq_slice on Bytes & Range
            assert!(extract_sorted_kv_res(&ctx, Word::int(5)).is_err());
            let bb = ctx.heap.alloc_bytes(b"abcdef").unwrap();
            let sl_ok = zed_jit_seq_slice_owned(
                &mut ctx,
                &at,
                bb.tag(),
                bb.payload_bits(),
                tag::INT,
                1,
                tag::INT,
                4,
            );
            let _ = ctx.heap.dec_rc(sl_ok);
            let sl_oob = zed_jit_seq_slice_owned(
                &mut ctx,
                &at,
                bb.tag(),
                bb.payload_bits(),
                tag::BOOL,
                1,
                tag::INT,
                2,
            );
            assert!(sl_oob.as_atom().is_some());
            let rng = ctx.heap.alloc_range(0, 5, 1, true).unwrap();
            let sl_rng = zed_jit_seq_slice_owned(
                &mut ctx,
                &at,
                bb.tag(),
                bb.payload_bits(),
                rng.tag(),
                rng.payload_bits(),
                tag::INT,
                0,
            );
            let _ = ctx.heap.dec_rc(sl_rng);

            // rt_linalg + rt_linalg_buf: tiled_gemm null/dim/bad-swizzle + batch OOM
            extern "C" fn noop_g(_: *const f64, _: *const f64, _: *mut f64) {}
            extern "C" fn bad_sw(_: i64, _: i64) -> i64 {
                -1
            }
            noop_g(ptr::null(), ptr::null(), ptr::null_mut());
            let gk = noop_g as *const () as usize;
            let swk = bad_sw as *const () as usize;
            assert!(
                zed_jit_linalg_tiled_gemm_f64(ptr::null_mut(), &at, gk, 0, 1, 1, 1, 7, 0, 0, 0, 0)
                    .as_atom()
                    .is_some()
            );
            assert!(
                zed_jit_linalg_tiled_gemm_f64(&mut ctx, &at, gk, 0, 0, 1, 1, 7, 0, 0, 0, 0)
                    .as_atom()
                    .is_some()
            );
            let fv = ctx.heap.alloc_flat_f64(&[1.0], 1).unwrap();
            let mat1 = ctx.heap.alloc_pvec(&[fv]).unwrap();
            assert_eq!(
                zed_jit_linalg_tiled_gemm_f64(
                    &mut ctx,
                    &at,
                    gk,
                    swk,
                    1,
                    1,
                    1,
                    7,
                    mat1.tag(),
                    mat1.payload_bits(),
                    mat1.tag(),
                    mat1.payload_bits()
                )
                .as_atom(),
                Some(7)
            );
            let mut tiny = RtContext::with_limits(64, 0);
            assert_eq!(
                write_batch_mat_f64(&mut tiny, &at, (1, 1, 1), &[1.0]).as_atom(),
                Some(at.alloc_failed)
            );

            // rt_owned: contains_closure across PMap, PVec, Bytes, Tuple
            let wrap = ctx.heap.alloc_tuple(&[m1, mat1, bb, rng]).unwrap();
            assert!(!contains_closure(&ctx, wrap));

            // rt_type_test + rt_type_test_ops: non-matching compound descriptors & carriers
            let mk_hdr = |node: &[u8]| {
                let mut b = Vec::from(*b"ZEDTY\x01\x00\x00\x00");
                b.extend_from_slice(&0u32.to_le_bytes());
                b.extend_from_slice(&1u32.to_le_bytes());
                b.extend_from_slice(node);
                b
            };
            // Tuple(1, child=0) on Int & on 2-tuple; Record(1, f=1, child=0) on Int; Array(child=0) on Int; AtomPayload(a=5, 1) on Int
            let mut d_tup = vec![15u8];
            d_tup.extend_from_slice(&1u32.to_le_bytes());
            d_tup.extend_from_slice(&0u32.to_le_bytes());
            let btup = mk_hdr(&d_tup);
            assert_eq!(
                zed_jit_type_test(&ctx, btup.as_ptr(), btup.len(), tag::INT, 1),
                0
            );
            let tup2 = ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
            assert_eq!(
                zed_jit_type_test(
                    &ctx,
                    btup.as_ptr(),
                    btup.len(),
                    tup2.tag(),
                    tup2.payload_bits()
                ),
                0
            );
            let mut d_rec = vec![16u8];
            d_rec.extend_from_slice(&1u32.to_le_bytes());
            d_rec.extend_from_slice(&1u32.to_le_bytes());
            d_rec.extend_from_slice(&0u32.to_le_bytes());
            let brec = mk_hdr(&d_rec);
            assert_eq!(
                zed_jit_type_test(&ctx, brec.as_ptr(), brec.len(), tag::INT, 1),
                0
            );
            let mut d_arr = vec![17u8];
            d_arr.extend_from_slice(&0u32.to_le_bytes());
            let barr = mk_hdr(&d_arr);
            assert_eq!(
                zed_jit_type_test(&ctx, barr.as_ptr(), barr.len(), tag::INT, 1),
                0
            );
            let mut d_ap = vec![18u8];
            d_ap.extend_from_slice(&5u32.to_le_bytes());
            d_ap.extend_from_slice(&1u32.to_le_bytes());
            d_ap.extend_from_slice(&0u32.to_le_bytes());
            let bap = mk_hdr(&d_ap);
            assert_eq!(
                zed_jit_type_test(&ctx, bap.as_ptr(), bap.len(), tag::INT, 1),
                0
            );
            for code in 0u8..=12 {
                let _ = matches_carrier(&ctx, code, Word::int(1));
            }
            assert!(!matches_carrier(&ctx, 99, Word::int(1)));

            for w in [m1, m2, bb, rng, fv, mat1, wrap, tup2] {
                let _ = ctx.heap.dec_rc(w);
            }
        }
    }
}
