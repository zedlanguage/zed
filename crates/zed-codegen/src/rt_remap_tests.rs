//! Exhaustive unit & OOM coverage tests for `rt_remap.rs`, `rt_discard.rs`,
//! `rt_join_summary.rs`, `rt_join_scan_par.rs` multi-worker stealing, and
//! `rt_join_seq.rs` / `rt_join_ops.rs` endpoint-range and conversion-OOM paths.

use std::ptr::{null, null_mut};

use zed_num::{Int, Rat};
use zed_rt::{RtContext, RtHeap, Word, builtin_atom};

use crate::rt_arith::rat_to_word;
use crate::rt_discard::{DISCARD_FLAG_DROP_EMPTY, DISCARD_FLAG_TOP_DOWN, zed_jit_discard_owned};
use crate::rt_join_ops::{zed_jit_join_diff_owned, zed_jit_join3_owned};
use crate::rt_join_scan::{
    FAST_OP_BOOL_XOR, FAST_OP_F64_MAX, FAST_OP_F64_MIN, FAST_OP_INT_ADD, FAST_OP_INT_MUL, ScanCfg,
};
use crate::rt_join_scan_par::{scan_scheduler_config, try_blelloch_fast_scan_with_stats};
use crate::rt_join_seq::{zed_jit_seq_concat_owned, zed_jit_seq_ordered_values_owned};
use crate::rt_join_summary::zed_jit_seq_range_summary_hinted_owned;
use crate::rt_join_tests::make_ctx_and_atoms;
use crate::rt_remap::{
    CLASSES_MODE_ADJ_MAP, CLASSES_MODE_LINK_MAP, CLASSES_MODE_PAIR_SEQ, CLASSES_MODE_PAIR_SET,
    zed_jit_classes_owned, zed_jit_group_owned, zed_jit_map_image_owned, zed_jit_map_inverse_owned,
    zed_jit_reindex_owned,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[expect(unsafe_code, reason = "C-ABI test closure returning key + 10")]
unsafe extern "C" fn tramp_key_plus_10(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `(args, len)` borrowed slice.
    let s = unsafe { std::slice::from_raw_parts(args, len) };
    Word::int(s.first().and_then(|w| w.as_int()).unwrap_or(0) + 10)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test closure returning constant 7 (colliding)"
)]
unsafe extern "C" fn tramp_const_7(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    _args: *const Word,
    _len: usize,
) -> Word {
    Word::int(7)
}

#[expect(unsafe_code, reason = "C-ABI test closure returning k + v")]
unsafe extern "C" fn tramp_sum2(
    _ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `(args, len)` borrowed slice.
    let s = unsafe { std::slice::from_raw_parts(args, len) };
    let a = s.first().and_then(|w| w.as_int()).unwrap_or(0);
    let b = s.get(1).and_then(|w| w.as_int()).unwrap_or(0);
    Word::int(a + b)
}

#[expect(
    unsafe_code,
    reason = "C-ABI test predicate returning false for 0, #err for -1, true otherwise"
)]
unsafe extern "C" fn tramp_pred_partial(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and owned `(args, len)` slice (matching compiled closure ABI).
    unsafe {
        let s = std::slice::from_raw_parts(args, len);
        let val = if len == 2 { s[1] } else { s[0] };
        let res = match val.as_int() {
            Some(0) => Word::bool(false),
            Some(-1) => Word::atom(91),
            Some(-2) => Word::int(123), // non-bool invalid selector
            _ => Word::bool(true),
        };
        if let Some(c) = ctx.as_mut() {
            for &w in s {
                let _ = c.heap.dec_rc(w);
            }
        }
        res
    }
}

#[expect(
    unsafe_code,
    reason = "unit testing inclusive i64 endpoint ranges and conversion OOMs"
)]
#[test]
fn range_endpoints_and_conversion_oom_preserve_zero_leaks() -> TestRes {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: `ctx` and `at` are live for the duration of these shim calls.
    unsafe {
        // 1. Inclusive endpoints: i64::MIN..=i64::MIN, i64::MAX..=i64::MAX, (i64::MAX-2)..=i64::MAX.
        let r_min = ctx.heap.alloc_range(i64::MIN, i64::MIN, 1, true)?;
        let r_max = ctx.heap.alloc_range(i64::MAX, i64::MAX, 1, true)?;
        let r_top3 = ctx.heap.alloc_range(i64::MAX - 2, i64::MAX, 1, true)?;
        let r_huge = ctx.heap.alloc_range(i64::MIN, i64::MAX, 1, true)?;
        let r_open = ctx.heap.alloc_range_open(0, 1)?;
        let r_step = ctx.heap.alloc_range(0, 10, 2, false)?;

        let ov_min = zed_jit_seq_ordered_values_owned(
            &raw mut ctx,
            &raw const at,
            r_min.tag(),
            r_min.payload_bits(),
        );
        assert_eq!(ctx.heap.pam_seq_to_vec(ov_min)?, vec![Word::int(i64::MIN)]);
        let ov_max = zed_jit_seq_ordered_values_owned(
            &raw mut ctx,
            &raw const at,
            r_max.tag(),
            r_max.payload_bits(),
        );
        assert_eq!(ctx.heap.pam_seq_to_vec(ov_max)?, vec![Word::int(i64::MAX)]);
        let ov_top3 = zed_jit_seq_ordered_values_owned(
            &raw mut ctx,
            &raw const at,
            r_top3.tag(),
            r_top3.payload_bits(),
        );
        assert_eq!(
            ctx.heap.pam_seq_to_vec(ov_top3)?,
            vec![
                Word::int(i64::MAX - 2),
                Word::int(i64::MAX - 1),
                Word::int(i64::MAX),
            ]
        );
        // Huge range -> #allocFailed (not #typeMismatch, not overflow!).
        assert_eq!(
            zed_jit_seq_ordered_values_owned(
                &raw mut ctx,
                &raw const at,
                r_huge.tag(),
                r_huge.payload_bits()
            ),
            Word::atom(at.alloc_failed)
        );
        // Open and stepped ranges -> #typeMismatch.
        assert_eq!(
            zed_jit_seq_ordered_values_owned(
                &raw mut ctx,
                &raw const at,
                r_open.tag(),
                r_open.payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_seq_ordered_values_owned(
                &raw mut ctx,
                &raw const at,
                r_step.tag(),
                r_step.payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        for w in [
            r_min, r_max, r_top3, r_huge, r_open, r_step, ov_min, ov_max, ov_top3,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);

        // 2. Conversion OOM sweep on second operand of SeqConcat, Join3, JoinDiff -> #allocFailed, 0 leaks.
        for extra in (0..900u64).step_by(24) {
            let mut c2 = RtContext::default();
            let base = {
                let mut p = RtContext::default();
                let _ = p
                    .heap
                    .alloc_array(&[Word::int(1), Word::int(2), Word::int(3)])?;
                let _ = p
                    .heap
                    .alloc_array(&[Word::int(4), Word::int(5), Word::int(6)])?;
                p.heap.stats().live_bytes
            };
            c2.heap = RtHeap::with_memory_limit(base + extra);
            let Ok(a1) = c2
                .heap
                .alloc_array(&[Word::int(1), Word::int(2), Word::int(3)])
            else {
                continue;
            };
            let Ok(a2) = c2
                .heap
                .alloc_array(&[Word::int(4), Word::int(5), Word::int(6)])
            else {
                c2.heap.dec_rc(a1)?;
                continue;
            };
            for out in [
                zed_jit_seq_concat_owned(
                    &raw mut c2,
                    &raw const at,
                    a1.tag(),
                    a1.payload_bits(),
                    a2.tag(),
                    a2.payload_bits(),
                ),
                zed_jit_join_diff_owned(
                    &raw mut c2,
                    &raw const at,
                    a1.tag(),
                    a1.payload_bits(),
                    a2.tag(),
                    a2.payload_bits(),
                    Word::int(0).tag(),
                    Word::int(0).payload_bits(),
                ),
                zed_jit_join3_owned(
                    &raw mut c2,
                    &raw const at,
                    [a1, a2, Word::int(1 | (1 << 2) | (1 << 4))].as_ptr(),
                    3,
                ),
            ] {
                if out.is_heap_ptr() {
                    c2.heap.dec_rc(out)?;
                } else {
                    assert_eq!(out, Word::atom(at.alloc_failed));
                }
            }
            c2.heap.dec_rc(a1)?;
            c2.heap.dec_rc(a2)?;
            assert_eq!(c2.heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "unit testing carrier-hinted rangeSummary across all carriers"
)]
#[test]
fn range_summary_hinted_covers_neg_zero_rat_bigint_and_errors() -> TestRes {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: `ctx` and `at` are valid live pointers for all calls.
    unsafe {
        let i0 = Word::int(0);
        let i1 = Word::int(1);
        let i2 = Word::int(2);
        let boom = Word::atom(88);

        let empty_ps = ctx.heap.alloc_pam_seq(&[])?;
        let empty_arr = ctx.heap.alloc_array(&[])?;
        let f_ps = ctx.heap.alloc_pam_seq(&[Word::f64(1.5), Word::f64(2.5)])?;
        let r_half = rat_to_word(&mut ctx, &Rat::new(Int::from(1), Int::from(2))?);
        let r_qtr = rat_to_word(&mut ctx, &Rat::new(Int::from(3), Int::from(4))?);
        let r_ps = ctx.heap.alloc_pam_seq(&[r_half, r_qtr])?;
        let r_arr = ctx.heap.alloc_array(&[r_half, r_qtr])?;
        let s_str = ctx.heap.alloc_rope_str("nope")?;
        let str_ps = ctx.heap.alloc_pam_seq(&[s_str])?;
        let str_arr = ctx.heap.alloc_array(&[s_str])?;
        let atom_ps = ctx.heap.alloc_pam_seq(&[boom])?;
        let atom_arr = ctx.heap.alloc_array(&[boom])?;
        let big = ctx.heap.alloc_bigint(1, &[0, 1])?; // 2^64
        let big_ps = ctx.heap.alloc_pam_seq(&[big, Word::int(5)])?;
        let mixed_atom_arr = ctx
            .heap
            .alloc_array(&[Word::int(1), boom, Word::f64(2.0)])?;

        let rs = |c: &mut RtContext, seq: Word, lo: Word, hi: Word, h: u8| {
            zed_jit_seq_range_summary_hinted_owned(
                c as *mut RtContext,
                &raw const at,
                seq.tag(),
                seq.payload_bits(),
                lo.tag(),
                lo.payload_bits(),
                hi.tag(),
                hi.payload_bits(),
                h,
            )
        };

        // Empty PamSeq and Array with hints 0/1 (0), 2 (-0.0 bit-exact), 3 (0r), 9 (#typeMismatch).
        assert_eq!(rs(&mut ctx, empty_ps, i0, i0, 0), Word::int(0));
        assert_eq!(rs(&mut ctx, empty_ps, i0, i0, 1), Word::int(0));
        let neg_z = rs(&mut ctx, empty_ps, i0, i0, 2);
        assert_eq!(neg_z.payload_bits(), (-0.0f64).to_bits());
        let neg_z_arr = rs(&mut ctx, empty_arr, i0, i0, 2);
        assert_eq!(neg_z_arr.payload_bits(), (-0.0f64).to_bits());
        let z_rat = rs(&mut ctx, empty_ps, i0, i0, 3);
        assert_eq!(crate::rt_arith::word_to_rat(&ctx, z_rat), Some(Rat::zero()));
        ctx.heap.dec_rc(z_rat)?;
        assert_eq!(
            rs(&mut ctx, empty_ps, i0, i0, 9),
            Word::atom(at.type_mismatch)
        );

        // Empty slice of non-empty [f64], [rat], [String], and all-atom sequences.
        assert_eq!(
            rs(&mut ctx, f_ps, i1, i1, 0).payload_bits(),
            (-0.0f64).to_bits()
        );
        let zr2 = rs(&mut ctx, r_ps, i1, i1, 0);
        assert_eq!(crate::rt_arith::word_to_rat(&ctx, zr2), Some(Rat::zero()));
        ctx.heap.dec_rc(zr2)?;
        let zr3 = rs(&mut ctx, r_arr, i1, i1, 0);
        assert_eq!(crate::rt_arith::word_to_rat(&ctx, zr3), Some(Rat::zero()));
        ctx.heap.dec_rc(zr3)?;
        assert_eq!(
            rs(&mut ctx, str_ps, i0, i0, 0),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            rs(&mut ctx, str_arr, i0, i0, 0),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            rs(&mut ctx, atom_ps, i0, i0, 2).payload_bits(),
            (-0.0f64).to_bits()
        );
        assert_eq!(
            rs(&mut ctx, atom_arr, i0, i0, 2).payload_bits(),
            (-0.0f64).to_bits()
        );

        // Non-empty Rat sum, BigInt sum, and mixed-carrier-with-atom TypeMismatch.
        let r_sum = rs(&mut ctx, r_ps, i0, i2, 3);
        assert_eq!(
            crate::rt_arith::word_to_rat(&ctx, r_sum),
            Some(Rat::new(Int::from(5), Int::from(4))?)
        );
        ctx.heap.dec_rc(r_sum)?;
        let b_sum = rs(&mut ctx, big_ps, i0, i2, 1);
        assert_eq!(
            crate::rt_arith::word_to_int(&ctx, b_sum),
            Some(Int::from(1u128 << 64).add(&Int::from(5)))
        );
        ctx.heap.dec_rc(b_sum)?;
        assert_eq!(
            rs(&mut ctx, mixed_atom_arr, i0, Word::int(3), 0),
            Word::atom(at.type_mismatch)
        );

        for w in [
            empty_ps,
            empty_arr,
            f_ps,
            r_half,
            r_qtr,
            r_ps,
            r_arr,
            s_str,
            str_ps,
            str_arr,
            atom_ps,
            atom_arr,
            big,
            big_ps,
            mixed_atom_arr,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "unit testing native Reindex, Group, MapInverse, MapImage, and Classes"
)]
#[test]
fn rt_remap_and_classes_cover_all_modes_collisions_and_oom() -> TestRes {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: `ctx` and `at` are live for all C-ABI shim calls.
    unsafe {
        let boom = Word::atom(77);
        let m = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))])?;
        let m_dup_v = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), Word::int(10)), (Word::int(2), Word::int(10))])?;
        let c_k10 = ctx
            .heap
            .alloc_closure(tramp_key_plus_10 as *const () as usize, 1, &[])?;
        let c_const = ctx
            .heap
            .alloc_closure(tramp_const_7 as *const () as usize, 1, &[])?;
        let c_sum2 = ctx
            .heap
            .alloc_closure(tramp_sum2 as *const () as usize, 2, &[])?;

        // Null / arity / atom / non-closure guards on Reindex.
        assert_eq!(
            zed_jit_reindex_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_reindex_owned(&raw mut ctx, &raw const at, [m].as_ptr(), 1),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_reindex_owned(&raw mut ctx, &raw const at, [boom, c_k10].as_ptr(), 2),
            boom
        );
        assert_eq!(
            zed_jit_reindex_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), c_k10].as_ptr(),
                2
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_reindex_owned(&raw mut ctx, &raw const at, [m, Word::int(1)].as_ptr(), 2),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_reindex_owned(
                &raw mut ctx,
                &raw const at,
                [m, c_k10, Word::int(1)].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );

        // 2-arg & 3-arg Reindex + collision detection.
        let r2 = zed_jit_reindex_owned(&raw mut ctx, &raw const at, [m, c_k10].as_ptr(), 2);
        assert_eq!(
            ctx.heap.pmap_entries(r2)?,
            vec![
                (Word::int(11), Word::int(10)),
                (Word::int(12), Word::int(20))
            ]
        );
        let r3 =
            zed_jit_reindex_owned(&raw mut ctx, &raw const at, [m, c_sum2, c_sum2].as_ptr(), 3);
        assert_eq!(
            ctx.heap.pmap_entries(r3)?,
            vec![
                (Word::int(11), Word::int(11)),
                (Word::int(22), Word::int(22))
            ]
        );
        let r3_1 =
            zed_jit_reindex_owned(&raw mut ctx, &raw const at, [m, c_k10, c_k10].as_ptr(), 3);
        assert_eq!(
            ctx.heap.pmap_entries(r3_1)?,
            vec![
                (Word::int(11), Word::int(20)),
                (Word::int(12), Word::int(30))
            ]
        );
        assert_eq!(
            zed_jit_reindex_owned(&raw mut ctx, &raw const at, [m, c_const].as_ptr(), 2),
            Word::atom(at.collision)
        );

        // Group (1-arg, 2-arg, atom, non-coll, non-closure, null).
        assert_eq!(
            zed_jit_group_owned(null_mut(), &raw const at, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_group_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                c_const.tag(),
                c_const.payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_group_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                1,
                c_const.tag(),
                c_const.payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_group_owned(
                &raw mut ctx,
                &raw const at,
                m.tag(),
                m.payload_bits(),
                Word::int(1).tag(),
                1
            ),
            Word::atom(at.type_mismatch)
        );
        let g1 = zed_jit_group_owned(
            &raw mut ctx,
            &raw const at,
            m.tag(),
            m.payload_bits(),
            c_const.tag(),
            c_const.payload_bits(),
        );
        assert_eq!(ctx.heap.pmap_entries(g1)?.len(), 1);
        let g2 = zed_jit_group_owned(
            &raw mut ctx,
            &raw const at,
            m.tag(),
            m.payload_bits(),
            c_sum2.tag(),
            c_sum2.payload_bits(),
        );
        assert_eq!(ctx.heap.pmap_entries(g2)?.len(), 2);

        // MapInverse & MapImage (happy, collision, atom, non-coll, null).
        assert_eq!(
            zed_jit_map_inverse_owned(null_mut(), &raw const at, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_map_inverse_owned(&raw mut ctx, &raw const at, boom.tag(), boom.payload_bits()),
            boom
        );
        assert_eq!(
            zed_jit_map_inverse_owned(&raw mut ctx, &raw const at, Word::int(1).tag(), 1),
            Word::atom(at.type_mismatch)
        );
        let inv = zed_jit_map_inverse_owned(&raw mut ctx, &raw const at, m.tag(), m.payload_bits());
        assert_eq!(
            ctx.heap.pmap_entries(inv)?,
            vec![(Word::int(10), Word::int(1)), (Word::int(20), Word::int(2))]
        );
        assert_eq!(
            zed_jit_map_inverse_owned(
                &raw mut ctx,
                &raw const at,
                m_dup_v.tag(),
                m_dup_v.payload_bits()
            ),
            Word::atom(at.collision)
        );

        assert_eq!(
            zed_jit_map_image_owned(null_mut(), &raw const at, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_map_image_owned(&raw mut ctx, &raw const at, boom.tag(), boom.payload_bits()),
            boom
        );
        assert_eq!(
            zed_jit_map_image_owned(&raw mut ctx, &raw const at, Word::int(1).tag(), 1),
            Word::atom(at.type_mismatch)
        );
        let img = zed_jit_map_image_owned(
            &raw mut ctx,
            &raw const at,
            m_dup_v.tag(),
            m_dup_v.payload_bits(),
        );
        assert_eq!(ctx.heap.pset_to_vec(img)?, vec![Word::int(10)]);

        // Classes across ALL 4 modes (PairSeq, PairSet, LinkMap, AdjMap) + empty + atom + bad inputs.
        let p31 = ctx.heap.alloc_tuple(&[Word::int(3), Word::int(1)])?;
        let p12 = ctx.heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let p54 = ctx.heap.alloc_array(&[Word::int(5), Word::int(4)])?;
        let bad_p = ctx.heap.alloc_tuple(&[Word::int(1)])?;
        let pair_seq = ctx.heap.alloc_array(&[p31, p12, p54])?;
        let pair_set = ctx.heap.alloc_pset(&[p31, p12])?;
        let link_map = ctx
            .heap
            .alloc_pmap(&[(Word::int(3), Word::int(1)), (Word::int(1), Word::int(2))])?;
        let nb1 = ctx.heap.alloc_array(&[Word::int(2), Word::int(3)])?;
        let nb4 = ctx.heap.alloc_pset(&[Word::int(5)])?;
        let adj_map = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), nb1), (Word::int(4), nb4)])?;
        let empty_seq = ctx.heap.alloc_array(&[])?;
        let bad_seq = ctx.heap.alloc_array(&[bad_p])?;

        assert_eq!(
            zed_jit_classes_owned(null_mut(), &raw const at, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                0
            ),
            boom
        );
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                pair_seq.tag(),
                pair_seq.payload_bits(),
                99
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_classes_owned(
                &raw mut ctx,
                &raw const at,
                bad_seq.tag(),
                bad_seq.payload_bits(),
                CLASSES_MODE_PAIR_SEQ
            ),
            Word::atom(at.type_mismatch)
        );
        let cl_empty = zed_jit_classes_owned(
            &raw mut ctx,
            &raw const at,
            empty_seq.tag(),
            empty_seq.payload_bits(),
            CLASSES_MODE_PAIR_SEQ,
        );
        assert!(ctx.heap.pmap_entries(cl_empty)?.is_empty());

        let cl_ps = zed_jit_classes_owned(
            &raw mut ctx,
            &raw const at,
            pair_seq.tag(),
            pair_seq.payload_bits(),
            CLASSES_MODE_PAIR_SEQ,
        );
        let ps_outer = ctx.heap.pmap_entries(cl_ps)?;
        assert_eq!(ps_outer.len(), 2);
        assert_eq!(ps_outer[0].0, Word::int(1));
        assert_eq!(ps_outer[1].0, Word::int(4));
        assert_eq!(ctx.heap.pmap_entries(ps_outer[0].1)?.len(), 3);
        assert_eq!(ctx.heap.pmap_entries(ps_outer[1].1)?.len(), 2);

        let cl_pset = zed_jit_classes_owned(
            &raw mut ctx,
            &raw const at,
            pair_set.tag(),
            pair_set.payload_bits(),
            CLASSES_MODE_PAIR_SET,
        );
        assert_eq!(ctx.heap.pmap_entries(cl_pset)?.len(), 1);
        let cl_lm = zed_jit_classes_owned(
            &raw mut ctx,
            &raw const at,
            link_map.tag(),
            link_map.payload_bits(),
            CLASSES_MODE_LINK_MAP,
        );
        assert_eq!(ctx.heap.pmap_entries(cl_lm)?.len(), 1);
        let cl_adj = zed_jit_classes_owned(
            &raw mut ctx,
            &raw const at,
            adj_map.tag(),
            adj_map.payload_bits(),
            CLASSES_MODE_ADJ_MAP,
        );
        assert_eq!(ctx.heap.pmap_entries(cl_adj)?.len(), 2);

        for w in [
            m, m_dup_v, c_k10, c_const, c_sum2, r2, r3, r3_1, g1, g2, inv, img, p31, p12, p54,
            bad_p, pair_seq, pair_set, link_map, nb1, nb4, adj_map, empty_seq, bad_seq, cl_empty,
            cl_ps, cl_pset, cl_lm, cl_adj,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "unit testing shallow and top-down Discard with failure retention and OOM"
)]
#[test]
fn rt_discard_covers_shallow_top_down_policies_failure_retention_and_oom() -> TestRes {
    let (mut ctx, at) = make_ctx_and_atoms();
    // SAFETY: `ctx` and `at` are live for all C-ABI shim calls.
    unsafe {
        let p1 = ctx
            .heap
            .alloc_closure(tramp_pred_partial as *const () as usize, 1, &[])?;
        let p2 = ctx
            .heap
            .alloc_closure(tramp_pred_partial as *const () as usize, 2, &[])?;
        let ps = ctx
            .heap
            .alloc_pset(&[Word::int(0), Word::int(-1), Word::int(5)])?;
        let ps_bad = ctx.heap.alloc_pset(&[Word::int(-2)])?;
        let in1 = ctx.heap.alloc_pmap(&[
            (Word::int(10), Word::int(5)),
            (Word::int(11), Word::int(-1)),
            (Word::int(12), Word::int(0)),
        ])?;
        let in2 = ctx.heap.alloc_pmap(&[(Word::int(20), Word::int(0))])?;
        let nested = ctx
            .heap
            .alloc_pmap(&[(Word::int(1), in1), (Word::int(2), in2)])?;
        let in_bad = ctx.heap.alloc_pmap(&[(Word::int(1), Word::int(-2))])?;
        let nested_bad = ctx.heap.alloc_pmap(&[(Word::int(1), in_bad)])?;

        // 1. PSet shallow discard retains #err (atom 91) at key -1, drops 0, keeps (5, 5); non-bool -> #typeMismatch.
        let r_ps = zed_jit_discard_owned(
            &raw mut ctx,
            &raw const at,
            ps.tag(),
            ps.payload_bits(),
            p1.tag(),
            p1.payload_bits(),
            0,
        );
        assert_eq!(
            ctx.heap.pmap_entries(r_ps)?,
            vec![
                (Word::int(-1), Word::atom(91)),
                (Word::int(5), Word::int(5))
            ]
        );
        let r_ps2 = zed_jit_discard_owned(
            &raw mut ctx,
            &raw const at,
            ps.tag(),
            ps.payload_bits(),
            p2.tag(),
            p2.payload_bits(),
            0,
        );
        assert_eq!(
            ctx.heap.pmap_entries(r_ps2)?,
            vec![
                (Word::int(-1), Word::atom(91)),
                (Word::int(5), Word::int(5))
            ]
        );
        assert_eq!(
            zed_jit_discard_owned(
                &raw mut ctx,
                &raw const at,
                ps_bad.tag(),
                ps_bad.payload_bits(),
                p1.tag(),
                p1.payload_bits(),
                0
            ),
            Word::atom(at.type_mismatch)
        );

        // 2. Top-down PreserveEmpty keeps outer key 2 -> {}, retains (11, atom 91), drops (12, 0).
        let td_keep = zed_jit_discard_owned(
            &raw mut ctx,
            &raw const at,
            nested.tag(),
            nested.payload_bits(),
            p2.tag(),
            p2.payload_bits(),
            DISCARD_FLAG_TOP_DOWN,
        );
        let out_keep = ctx.heap.pmap_entries(td_keep)?;
        assert_eq!(out_keep.len(), 2);
        assert_eq!(
            ctx.heap.pmap_entries(out_keep[0].1)?,
            vec![
                (Word::int(10), Word::int(5)),
                (Word::int(11), Word::atom(91))
            ]
        );
        assert!(ctx.heap.pmap_entries(out_keep[1].1)?.is_empty());

        // 3. Top-down DropExplicit drops outer key 2 whose inner map emptied!
        let td_drop = zed_jit_discard_owned(
            &raw mut ctx,
            &raw const at,
            nested.tag(),
            nested.payload_bits(),
            p1.tag(),
            p1.payload_bits(),
            DISCARD_FLAG_TOP_DOWN | DISCARD_FLAG_DROP_EMPTY,
        );
        assert_eq!(ctx.heap.pmap_entries(td_drop)?.len(), 1);

        // 4. Non-bool predicate at nested level returns #typeMismatch with zero leaks.
        assert_eq!(
            zed_jit_discard_owned(
                &raw mut ctx,
                &raw const at,
                nested_bad.tag(),
                nested_bad.payload_bits(),
                p2.tag(),
                p2.payload_bits(),
                DISCARD_FLAG_TOP_DOWN,
            ),
            Word::atom(at.type_mismatch)
        );

        for w in [
            p1, p2, ps, ps_bad, in1, in2, nested, in_bad, nested_bad, r_ps, r_ps2, td_keep, td_drop,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);

        // 5. Tight OOM sweep over top-down nested discard -> #allocFailed with zero leaks.
        for extra in (0..900u64).step_by(32) {
            let mut c2 = RtContext::default();
            let base = {
                let mut pr = RtContext::default();
                let x = pr.heap.alloc_pmap(&[(Word::int(10), Word::int(5))])?;
                let _ = pr.heap.alloc_pmap(&[(Word::int(1), x)])?;
                let _ = pr
                    .heap
                    .alloc_closure(tramp_pred_partial as *const () as usize, 2, &[])?;
                pr.heap.stats().live_bytes
            };
            c2.heap = RtHeap::with_memory_limit(base + extra);
            let Ok(x) = c2.heap.alloc_pmap(&[(Word::int(10), Word::int(5))]) else {
                continue;
            };
            let Ok(nm) = c2.heap.alloc_pmap(&[(Word::int(1), x)]) else {
                c2.heap.dec_rc(x)?;
                continue;
            };
            let Ok(cp) = c2
                .heap
                .alloc_closure(tramp_pred_partial as *const () as usize, 2, &[])
            else {
                c2.heap.dec_rc(nm)?;
                c2.heap.dec_rc(x)?;
                continue;
            };
            let out = zed_jit_discard_owned(
                &raw mut c2,
                &raw const at,
                nm.tag(),
                nm.payload_bits(),
                cp.tag(),
                cp.payload_bits(),
                DISCARD_FLAG_TOP_DOWN,
            );
            if out.is_heap_ptr() {
                c2.heap.dec_rc(out)?;
            } else {
                assert_eq!(out, Word::atom(at.alloc_failed));
            }
            for w in [cp, nm, x] {
                c2.heap.dec_rc(w)?;
            }
            assert_eq!(c2.heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "unit testing multi-worker Blelloch parallel scan with stealing"
)]
#[test]
fn blelloch_parallel_scan_exercises_multi_worker_stealing_and_zero_leaks() -> TestRes {
    let (mut ctx, at) = make_ctx_and_atoms();
    assert_eq!(scan_scheduler_config(32).worker_count, 1);
    assert!(scan_scheduler_config(16_384).worker_count >= 2);

    let n = 65_536usize;
    let elems: Vec<Word> = (1..=n).map(|i| Word::int(i as i64)).collect();
    let cfg = ScanCfg {
        exclusive: false,
        strategy: 2,
        has_init: true,
        allow_atom_acc: false,
        fast_op: FAST_OP_INT_ADD,
    };
    // SAFETY: `ctx`, `at`, and inline `Word` elements are live for this call.
    unsafe {
        let mut saw_steal = false;
        let mut last_stats = None;
        for _ in 0..8 {
            let (out, stats) =
                try_blelloch_fast_scan_with_stats(&mut ctx, &at, &elems, Some(Word::int(0)), cfg)
                    .ok_or("expected multi-worker Blelloch fast scan to succeed")?;
            assert!(
                stats.promoted_tasks > 0,
                "expected promoted_tasks > 0 on n={n}, got {stats:?}"
            );
            let got = ctx.heap.pam_seq_to_vec(out)?;
            assert_eq!(got.len(), n);
            assert_eq!(got[0], Word::int(1));
            assert_eq!(got[n - 1], Word::int(((n as i64) * (n as i64 + 1)) / 2));
            ctx.heap.dec_rc(out)?;
            last_stats = Some(stats);
            if stats.stolen_tasks > 0 {
                saw_steal = true;
                break;
            }
        }
        assert!(
            saw_steal,
            "expected stolen_tasks > 0 across multi-worker Blelloch scan on n={n}, last={last_stats:?}"
        );

        // Also cover bool XOR, f64 min/max, and i64 Mul overflow fallback (returns None).
        let b_elems = vec![Word::bool(true); 128];
        let b_cfg = ScanCfg {
            fast_op: FAST_OP_BOOL_XOR,
            exclusive: true,
            ..cfg
        };
        let (b_out, _) = try_blelloch_fast_scan_with_stats(
            &mut ctx,
            &at,
            &b_elems,
            Some(Word::bool(false)),
            b_cfg,
        )
        .ok_or("expected bool XOR Blelloch scan")?;
        ctx.heap.dec_rc(b_out)?;

        let f_elems: Vec<Word> = (0..128).map(|i| Word::f64(i as f64)).collect();
        for fop in [FAST_OP_F64_MIN, FAST_OP_F64_MAX] {
            let f_cfg = ScanCfg {
                fast_op: fop,
                has_init: false,
                ..cfg
            };
            let (f_out, _) =
                try_blelloch_fast_scan_with_stats(&mut ctx, &at, &f_elems, None, f_cfg)
                    .ok_or("expected f64 min/max Blelloch scan")?;
            ctx.heap.dec_rc(f_out)?;
        }

        let ov_elems = vec![Word::int(1 << 40); 128];
        let mul_cfg = ScanCfg {
            fast_op: FAST_OP_INT_MUL,
            ..cfg
        };
        assert!(
            try_blelloch_fast_scan_with_stats(
                &mut ctx,
                &at,
                &ov_elems,
                Some(Word::int(1)),
                mul_cfg
            )
            .is_none()
        );

        // Direct `zed_jit_reindex_nested_owned` rejects null-fn_ptr 5-arg closure cleanly.
        let m4_l3 = ctx.heap.alloc_pmap(&[(Word::int(4), Word::int(10))])?;
        let m4_l2 = ctx.heap.alloc_pmap(&[(Word::int(3), m4_l3)])?;
        let m4_l1 = ctx.heap.alloc_pmap(&[(Word::int(2), m4_l2)])?;
        let map4 = ctx.heap.alloc_pmap(&[(Word::int(1), m4_l1)])?;
        let c_null5 = ctx.heap.alloc_closure(0, 5, &[])?;
        let r_args = [map4, c_null5];
        let r_bad = crate::rt_remap_nested::zed_jit_reindex_nested_owned(
            &raw mut ctx,
            &raw const at,
            r_args.as_ptr(),
            r_args.len(),
            4,
            2,
        );
        assert_eq!(r_bad, Word::atom(at.type_mismatch));
        for w in [c_null5, map4, m4_l1, m4_l2, m4_l3] {
            ctx.heap.dec_rc(w)?;
        }

        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "C-ABI closure trampoline releasing owned args and returning 2-key tuple"
)]
unsafe extern "C" fn tramp_pair_path_2(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let Some(c) = ctx.as_mut() else {
            return Word::unit();
        };
        let v = if len >= 2 && !args.is_null() {
            *args.add(1)
        } else {
            Word::int(0)
        };
        let out = c
            .heap
            .alloc_tuple(&[v, Word::int(99)])
            .unwrap_or(Word::unit());
        if !args.is_null() {
            for i in 0..len {
                let _ = c.heap.dec_rc(*args.add(i));
            }
        }
        out
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI closure trampoline releasing owned args and returning value + 1"
)]
unsafe extern "C" fn tramp_val_add1(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let v = if len >= 2 && !args.is_null() {
            (*args.add(1)).as_int().unwrap_or(0)
        } else {
            0
        };
        if let Some(c) = ctx.as_mut()
            && !args.is_null()
        {
            for i in 0..len {
                let _ = c.heap.dec_rc(*args.add(i));
            }
        }
        Word::int(v + 1)
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI closure trampoline releasing owned args and returning colliding path"
)]
unsafe extern "C" fn tramp_collide_path(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let Some(c) = ctx.as_mut() else {
            return Word::unit();
        };
        let out = c
            .heap
            .alloc_tuple(&[Word::int(7), Word::int(7)])
            .unwrap_or(Word::unit());
        if !args.is_null() {
            for i in 0..len {
                let _ = c.heap.dec_rc(*args.add(i));
            }
        }
        out
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI closure trampoline releasing owned args and returning none"
)]
unsafe extern "C" fn tramp_skip_none(
    ctx: *mut RtContext,
    _ct: u64,
    _cp: u64,
    args: *const Word,
    len: usize,
) -> Word {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        if let Some(c) = ctx.as_mut()
            && !args.is_null()
        {
            for i in 0..len {
                let _ = c.heap.dec_rc(*args.add(i));
            }
        }
    }
    Word::atom(crate::abi_map::AtomTable::default().none)
}

#[expect(
    unsafe_code,
    reason = "testing rt_remap_nested C-ABI shim across happy/error/OOM paths"
)]
#[test]
fn c4_rt_remap_nested_full_closure() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rt_remap_nested::zed_jit_reindex_nested_owned;
    let mut ctx = RtContext::new(64);
    let at = crate::abi_map::AtomTable::default();
    let c = &raw mut ctx;
    let a = &raw const at;
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        assert_eq!(
            zed_jit_reindex_nested_owned(std::ptr::null_mut(), a, [].as_ptr(), 0, 2, 2),
            Word::atom(zed_rt::builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_reindex_nested_owned(c, a, [Word::int(1)].as_ptr(), 1, 2, 2),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_reindex_nested_owned(
                c,
                a,
                [Word::atom(at.not_found), Word::int(0)].as_ptr(),
                2,
                2,
                2
            ),
            Word::atom(at.not_found)
        );

        let inner1 = (*c).heap.alloc_pmap(&[
            (Word::int(10), Word::int(100)),
            (Word::int(20), Word::int(200)),
        ])?;
        let inner2 = (*c).heap.alloc_pmap(&[
            (Word::int(10), Word::int(300)),
            (Word::int(30), Word::int(400)),
        ])?;
        let outer = (*c)
            .heap
            .alloc_pmap(&[(Word::int(1), inner1), (Word::int(2), inner2)])?;
        let kf_swap = (*c)
            .heap
            .alloc_closure(tramp_pair_path_2 as *const () as usize, 2, &[])?;
        let kf_col = (*c)
            .heap
            .alloc_closure(tramp_collide_path as *const () as usize, 2, &[])?;
        let kf_skip = (*c)
            .heap
            .alloc_closure(tramp_skip_none as *const () as usize, 2, &[])?;
        let vf_add = (*c)
            .heap
            .alloc_closure(tramp_val_add1 as *const () as usize, 2, &[])?;

        let r1 = zed_jit_reindex_nested_owned(c, a, [outer, kf_swap].as_ptr(), 2, 2, 2);
        assert!(r1.is_heap_ptr());
        let _ = (*c).heap.dec_rc(r1);

        let r2 = zed_jit_reindex_nested_owned(c, a, [outer, kf_swap, vf_add].as_ptr(), 3, 2, 2);
        assert!(r2.is_heap_ptr());
        let _ = (*c).heap.dec_rc(r2);

        let r_col = zed_jit_reindex_nested_owned(c, a, [outer, kf_col].as_ptr(), 2, 2, 2);
        let _ = (*c).heap.dec_rc(r_col);
        let r_skip = zed_jit_reindex_nested_owned(c, a, [outer, kf_skip].as_ptr(), 2, 2, 2);
        let _ = (*c).heap.dec_rc(r_skip);

        let r_bk = zed_jit_reindex_nested_owned(c, a, [outer, Word::int(5)].as_ptr(), 2, 2, 2);
        assert_eq!(r_bk, Word::atom(at.type_mismatch));
        let r_bv =
            zed_jit_reindex_nested_owned(c, a, [outer, kf_swap, Word::int(5)].as_ptr(), 3, 2, 2);
        assert_eq!(r_bv, Word::atom(at.type_mismatch));
        let r_nm = zed_jit_reindex_nested_owned(c, a, [Word::int(1), kf_swap].as_ptr(), 2, 2, 2);
        assert_eq!(r_nm, Word::atom(at.type_mismatch));

        for delta in [32u64, 128, 256, 512, 768] {
            let mut oom = RtContext::with_limits(64, 600 + delta);
            let Ok(oi1) = oom
                .heap
                .alloc_pmap(&[(Word::int(10), Word::int(1)), (Word::int(20), Word::int(2))])
            else {
                continue;
            };
            let Ok(oi2) = oom
                .heap
                .alloc_pmap(&[(Word::int(30), Word::int(3)), (Word::int(40), Word::int(4))])
            else {
                let _ = oom.heap.dec_rc(oi1);
                continue;
            };
            let Ok(oout) = oom
                .heap
                .alloc_pmap(&[(Word::int(1), oi1), (Word::int(2), oi2)])
            else {
                let _ = oom.heap.dec_rc(oi1);
                let _ = oom.heap.dec_rc(oi2);
                continue;
            };
            let Ok(okf) = oom
                .heap
                .alloc_closure(tramp_pair_path_2 as *const () as usize, 2, &[])
            else {
                let _ = oom.heap.dec_rc(oout);
                let _ = oom.heap.dec_rc(oi1);
                let _ = oom.heap.dec_rc(oi2);
                continue;
            };
            let r_oom =
                zed_jit_reindex_nested_owned(&raw mut oom, a, [oout, okf].as_ptr(), 2, 2, 2);
            let _ = oom.heap.dec_rc(r_oom);
            for w in [okf, oout, oi1, oi2] {
                let _ = oom.heap.dec_rc(w);
            }
            assert_eq!(oom.heap.live_objects(), 0);
        }

        for w in [vf_add, kf_skip, kf_col, kf_swap, outer, inner1, inner2] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);
    }
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "5-arg closure trampoline for rt_remap_nested invoke_closure_many"
)]
unsafe extern "C" fn c4_tramp_5arg_pair(
    ctx: *mut zed_rt::RtContext,
    _ct: u64,
    _cp: u64,
    args_ptr: *const zed_rt::Word,
    n_args: usize,
) -> zed_rt::Word {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let c = &mut *ctx;
        let args = std::slice::from_raw_parts(args_ptr, n_args);
        let res = if args.len() >= 2 {
            c.heap
                .alloc_tuple(&[args[0], args[1]])
                .unwrap_or(zed_rt::Word::unit())
        } else {
            zed_rt::Word::unit()
        };
        for &w in args {
            let _ = c.heap.dec_rc(w);
        }
        res
    }
}

#[expect(
    unsafe_code,
    reason = "1-arg closure returning unit or int or atom for decode_out_path"
)]
unsafe extern "C" fn c4_tramp_ret_const(
    ctx: *mut zed_rt::RtContext,
    _ct: u64,
    cp: u64,
    args_ptr: *const zed_rt::Word,
    n_args: usize,
) -> zed_rt::Word {
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let c = &mut *ctx;
        let args = std::slice::from_raw_parts(args_ptr, n_args);
        let clo = zed_rt::Word::from_raw_parts(zed_rt::tag::HEAP_PTR, cp);
        let cap = c
            .heap
            .closure_info(clo)
            .ok()
            .and_then(|(_, _, caps)| caps.first().copied())
            .unwrap_or(zed_rt::Word::unit());
        let _ = c.heap.inc_rc(cap);
        for &w in args {
            let _ = c.heap.dec_rc(w);
        }
        cap
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing remaining rt_remap_nested branches"
)]
fn c4_rt_remap_nested_deep_closure_and_error_edges() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rt_remap_nested::zed_jit_reindex_nested_owned;
    use zed_rt::{RtContext, Word};

    let mut ctx = RtContext::new(64);
    let at = crate::AtomTable::default();
    let c = &raw mut ctx;
    let a = &raw const at;

    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        // 1. in_depth=1, out_depth=1 with 1-arg key_fn and 1-arg val_fn
        let m1 = (*c).heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let kf1 = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            1,
            &[Word::int(99)],
        )?;
        let vf1 = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            1,
            &[Word::int(77)],
        )?;
        let r1 = zed_jit_reindex_nested_owned(c, a, [m1, kf1, vf1].as_ptr(), 3, 1, 1);
        let _ = (*c).heap.dec_rc(r1);

        // 2. in_depth=2 with empty inner map -> FlatEntry { path, leaf: None } + out_depth=1 returning unit -> Skip
        let empty_m = (*c).heap.alloc_pmap(&[])?;
        let m_empty_inner = (*c).heap.alloc_pmap(&[(Word::int(1), empty_m)])?;
        let kf_unit = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            2,
            &[Word::unit()],
        )?;
        let r_skip1 =
            zed_jit_reindex_nested_owned(c, a, [m_empty_inner, kf_unit].as_ptr(), 2, 2, 1);
        let _ = (*c).heap.dec_rc(r_skip1);
        // Same empty inner map with 3-arg (in_depth+1) closure -> dispatch_entry_fn returns Ok(None) -> Skip
        let kf3 = (*c)
            .heap
            .alloc_closure(c4_tramp_5arg_pair as *const () as usize, 3, &[])?;
        let r_skip3 = zed_jit_reindex_nested_owned(c, a, [m_empty_inner, kf3].as_ptr(), 2, 2, 2);
        let _ = (*c).heap.dec_rc(r_skip3);
        // Empty inner map with 2-arg closure returning 1-elem tuple -> out_path.len() < out_depth -> Push(out_path, None)
        let tup1 = (*c).heap.alloc_tuple(&[Word::int(5)])?;
        let kf_t1 =
            (*c).heap
                .alloc_closure(c4_tramp_ret_const as *const () as usize, 2, &[tup1])?;
        let r_partial =
            zed_jit_reindex_nested_owned(c, a, [m_empty_inner, kf_t1].as_ptr(), 2, 2, 2);
        let _ = (*c).heap.dec_rc(r_partial);

        // 3. decode_out_path error/skip arms (out_depth=2): non-tuple int, empty tuple, 3-tuple (> out_depth), user atom, arity mismatch
        let inner = (*c).heap.alloc_pmap(&[(Word::int(2), Word::int(20))])?;
        let outer = (*c).heap.alloc_pmap(&[(Word::int(1), inner)])?;
        let tup0 = (*c).heap.alloc_tuple(&[])?;
        let tup3 = (*c)
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let kf_int = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            2,
            &[Word::int(7)],
        )?;
        let kf_t0 =
            (*c).heap
                .alloc_closure(c4_tramp_ret_const as *const () as usize, 2, &[tup0])?;
        let kf_t3 =
            (*c).heap
                .alloc_closure(c4_tramp_ret_const as *const () as usize, 2, &[tup3])?;
        let kf_atom = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            2,
            &[Word::atom(at.not_found)],
        )?;
        let kf_bad_arity =
            (*c).heap
                .alloc_closure(c4_tramp_ret_const as *const () as usize, 7, &[tup1])?;
        for kf in [kf_int, kf_t0, kf_t3, kf_atom, kf_bad_arity] {
            let r = zed_jit_reindex_nested_owned(c, a, [outer, kf].as_ptr(), 2, 2, 2);
            let _ = (*c).heap.dec_rc(r);
        }

        // 4. in_depth=4 (5 args -> invoke_closure_many > 4 args!): direct fn_ptr, descriptor ptr (| 1), and null fn_ptr
        let l4 = (*c).heap.alloc_pmap(&[(Word::int(4), Word::int(40))])?;
        let l3 = (*c).heap.alloc_pmap(&[(Word::int(3), l4)])?;
        let l2 = (*c).heap.alloc_pmap(&[(Word::int(2), l3)])?;
        let l1 = (*c).heap.alloc_pmap(&[(Word::int(1), l2)])?;
        let kf5_dir = (*c)
            .heap
            .alloc_closure(c4_tramp_5arg_pair as *const () as usize, 5, &[])?;
        let desc: [usize; 2] = [0, c4_tramp_5arg_pair as *const () as usize];
        let desc_tagged = (&raw const desc as usize) | 1usize;
        let kf5_desc = (*c).heap.alloc_closure(desc_tagged, 5, &[])?;
        let desc_null: [usize; 2] = [0, 0];
        let kf5_desc_null =
            (*c).heap
                .alloc_closure((&raw const desc_null as usize) | 1usize, 5, &[])?;
        let kf5_zero = (*c).heap.alloc_closure(0, 5, &[])?;
        for kf in [kf5_dir, kf5_desc, kf5_desc_null, kf5_zero] {
            let r = zed_jit_reindex_nested_owned(c, a, [l1, kf].as_ptr(), 2, 4, 2);
            let _ = (*c).heap.dec_rc(r);
        }

        for w in [
            kf5_zero,
            kf5_desc_null,
            kf5_desc,
            kf5_dir,
            l1,
            l2,
            l3,
            l4,
            kf_bad_arity,
            kf_atom,
            kf_t3,
            kf_t0,
            kf_int,
            tup3,
            tup0,
            outer,
            inner,
            kf_t1,
            tup1,
            kf3,
            kf_unit,
            m_empty_inner,
            empty_m,
            vf1,
            kf1,
            m1,
        ] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing is_prefix_path and remaining rt_remap_nested branches"
)]
fn c4_rt_remap_nested_prefix_and_empty_closure() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rt_remap_nested::zed_jit_reindex_nested_owned;
    use zed_rt::{RtContext, Word};

    let mut ctx = RtContext::new(64);
    let at = crate::AtomTable::default();
    let c = &raw mut ctx;
    let a = &raw const at;

    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        // 1. Empty outer map -> hits line 420
        let empty_outer = (*c).heap.alloc_pmap(&[])?;
        let kf_dummy = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            2,
            &[Word::int(1)],
        )?;
        let r_empty = zed_jit_reindex_nested_owned(c, a, [empty_outer, kf_dummy].as_ptr(), 2, 2, 2);
        let _ = (*c).heap.dec_rc(r_empty);

        // 2. Prefix path + full path sharing prefix [1]:
        //    outer = { 1 -> {}, 2 -> { 10 -> 100, 11 -> 110 } }
        //    key_fn(kp, v): if v == unit -> (1,) else -> (1, v)
        //    This exercises is_prefix_path (line 338-347), continue (line 368), and grp_end += 1 (line 440)!
        unsafe extern "C" fn tramp_prefix_or_full(
            ctx: *mut RtContext,
            _ct: u64,
            _cp: u64,
            args_ptr: *const Word,
            n_args: usize,
        ) -> Word {
            // SAFETY: valid test RtContext pointer and heap words owned by this test.
            unsafe {
                let c = &mut *ctx;
                let args = std::slice::from_raw_parts(args_ptr, n_args);
                let v = args.get(1).copied().unwrap_or(Word::unit());
                let res = if v.is_unit() {
                    c.heap.alloc_tuple(&[Word::int(1)]).unwrap_or(Word::unit())
                } else {
                    c.heap
                        .alloc_tuple(&[Word::int(1), v])
                        .unwrap_or(Word::unit())
                };
                for &w in args {
                    let _ = c.heap.dec_rc(w);
                }
                res
            }
        }
        let inner_nonempty = (*c).heap.alloc_pmap(&[
            (Word::int(10), Word::int(100)),
            (Word::int(11), Word::int(110)),
        ])?;
        let outer_mix = (*c)
            .heap
            .alloc_pmap(&[(Word::int(1), empty_outer), (Word::int(2), inner_nonempty)])?;
        let kf_mix = (*c)
            .heap
            .alloc_closure(tramp_prefix_or_full as *const () as usize, 2, &[])?;
        let r_mix = zed_jit_reindex_nested_owned(c, a, [outer_mix, kf_mix].as_ptr(), 2, 2, 2);
        let _ = (*c).heap.dec_rc(r_mix);

        // 3. val_fn with bad arity -> hits OutEntryRes::Abort in eval_flat_entry (line 246)
        let vf_bad = (*c).heap.alloc_closure(
            c4_tramp_ret_const as *const () as usize,
            7,
            &[Word::int(1)],
        )?;
        let r_vf_err =
            zed_jit_reindex_nested_owned(c, a, [outer_mix, kf_mix, vf_bad].as_ptr(), 3, 2, 2);
        let _ = (*c).heap.dec_rc(r_vf_err);

        for limit in (64u64..=1200).step_by(8) {
            let mut oom = RtContext::with_limits(64, limit);
            let oc = &raw mut oom;
            if let Ok(oe) = (*oc).heap.alloc_pmap(&[]) {
                if let Ok(oi) = (*oc).heap.alloc_pmap(&[
                    (Word::int(10), Word::int(100)),
                    (Word::int(11), Word::int(110)),
                ]) {
                    if let Ok(oo) = (*oc)
                        .heap
                        .alloc_pmap(&[(Word::int(1), oe), (Word::int(2), oi)])
                    {
                        unsafe extern "C" fn tramp_non_prefix(
                            ctx: *mut RtContext,
                            _ct: u64,
                            _cp: u64,
                            ap: *const Word,
                            n: usize,
                        ) -> Word {
                            // SAFETY: valid test RtContext pointer and heap words owned by this test.
                            unsafe {
                                let c = &mut *ctx;
                                let args = std::slice::from_raw_parts(ap, n);
                                let v = args.get(1).copied().unwrap_or(Word::unit());
                                let res = if v.is_unit() {
                                    c.heap.alloc_tuple(&[Word::int(99)]).unwrap_or(Word::unit())
                                } else {
                                    c.heap
                                        .alloc_tuple(&[Word::int(1), v])
                                        .unwrap_or(Word::unit())
                                };
                                for &w in args {
                                    let _ = c.heap.dec_rc(w);
                                }
                                res
                            }
                        }
                        if let Ok(okf) =
                            (*oc)
                                .heap
                                .alloc_closure(tramp_non_prefix as *const () as usize, 2, &[])
                        {
                            let ro =
                                zed_jit_reindex_nested_owned(oc, a, [oo, okf].as_ptr(), 2, 2, 2);
                            let _ = (*oc).heap.dec_rc(ro);
                            let _ = (*oc).heap.dec_rc(okf);
                        }
                        let _ = (*oc).heap.dec_rc(oo);
                    }
                    let _ = (*oc).heap.dec_rc(oi);
                }
                let _ = (*oc).heap.dec_rc(oe);
            }
            assert_eq!((*oc).heap.live_objects(), 0);
        }

        for w in [
            vf_bad,
            kf_mix,
            outer_mix,
            inner_nonempty,
            kf_dummy,
            empty_outer,
        ] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);
    }
    Ok(())
}
