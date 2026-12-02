//! Direct unit coverage for `rt_join_scan`, `rt_join_ops`, and `rt_join_nway`
//! error and edge branches.

use std::ptr::{null, null_mut};

use zed_rt::{Word, builtin_atom};

use crate::rt_join_nway::{zed_jit_join_nway_owned, zed_jit_seq_filter_owned};
use crate::rt_join_ops::{zed_jit_join_diff_owned, zed_jit_join3_owned};
use crate::rt_join_scan::zed_jit_prefix_scan_owned;
use crate::rt_join_tests::make_ctx_and_atoms;

#[expect(
    unsafe_code,
    reason = "unit testing C-ABI rt_join_scan, rt_join_ops, and rt_join_nway shims"
)]
#[test]
fn rt_join_scan_ops_and_nway_error_and_edge_branches() -> Result<(), Box<dyn std::error::Error>> {
    let (mut ctx, at) = make_ctx_and_atoms();
    let boom = Word::atom(999);

    // SAFETY: Direct unit tests on C-ABI shims with valid `ctx`/`at` or intentional null guards.
    unsafe {
        // Null ctx & arity guards.
        assert_eq!(
            zed_jit_prefix_scan_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_join3_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_join_diff_owned(null_mut(), &raw const at, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_join_nway_owned(null_mut(), &raw const at, null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_seq_filter_owned(null_mut(), &raw const at, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        let seq = ctx.heap.alloc_pam_seq(&[Word::int(1), Word::int(2)])?;
        let seq_atom = ctx.heap.alloc_pam_seq(&[Word::int(1), boom])?;
        let bad_seq = ctx.heap.alloc_pam_seq(&[Word::bool(true), Word::int(2)])?;
        let f_seq = ctx.heap.alloc_pam_seq(&[Word::f64(1.0), Word::f64(2.0)])?;
        let f_atom_seq = ctx.heap.alloc_pam_seq(&[Word::f64(1.0), boom])?;
        let b_seq = ctx
            .heap
            .alloc_pam_seq(&[Word::bool(true), Word::bool(false)])?;
        let m1 = ctx.heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let pset = ctx.heap.alloc_pset(&[Word::int(1), Word::int(2)])?;

        // PrefixScan error & fast-op branches (linear, canonical tree, Blelloch fallback).
        assert_eq!(
            zed_jit_prefix_scan_owned(&raw mut ctx, &raw const at, [seq].as_ptr(), 1),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [boom, Word::int(0), Word::unit()].as_ptr(),
                3
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), Word::int(0), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(1), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq_atom, Word::int(1 << 5), Word::unit()].as_ptr(),
                3
            ),
            boom
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(31 << 5), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [bad_seq, Word::int(1 << 5), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(8 << 5), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(11 << 5), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_seq, Word::int(1 | (1 << 2) | (11 << 5)), Word::unit()].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_atom_seq, Word::int((1 << 2) | (11 << 5)), Word::unit()].as_ptr(),
                3
            ),
            boom
        );
        for op in [1i64, 2, 3, 4, 5, 6, 7] {
            let r = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int(op << 5), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r)?;
        }
        for op in [8i64, 9, 10] {
            let r = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [b_seq, Word::int(op << 5), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r)?;
        }
        for op in [11i64, 12, 13, 14] {
            let r = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_seq, Word::int((1 << 2) | (op << 5)), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r)?;
        }
        // Blelloch #parallel direct paths: all int ops, bool ops, f64 min/max (incl/excl + init + fallback).
        for op in [1i64, 2, 3, 4, 5, 6, 7] {
            let r1 = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [seq, Word::int((2 << 2) | (op << 5)), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r1)?;
            let r2 = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [
                    seq,
                    Word::int(1 | (2 << 2) | 16 | (op << 5)),
                    Word::unit(),
                    Word::int(0),
                ]
                .as_ptr(),
                4,
            );
            ctx.heap.dec_rc(r2)?;
        }
        for op in [8i64, 9, 10] {
            let r1 = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [b_seq, Word::int((2 << 2) | (op << 5)), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r1)?;
            let r2 = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [
                    b_seq,
                    Word::int(1 | (2 << 2) | 16 | (op << 5)),
                    Word::unit(),
                    Word::bool(false),
                ]
                .as_ptr(),
                4,
            );
            ctx.heap.dec_rc(r2)?;
        }
        for op in [13i64, 14] {
            let r1 = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [f_seq, Word::int((2 << 2) | (op << 5)), Word::unit()].as_ptr(),
                3,
            );
            ctx.heap.dec_rc(r1)?;
            let r2 = zed_jit_prefix_scan_owned(
                &raw mut ctx,
                &raw const at,
                [
                    f_seq,
                    Word::int(1 | (2 << 2) | 16 | (op << 5)),
                    Word::unit(),
                    Word::f64(0.0),
                ]
                .as_ptr(),
                4,
            );
            ctx.heap.dec_rc(r2)?;
        }
        // Blelloch fallback when element type mismatches or fast_op is unsupported for Blelloch.
        let r_fb = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [f_seq, Word::int((2 << 2) | (11 << 5)), Word::unit()].as_ptr(),
            3,
        );
        ctx.heap.dec_rc(r_fb)?;
        let r_fb2 = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [bad_seq, Word::int((2 << 2) | (1 << 5)), Word::unit()].as_ptr(),
            3,
        );
        assert_eq!(r_fb2, Word::atom(at.type_mismatch));
        let r_fb3 = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [bad_seq, Word::int((2 << 2) | (8 << 5)), Word::unit()].as_ptr(),
            3,
        );
        assert_eq!(r_fb3, Word::atom(at.type_mismatch));
        let r_fb4 = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [bad_seq, Word::int((2 << 2) | (13 << 5)), Word::unit()].as_ptr(),
            3,
        );
        assert_eq!(r_fb4, Word::atom(at.type_mismatch));
        // Blelloch exclusive with non-init / overflow fallback.
        let r_big = zed_jit_prefix_scan_owned(
            &raw mut ctx,
            &raw const at,
            [
                seq,
                Word::int((2 << 2) | 16 | (1 << 5)),
                Word::unit(),
                Word::int(i64::MAX),
            ]
            .as_ptr(),
            4,
        );
        ctx.heap.dec_rc(r_big)?;

        // Join3 arity & bad-coll guards.
        assert_eq!(
            zed_jit_join3_owned(&raw mut ctx, &raw const at, [m1].as_ptr(), 1),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_join3_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(1), m1, Word::int(0)].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );

        // JoinDiff atom, non-map lhs/rhs with tmp cleanup.
        assert_eq!(
            zed_jit_join_diff_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                m1.tag(),
                m1.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_join_diff_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                m1.tag(),
                m1.payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_diff_owned(
                &raw mut ctx,
                &raw const at,
                pset.tag(),
                pset.payload_bits(),
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                Word::int(0).tag(),
                Word::int(0).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        // JoinNWay arity, atom, invalid mode, bad coll, bad interval/range arity & bad tuple shapes.
        assert_eq!(
            zed_jit_join_nway_owned(&raw mut ctx, &raw const at, [Word::int(0)].as_ptr(), 1),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(0), boom, m1].as_ptr(),
                3
            ),
            boom
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(99), m1, m1].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(0), Word::int(1), m1].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(&raw mut ctx, &raw const at, [Word::int(2), seq].as_ptr(), 2),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(2), Word::int(1), seq].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(2), seq, seq].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(&raw mut ctx, &raw const at, [Word::int(4), seq].as_ptr(), 2),
            Word::atom(at.arity_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(4), Word::int(1), seq].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_join_nway_owned(
                &raw mut ctx,
                &raw const at,
                [Word::int(4), seq, seq].as_ptr(),
                3
            ),
            Word::atom(at.type_mismatch)
        );

        // SeqFilter atom & non-collection guards.
        assert_eq!(
            zed_jit_seq_filter_owned(
                &raw mut ctx,
                &raw const at,
                boom.tag(),
                boom.payload_bits(),
                Word::unit().tag(),
                Word::unit().payload_bits()
            ),
            boom
        );
        assert_eq!(
            zed_jit_seq_filter_owned(
                &raw mut ctx,
                &raw const at,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                Word::unit().tag(),
                Word::unit().payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        let bad_coll = ctx.heap.alloc_bytes(&[1, 2])?;
        assert_eq!(
            zed_jit_seq_filter_owned(
                &raw mut ctx,
                &raw const at,
                bad_coll.tag(),
                bad_coll.payload_bits(),
                Word::unit().tag(),
                Word::unit().payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );

        for w in [
            seq, seq_atom, bad_seq, f_seq, f_atom_seq, b_seq, m1, pset, bad_coll,
        ] {
            ctx.heap.dec_rc(w)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
