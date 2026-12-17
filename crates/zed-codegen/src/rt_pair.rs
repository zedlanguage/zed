//! Pure C-ABI runtime shims for compact 24-byte `zed_rt::NichedPairNode` trees and
//! 56-byte slab-backed 2-tuples (`Wave O3-A` / `P0-5`). Zero Cranelift dependencies so
//! `libzed_aot_rt.a` embeds this module directly.

use zed_rt::{RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_shims::{atoms_ref, ctx_mut, or_atom};

/// Allocates a slab-backed 2-element `ObjTag::Tuple` taking ownership of `(w0, w1)` directly.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for owned-move 2-tuple slab allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_tuple_pair_new_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    t0: u64,
    p0: u64,
    t1: u64,
    p1: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and owned words `(w0, w1)` in `ctx.heap`.
    unsafe {
        let at = atoms_ref(atoms);
        let w0 = Word::from_raw_parts(t0, p0);
        let w1 = Word::from_raw_parts(t1, p1);
        let Some(c) = ctx_mut(ctx) else {
            return Word::atom(at.type_mismatch);
        };
        match c.heap.alloc_tuple_pair_owned(w0, w1) {
            Ok(w) => w,
            Err(_) => {
                let _ = c.heap.dec_rc(w0);
                let _ = c.heap.dec_rc(w1);
                Word::atom(at.alloc_failed)
            }
        }
    }
}

/// Allocates a compact 24-byte `NichedPairNode` taking ownership of `(left, right)`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for 24-byte NichedPairNode slab allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_alloc(
    ctx: *mut RtContext,
    left: u64,
    right: u64,
) -> u64 {
    // SAFETY: JIT caller provides a valid `ctx` and owned `(left, right)` that are each either
    // a sentinel (`0` or `(v & 7) == 1`) or a live `NichedPairNode` allocated on `ctx.heap`,
    // satisfying `RtHeap::dec_rc_niched_pair` on the OOM rollback path.
    unsafe {
        let Some(c) = ctx_mut(ctx) else {
            return 0;
        };
        match c.heap.alloc_niched_pair(left, right) {
            Ok(raw) => raw,
            Err(_) => {
                let _ = c.heap.dec_rc_niched_pair(left);
                let _ = c.heap.dec_rc_niched_pair(right);
                0
            }
        }
    }
}

/// Reuses a unique 24-byte `NichedPairNode` in place when `rc == 1`, else allocates from slab.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for 24-byte NichedPairNode Perceus reuse"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_reuse(
    ctx: *mut RtContext,
    old: u64,
    left: u64,
    right: u64,
) -> u64 {
    // SAFETY: JIT caller provides a valid `ctx` and owned `old`, `left`, `right` that are each
    // either a sentinel (`0` or `(v & 7) == 1`) or a live `NichedPairNode` allocated on
    // `ctx.heap`, satisfying `reuse_niched_pair` and error-path `dec_rc_niched_pair`.
    unsafe {
        let Some(c) = ctx_mut(ctx) else {
            return 0;
        };
        match c.heap.reuse_niched_pair(old, left, right) {
            Ok(raw) => raw,
            Err(zed_rt::RtError::OutOfMemory { .. }) => {
                let _ = c.heap.dec_rc_niched_pair(old);
                let _ = c.heap.dec_rc_niched_pair(left);
                let _ = c.heap.dec_rc_niched_pair(right);
                0
            }
            Err(_) => 0,
        }
    }
}

/// Iteratively drops a 24-byte `NichedPairNode` tree, skipping `0` / low-bit sentinels.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for 24-byte NichedPairNode teardown"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_drop(ctx: *mut RtContext, raw: u64) {
    // SAFETY: JIT caller provides a valid `ctx` and an owned `raw` that is either a sentinel
    // (`0` or `(raw & 7) == 1`) or a live `NichedPairNode` tree allocated on `ctx.heap`.
    unsafe {
        if let Some(c) = ctx_mut(ctx) {
            let _ = c.heap.dec_rc_niched_pair(raw);
        }
    }
}

/// Materializes a 24-byte `NichedPairNode` tree into a canonical `Word` at an external boundary.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for NichedPairNode -> Word boundary materialization"
)]
pub(crate) unsafe extern "C" fn zed_jit_niched_pair_to_word(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    raw: u64,
    sentinel_atom_id: u32,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and a live `raw` sentinel or
    // `NichedPairNode` tree allocated on `ctx.heap`, satisfying `niched_pair_to_word`.
    unsafe {
        let at = atoms_ref(atoms);
        let Some(c) = ctx_mut(ctx) else {
            return Word::atom(at.type_mismatch);
        };
        or_atom(
            c.heap.niched_pair_to_word(raw, sentinel_atom_id),
            at.alloc_failed,
        )
    }
}

/// Converts a canonical `Word` tree into a 24-byte `NichedPairNode` tree at an ABI boundary.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for Word -> NichedPairNode boundary unboxing"
)]
pub(crate) unsafe extern "C" fn zed_jit_word_to_niched_pair(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
    sentinel_atom_id: u32,
) -> u64 {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and a live `Word` tree whose heap
    // pointers belong to `ctx.heap`, satisfying `word_to_niched_pair`.
    unsafe {
        let _ = atoms_ref(atoms);
        let Some(c) = ctx_mut(ctx) else {
            return 0;
        };
        let word = Word::from_raw_parts(w_tag, w_payload);
        c.heap
            .word_to_niched_pair(word, sentinel_atom_id)
            .unwrap_or(0)
    }
}

#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "unit tests exercising internal C-ABI runtime shims"
)]
mod c1_cov_tests {
    use std::ptr;
    use zed_rt::{RtContext, Word, builtin_atom, tag};

    use crate::AtomTable;
    use crate::rt_arith::{zed_jit_const_bigint, zed_jit_i64_rem_pos, zed_jit_prim_unary};
    use crate::rt_atoms_hole::{zed_jit_translate_port_word, zed_jit_write_hole_slot_owned};
    use crate::rt_join_ops::zed_jit_join3_owned;
    use crate::rt_join_seq::{extract_seq_words_res, invoke_closure_borrowed};

    #[test]
    fn c1_arith_and_atoms_hole_edges() {
        let mut ctx = RtContext::new(256);
        let at = AtomTable::default();
        assert_eq!(zed_jit_i64_rem_pos(7, 0), 0);
        // SAFETY: Valid ctx/atoms and intentional edge inputs.
        unsafe {
            let bad_bi = [1u8, 2, 3];
            assert!(
                zed_jit_const_bigint(&mut ctx, &at, 1, bad_bi.as_ptr(), bad_bi.len())
                    .as_atom()
                    .is_some()
            );
            let neg_bi = 5u64.to_le_bytes();
            let neg_w = zed_jit_const_bigint(&mut ctx, &at, -1, neg_bi.as_ptr(), neg_bi.len());
            assert!(crate::rt_arith::word_to_int(&ctx, neg_w).is_some());
            let _ = ctx.heap.dec_rc(neg_w);

            assert!(
                zed_jit_prim_unary(ptr::null_mut(), 6, &at, tag::INT, 1)
                    .as_atom()
                    .is_some()
            );
            let err_a = Word::atom(at.div_by_zero);
            assert_eq!(
                zed_jit_prim_unary(&mut ctx, 6, &at, err_a.tag(), err_a.payload_bits()).as_atom(),
                Some(at.div_by_zero)
            );
            assert_eq!(
                zed_jit_prim_unary(&mut ctx, 22, &at, tag::INT, 5).as_int(),
                Some(!5)
            );
            assert!(
                zed_jit_prim_unary(&mut ctx, 99, &at, tag::INT, 5)
                    .as_atom()
                    .is_some()
            );
            let f_neg = Word::f64(-3.5);
            assert_eq!(
                zed_jit_prim_unary(&mut ctx, 7, &at, f_neg.tag(), f_neg.payload_bits()).as_f64(),
                Some(3.5)
            );
            assert_eq!(
                zed_jit_prim_unary(&mut ctx, 6, &at, f_neg.tag(), f_neg.payload_bits()).as_f64(),
                Some(3.5)
            );

            let all_builtins = [
                builtin_atom::DIV_BY_ZERO,
                builtin_atom::INT_OVERFLOW,
                builtin_atom::OUT_OF_BOUNDS,
                builtin_atom::NOT_FOUND,
                builtin_atom::STACK_OVERFLOW,
                builtin_atom::TYPE_MISMATCH,
                builtin_atom::ALLOC_FAILED,
                builtin_atom::INVALID_UTF8,
                builtin_atom::ARITY_MISMATCH,
                builtin_atom::TIMEOUT,
                builtin_atom::PERMISSION_DENIED,
                builtin_atom::IO_ERROR,
                builtin_atom::REPLAY_MISMATCH,
                builtin_atom::INVALID_LIMIT,
                builtin_atom::OK,
                builtin_atom::FULL,
                builtin_atom::BREAKER_OPEN,
                builtin_atom::CONTRACT_MISMATCH,
                builtin_atom::COLLISION,
                builtin_atom::NOT_FINITE,
                builtin_atom::EMPTY,
                builtin_atom::RATE_LIMITED,
                builtin_atom::PMU_UNAVAILABLE,
                builtin_atom::PMU_MULTIPLEXED,
                99_999,
            ];
            for code in all_builtins {
                assert!(
                    zed_jit_translate_port_word(&at, tag::ATOM, u64::from(code))
                        .as_atom()
                        .is_some()
                );
            }
            assert_eq!(
                zed_jit_translate_port_word(&at, tag::INT, 42).as_int(),
                Some(42)
            );

            let h_null =
                zed_jit_write_hole_slot_owned(ptr::null_mut(), &at, 0, 0, tag::INT, 0, tag::INT, 1);
            assert!(h_null.as_atom().is_some());
            let h_tm =
                zed_jit_write_hole_slot_owned(&mut ctx, &at, tag::INT, 1, tag::INT, 0, tag::INT, 2);
            assert_eq!(h_tm.as_atom(), Some(at.type_mismatch));
            let tup = ctx.heap.alloc_tuple(&[Word::int(1)]).unwrap();
            let h_oob = zed_jit_write_hole_slot_owned(
                &mut ctx,
                &at,
                tup.tag(),
                tup.payload_bits(),
                tag::INT,
                9,
                tag::INT,
                2,
            );
            assert_eq!(h_oob.as_atom(), Some(at.out_of_bounds));
            let _ = ctx.heap.dec_rc(tup);
        }
    }

    #[test]
    fn c1_join_ops_and_seq_edges() {
        let mut ctx = RtContext::new(256);
        let at = AtomTable::default();
        // SAFETY: Valid ctx/atoms and heap-allocated collections.
        unsafe {
            assert!(
                zed_jit_join3_owned(ptr::null_mut(), &at, ptr::null(), 0)
                    .as_atom()
                    .is_some()
            );
            let bad_arity = [Word::int(0)];
            assert_eq!(
                zed_jit_join3_owned(&mut ctx, &at, bad_arity.as_ptr(), bad_arity.len()).as_atom(),
                Some(at.arity_mismatch)
            );
            let m1 = ctx
                .heap
                .alloc_pmap(&[(Word::int(1), Word::int(10))])
                .unwrap();
            let m2 = ctx
                .heap
                .alloc_pmap(&[(Word::int(1), Word::int(20))])
                .unwrap();
            let cfg_assert_empty = Word::int(2 << 2);
            let prop_args = [Word::atom(at.div_by_zero), m2, cfg_assert_empty];
            assert_eq!(
                zed_jit_join3_owned(&mut ctx, &at, prop_args.as_ptr(), 3).as_atom(),
                Some(at.div_by_zero)
            );
            let bad_l = [Word::int(9), m2, cfg_assert_empty];
            assert!(
                zed_jit_join3_owned(&mut ctx, &at, bad_l.as_ptr(), 3)
                    .as_atom()
                    .is_some()
            );
            let bad_r = [m1, Word::int(9), cfg_assert_empty];
            assert!(
                zed_jit_join3_owned(&mut ctx, &at, bad_r.as_ptr(), 3)
                    .as_atom()
                    .is_some()
            );
            let ae_args = [m1, m2, cfg_assert_empty];
            assert!(
                zed_jit_join3_owned(&mut ctx, &at, ae_args.as_ptr(), 3)
                    .as_atom()
                    .is_some()
            );

            let fi = ctx.heap.alloc_flat_i64(&[1, 2], 2).unwrap();
            let ff = ctx.heap.alloc_flat_f64(&[1.0, 2.0], 2).unwrap();
            let pv = ctx.heap.alloc_pvec(&[Word::int(3)]).unwrap();
            let bb = ctx.heap.alloc_bytes(&[b'a'; 16]).unwrap();
            let bs = ctx.heap.alloc_bytes(b"xy").unwrap();
            for c in [fi, ff, pv, m1, bb, bs] {
                assert!(extract_seq_words_res(&ctx, c).is_ok());
            }
            assert!(
                invoke_closure_borrowed(&mut ctx, &at, Word::int(1), &[Word::int(2)])
                    .as_atom()
                    .is_some()
            );
            let clo_null = ctx.heap.alloc_closure(0, 1, &[]).unwrap();
            assert!(
                invoke_closure_borrowed(&mut ctx, &at, clo_null, &[Word::int(2)])
                    .as_atom()
                    .is_some()
            );
            let clo_bad_dp = ctx.heap.alloc_closure(1, 1, &[]).unwrap();
            assert!(
                invoke_closure_borrowed(&mut ctx, &at, clo_bad_dp, &[Word::int(2)])
                    .as_atom()
                    .is_some()
            );
            for w in [m1, m2, fi, ff, pv, bb, bs, clo_null, clo_bad_dp] {
                let _ = ctx.heap.dec_rc(w);
            }
        }
    }
}
