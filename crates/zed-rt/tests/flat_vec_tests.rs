//! Comprehensive unit and integration tests for flat unboxed `i64`/`f64` arrays
//! (`ObjTag::FlatI64 = 20`, `ObjTag::FlatF64 = 21`), Perceus in-place reuse,
//! COW sharing, `2x` growth, transparent `PVec` promotion, cross-representation
//! equality/ordering/hashing, zero-copy `par_fold`, `O(1)` drop, and C-ABI shims.

use std::cmp::Ordering;
use std::ptr;

use zed_rt::abi::{
    zed_rt_array_get, zed_rt_array_len, zed_rt_array_make, zed_rt_array_new, zed_rt_array_push,
    zed_rt_array_set_reuse, zed_rt_array_slice, zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_dec_rc,
    zed_rt_inc_rc, zed_rt_live_objects, zed_rt_par_fold_seq_canonical,
};
use zed_rt::par_fold_rt::{par_fold_carrier, par_fold_op, par_fold_policy};
use zed_rt::{
    CANON_NAN_BITS, FLAT_PAYLOAD_OFFSET, FlatKind, ObjTag, OwnedWord, RtContext, RtError, RtHeap,
    Word, builtin_atom, canon_f64_bits, layout_on_cycle, object_layout,
};

#[test]
fn flat_layout_kinds_and_nan_canonicalization() {
    assert_eq!(FLAT_PAYLOAD_OFFSET, 24);
    assert_eq!(ObjTag::FlatI64 as u8, 20);
    assert_eq!(ObjTag::FlatF64 as u8, 21);
    assert!(!layout_on_cycle(ObjTag::FlatI64));
    assert!(!layout_on_cycle(ObjTag::FlatF64));
    assert_eq!(object_layout(ObjTag::FlatI64, 0).unwrap().size(), 24);
    assert_eq!(object_layout(ObjTag::FlatI64, 8).unwrap().size(), 24 + 64);
    assert_eq!(object_layout(ObjTag::FlatF64, 5).unwrap().size(), 24 + 40);
    assert_eq!(object_layout(ObjTag::FlatI64, 8).unwrap().align(), 8);
    assert_eq!(FlatKind::of_tag(ObjTag::FlatI64), Some(FlatKind::I64));
    assert_eq!(FlatKind::of_tag(ObjTag::FlatF64), Some(FlatKind::F64));
    assert_eq!(FlatKind::of_tag(ObjTag::Array), None);
    assert_eq!(FlatKind::of_word(Word::int(7)), Some(FlatKind::I64));
    assert_eq!(FlatKind::of_word(Word::f64(1.5)), Some(FlatKind::F64));
    assert_eq!(FlatKind::of_word(Word::bool(true)), None);
    assert_eq!(FlatKind::I64.obj_tag(), ObjTag::FlatI64);
    assert_eq!(FlatKind::F64.obj_tag(), ObjTag::FlatF64);
    assert_eq!(FlatKind::I64.bits_of(Word::f64(1.0)), None);
    assert_eq!(FlatKind::F64.bits_of(Word::int(1)), None);
    // Signaling and payload NaNs collapse to CANON_NAN_BITS; finite & signed zeros preserved.
    assert_eq!(canon_f64_bits(0x7ff8_1234_5678_9abc), CANON_NAN_BITS);
    assert_eq!(canon_f64_bits(0xfff0_0000_0000_0001), CANON_NAN_BITS);
    assert_eq!(canon_f64_bits((-0.0f64).to_bits()), (-0.0f64).to_bits());
    assert_eq!(canon_f64_bits(3.25f64.to_bits()), 3.25f64.to_bits());
}

#[test]
#[expect(unsafe_code, reason = "exercises unsafe raw-Word RtHeap flat_vec APIs")]
fn flat_i64_f64_set_push_pop_cow_growth_and_promotion() {
    // SAFETY: All Words in this test are allocated and released on `heap`.
    unsafe {
        let mut heap = RtHeap::new();

        // 1. FlatI64 creation, slices, indexing, OOB, Perceus in-place set & COW sharing.
        let mut a = heap.alloc_flat_i64(&[10, 20, 30], 4).unwrap();
        assert_eq!(heap.flat_kind(a), Some(FlatKind::I64));
        assert_eq!(heap.flat_len(a).unwrap(), 3);
        assert_eq!(heap.flat_capacity(a).unwrap(), 4);
        assert_eq!(heap.flat_i64_slice(a).unwrap(), &[10, 20, 30]);
        assert!(matches!(
            heap.flat_f64_slice(a),
            Err(RtError::TagMismatch {
                expected: ObjTag::FlatF64,
                actual: ObjTag::FlatI64
            })
        ));
        assert_eq!(heap.flat_get(a, 1).unwrap(), Word::int(20));
        assert!(matches!(
            heap.flat_get(a, 3),
            Err(RtError::OutOfBounds { index: 3, len: 3 })
        ));
        assert!(matches!(
            heap.flat_set(a, 3, Word::int(0)),
            Err(RtError::OutOfBounds { index: 3, len: 3 })
        ));

        let orig_ptr = a;
        let reuses0 = heap.stats().total_reuses;
        a = heap.flat_set(a, 1, Word::int(200)).unwrap();
        assert_eq!(a, orig_ptr, "unique flat_set must mutate in place");
        assert_eq!(heap.stats().total_reuses, reuses0 + 1);
        assert_eq!(heap.flat_i64_slice(a).unwrap(), &[10, 200, 30]);

        // In-place push into spare slot (len=3 < cap=4) -> zero alloc!
        let allocs_before = heap.stats().total_allocs;
        a = heap.flat_push(a, Word::int(40)).unwrap();
        assert_eq!(a, orig_ptr, "unique flat_push with len < cap reuses");
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.flat_len(a).unwrap(), 4);

        // Next push hits cap=4 -> grows to cap=8.
        a = heap.flat_push(a, Word::int(50)).unwrap();
        assert_ne!(a, orig_ptr);
        assert_eq!(heap.flat_len(a).unwrap(), 5);
        assert_eq!(heap.flat_capacity(a).unwrap(), 8);
        assert_eq!(heap.flat_i64_slice(a).unwrap(), &[10, 200, 30, 40, 50]);

        // Shared (rc == 2): set, push, pop must COW copy without aliasing `a`.
        heap.inc_rc(a).unwrap();
        let b = heap.flat_set(a, 0, Word::int(999)).unwrap();
        assert_ne!(b, a);
        assert_eq!(heap.flat_i64_slice(a).unwrap(), &[10, 200, 30, 40, 50]);
        assert_eq!(heap.flat_i64_slice(b).unwrap(), &[999, 200, 30, 40, 50]);
        heap.inc_rc(b).unwrap();
        let (b_popped, last) = heap.flat_pop(b).unwrap();
        assert_ne!(b_popped, b);
        assert_eq!(last, Word::int(50));
        assert_eq!(heap.flat_len(b).unwrap(), 5);
        assert_eq!(heap.flat_len(b_popped).unwrap(), 4);
        let (b_popped2, last2) = heap.flat_pop(b_popped).unwrap();
        assert_eq!(b_popped2, b_popped, "unique flat_pop shrinks in place");
        assert_eq!(last2, Word::int(40));

        // Transparent promotion to PVec on BigInt / f64 / Rope store & push.
        let big = heap.alloc_bigint(1, &[1, 1]).unwrap();
        let promoted_set = heap.flat_set(b_popped2, 0, big).unwrap();
        assert_eq!(heap.header(promoted_set).unwrap().tag, ObjTag::PVecRoot);
        assert_eq!(heap.pvec_get(promoted_set, 0).unwrap(), big);
        assert_eq!(heap.pvec_get(promoted_set, 1).unwrap(), Word::int(200));
        let promoted_push = heap.flat_push(b, Word::f64(1.5)).unwrap();
        assert_eq!(heap.header(promoted_push).unwrap().tag, ObjTag::PVecRoot);
        assert_eq!(heap.pvec_len(promoted_push).unwrap(), 6);
        assert_eq!(heap.pvec_get(promoted_push, 5).unwrap(), Word::f64(1.5));

        // Explicit flat_promote and self-aliasing flat_set(x, 0, x).
        let c = heap.alloc_flat_i64(&[7, 8], 2).unwrap();
        let c_prom = heap.flat_promote(c).unwrap();
        assert_eq!(heap.header(c_prom).unwrap().tag, ObjTag::PVecRoot);
        assert_eq!(heap.pvec_get(c_prom, 1).unwrap(), Word::int(8));

        let d = heap.alloc_flat_i64(&[1, 2], 2).unwrap();
        let d_self = heap.flat_set(d, 0, d).unwrap();
        assert_eq!(heap.header(d_self).unwrap().tag, ObjTag::PVecRoot);
        let inner = heap.pvec_get(d_self, 0).unwrap();
        assert_eq!(heap.flat_i64_slice(inner).unwrap(), &[1, 2]);

        // Atomic-RC flat array must NOT mutate in place.
        let e = heap.alloc_flat_i64(&[3, 4], 4).unwrap();
        heap.promote_rc_atomic(e).unwrap();
        let e2 = heap.flat_set(e, 0, Word::int(99)).unwrap();
        assert_ne!(e2, e);
        assert_eq!(heap.flat_i64_slice(e2).unwrap(), &[99, 4]);

        // FlatF64 creation, NaN canonicalization, reuse_from_words, slice, concat.
        let non_canon = f64::from_bits(0x7ff8_0000_0000_1234);
        let mut f = heap.alloc_flat_f64(&[1.25, non_canon, -0.0], 4).unwrap();
        assert_eq!(heap.flat_kind(f), Some(FlatKind::F64));
        assert_eq!(heap.flat_f64_slice(f).unwrap()[1].to_bits(), CANON_NAN_BITS);
        assert_eq!(
            heap.flat_f64_slice(f).unwrap()[2].to_bits(),
            (-0.0f64).to_bits()
        );
        let f_orig = f;
        f = heap
            .flat_reuse_from_words(f, &[Word::f64(2.5), Word::f64(3.5)])
            .unwrap()
            .unwrap();
        assert_eq!(f, f_orig);
        assert_eq!(heap.flat_f64_slice(f).unwrap(), &[2.5, 3.5]);
        assert!(
            heap.flat_reuse_from_words(f, &[Word::int(1)])
                .unwrap()
                .is_none()
        );
        let f_full = heap.flat_slice(f, 0, 2).unwrap();
        assert_eq!(f_full, f, "full slice retains in O(1)");
        let f_sub = heap.flat_slice(f, 1, 2).unwrap();
        assert_eq!(heap.flat_f64_slice(f_sub).unwrap(), &[3.5]);
        assert!(matches!(
            heap.flat_slice(f, 2, 1),
            Err(RtError::OutOfBounds { .. })
        ));
        let f_cat = heap.flat_concat(f, f_sub).unwrap().unwrap();
        assert_eq!(heap.flat_f64_slice(f_cat).unwrap(), &[2.5, 3.5, 3.5]);
        assert!(heap.flat_concat(f, a).unwrap().is_none());
        assert!(heap.flat_concat(Word::unit(), f).unwrap().is_none());

        // Empty flat pop -> OOB; empty alloc_flat_filled; singleton.
        let emp = heap.alloc_flat_filled(0, Word::int(0)).unwrap().unwrap();
        assert_eq!(heap.flat_i64_slice(emp).unwrap(), &[]);
        assert!(matches!(
            heap.flat_pop(emp),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));
        let emp_f = heap.alloc_flat_filled(0, Word::f64(0.0)).unwrap().unwrap();
        assert_eq!(heap.flat_f64_slice(emp_f).unwrap(), &[]);
        assert!(
            heap.alloc_flat_filled(3, Word::bool(true))
                .unwrap()
                .is_none()
        );
        let filled = heap.alloc_flat_filled(5, Word::int(42)).unwrap().unwrap();
        assert_eq!(heap.flat_i64_slice(filled).unwrap(), &[42, 42, 42, 42, 42]);
        let sing = heap.flat_singleton(Word::int(77)).unwrap().unwrap();
        assert_eq!(heap.flat_i64_slice(sing).unwrap(), &[77]);
        assert_eq!(heap.flat_capacity(sing).unwrap(), 4);
        assert!(heap.flat_singleton(Word::unit()).unwrap().is_none());

        // Acyclic O(1) drop telemetry check.
        let tel = heap.dec_rc_with_telemetry(filled).unwrap();
        assert_eq!(tel.freed_objects, 1);
        assert_eq!(tel.acyclic_bypassed, 1);
        assert_eq!(tel.queued_nodes, 0);

        for w in [
            a,
            big,
            promoted_set,
            promoted_push,
            c_prom,
            d_self,
            e2,
            f,
            f_full,
            f_sub,
            f_cat,
            emp,
            emp_f,
            sing,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "tests cross-tag Word equality, ordering, inspection, and par_fold"
)]
fn flat_equality_ordering_inspection_and_zero_copy_par_fold() {
    // SAFETY: All Words belong to `ctx.heap` and are released before exit.
    unsafe {
        let mut ctx = RtContext::default();
        let fi = ctx.heap.alloc_flat_i64(&[1, 2, 3], 3).unwrap();
        let fi2 = ctx.heap.alloc_flat_i64(&[1, 2, 4], 3).unwrap();
        let arr = ctx
            .heap
            .alloc_array(&[Word::int(1), Word::int(2), Word::int(3)])
            .unwrap();
        let pv = ctx
            .heap
            .alloc_pvec(&[Word::int(1), Word::int(2), Word::int(3)])
            .unwrap();
        assert!(ctx.heap.words_eq(fi, arr).unwrap());
        assert!(ctx.heap.words_eq(fi, pv).unwrap());
        assert!(ctx.heap.words_eq(arr, fi).unwrap());
        assert_eq!(ctx.heap.cmp_words(fi, fi2).unwrap(), Ordering::Less);
        assert_eq!(ctx.heap.cmp_words(fi2, pv).unwrap(), Ordering::Greater);

        // FlatF64 total_cmp (-0.0 < +0.0 < NaN) + OwnedWord inspection.
        let ff1 = ctx.heap.alloc_flat_f64(&[-0.0, 1.0], 2).unwrap();
        let ff2 = ctx.heap.alloc_flat_f64(&[0.0, 1.0], 2).unwrap();
        let ff_pv = ctx
            .heap
            .alloc_pvec(&[Word::f64(-0.0), Word::f64(1.0)])
            .unwrap();
        assert!(ctx.heap.words_eq(ff1, ff_pv).unwrap());
        assert_eq!(ctx.heap.cmp_words(ff1, ff2).unwrap(), Ordering::Less);

        // Safe OwnedWord inspection helpers.
        ctx.heap.inc_rc(fi).unwrap();
        let ow_i = OwnedWord::from_raw_word(&ctx.heap, fi).unwrap();
        assert_eq!(
            ctx.heap
                .inspect_flat_i64_slice(ow_i.as_ref(&ctx.heap).unwrap())
                .unwrap(),
            &[1, 2, 3]
        );
        assert_eq!(
            ctx.heap
                .inspect_flat_items(ow_i.as_ref(&ctx.heap).unwrap())
                .unwrap()
                .len(),
            3
        );
        ctx.heap.release(ow_i).unwrap();

        ctx.heap.inc_rc(ff1).unwrap();
        let ow_f = OwnedWord::from_raw_word(&ctx.heap, ff1).unwrap();
        assert_eq!(
            ctx.heap
                .inspect_flat_f64_slice(ow_f.as_ref(&ctx.heap).unwrap())
                .unwrap()
                .len(),
            2
        );
        ctx.heap.release(ow_f).unwrap();

        // Zero-copy par_fold on FlatI64 & FlatF64 across all ops and policies.
        let cptr: *mut RtContext = &mut ctx;
        let sum_i = zed_rt_par_fold_seq_canonical(
            cptr,
            fi,
            par_fold_op::ADD,
            0,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(sum_i, Word::int(6));
        let mul_i = zed_rt_par_fold_seq_canonical(
            cptr,
            fi2,
            par_fold_op::MUL,
            0,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(mul_i, Word::int(8));
        let max_i = zed_rt_par_fold_seq_canonical(
            cptr,
            fi2,
            par_fold_op::MAX,
            0,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(max_i, Word::int(4));
        let bad_carrier = zed_rt_par_fold_seq_canonical(
            cptr,
            fi,
            par_fold_op::ADD,
            u32::from(par_fold_carrier::F64) << 6,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(bad_carrier, Word::atom(builtin_atom::TYPE_MISMATCH));

        let sum_f = zed_rt_par_fold_seq_canonical(
            cptr,
            ff2,
            par_fold_op::ADD,
            u32::from(par_fold_policy::COMPENSATED_F64) << 4,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(sum_f, Word::f64(1.0));
        let exact_f = zed_rt_par_fold_seq_canonical(
            cptr,
            ff2,
            par_fold_op::ADD,
            u32::from(par_fold_policy::EXACT_F64) << 4,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(exact_f, Word::f64(1.0));
        let canon_f = zed_rt_par_fold_seq_canonical(
            cptr,
            ff2,
            par_fold_op::MAX,
            0,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(canon_f, Word::f64(1.0));

        // Empty flat par_fold returns identity.
        let emp_i = ctx.heap.alloc_flat_i64(&[], 0).unwrap();
        let emp_f = ctx.heap.alloc_flat_f64(&[], 0).unwrap();
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, emp_i, par_fold_op::ADD, 0, 99, 100),
            Word::int(0)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(
                cptr,
                emp_f,
                par_fold_op::ADD,
                u32::from(par_fold_carrier::F64) << 6,
                99,
                100
            ),
            Word::f64(-0.0)
        );

        for w in [fi, fi2, arr, pv, ff1, ff2, ff_pv, emp_i, emp_f] {
            ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI zed_rt_array_* flat array entrypoints"
)]
fn c_abi_array_make_new_push_set_slice_and_null_guards() {
    // SAFETY: Context created by `zed_rt_ctx_new` and freed after releasing all Words.
    unsafe {
        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        assert_eq!(zed_rt_array_make(ptr::null_mut(), 3, Word::int(0)), tm);
        assert_eq!(
            zed_rt_array_push(ptr::null_mut(), Word::unit(), Word::int(1)),
            tm
        );
        assert_eq!(zed_rt_array_slice(ptr::null_mut(), Word::unit(), 0, 0), tm);

        let ctx = zed_rt_ctx_new(64);
        let a = zed_rt_array_make(ctx, 4, Word::int(7));
        assert_eq!(zed_rt_array_len(ctx, a), 4);
        assert_eq!(zed_rt_array_get(ctx, a, 2), Word::int(7));
        let a = zed_rt_array_set_reuse(ctx, a, 2, Word::int(99));
        assert_eq!(zed_rt_array_get(ctx, a, 2), Word::int(99));
        let a = zed_rt_array_push(ctx, a, Word::int(100));
        assert_eq!(zed_rt_array_len(ctx, a), 5);
        assert_eq!(zed_rt_array_get(ctx, a, 4), Word::int(100));
        let sl = zed_rt_array_slice(ctx, a, 2, 5);
        assert_eq!(zed_rt_array_len(ctx, sl), 3);
        assert_eq!(zed_rt_array_get(ctx, sl, 0), Word::int(99));
        zed_rt_dec_rc(ctx, sl);
        zed_rt_dec_rc(ctx, a);

        // Non-scalar init falls back to Array; empty array + int push promotes to FlatI64.
        let b = zed_rt_array_make(ctx, 2, Word::bool(true));
        assert_eq!(zed_rt_array_len(ctx, b), 2);
        let b = zed_rt_array_push(ctx, b, Word::bool(false));
        assert_eq!(zed_rt_array_len(ctx, b), 3);
        zed_rt_dec_rc(ctx, b);

        let e = zed_rt_array_new(ctx, ptr::null(), 0);
        let e = zed_rt_array_push(ctx, e, Word::f64(2.25));
        assert_eq!(zed_rt_array_len(ctx, e), 1);
        assert_eq!(zed_rt_array_get(ctx, e, 0), Word::f64(2.25));
        zed_rt_inc_rc(ctx, e);
        let e2 = zed_rt_array_push(ctx, e, Word::f64(3.25));
        assert_eq!(zed_rt_array_len(ctx, e), 1);
        assert_eq!(zed_rt_array_len(ctx, e2), 2);
        zed_rt_dec_rc(ctx, e);
        zed_rt_dec_rc(ctx, e2);

        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "covers remaining flat_vec edge/OOM/tag-dispatch branches"
)]
fn flat_vec_edge_branches_oom_and_all_cabi_seq_tags() {
    // SAFETY: All Words belong to their respective `RtContext`s and are freed before exit.
    unsafe {
        let mut ctx = RtContext::default();
        let cptr: *mut RtContext = &mut ctx;

        // Scalar flat_kind -> None; empty flat_to_words; alloc_flat_from_words (empty/mixed/valid).
        assert_eq!(ctx.heap.flat_kind(Word::int(5)), None);
        let emp = ctx.heap.alloc_flat_i64(&[], 0).unwrap();
        assert!(ctx.heap.flat_to_words(emp).unwrap().is_empty());
        assert!(ctx.heap.alloc_flat_from_words(&[]).unwrap().is_none());
        assert!(
            ctx.heap
                .alloc_flat_from_words(&[Word::int(1), Word::f64(2.0)])
                .unwrap()
                .is_none()
        );
        let from_w = ctx
            .heap
            .alloc_flat_from_words(&[Word::int(1), Word::int(2)])
            .unwrap()
            .unwrap();
        assert_eq!(
            ctx.heap.flat_to_words(from_w).unwrap(),
            vec![Word::int(1), Word::int(2)]
        );

        // flat_for_each via pvec_for_each, prefix compare (len tie-break), reuse_from_words misses.
        let mut seen = Vec::new();
        ctx.heap.pvec_for_each(from_w, |w| seen.push(w)).unwrap();
        assert_eq!(seen, vec![Word::int(1), Word::int(2)]);
        let longer = ctx.heap.alloc_flat_i64(&[1, 2, 3], 3).unwrap();
        assert_eq!(ctx.heap.cmp_words(from_w, longer).unwrap(), Ordering::Less);
        assert!(
            ctx.heap
                .flat_reuse_from_words(from_w, &[Word::int(1), Word::int(2), Word::int(3)])
                .unwrap()
                .is_none()
        );
        let tup = ctx.heap.alloc_tuple(&[Word::int(1)]).unwrap();
        assert!(
            ctx.heap
                .flat_reuse_from_words(tup, &[Word::int(1)])
                .unwrap()
                .is_none()
        );

        // flat_push promoting with heap element (`Rope`)!
        let rope = ctx.heap.alloc_rope_str("promo").unwrap();
        let fi_p = ctx.heap.alloc_flat_i64(&[9], 2).unwrap();
        let promoted = ctx.heap.flat_push(fi_p, rope).unwrap();
        assert_eq!(ctx.heap.header(promoted).unwrap().tag, ObjTag::PVecRoot);

        // C-ABI zed_rt_array_* across Array, PVecRoot (empty & non-empty), PamSeq, and Tuple error!
        let arr_box = ctx.heap.alloc_array(&[Word::bool(true)]).unwrap();
        assert_eq!(zed_rt_array_len(cptr, arr_box), 1);
        assert_eq!(zed_rt_array_get(cptr, arr_box, 0), Word::bool(true));
        let arr_box = zed_rt_array_set_reuse(cptr, arr_box, 0, Word::bool(false));
        let arr_sl = zed_rt_array_slice(cptr, arr_box, 0, 1);
        assert_eq!(zed_rt_array_len(cptr, arr_sl), 1);

        let pv_emp = ctx.heap.alloc_pvec_empty().unwrap();
        let pv_flat = zed_rt_array_push(cptr, pv_emp, Word::int(11));
        assert_eq!(ctx.heap.header(pv_flat).unwrap().tag, ObjTag::FlatI64);
        let pv_non = ctx.heap.alloc_pvec(&[Word::bool(true)]).unwrap();
        assert_eq!(zed_rt_array_len(cptr, pv_non), 1);
        assert_eq!(zed_rt_array_get(cptr, pv_non, 0), Word::bool(true));
        let pv_non = zed_rt_array_set_reuse(cptr, pv_non, 0, Word::bool(false));
        let pv_non = zed_rt_array_push(cptr, pv_non, Word::int(2));
        let pv_sl = zed_rt_array_slice(cptr, pv_non, 0, 1);
        assert_eq!(zed_rt_array_len(cptr, pv_sl), 1);

        let pam = ctx
            .heap
            .alloc_pam_seq(&[Word::int(5), Word::int(6)])
            .unwrap();
        assert_eq!(zed_rt_array_len(cptr, pam), 2);
        assert_eq!(zed_rt_array_get(cptr, pam, 1), Word::int(6));

        let heap_made = zed_rt_array_make(cptr, 2, rope);
        assert_eq!(zed_rt_array_len(cptr, heap_made), 2);

        let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
        assert_eq!(zed_rt_array_len(cptr, tup), -1);
        assert_eq!(zed_rt_array_get(cptr, tup, 0), tm);
        assert_eq!(zed_rt_array_set_reuse(cptr, tup, 0, Word::int(1)), tm);
        assert_eq!(zed_rt_array_push(cptr, tup, Word::int(1)), tm);
        assert_eq!(zed_rt_array_slice(cptr, tup, 0, 1), tm);

        // Zero-copy par_fold MUL overflow & FlatF64 carrier mismatch & BIT_XOR!
        let ovf_arr = ctx.heap.alloc_flat_i64(&[i64::MAX, 2], 2).unwrap();
        assert_eq!(
            zed_rt_par_fold_seq_canonical(
                cptr,
                ovf_arr,
                par_fold_op::MUL,
                0,
                builtin_atom::OUT_OF_BOUNDS,
                builtin_atom::TYPE_MISMATCH,
            ),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        let xor_i = zed_rt_par_fold_seq_canonical(
            cptr,
            longer,
            par_fold_op::BIT_XOR,
            0,
            builtin_atom::OUT_OF_BOUNDS,
            builtin_atom::TYPE_MISMATCH,
        );
        assert_eq!(xor_i, Word::int(0));
        let ff = ctx.heap.alloc_flat_f64(&[1.0, 2.0], 2).unwrap();
        assert_eq!(
            zed_rt_par_fold_seq_canonical(
                cptr,
                ff,
                par_fold_op::ADD,
                u32::from(par_fold_carrier::INT) << 6,
                builtin_atom::OUT_OF_BOUNDS,
                builtin_atom::TYPE_MISMATCH,
            ),
            tm
        );

        for w in [
            emp, from_w, longer, tup, rope, promoted, arr_box, arr_sl, pv_flat, pv_non, pv_sl, pam,
            heap_made, ovf_arr, ff,
        ] {
            ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(ctx.heap.live_objects(), 0);

        // OOM rollback on flat_clone_range & zed_rt_array_push(Array) -> zero leaks!
        let mut oom_ctx = RtContext::with_limits(64, 64);
        let oom_a = oom_ctx.heap.alloc_flat_i64(&[1, 2], 2).unwrap();
        assert!(oom_ctx.heap.flat_push(oom_a, Word::int(3)).is_err());
        oom_ctx.heap.inc_rc(oom_a).unwrap();
        assert!(oom_ctx.heap.flat_set(oom_a, 0, Word::int(9)).is_err());
        assert!(oom_ctx.heap.flat_pop(oom_a).is_err());
        assert!(oom_ctx.heap.flat_slice(oom_a, 0, 1).is_err());
        assert!(oom_ctx.heap.flat_concat(oom_a, oom_a).is_err());
        assert!(oom_ctx.heap.flat_promote(oom_a).is_err());
        oom_ctx.heap.dec_rc(oom_a).unwrap();
        oom_ctx.heap.dec_rc(oom_a).unwrap();
        let oom_arr = oom_ctx.heap.alloc_array(&[Word::bool(true)]).unwrap();
        assert_eq!(
            zed_rt_array_push(&raw mut oom_ctx, oom_arr, Word::bool(false)),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        oom_ctx.heap.dec_rc(oom_arr).unwrap();
        assert_eq!(oom_ctx.heap.live_objects(), 0);

        // Non-flat tag/scalar error paths & zero-budget allocation errors.
        let mut z = RtHeap::with_memory_limit(0);
        assert!(z.alloc_flat_i64(&[1], 1).is_err());
        assert!(z.alloc_flat_f64(&[1.0], 1).is_err());
        assert!(z.flat_singleton(Word::int(1)).is_err());
        assert!(z.alloc_flat_i64(&[], usize::MAX).is_err());
        assert!(z.alloc_flat_filled(usize::MAX, Word::int(0)).is_err());
        assert!(z.alloc_flat_filled(1, Word::int(0)).is_err());
        let mut z_ctx = RtContext::with_limits(64, 0);
        assert_eq!(
            zed_rt_array_make(&raw mut z_ctx, 4, Word::int(1)),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        let null_ptr = Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0);
        assert_eq!(
            zed_rt_array_make(&raw mut z_ctx, 2, null_ptr),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert!(z.flat_len(Word::int(0)).is_err());
        assert!(z.flat_get(Word::int(0), 0).is_err());
        assert!(z.flat_to_words(Word::int(0)).is_err());
        assert!(z.flat_i64_slice(Word::int(0)).is_err());
        assert!(z.flat_f64_slice(Word::int(0)).is_err());
        assert!(z.flat_set(Word::int(0), 0, Word::int(1)).is_err());
        assert!(z.flat_push(Word::int(0), Word::int(1)).is_err());
        assert!(z.flat_pop(Word::int(0)).is_err());
        assert!(z.flat_slice(Word::int(0), 0, 0).is_err());
        assert!(z.flat_promote(Word::int(0)).is_err());
        assert!(z.flat_capacity(Word::int(0)).is_err());
        let mut bad_h = RtHeap::new();
        let ok_a = bad_h.alloc_flat_i64(&[1], 2).unwrap();
        assert!(bad_h.flat_set(ok_a, 0, null_ptr).is_err());
        assert!(bad_h.flat_push(ok_a, null_ptr).is_err());
        bad_h.dec_rc(ok_a).unwrap();
        assert_eq!(bad_h.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "verifies bit-identical SerialBackend vs PooledBackend parity on FlatI64/FlatF64"
)]
fn flat_vec_fold_serial_and_pooled_parity_and_overflow() {
    use zed_rt::abi::zed_rt_fold_seq_serial;
    // SAFETY: All Words belong to `ctx.heap` and are released before exit.
    unsafe {
        let mut ctx = RtContext::default();
        let cptr: *mut RtContext = &mut ctx;
        let w2: u32 = 2 << 16;
        let emp = builtin_atom::OUT_OF_BOUNDS;
        let tm = builtin_atom::TYPE_MISMATCH;

        let fi = ctx.heap.alloc_flat_i64(&[3, 5, 7, 11], 0).unwrap();
        let fi_ov = ctx.heap.alloc_flat_i64(&[i64::MAX, 2], 0).unwrap();
        let ff = ctx
            .heap
            .alloc_flat_f64(&[1e16, 1.0, -1e16, 2.5], 0)
            .unwrap();

        for (op, expected) in [
            (par_fold_op::ADD, Word::int(26)),
            (par_fold_op::MUL, Word::int(1155)),
            (par_fold_op::MIN, Word::int(3)),
        ] {
            let s = zed_rt_fold_seq_serial(cptr, fi, op, 0, emp, tm);
            let p = zed_rt_par_fold_seq_canonical(cptr, fi, op, w2, emp, tm);
            assert_eq!(s, expected);
            assert_eq!(p, expected);
        }
        // MUL overflow on both serial and pooled paths.
        assert_eq!(
            zed_rt_fold_seq_serial(cptr, fi_ov, par_fold_op::MUL, 0, emp, tm),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, fi_ov, par_fold_op::MUL, w2, emp, tm),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );

        // FlatF64 across CanonicalTree, Compensated, and Exact policies on both backends.
        for (op, pol) in [
            (par_fold_op::MAX, par_fold_policy::CANONICAL_TREE),
            (par_fold_op::ADD, par_fold_policy::COMPENSATED_F64),
            (par_fold_op::ADD, par_fold_policy::EXACT_F64),
        ] {
            let pf = u32::from(pol) << 4;
            let s = zed_rt_fold_seq_serial(cptr, ff, op, pf, emp, tm);
            let p = zed_rt_par_fold_seq_canonical(cptr, ff, op, w2 | pf, emp, tm);
            assert_eq!(s, p);
        }

        for w in [fi, fi_ov, ff] {
            ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "exercises unsafe RtHeap flat_set/push/pop APIs")]
fn flat_shared_long_set_push_pop_promotes_to_pvec() {
    let mut ctx = RtContext::default();
    let vals: Vec<i64> = (0..20).collect();
    // SAFETY: Test owns `ctx` exclusively and releases every allocated Word before drop.
    unsafe {
        let base = ctx.heap.alloc_flat_i64(&vals, 20).unwrap();
        // Share `base` (rc = 2) so set, push, and pop promote to persistent PVec.
        ctx.heap.inc_rc(base).unwrap();
        let after_set = ctx.heap.flat_set(base, 5, Word::int(99)).unwrap();
        assert_eq!(ctx.heap.header(after_set).unwrap().tag, ObjTag::PVecRoot);
        assert_eq!(ctx.heap.pvec_get(after_set, 5).unwrap(), Word::int(99));
        assert_eq!(ctx.heap.flat_get(base, 5).unwrap(), Word::int(5));

        ctx.heap.inc_rc(base).unwrap();
        let after_push = ctx.heap.flat_push(base, Word::int(20)).unwrap();
        assert_eq!(ctx.heap.header(after_push).unwrap().tag, ObjTag::PVecRoot);
        assert_eq!(ctx.heap.pvec_len(after_push).unwrap(), 21);

        ctx.heap.inc_rc(base).unwrap();
        let (after_pop, popped) = ctx.heap.flat_pop(base).unwrap();
        assert_eq!(ctx.heap.header(after_pop).unwrap().tag, ObjTag::PVecRoot);
        assert_eq!(popped, Word::int(19));
        assert_eq!(ctx.heap.pvec_len(after_pop).unwrap(), 19);

        for w in [base, after_set, after_push, after_pop] {
            ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises zed_rt_array_new and preallocated Array push paths"
)]
fn array_any_new_flat_and_prealloc_boxed_push_paths() {
    let mut ctx = RtContext::default();
    let cptr: *mut RtContext = &raw mut ctx;
    // SAFETY: Test passes valid RtContext pointers and releases every allocated Word.
    unsafe {
        // zed_rt_array_new with all ints returns FlatI64.
        let items = [Word::int(1), Word::int(2)];
        let fl = zed_rt_array_new(cptr, items.as_ptr(), items.len());
        assert_eq!((*cptr).heap.header(fl).unwrap().tag, ObjTag::FlatI64);
        (*cptr).heap.dec_rc(fl).unwrap();

        // Preallocated boxed ObjTag::Array unique in-place push for scalar + heap item.
        let boxed = (*cptr).heap.alloc_array_with_capacity(2, 4).unwrap();
        let s = (*cptr).heap.alloc_rope_str("hello boxed array").unwrap();
        let b1 = zed_rt_array_push(cptr, boxed, Word::int(7));
        let b2 = zed_rt_array_push(cptr, b1, s);
        assert_eq!((*cptr).heap.header(b2).unwrap().tag, ObjTag::Array);
        assert_eq!(zed_rt_array_len(cptr, b2), 2);
        (*cptr).heap.dec_rc(s).unwrap();
        (*cptr).heap.dec_rc(b2).unwrap();
        assert_eq!((*cptr).heap.live_objects(), 0);

        // OOM during promotion of a 32-element full ObjTag::Array: alloc_pvec succeeds, pvec_push hits OOM.
        let elems32 = [Word::int(1); 32];
        let pv32 = (*cptr).heap.alloc_pvec(&elems32).unwrap();
        let pv32_bytes = (*cptr).heap.stats().live_bytes;
        (*cptr).heap.dec_rc(pv32).unwrap();
        let f0 = (*cptr).heap.alloc_array_with_capacity(2, 32).unwrap();
        let f0_bytes = (*cptr).heap.stats().live_bytes;
        (*cptr).heap.dec_rc(f0).unwrap();
        let mut oom_arr = RtContext::with_limits(64, f0_bytes + pv32_bytes);
        let mut full = oom_arr.heap.alloc_array_with_capacity(2, 32).unwrap();
        for i in 0..32 {
            full = zed_rt_array_push(&raw mut oom_arr, full, Word::int(i));
        }
        let pv_err = zed_rt_array_push(&raw mut oom_arr, full, Word::int(32));
        assert!(pv_err.is_atom());
        oom_arr.heap.dec_rc(full).unwrap();
        assert_eq!(oom_arr.heap.live_objects(), 0);
        // Null heap pointer on unique prealloc Array push hits line 416 Err branch.
        let bad_boxed = (*cptr).heap.alloc_array_with_capacity(2, 4).unwrap();
        let null_heap = Word::from_raw_parts(zed_rt::word::tag::HEAP_PTR, 0);
        let bad_push = zed_rt_array_push(cptr, bad_boxed, null_heap);
        assert!(bad_push.is_atom());
        (*cptr).heap.dec_rc(bad_boxed).unwrap();

        // OOM during shared long FlatI64 set/push/pop promotion.
        let vals: Vec<i64> = (0..20).collect();
        let m = (*cptr).heap.alloc_flat_i64(&vals, 20).unwrap();
        let exact = (*cptr).heap.stats().live_bytes;
        (*cptr).heap.dec_rc(m).unwrap();
        let mut oom_fl = RtContext::with_limits(64, exact);
        let fl_base = oom_fl.heap.alloc_flat_i64(&vals, 20).unwrap();
        oom_fl.heap.inc_rc(fl_base).unwrap();
        assert!(oom_fl.heap.flat_set(fl_base, 0, Word::int(1)).is_err());
        assert!(oom_fl.heap.flat_push(fl_base, Word::int(1)).is_err());
        assert!(oom_fl.heap.flat_pop(fl_base).is_err());
        oom_fl.heap.dec_rc(fl_base).unwrap();
        oom_fl.heap.dec_rc(fl_base).unwrap();
        assert_eq!(oom_fl.heap.live_objects(), 0);
    }
}
