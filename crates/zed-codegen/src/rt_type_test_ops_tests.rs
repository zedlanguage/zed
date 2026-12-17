//! Unit tests exercising malformed/truncated wire byte slices and stack overflow
//! guards in [`super`] (`rt_type_test_ops.rs`).

use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, Word};

use super::{
    Task, TaskStack, eval_comb_node, index_node_offsets, matches_int_bound, matches_int_mod,
    matches_int_set, read_i64_at, read_u32_at, read_u64_at,
};

#[test]
fn truncated_and_overflow_wire_slices_fail_closed() {
    let empty: &[u8] = &[];
    let short: &[u8] = &[1, 2, 3];

    // `read_*_at` on both out-of-bounds `pos` and truncated remaining slice.
    assert_eq!(read_u32_at(empty, 0), None);
    assert_eq!(read_u32_at(short, 0), None);
    assert_eq!(read_u32_at(short, usize::MAX), None);
    assert_eq!(read_i64_at(empty, 0), None);
    assert_eq!(read_i64_at(short, 0), None);
    assert_eq!(read_i64_at(short, usize::MAX), None);
    assert_eq!(read_u64_at(empty, 0), None);
    assert_eq!(read_u64_at(short, 0), None);
    assert_eq!(read_u64_at(short, usize::MAX), None);

    // `eval_comb_node` truncated length and truncated first child.
    let mut stack = TaskStack::new();
    assert_eq!(
        eval_comb_node(&[12, 1], &[0], 0, 12, 0, Word::int(1), &mut stack),
        None
    );
    let mut len_only = vec![12u8];
    len_only.extend_from_slice(&1u32.to_le_bytes());
    assert_eq!(
        eval_comb_node(&len_only, &[0], 0, 12, 0, Word::int(1), &mut stack),
        None
    );

    // `index_node_offsets` / `skip_node` overflow checks for opcodes 4, 9, 10 and truncated header.
    let mut offs = [0usize; 2];
    for &(op, extra) in &[(4u8, 0usize), (9u8, 0usize), (10u8, 1usize)] {
        let mut buf = vec![0u8; 17];
        buf.push(op);
        buf.extend(std::iter::repeat_n(0u8, extra));
        buf.extend_from_slice(&u32::MAX.to_le_bytes());
        assert!(!index_node_offsets(&buf, 1, &mut offs));
    }

    // Scalar/leaf matchers on truncated slices fail closed with `false` (zero panics).
    let ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w = Word::int(42);
    #[expect(
        unsafe_code,
        reason = "testing scalar Word leaf matchers on truncated wire buffers"
    )]
    // SAFETY: `w` is an inline integer Word (no heap pointer).
    unsafe {
        // `matches_int_bound`: truncated `lo` and truncated `hi`.
        assert!(!matches_int_bound(&ctx, &[2, 3, 0, 0], 0, w));
        let mut only_lo = vec![2u8, 3u8];
        only_lo.extend_from_slice(&0i64.to_le_bytes());
        assert!(!matches_int_bound(&ctx, &only_lo, 0, w));

        // `matches_int_mod`: truncated `modulus` and truncated `rem`.
        assert!(!matches_int_mod(&ctx, &[3, 0, 0], 0, w));
        let mut only_mod = vec![3u8];
        only_mod.extend_from_slice(&2i64.to_le_bytes());
        assert!(!matches_int_mod(&ctx, &only_mod, 0, w));

        // `matches_int_set`: truncated `len` and truncated interval entry.
        assert!(!matches_int_set(&ctx, &[4, 0], 0, w));
        let mut trunc_iv = vec![4u8];
        trunc_iv.extend_from_slice(&1u32.to_le_bytes());
        trunc_iv.extend_from_slice(&0i64.to_le_bytes()); // missing hi
        assert!(!matches_int_set(&ctx, &trunc_iv, 0, w));
    }

    // Exercise `TaskStack` overflow path beyond `INLINE_CAP`.
    let mut ts = TaskStack::new();
    for _ in 0..40 {
        ts.push(Task::Not);
    }
    let mut popped = 0usize;
    while ts.pop().is_some() {
        popped += 1;
    }
    assert_eq!(popped, 40);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing rt_type_test and rt_type_test_ops branches"
)]
fn c4_rt_type_test_and_ops_complete_branch_closure() {
    use zed_rt::{RtContext, Word};

    fn make_zedty(neg: bool, root: u32, count: u32, body: &[u8]) -> Vec<u8> {
        let mut b = Vec::from(*b"ZEDTY\x01\x00\x00");
        b.push(u8::from(neg));
        b.extend_from_slice(&root.to_le_bytes());
        b.extend_from_slice(&count.to_le_bytes());
        b.extend_from_slice(body);
        b
    }

    unsafe fn eval(c: *const RtContext, spec: &[u8], val: Word) -> u8 {
        // SAFETY: valid test RtContext pointer and heap words owned by this test.
        unsafe {
            crate::rt_type_test::zed_jit_type_test(
                c,
                spec.as_ptr(),
                spec.len(),
                val.tag(),
                val.payload_bits(),
            )
        }
    }

    let mut ctx = RtContext::new(64);
    let c = &raw mut ctx;
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let long_bytes = (*c)
            .heap
            .alloc_bytes(b"0123456789abcdef")
            .unwrap_or(Word::unit());
        let tag_bytes = (*c)
            .heap
            .alloc_atom_payload(crate::abi_map::INTERNAL_BYTES_TAG, long_bytes)
            .unwrap_or(Word::unit());
        let pmap_w = (*c)
            .heap
            .alloc_pmap(&[(Word::int(1), Word::int(2))])
            .unwrap_or(Word::unit());
        let pset_w = (*c)
            .heap
            .alloc_pset(&[Word::int(1)])
            .unwrap_or(Word::unit());
        let iv_w = (*c)
            .heap
            .alloc_interval_set(&[(1, 5)])
            .unwrap_or(Word::unit());
        let tup_w = (*c)
            .heap
            .alloc_tuple(&[Word::int(1)])
            .unwrap_or(Word::unit());
        let rec_w = (*c)
            .heap
            .alloc_record(&[(1, Word::int(1))])
            .unwrap_or(Word::unit());
        let arr_w = (*c)
            .heap
            .alloc_array(&[Word::int(1)])
            .unwrap_or(Word::unit());
        let cls_w = (*c)
            .heap
            .alloc_closure(0x1000, 1, &[])
            .unwrap_or(Word::unit());
        let big_w = (*c).heap.alloc_bigint(1, &[5]).unwrap_or(Word::unit());
        let big_huge = (*c)
            .heap
            .alloc_bigint(1, &[1, 1, 1])
            .unwrap_or(Word::unit());
        let fi64_w = (*c).heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(Word::unit());
        let ff64_w = (*c).heap.alloc_flat_f64(&[1.0], 1).unwrap_or(Word::unit());
        let str_w = (*c).heap.alloc_rope_str("hello").unwrap_or(Word::unit());
        let rng_w = (*c)
            .heap
            .alloc_range(1, 5, 1, false)
            .unwrap_or(Word::unit());
        let ap77 = (*c)
            .heap
            .alloc_atom_payload(77, Word::int(1))
            .unwrap_or(Word::unit());

        // Exercise every carrier code 0..=17
        for code in 0u8..=17 {
            for &w in &[
                Word::unit(),
                Word::bool(true),
                Word::int(5),
                big_w,
                Word::f64(1.5),
                str_w,
                long_bytes,
                tag_bytes,
                arr_w,
                fi64_w,
                ff64_w,
                pset_w,
                pmap_w,
                rng_w,
                iv_w,
                tup_w,
                rec_w,
                cls_w,
                Word::atom(77),
            ] {
                let _ = crate::rt_type_test_ops::matches_carrier(&*c, code, w);
            }
        }

        // matches_int_set with inline int, heap BigInt fitting i64, and huge BigInt
        let mut iset_node = vec![4u8];
        iset_node.extend_from_slice(&2u32.to_le_bytes());
        iset_node.extend_from_slice(&1i64.to_le_bytes());
        iset_node.extend_from_slice(&10i64.to_le_bytes());
        iset_node.extend_from_slice(&20i64.to_le_bytes());
        iset_node.extend_from_slice(&30i64.to_le_bytes());
        assert!(crate::rt_type_test_ops::matches_int_set(
            &*c,
            &iset_node,
            0,
            Word::int(5)
        ));
        assert!(crate::rt_type_test_ops::matches_int_set(
            &*c,
            &iset_node,
            0,
            Word::int(25)
        ));
        assert!(!crate::rt_type_test_ops::matches_int_set(
            &*c,
            &iset_node,
            0,
            Word::int(15)
        ));
        assert!(!crate::rt_type_test_ops::matches_int_set(
            &*c,
            &iset_node,
            0,
            Word::int(0)
        ));
        assert!(crate::rt_type_test_ops::matches_int_set(
            &*c, &iset_node, 0, big_w
        ));
        assert!(!crate::rt_type_test_ops::matches_int_set(
            &*c, &iset_node, 0, big_huge
        ));

        // matches_float_bound with lo, hi, NaN, and flags
        let mut fb_hi = vec![5u8, 2u8];
        fb_hi.extend_from_slice(&0.0f64.to_bits().to_le_bytes());
        fb_hi.extend_from_slice(&5.0f64.to_bits().to_le_bytes());
        assert!(!crate::rt_type_test_ops::matches_float_bound(
            &fb_hi,
            0,
            Word::f64(9.0)
        ));
        assert!(crate::rt_type_test_ops::matches_float_bound(
            &fb_hi,
            0,
            Word::f64(3.0)
        ));
        assert!(!crate::rt_type_test_ops::matches_float_bound(
            &fb_hi,
            0,
            Word::f64(f64::NAN)
        ));
        assert!(!crate::rt_type_test_ops::matches_float_bound(
            &fb_hi,
            0,
            Word::int(3)
        ));
        let mut fb_hi_nan = vec![5u8, 6u8];
        fb_hi_nan.extend_from_slice(&0.0f64.to_bits().to_le_bytes());
        fb_hi_nan.extend_from_slice(&f64::NAN.to_bits().to_le_bytes());
        assert!(!crate::rt_type_test_ops::matches_float_bound(
            &fb_hi_nan,
            0,
            Word::f64(3.0)
        ));
        assert!(crate::rt_type_test_ops::matches_float_bound(
            &fb_hi_nan,
            0,
            Word::f64(f64::NAN)
        ));

        // Union (12) and Inter (13) with 2 children, plus heap-allocated >32 nodes
        let mut union_body = vec![0, 2, 0, 1, 12];
        union_body.extend_from_slice(&2u32.to_le_bytes());
        union_body.extend_from_slice(&0u32.to_le_bytes());
        union_body.extend_from_slice(&1u32.to_le_bytes());
        assert_eq!(
            eval(c, &make_zedty(false, 2, 3, &union_body), Word::int(1)),
            1
        );
        assert_eq!(
            eval(c, &make_zedty(false, 2, 3, &union_body), Word::bool(true)),
            1
        );
        assert_eq!(
            eval(c, &make_zedty(false, 2, 3, &union_body), Word::unit()),
            0
        );

        let mut inter_body = vec![0, 2, 0, 16, 13];
        inter_body.extend_from_slice(&2u32.to_le_bytes());
        inter_body.extend_from_slice(&0u32.to_le_bytes());
        inter_body.extend_from_slice(&1u32.to_le_bytes());
        assert_eq!(
            eval(c, &make_zedty(false, 2, 3, &inter_body), Word::int(1)),
            1
        );
        assert_eq!(
            eval(c, &make_zedty(false, 2, 3, &inter_body), Word::bool(true)),
            0
        );

        // >32 nodes to exercise heap-backed node offset table + malformed / OOB specs
        let mut many = Vec::new();
        for _ in 0..34 {
            many.push(0);
            many.push(16);
        }
        assert_eq!(eval(c, &make_zedty(false, 33, 34, &many), Word::int(1)), 1);

        let mut bad_specs: Vec<Vec<u8>> = vec![
            make_zedty(false, 5, 1, &[0, 2]),
            make_zedty(false, 0, 0, &[]),
            make_zedty(false, 0, 1, &[250]),
        ];
        for op in [8u8, 9, 10, 11, 12, 13, 14] {
            bad_specs.push(make_zedty(false, 0, 1, &[op]));
        }
        for spec in &bad_specs {
            for &val in &[Word::int(1), tup_w, arr_w, ap77] {
                let _ = eval(c, spec, val);
            }
        }

        for w in [
            ap77, rng_w, str_w, ff64_w, fi64_w, big_huge, big_w, cls_w, arr_w, rec_w, tup_w, iv_w,
            pset_w, pmap_w, tag_bytes, long_bytes,
        ] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing op 2/3/4/11 in rt_type_test and rt_type_test_ops"
)]
fn c4_rt_type_test_int_bound_mod_set_and_flat_array() {
    use zed_rt::{RtContext, Word};

    fn make_zedty(neg: bool, root: u32, count: u32, body: &[u8]) -> Vec<u8> {
        let mut b = Vec::from(*b"ZEDTY\x01\x00\x00");
        b.push(u8::from(neg));
        b.extend_from_slice(&root.to_le_bytes());
        b.extend_from_slice(&count.to_le_bytes());
        b.extend_from_slice(body);
        b
    }

    let mut ctx = RtContext::new(64);
    let c = &raw mut ctx;
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let eval = |spec: &[u8], val: Word| -> u8 {
            crate::rt_type_test::zed_jit_type_test(
                c,
                spec.as_ptr(),
                spec.len(),
                val.tag(),
                val.payload_bits(),
            )
        };
        let big_w = (*c).heap.alloc_bigint(1, &[5]).unwrap_or(Word::unit());
        let fi64_w = (*c).heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(Word::unit());

        // op 2: INT_BOUND [2, flags=3 (lo+hi), lo=1, hi=10]
        let mut b2 = vec![2u8, 3u8];
        b2.extend_from_slice(&1i64.to_le_bytes());
        b2.extend_from_slice(&10i64.to_le_bytes());
        let s2 = make_zedty(false, 0, 1, &b2);
        assert_eq!(eval(&s2, Word::int(5)), 1);
        assert_eq!(eval(&s2, Word::int(20)), 0);
        assert_eq!(eval(&s2, big_w), 1);
        assert_eq!(eval(&s2, Word::bool(true)), 0);

        // op 3: INT_MOD [3, mod=3, rem=2] and [3, mod=0, rem=0]
        let mut b3 = vec![3u8];
        b3.extend_from_slice(&3i64.to_le_bytes());
        b3.extend_from_slice(&2i64.to_le_bytes());
        let s3 = make_zedty(false, 0, 1, &b3);
        assert_eq!(eval(&s3, Word::int(5)), 1);
        assert_eq!(eval(&s3, Word::int(4)), 0);
        assert_eq!(eval(&s3, big_w), 1);
        assert_eq!(eval(&s3, Word::bool(true)), 0);
        let mut b3_zero = vec![3u8];
        b3_zero.extend_from_slice(&0i64.to_le_bytes());
        b3_zero.extend_from_slice(&0i64.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &b3_zero), Word::int(0)), 0);

        // op 4: INT_SET [4, len=1, lo=1, hi=10]
        let mut b4 = vec![4u8];
        b4.extend_from_slice(&1u32.to_le_bytes());
        b4.extend_from_slice(&1i64.to_le_bytes());
        b4.extend_from_slice(&10i64.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &b4), Word::int(5)), 1);

        // op 11: Array(Int) on FlatI64 (exercises flat_to_words)
        let mut b11 = vec![0u8, 2u8, 11u8];
        b11.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 1, 2, &b11), fi64_w), 1);

        // 2-field Record spec { 1: int, 2: int } tested against { 1: 5, 3: 6 } (hits step_record_cont missing 2nd field)
        let rec_miss2 = (*c)
            .heap
            .alloc_record(&[(1, Word::int(5)), (3, Word::int(6))])
            .unwrap_or(Word::unit());
        let mut b_rec2 = vec![0u8, 2u8, 10u8, 0u8];
        b_rec2.extend_from_slice(&2u32.to_le_bytes());
        b_rec2.extend_from_slice(&1u32.to_le_bytes());
        b_rec2.extend_from_slice(&0u32.to_le_bytes());
        b_rec2.extend_from_slice(&2u32.to_le_bytes());
        b_rec2.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 1, 2, &b_rec2), rec_miss2), 0);
        // 2-elem Tuple spec (int, int) tested against (1, true) (hits step_tuple_cont 2nd elem)
        let tup_bad2 = (*c)
            .heap
            .alloc_tuple(&[Word::int(1), Word::bool(true)])
            .unwrap_or(Word::unit());
        let mut b_tup2 = vec![0u8, 2u8, 9u8];
        b_tup2.extend_from_slice(&2u32.to_le_bytes());
        b_tup2.extend_from_slice(&0u32.to_le_bytes());
        b_tup2.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 1, 2, &b_tup2), tup_bad2), 0);
        // Multi-payload AtomPayload(77, (int, int))
        let tup_ok2 = (*c)
            .heap
            .alloc_tuple(&[Word::int(1), Word::int(2)])
            .unwrap_or(Word::unit());
        let mp_mark = (*c)
            .heap
            .alloc_atom_payload(crate::abi_map::INTERNAL_MULTI_PAYLOAD_TAG, tup_ok2)
            .unwrap_or(Word::unit());
        let ap_multi = (*c)
            .heap
            .alloc_atom_payload(77, mp_mark)
            .unwrap_or(Word::unit());
        let mut b_ap = vec![0u8, 2u8, 9u8];
        b_ap.extend_from_slice(&2u32.to_le_bytes());
        b_ap.extend_from_slice(&0u32.to_le_bytes());
        b_ap.extend_from_slice(&0u32.to_le_bytes());
        b_ap.push(8u8);
        b_ap.extend_from_slice(&77u32.to_le_bytes());
        b_ap.extend_from_slice(&1u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 2, 3, &b_ap), ap_multi), 1);
        // Empty PVec for Array(Int)
        let pv_e = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        assert_eq!(eval(&make_zedty(false, 1, 2, &b11), pv_e), 1);
        // PamSeq, FlatF64, non-empty PVec failing Array(Int), empty Union/Inter, open Record
        let pam1 = (*c)
            .heap
            .alloc_pam_seq(&[Word::int(1)])
            .unwrap_or(Word::unit());
        let ff1 = (*c).heap.alloc_flat_f64(&[1.0], 1).unwrap_or(Word::unit());
        let pv_bad = (*c)
            .heap
            .alloc_pvec(&[Word::bool(true)])
            .unwrap_or(Word::unit());
        let arr_bad = (*c)
            .heap
            .alloc_array(&[Word::bool(true)])
            .unwrap_or(Word::unit());
        assert_eq!(eval(&make_zedty(false, 1, 2, &b11), pam1), 1);
        assert_eq!(eval(&make_zedty(false, 1, 2, &b11), ff1), 0);
        assert_eq!(eval(&make_zedty(false, 1, 2, &b11), pv_bad), 0);
        assert_eq!(eval(&make_zedty(false, 1, 2, &b11), arr_bad), 0);
        let mut u0 = vec![12u8];
        u0.extend_from_slice(&0u32.to_le_bytes());
        let mut i0 = vec![13u8];
        i0.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &u0), Word::int(1)), 0);
        assert_eq!(eval(&make_zedty(false, 0, 1, &i0), Word::int(1)), 1);
        // Closed record with wrong length (extra field) vs open record
        let mut b_rec1_closed = vec![0u8, 2u8, 10u8, 0u8];
        b_rec1_closed.extend_from_slice(&1u32.to_le_bytes());
        b_rec1_closed.extend_from_slice(&1u32.to_le_bytes());
        b_rec1_closed.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 1, 2, &b_rec1_closed), rec_miss2), 0);
        let mut b_rec1_open = b_rec1_closed.clone();
        b_rec1_open[3] = 1;
        assert_eq!(eval(&make_zedty(false, 1, 2, &b_rec1_open), rec_miss2), 1);
        // Empty tuple spec on empty vs non-empty
        let tup0 = (*c).heap.alloc_tuple(&[]).unwrap_or(Word::unit());
        let mut b_t0 = vec![9u8];
        b_t0.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &b_t0), tup0), 1);
        assert_eq!(eval(&make_zedty(false, 0, 1, &b_t0), tup_bad2), 0);
        // Direct op 1 (BoolLit), op 5 (FloatBound), op 6 (UserAtom), op 7 (ExactAtom), and 3-field Record missing field 2
        assert_eq!(eval(&make_zedty(false, 0, 1, &[1, 1]), Word::bool(true)), 1);
        let mut b5 = vec![5u8, 3u8];
        b5.extend_from_slice(&0.0f64.to_bits().to_le_bytes());
        b5.extend_from_slice(&5.0f64.to_bits().to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &b5), Word::f64(2.5)), 1);
        let mut b6 = vec![6u8];
        b6.extend_from_slice(&77u32.to_le_bytes());
        let mut b7 = vec![7u8];
        b7.extend_from_slice(&77u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &b6), Word::atom(77)), 1);
        assert_eq!(eval(&make_zedty(false, 0, 1, &b7), Word::atom(77)), 1);
        // Open 2-field Record spec { 1: int, 2: int, .. } on { 1: 5, 3: 6 } -> hits step_record_cont missing key 2!
        let mut b_rec2_open = b_rec2.clone();
        b_rec2_open[3] = 1;
        assert_eq!(eval(&make_zedty(false, 1, 2, &b_rec2_open), rec_miss2), 0);
        // Record with empty fields
        let rec0 = (*c).heap.alloc_record(&[]).unwrap_or(Word::unit());
        let mut b_rec0 = vec![10u8, 0u8];
        b_rec0.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(eval(&make_zedty(false, 0, 1, &b_rec0), rec0), 1);
        assert_eq!(eval(&make_zedty(false, 0, 1, &b_rec0), Word::int(1)), 0);
        // Non-heap word for AtomPayload
        assert_eq!(eval(&make_zedty(false, 2, 3, &b_ap), Word::int(1)), 0);
        for w in [
            rec0, tup0, arr_bad, pv_bad, ff1, pam1, pv_e, ap_multi, mp_mark, tup_ok2, tup_bad2,
            rec_miss2,
        ] {
            let _ = (*c).heap.dec_rc(w);
        }
        let _ = (*c).heap.dec_rc(fi64_w);
        let _ = (*c).heap.dec_rc(big_w);
        assert_eq!((*c).heap.live_objects(), 0);
    }
}
