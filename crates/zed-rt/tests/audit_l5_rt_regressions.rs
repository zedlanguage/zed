//! Pre-v0.0.1 adversarial audit regressions for `zed-rt`:
//! - RT-1: Double-free / UAF of `val` on OOM in `PVEC_MODE_LAZY_FLAT` `set` & `push`.
//! - RT-2: Boundary IEEE-754 NaN canonicalization escape in binary user-grammar encoder.
#![expect(
    clippy::panic,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_rt::user_grammar_rt::{
    RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram, RtGrammarRule,
    RtGrammarVal, RtRepeatKind, RtRuleKind, RtScalarType, serialize_bytes,
};
use zed_rt::{RtError, RtHeap, Word};

#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
unsafe fn make_shared_lazy_flat(heap: &mut RtHeap, n: usize) -> (Word, Word) {
    // SAFETY: Caller owns all returned words on `heap`.
    unsafe {
        let items: Vec<i64> = (0..n).map(|i| i as i64).collect();
        let base = heap.alloc_flat_i64(&items, n).expect("alloc_flat_i64");
        heap.inc_rc(base).expect("inc_rc base");
        let v0 = heap
            .flat_set(base, 0, Word::int(999))
            .expect("promote to lazy_flat");
        (base, v0)
    }
}

/// RT-1a: Shared `PVEC_MODE_LAZY_FLAT` `set` must not double-release `val` when OOM occurs
/// during spine copy after `alloc_lazy_leaf_with` succeeds.
#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn rt1_lazy_flat_set_copy_oom_does_not_double_release_val() {
    // SAFETY: All words are owned by `heap` and released before drop.
    unsafe {
        // Measure baseline live bytes for setup.
        let baseline = {
            let mut probe = RtHeap::new();
            let (base, v) = make_shared_lazy_flat(&mut probe, 40);
            probe.inc_rc(v).unwrap();
            let val = probe.alloc_bigint(1, &[0x1234, 0x5678]).unwrap();
            let bytes = probe.stats().live_bytes;
            probe.dec_rc(val).unwrap();
            probe.dec_rc(v).unwrap();
            probe.dec_rc(v).unwrap();
            probe.dec_rc(base).unwrap();
            bytes
        };

        let mut saw_oom = false;
        for extra in (0u64..=1024).step_by(32) {
            let mut heap = RtHeap::with_memory_limit(baseline + extra);
            let (base, v) = make_shared_lazy_flat(&mut heap, 40);
            heap.inc_rc(v).unwrap(); // shared => forces lazy_flat_set_copy
            let val = heap.alloc_bigint(1, &[0x1234, 0x5678]).unwrap();
            let live_before = heap.live_objects();
            assert_eq!(
                heap.header(val)
                    .unwrap()
                    .refcount
                    .load(std::sync::atomic::Ordering::Relaxed),
                1
            );

            match heap.pvec_set(v, 35, val) {
                Err(RtError::OutOfMemory { .. }) => {
                    saw_oom = true;
                    // `val` must still be alive with refcount == 1 and live_objects unchanged!
                    assert_eq!(
                        heap.live_objects(),
                        live_before,
                        "OOM leaked or prematurely freed an object (extra={extra})"
                    );
                    assert_eq!(
                        heap.header(val)
                            .unwrap()
                            .refcount
                            .load(std::sync::atomic::Ordering::Relaxed),
                        1,
                        "val refcount corrupted on OOM (extra={extra})"
                    );
                    heap.dec_rc(v).unwrap();
                }
                Ok(v2) => {
                    heap.dec_rc(v2).unwrap();
                }
                Err(other) => panic!("unexpected error: {other:?}"),
            }
            heap.dec_rc(val).unwrap();
            heap.dec_rc(v).unwrap();
            heap.dec_rc(base).unwrap();
            assert_eq!(heap.live_objects(), 0);
        }
        assert!(saw_oom, "expected at least one OOM in budget sweep");
    }
}

/// RT-1b: Unique deep `PVEC_MODE_LAZY_FLAT` `set` (`shift >= 10`) must not double-release `val`
/// when `wrap_lazy_chain` hits OOM after `alloc_lazy_leaf_with` succeeds.
#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn rt1_lazy_flat_set_in_place_oom_does_not_double_release_val() {
    // SAFETY: All words are owned by `heap` and released before drop.
    unsafe {
        let baseline = {
            let mut probe = RtHeap::new();
            let (base, v) = make_shared_lazy_flat(&mut probe, 1500);
            let val = probe.alloc_bigint(1, &[0x1234, 0x5678]).unwrap();
            let bytes = probe.stats().live_bytes;
            probe.dec_rc(val).unwrap();
            probe.dec_rc(v).unwrap();
            probe.dec_rc(base).unwrap();
            bytes
        };

        let mut saw_oom = false;
        for extra in (0u64..=1536).step_by(32) {
            let mut heap = RtHeap::with_memory_limit(baseline + extra);
            let (base, mut v) = make_shared_lazy_flat(&mut heap, 1500);
            let val = heap.alloc_bigint(1, &[0x1234, 0x5678]).unwrap();
            let live_before = heap.live_objects();

            match heap.pvec_set(v, 1400, val) {
                Err(RtError::OutOfMemory { .. }) => {
                    saw_oom = true;
                    assert_eq!(
                        heap.live_objects(),
                        live_before,
                        "in-place set OOM leaked or prematurely freed an object (extra={extra})"
                    );
                    assert_eq!(
                        heap.header(val)
                            .unwrap()
                            .refcount
                            .load(std::sync::atomic::Ordering::Relaxed),
                        1,
                        "val refcount corrupted on in-place set OOM (extra={extra})"
                    );
                }
                Ok(v2) => {
                    v = v2;
                }
                Err(other) => panic!("unexpected error: {other:?}"),
            }
            heap.dec_rc(val).unwrap();
            heap.dec_rc(v).unwrap();
            heap.dec_rc(base).unwrap();
            assert_eq!(heap.live_objects(), 0);
        }
        assert!(saw_oom, "expected at least one OOM in budget sweep");
    }
}

/// RT-1c: Shared & unique `PVEC_MODE_LAZY_FLAT` `push` must not double-release `val` on OOM.
#[test]
#[expect(
    unsafe_code,
    reason = "exercises unsafe raw-Word RtHeap lazy_flat APIs"
)]
fn rt1_lazy_flat_push_oom_does_not_double_release_val() {
    // SAFETY: All words are owned by `heap` and released before drop.
    unsafe {
        for &shared in &[false, true] {
            let baseline = {
                let mut probe = RtHeap::new();
                let (base, v) = make_shared_lazy_flat(&mut probe, 1056);
                if shared {
                    probe.inc_rc(v).unwrap();
                }
                let val = probe.alloc_bigint(1, &[0x1234, 0x5678]).unwrap();
                let bytes = probe.stats().live_bytes;
                probe.dec_rc(val).unwrap();
                if shared {
                    probe.dec_rc(v).unwrap();
                }
                probe.dec_rc(v).unwrap();
                probe.dec_rc(base).unwrap();
                bytes
            };

            let mut saw_oom = false;
            for extra in (0u64..=1536).step_by(32) {
                let mut heap = RtHeap::with_memory_limit(baseline + extra);
                let (base, mut v) = make_shared_lazy_flat(&mut heap, 1056);
                if shared {
                    heap.inc_rc(v).unwrap();
                }
                let val = heap.alloc_bigint(1, &[0x1234, 0x5678]).unwrap();
                let live_before = heap.live_objects();

                match heap.pvec_push(v, val) {
                    Err(RtError::OutOfMemory { .. }) => {
                        saw_oom = true;
                        assert_eq!(
                            heap.live_objects(),
                            live_before,
                            "push OOM leaked/freed (shared={shared}, extra={extra})"
                        );
                        assert_eq!(
                            heap.header(val)
                                .unwrap()
                                .refcount
                                .load(std::sync::atomic::Ordering::Relaxed),
                            1,
                            "val refcount corrupted on push OOM (shared={shared}, extra={extra})"
                        );
                        if shared {
                            heap.dec_rc(v).unwrap();
                        }
                    }
                    Ok(v2) => {
                        if shared {
                            heap.dec_rc(v2).unwrap();
                        } else {
                            v = v2;
                        }
                    }
                    Err(other) => panic!("unexpected error: {other:?}"),
                }
                heap.dec_rc(val).unwrap();
                heap.dec_rc(v).unwrap();
                heap.dec_rc(base).unwrap();
                assert_eq!(heap.live_objects(), 0);
            }
            assert!(saw_oom, "expected OOM in push sweep (shared={shared})");
        }
    }
}

/// RT-2: Binary user-grammar encoder must canonicalize all IEEE-754 NaNs on wire output.
#[test]
fn rt2_user_grammar_binary_encode_canonicalizes_nan() {
    let make_prog = |ty: RtScalarType, endian: RtEndian| RtGrammarProgram {
        mode: RtGrammarMode::Binary,
        syntax_error_sym: 1,
        pos_sym: 2,
        expected_sym: 3,
        none_sym: 4,
        rules: vec![RtGrammarRule {
            name: "root".to_owned(),
            kind: RtRuleKind::StructBinary,
            is_lr: false,
            root_expr: 1,
            field_syms: vec![10],
        }],
        exprs: vec![
            RtGExpr::Scalar(ty),
            RtGExpr::Item {
                capture_sym: Some(10),
                primary: 0,
                repeat: RtRepeatKind::Once,
                sep: None,
                endian,
                length_field_sym: None,
                tagged_field_sym: None,
                tags_start: 0,
                tags_len: 0,
            },
        ],
        children: vec![],
        tags: vec![],
    };

    let non_canon_nans = [
        f64::from_bits(0xfff8_0000_0000_0000), // negative qNaN
        f64::from_bits(0xfff8_0000_0000_0001), // negative payload qNaN
        f64::from_bits(0x7ff0_0000_0000_0001), // positive sNaN
        f64::from_bits(0x7ff8_1234_5678_9abc), // custom payload qNaN
    ];

    let prog_f64_be = make_prog(RtScalarType::F64, RtEndian::Big);
    let prog_f64_le = make_prog(RtScalarType::F64, RtEndian::Little);
    let prog_f32_be = make_prog(RtScalarType::F32, RtEndian::Big);
    let prog_f32_le = make_prog(RtScalarType::F32, RtEndian::Little);

    for &nan in &non_canon_nans {
        let val = RtGrammarVal::Record(vec![(10, RtGrammarVal::F64(nan))]);
        assert_eq!(
            serialize_bytes(&prog_f64_be, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(
                0x7ff8_0000_0000_0000u64.to_be_bytes().to_vec()
            )),
            "F64 BE non-canonical NaN escaped"
        );
        assert_eq!(
            serialize_bytes(&prog_f64_le, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(
                0x7ff8_0000_0000_0000u64.to_le_bytes().to_vec()
            )),
            "F64 LE non-canonical NaN escaped"
        );
        assert_eq!(
            serialize_bytes(&prog_f32_be, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(0x7fc0_0000u32.to_be_bytes().to_vec())),
            "F32 BE non-canonical NaN escaped"
        );
        assert_eq!(
            serialize_bytes(&prog_f32_le, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(0x7fc0_0000u32.to_le_bytes().to_vec())),
            "F32 LE non-canonical NaN escaped"
        );
    }
}
