//! Slice C hardware-PMU `1x -> 8x` scaling and fail-closed negative-control
//! suite (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers 5 linear/O(1) scaling laws + fail-closed quadratic/alloc negative controls.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "PMU integration tests"
)]

use std::borrow::Cow;
use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_rt::RtHeap;
use zed_rt::codec_text::{CsvConfig, decode_csv_heap, decode_lines_heap};
use zed_rt::codec_value::{CodecValue, MAX_DECOMPRESSED_BYTES, apply_codec, valid_param};
use zed_rt::math_fast::{
    zed_rt_fma_f64, zed_rt_math_cos_f64, zed_rt_math_exp_f64, zed_rt_math_ln_f64,
    zed_rt_math_sin_f64,
};
use zed_rt::zset::{ZBatch, ZEntry};
use zed_rt::{
    F64ReduceOp, HeartbeatConfig, HeartbeatScheduler, edit_distance_serial_omin_i64,
    par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const FOLD_BASE_N: usize = 2_048;
const WF_BASE_N: usize = 512;
const ZSET_BASE_N: usize = 512;
const CODEC_BASE_N: usize = 2_048;
const QUAD_BASE_N: usize = 128;

fn assert_linear(rep: &zed_benchkit::ScalingReport, bytes: BytesExpectation) -> TestRes {
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

fn slice_c_par_fold_f64_linear_zero_alloc_pmu_scaling() -> TestRes {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1))?;
    let rep = check_scaling(
        "slice_c_par_fold_f64_canonical_linear",
        FOLD_BASE_N,
        3,
        |n| (0..n).map(|i| (i as f64) * 0.25 + 1.0).collect::<Vec<_>>(),
        |xs| {
            black_box(par_fold_f64_canonical(
                &sched,
                black_box(xs),
                F64ReduceOp::Add,
            ))
        },
    )?;
    assert_linear(&rep, BytesExpectation::ExpectZero)
}

fn slice_c_wavefront_fixed_strip_linear_zero_alloc_pmu_scaling() -> TestRes {
    let fixed_b: [i64; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let rep = check_scaling(
        "slice_c_wavefront_omin_strip_linear",
        WF_BASE_N,
        3,
        |n| (0..n as i64).map(|i| (i % 16) + 1).collect::<Vec<_>>(),
        |a| {
            black_box(edit_distance_serial_omin_i64(
                black_box(a),
                black_box(&fixed_b),
            ))
        },
    )?;
    assert_linear(&rep, BytesExpectation::ExpectZero)
}

fn slice_c_math_fast_o1_zero_alloc_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "slice_c_math_fast_cos_exp_o1",
        FOLD_BASE_N,
        5,
        |n| (0..n).map(|i| (i as f64) * 0.001).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0.0f64;
            for &item in xs.iter().take(64) {
                let x = black_box(item);
                acc += zed_rt_math_cos_f64(x) + zed_rt_math_exp_f64(x);
            }
            black_box(acc)
        },
    )?;
    assert!(
        rep.work_ratio <= 1.5,
        "math_fast fixed work must be O(1) (<= 1.5x), got {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

fn slice_c_dbsp_zbatch_merge_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "slice_c_dbsp_zbatch_add_linear",
        ZSET_BASE_N,
        3,
        |n| {
            let a =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i * 2, i, 1))).expect("a");
            let b = ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i * 2 + 1, i, 1)))
                .expect("b");
            (a, b)
        },
        |(a, b)| {
            let merged = a.add(b).expect("merge");
            black_box(merged.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn slice_c_codec_base64_roundtrip_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "slice_c_codec_base64_roundtrip_linear",
        CODEC_BASE_N,
        3,
        |n| (0..n).map(|i| (i & 0xff) as u8).collect::<Vec<_>>(),
        |buf| {
            let enc = apply_codec(17, 0, CodecValue::Bytes(Cow::Borrowed(black_box(buf))))
                .expect("b64 enc");
            let dec = apply_codec(-17, 0, enc).expect("b64 dec");
            match dec {
                CodecValue::Bytes(b) => black_box(b.len()),
                _ => 0,
            }
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn slice_c_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "slice_c_neg_quadratic_exceeds_hard_cap",
        QUAD_BASE_N,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut hits = 0usize;
            for &a in xs {
                for &b in xs {
                    if black_box(a) == black_box(b) {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    );
    assert!(
        quad.is_err(),
        "quadratic negative control must fail closed with WorkLimitExceeded, got {:?}",
        quad
    );
    eprintln!("PMU_NEG_QUAD: {:?}", quad.unwrap_err());

    let alloc_rep = check_scaling(
        "slice_c_neg_heap_alloc_detected",
        FOLD_BASE_N,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "heap allocation negative control must fail ExpectZero"
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

fn math_fast_and_par_fold_f64_edge_cases() {
    assert!((zed_rt_math_cos_f64(0.0) - 1.0).abs() < 1e-12);
    assert!((zed_rt_math_cos_f64(core::f64::consts::PI) + 1.0).abs() < 1e-12);
    assert!(zed_rt_math_cos_f64(f64::NAN).is_nan() && zed_rt_math_cos_f64(f64::INFINITY).is_nan());
    assert!(zed_rt_math_sin_f64(1e20).is_finite() && zed_rt_math_cos_f64(1e20).is_finite());
    assert!(zed_rt_math_exp_f64(f64::NAN).is_nan());
    assert_eq!(zed_rt_math_exp_f64(800.0), f64::INFINITY);
    assert_eq!(zed_rt_math_exp_f64(-800.0), 0.0);
    assert!(zed_rt_math_exp_f64(20.0).is_finite() && zed_rt_math_exp_f64(-20.0).is_finite());
    assert!(zed_rt_math_ln_f64(f64::NAN).is_nan() && zed_rt_math_ln_f64(-1.0).is_nan());
    assert_eq!(zed_rt_math_ln_f64(0.0), f64::NEG_INFINITY);
    for x in [1e10, 1e-10, 2.0, 0.5, 1.0] {
        assert!(zed_rt_math_ln_f64(x).is_finite());
    }
    assert_eq!(zed_rt_fma_f64(2.0, 3.0, 4.0), 10.0);

    let s1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1)).unwrap();
    let s4 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4)).unwrap();
    let mut vals: Vec<f64> = (0..256).map(|i| (i as f64 - 128.0) * 0.125).collect();
    (vals[17], vals[19], vals[99]) = (-0.0, 0.0, f64::MIN_POSITIVE);
    let eq_bits = |a: f64, b: f64| assert_eq!(a.to_bits(), b.to_bits());
    for op in [
        F64ReduceOp::Add,
        F64ReduceOp::Mul,
        F64ReduceOp::Min,
        F64ReduceOp::Max,
    ] {
        eq_bits(
            par_fold_f64_canonical(&s1, &vals, op).unwrap(),
            par_fold_f64_canonical(&s4, &vals, op).unwrap(),
        );
    }
    eq_bits(
        par_fold_f64_compensated(&s1, &vals),
        par_fold_f64_compensated(&s4, &vals),
    );
    eq_bits(
        par_fold_f64_exact(&s1, &vals),
        par_fold_f64_exact(&s4, &vals),
    );
    let wn = [1.0, f64::NAN, -0.0, f64::INFINITY];
    eq_bits(
        par_fold_f64_canonical(&s1, &wn, F64ReduceOp::Min).unwrap(),
        par_fold_f64_canonical(&s4, &wn, F64ReduceOp::Min).unwrap(),
    );
}

fn archive_entries() -> CodecValue<'static> {
    CodecValue::List(vec![CodecValue::Tuple(vec![
        CodecValue::Text("a.txt".into()),
        CodecValue::Int(0),
        CodecValue::Bytes(Cow::Borrowed(b"hello archive world")),
    ])])
}

fn codec_archive_and_text_budget_soundness() {
    let over = (MAX_DECOMPRESSED_BYTES as i64).saturating_add(1);
    assert!(valid_param(-39, 1024) && !valid_param(39, 1024));
    assert!(!valid_param(-39, over) && !valid_param(-39, -5));
    let rar_s = apply_codec(39, 0, archive_entries()).unwrap();
    assert!(matches!(
        apply_codec(-39, 4096, rar_s).unwrap(),
        CodecValue::List(_)
    ));
    let CodecValue::Bytes(rar_raw) = apply_codec(40, 0, archive_entries()).unwrap() else {
        panic!("expected bytes");
    };
    assert!(matches!(
        apply_codec(-40, 4096, CodecValue::Bytes(Cow::Borrowed(&rar_raw))).unwrap(),
        CodecValue::List(_)
    ));
    assert!(apply_codec(-39, over, CodecValue::Bytes(Cow::Borrowed(&rar_raw))).is_err());
    assert!(
        apply_codec(
            -39,
            0,
            CodecValue::Bytes(Cow::Borrowed(b"Rar!\x1a\x07\x01\x00bad"))
        )
        .is_err()
    );
    let CodecValue::Bytes(zip_raw) = apply_codec(35, 0, archive_entries()).unwrap() else {
        panic!("expected zip bytes");
    };
    assert!(
        matches!(apply_codec(36, 0, CodecValue::Bytes(Cow::Borrowed(&zip_raw))).unwrap(), CodecValue::List(ref v) if v.len() == 1)
    );
    assert!(
        apply_codec(
            37,
            0,
            CodecValue::Tuple(vec![
                CodecValue::Bytes(Cow::Borrowed(&zip_raw)),
                CodecValue::Text("../bad".into())
            ])
        )
        .is_err()
    );

    let lines = "alpha_beta_gamma_delta_epsilon_zeta\n".repeat(4);
    for b in [16u64, 48, 96, 160] {
        let mut h = RtHeap::with_memory_limit(b);
        if let Ok(w) = decode_lines_heap(&mut h, &lines, 0) {
            h.release(w).unwrap();
        }
        assert_eq!(h.live_objects(), 0);
    }
    let csv = "col1_long_field,col2_long_field\nval1_long_value,val2_long_value\n";
    let cfg = CsvConfig::default();
    for b in [16u64, 64, 128, 224] {
        let mut h = RtHeap::with_memory_limit(b);
        if let Ok(w) = decode_csv_heap(&mut h, csv, &cfg, 0) {
            h.release(w).unwrap();
        }
        assert_eq!(h.live_objects(), 0);
    }
}

fn patch_pmap_and_patch_vec_foreign_and_type_guards() {
    use zed_rt::patch::{EditRank, HeapEditOp, HeapKeyedEdit, PatchAtoms};
    use zed_rt::{OwnedWord, RtError, patch_pmap_owned, splice_pvec_owned};
    type UpdFn = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;
    let ke = |k, v| HeapKeyedEdit {
        key: k,
        rank: EditRank(0),
        op: HeapEditOp::<UpdFn>::Set(v),
    };
    let (mut ph, mut ph2, atoms) = (RtHeap::new(), RtHeap::new(), PatchAtoms::canonical());
    let (k1, v1) = (OwnedWord::int(1), OwnedWord::int(9));
    let empty_map = ph.alloc_pmap_owned(&[]).unwrap();
    let foreign_k = ph2.alloc_rope_str_owned(&"f".repeat(40)).unwrap();
    let foreign_map = ph2.alloc_pmap_owned(&[]).unwrap();
    let clo_k = ph.alloc_closure_owned(0, 0, &[]).unwrap();
    assert!(patch_pmap_owned(&mut ph, &foreign_map, &[ke(&k1, &v1)], atoms).is_err());
    assert!(patch_pmap_owned(&mut ph, &empty_map, &[ke(&foreign_k, &v1)], atoms).is_err());
    assert!(patch_pmap_owned(&mut ph, &empty_map, &[ke(&k1, &foreign_k)], atoms).is_err());
    assert!(patch_pmap_owned(&mut ph, &empty_map, &[ke(&clo_k, &v1)], atoms).is_err());
    assert!(splice_pvec_owned::<UpdFn>(&mut ph, &k1, &[], atoms).is_err());
    for w in [foreign_k, foreign_map] {
        ph2.release(w).unwrap();
    }
    for w in [clo_k, empty_map] {
        ph.release(w).unwrap();
    }
    assert_eq!((ph.live_objects(), ph2.live_objects()), (0, 0));
}

fn slice_c_archive_frame_ring_and_patch_oom_edges() {
    use zed_rt::frame_ring::{FrameRetention, FrameRing};
    use zed_rt::patch::{
        EditRank, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, PatchAtoms, SpliceOutcome,
    };
    use zed_rt::{OwnedWord, RtError, patch_pmap_owned, patch_pvec_owned, splice_pvec_owned};
    type UpdFn = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;

    // codec_value_archive: entry.read_all(max) overflow error (L156)
    let entries = CodecValue::List(vec![CodecValue::Tuple(vec![
        CodecValue::Text("a.txt".into()),
        CodecValue::Int(0),
        CodecValue::Bytes(Cow::Borrowed(b"hello_world")),
    ])]);
    let tar = apply_codec(34, 0, entries).unwrap();
    assert!(apply_codec(-34, 2, tar).is_err());

    // frame_ring + frame_ring_ops: CapacityOverflow + InPlaceZero ref with heap word
    assert!(FrameRing::new(FrameRetention::FixedRing(1), 1usize << 55).is_err());
    assert!(FrameRing::new(FrameRetention::FullHistory, 1usize << 61).is_err());
    assert!(FrameRing::new(FrameRetention::FullHistory, 1usize << 55).is_err());
    let mut fh = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(2), 1).unwrap();
    let w = fh.alloc_rope_str_owned(&"x".repeat(40)).unwrap();
    ring.push_owned_refs(&mut fh, &[&w]).unwrap();
    assert!(ring.get_relative_ref(&fh, 1, 0).is_ok());
    ring.clear(&mut fh).unwrap();
    fh.release(w).unwrap();
    assert_eq!(fh.live_objects(), 0);

    // patch_pmap + patch_vec: type guard, FlatMap + PMap OOM sweep, Delete -> Absent, splice OOM
    fn fail_upd(_: &mut RtHeap, _: &OwnedWord) -> Result<OwnedWord, RtError> {
        Err(RtError::OutOfMemory { bytes: 1 })
    }
    let mut ph = RtHeap::new();
    let atoms = PatchAtoms::canonical();
    let (k1, k2, v1) = (OwnedWord::int(1), OwnedWord::int(2), OwnedWord::int(9));
    assert!(patch_pmap_owned::<UpdFn>(&mut ph, &k1, &[], atoms).is_err());
    let base_vec = ph.alloc_pvec_owned(&[&k1, &k2]).unwrap();
    let ie = |i, op| HeapIndexEdit {
        index: i,
        rank: EditRank(0),
        op,
    };
    let del_e = [ie(0, HeapEditOp::<UpdFn>::Delete)];
    use zed_rt::patch::RankPatchOutcome;
    if let RankPatchOutcome::Applied(w) = patch_pvec_owned(
        &mut ph,
        &base_vec,
        &[ie(0, HeapEditOp::<UpdFn>::Set(&v1))],
        atoms,
    )
    .unwrap()
    {
        ph.release(w).unwrap();
    }
    assert!(patch_pvec_owned(&mut ph, &base_vec, &del_e, atoms).is_err());
    if let SpliceOutcome::Applied(w) = splice_pvec_owned(&mut ph, &base_vec, &del_e, atoms).unwrap()
    {
        ph.release(w).unwrap();
    }
    assert!(
        patch_pvec_owned(
            &mut ph,
            &base_vec,
            &[ie(0, HeapEditOp::Update(fail_upd as UpdFn))],
            atoms
        )
        .is_err()
    );
    ph.release(base_vec).unwrap();
    assert_eq!(ph.live_objects(), 0);

    let em = ph.alloc_pmap_owned(&[]).unwrap();
    let ke = |k, r, op| HeapKeyedEdit {
        key: k,
        rank: EditRank(r),
        op,
    };
    let k3 = OwnedWord::int(3);
    let me_ok = [
        ke(&k1, 0, HeapEditOp::<UpdFn>::Delete),
        ke(&k2, 0, HeapEditOp::<UpdFn>::Set(&v1)),
        ke(&k3, 0, HeapEditOp::<UpdFn>::Update(fail_upd as UpdFn)),
    ];
    let m_ok = patch_pmap_owned(&mut ph, &em, &me_ok, atoms).unwrap();
    ph.release(m_ok).unwrap();
    let me_err = [
        ke(&k1, 0, HeapEditOp::Set(&v1)),
        ke(&k2, 0, HeapEditOp::Set(&v1)),
        ke(&k2, 1, HeapEditOp::Update(fail_upd as UpdFn)),
    ];
    assert!(patch_pmap_owned(&mut ph, &em, &me_err, atoms).is_err());
    ph.release(em).unwrap();

    let ks: Vec<OwnedWord> = (0..40).map(OwnedWord::int).collect();
    let krefs: Vec<&OwnedWord> = ks.iter().collect();
    let end_e = [
        ie(0, HeapEditOp::<UpdFn>::Delete),
        ie(20, HeapEditOp::<UpdFn>::Insert(&v1)),
        ie(40, HeapEditOp::<UpdFn>::Insert(&k2)),
    ];
    let big_err = ph.alloc_pvec_owned(&krefs).unwrap();
    let err_e = [
        ie(0, HeapEditOp::<UpdFn>::Delete),
        ie(10, HeapEditOp::Update(fail_upd as UpdFn)),
    ];
    assert!(splice_pvec_owned(&mut ph, &big_err, &err_e, atoms).is_err());
    ph.release(big_err).unwrap();
    for budget in (512u64..=3072).step_by(32) {
        let mut h = RtHeap::with_memory_limit(budget);
        if let Ok(big_v) = h.alloc_pvec_owned(&krefs) {
            if let Ok(SpliceOutcome::Applied(w)) = splice_pvec_owned(&mut h, &big_v, &end_e, atoms)
            {
                h.release(w).unwrap();
            }
            if let Ok(RankPatchOutcome::Applied(w)) = patch_pvec_owned(
                &mut h,
                &big_v,
                &[ie(0, HeapEditOp::<UpdFn>::Set(&v1))],
                atoms,
            ) {
                h.release(w).unwrap();
            }
            h.release(big_v).unwrap();
        }
        assert_eq!(h.live_objects(), 0);
    }
    assert_eq!(ph.live_objects(), 0);
}

#[test]
fn slice_c_pmu_scaling_and_edge_suite() -> TestRes {
    slice_c_par_fold_f64_linear_zero_alloc_pmu_scaling()?;
    slice_c_wavefront_fixed_strip_linear_zero_alloc_pmu_scaling()?;
    slice_c_math_fast_o1_zero_alloc_pmu_scaling()?;
    slice_c_dbsp_zbatch_merge_linear_pmu_scaling()?;
    slice_c_codec_base64_roundtrip_linear_pmu_scaling()?;
    slice_c_negative_controls_fail_closed()?;
    math_fast_and_par_fold_f64_edge_cases();
    codec_archive_and_text_budget_soundness();
    patch_pmap_and_patch_vec_foreign_and_type_guards();
    slice_c_archive_frame_ring_and_patch_oom_edges();
    Ok(())
}
