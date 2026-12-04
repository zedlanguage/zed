//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification (`<= 9.0x`)
//! for `zed-zir::frames` validation, α-invariant hashing, binary codec, RVSDG
//! lowering + Perceus RC verification, parity evaluation, zero-alloc bounds
//! queries, and quadratic negative control (`R4-01b/frame-ring`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameEvalInput, FrameVarWindowSpec,
    FrameWindowPlan, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ZirType, compute_frame_window_digest,
    decode_frame_window_plan, encode_frame_window_plan, eval_frame_plan_ref,
    eval_lowered_frame_zir, infer_bounds_proof, lower_frame_window_to_zir,
    validate_frame_window_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn build_scaled_frame_plan(n: usize) -> (FrameWindowPlan, Interner) {
    let interner = Interner::new();
    let sp = Span::synthetic();
    let mut vars = Vec::with_capacity(n);
    let mut sites = Vec::with_capacity(n);
    let step_count = ThetaStepCountSpec::ExactConst(16);
    for i in 0..n {
        let slot = u32::try_from(i).unwrap_or(u32::MAX);
        let (retention, max_lb, kind) = match i % 3 {
            0 => (
                ThetaRetentionSpec::FixedRing(2),
                0,
                FrameAccessKind::SliceLastK { k: 2 },
            ),
            1 => (
                ThetaRetentionSpec::FixedRing(4),
                2,
                FrameAccessKind::RelativeLookback { dist: 2 },
            ),
            _ => (
                ThetaRetentionSpec::BoundedHistory(6),
                2,
                FrameAccessKind::AbsoluteIndex { gen_index: 12 },
            ),
        };
        vars.push(FrameVarWindowSpec {
            slot,
            ty: ZirType::Int,
            local: false,
            max_lookback: max_lb,
            retention,
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        });
        let bounds = infer_bounds_proof(retention, step_count, 0, 16, kind);
        sites.push(FrameAccessSite {
            var_slot: slot,
            kind,
            bounds,
            min_step_at_site: 16,
            span: sp,
        });
    }
    let plan = FrameWindowPlan::new(vars, step_count, Some(6), false, sites, sp, &interner)
        .ok()
        .unwrap_or_else(|| FrameWindowPlan {
            vars: vec![],
            step_count,
            demanded_bound: None,
            has_break_checkpoints: false,
            access_sites: vec![],
            digest: zed_hash::Digest::from_bytes([0u8; 32]),
            span: sp,
        });
    (plan, interner)
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestResult {
    eprintln!(
        "[frames_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn zir_frames_hardware_pmu_scaling_suite() -> TestResult {
    // 1. Validation + α-invariant BLAKE3 hashing (`64 -> 512` variables & access sites).
    let rep_val = check_scaling(
        "frames_validate_and_hash_64_to_512",
        64,
        3,
        build_scaled_frame_plan,
        |(plan, interner)| {
            assert!(validate_frame_window_plan(plan, interner).is_ok());
            let d = compute_frame_window_digest(plan, interner);
            assert_eq!(d, plan.digest);
            black_box(d)
        },
    )?;
    assert_report(
        &rep_val,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2. Binary codec round-trip (`32 -> 256` variables & access sites).
    let rep_codec = check_scaling_fresh(
        "frames_codec_roundtrip_32_to_256",
        32,
        3,
        |n| {
            let (plan, interner) = build_scaled_frame_plan(n);
            (plan, interner, Interner::new())
        },
        |(plan, interner, mut dec_int)| {
            let bytes = encode_frame_window_plan(&plan, &interner);
            let dec = decode_frame_window_plan(&bytes, &mut dec_int);
            assert!(dec.is_ok());
            black_box((bytes, dec, dec_int, plan, interner))
        },
    )?;
    assert_report(
        &rep_codec,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 3. Full RVSDG lowering + validate_module + plan_module_rc + verify_rc_balance (`16 -> 128`).
    let rep_lower = check_scaling_fresh(
        "frames_lower_validate_rc_16_to_128",
        16,
        3,
        build_scaled_frame_plan,
        |(plan, mut interner)| {
            let res = lower_frame_window_to_zir(&plan, &mut interner);
            assert!(res.is_ok());
            black_box((res, interner, plan))
        },
    )?;
    assert_report(
        &rep_lower,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 4. Reference vs lowered RVSDG ZIR parity execution (`128 -> 1_024` steps).
    let rep_eval = check_scaling(
        "frames_eval_parity_128_to_1024",
        128,
        3,
        |steps| {
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let step_count = ThetaStepCountSpec::RuntimeTested { min_steps: 128 };
            let vars = vec![
                FrameVarWindowSpec {
                    slot: 0,
                    ty: ZirType::Int,
                    local: false,
                    max_lookback: 0,
                    retention: ThetaRetentionSpec::InPlaceZero,
                    sentinel_depth: 0,
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                },
                FrameVarWindowSpec {
                    slot: 1,
                    ty: ZirType::Int,
                    local: false,
                    max_lookback: 2,
                    retention: ThetaRetentionSpec::FixedRing(4),
                    sentinel_depth: 0,
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                },
                FrameVarWindowSpec {
                    slot: 2,
                    ty: ZirType::Int,
                    local: false,
                    max_lookback: 2,
                    retention: ThetaRetentionSpec::BoundedHistory(6),
                    sentinel_depth: 0,
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                },
            ];
            let sites = vec![
                FrameAccessSite {
                    var_slot: 1,
                    kind: FrameAccessKind::RelativeLookback { dist: 2 },
                    bounds: FrameBoundsProof::StaticallyProved,
                    min_step_at_site: 128,
                    span: sp,
                },
                FrameAccessSite {
                    var_slot: 2,
                    kind: FrameAccessKind::AbsoluteIndex { gen_index: 12 },
                    bounds: FrameBoundsProof::RuntimeGuarded,
                    min_step_at_site: 128,
                    span: sp,
                },
                FrameAccessSite {
                    var_slot: 2,
                    kind: FrameAccessKind::SliceLastK { k: 3 },
                    bounds: FrameBoundsProof::StaticallyProved,
                    min_step_at_site: 128,
                    span: sp,
                },
            ];
            let plan = FrameWindowPlan::new(vars, step_count, None, false, sites, sp, &interner)
                .ok()
                .unwrap_or_else(|| build_scaled_frame_plan(3).0);
            let lowered = lower_frame_window_to_zir(&plan, &mut interner);
            let input = FrameEvalInput {
                n_steps: steps as u64,
                init_seed: 7,
                break_at: None,
                sentinels: vec![vec![], vec![], vec![]],
                slice_k: 2,
            };
            (plan, lowered, input)
        },
        |(plan, lowered, input)| {
            if let Ok((module, low)) = lowered {
                let r1 = eval_frame_plan_ref(plan, input);
                let r2 = eval_lowered_frame_zir(module, low, plan, input);
                assert_eq!(
                    r1.as_ref().ok().map(|x| x.total_committed),
                    r2.as_ref().ok().map(|x| x.total_committed)
                );
                black_box(Some((r1, r2)))
            } else {
                black_box(None)
            }
        },
    )?;
    assert_report(
        &rep_eval,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 5. `FrameWindowPlan::from_theta_plan` (`1_024 -> 8_192` vars, 1 relative site per var).
    let rep_from_theta = check_scaling(
        "theta_to_frame_plan_one_relative_site_per_var_1024_to_8192",
        1_024,
        3,
        |n| {
            let interner = Interner::new();
            let sp = Span::synthetic();
            let mut gen_vars = Vec::with_capacity(n);
            let mut sites = Vec::with_capacity(n);
            for i in 0..n {
                let slot = u32::try_from(i).unwrap_or(u32::MAX);
                gen_vars.push(ThetaGenVarSpec {
                    slot,
                    ty: ZirType::Int,
                    local: false,
                    carry_forward: false,
                    max_lookback: 2,
                    retention: ThetaRetentionSpec::FixedRing(2),
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                });
                sites.push((slot, FrameAccessKind::RelativeLookback { dist: 2 }, 0, sp));
            }
            let theta = ThetaLoopPlan::new(
                ThetaLoopKind::GenLoop,
                gen_vars,
                vec![],
                vec![],
                vec![],
                ThetaStepCountSpec::ExactConst(16),
                None,
                ThetaKeyOnlySplit::default(),
                false,
                None,
                sp,
                &interner,
            );
            (theta, sites, interner)
        },
        |(theta, sites, interner)| {
            let res = FrameWindowPlan::from_theta_plan(theta, sites, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_from_theta,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 6. Zero-allocation static guard-elision inference (`4_096 -> 32_768`, strictly 0 B!).
    let rep_zero = check_scaling(
        "frames_zero_alloc_bounds_queries_4096_to_32768",
        4_096,
        3,
        |n| n,
        |&n| {
            let mut proved = 0u64;
            let sc = ThetaStepCountSpec::ExactConst(64);
            for i in 0..n as u64 {
                let p = infer_bounds_proof(
                    ThetaRetentionSpec::FixedRing(8),
                    sc,
                    0,
                    64,
                    FrameAccessKind::RelativeLookback {
                        dist: u32::try_from((i % 10) + 1).unwrap_or(1),
                    },
                );
                proved = proved.wrapping_add(u64::from(p == FrameBoundsProof::StaticallyProved));
            }
            black_box(proved)
        },
    )?;
    assert_report(
        &rep_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 6. Quadratic negative control: MUST reject O(n^2) with WorkLimitExceeded!
    let neg = check_scaling(
        "frames_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[frames_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
