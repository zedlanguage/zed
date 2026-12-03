//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification (`<= 9.0x`)
//! for `zed-zir` `ThetaLoopPlan` validation, α-hashing, binary codec, RVSDG
//! lowering + Perceus RC verification, parity evaluation, zero-alloc queries,
//! and quadratic negative control (`R4-01a/gen-zir`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ThetaCheckpointSlot, ThetaEvalInput, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind,
    ThetaStopSpec, ZirModule, ZirType, compute_theta_plan_digest, decode_theta_plan,
    encode_theta_plan, eval_lowered_theta_zir, eval_theta_plan_ref, lower_theta_plan_to_zir,
    validate_theta_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn build_scaled_plan(n: usize) -> (ThetaLoopPlan, Interner) {
    let mut interner = Interner::new();
    let skipped = interner.intern("skippedByBreak");
    let mut gen_vars = Vec::with_capacity(n);
    let mut step_locals = Vec::with_capacity(n);
    let mut checkpoints = Vec::with_capacity(n);
    let mut ko_slots = Vec::new();
    for i in 0..n {
        let slot = u32::try_from(i).unwrap_or(u32::MAX);
        let level = slot + 1;
        gen_vars.push(ThetaGenVarSpec {
            slot,
            ty: ZirType::Int,
            local: false,
            carry_forward: i % 4 == 0,
            max_lookback: 0,
            retention: ThetaRetentionSpec::InPlaceZero,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        });
        let key_only = i % 2 == 0;
        if key_only {
            ko_slots.push(slot);
        }
        step_locals.push(ThetaStepLocalSpec {
            slot,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(level),
            skippable: level > 1,
            skipped_sentinel_atom: (level > 1).then_some(skipped),
            key_only,
            debug_name: None,
        });
        checkpoints.push(ThetaCheckpointSlot {
            level,
            break_count: 1,
            new_step_locals: vec![slot],
            depends_on_levels: if level > 1 { vec![level - 1] } else { vec![] },
            reads_primed: false,
        });
    }
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    let plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        step_locals,
        stops,
        checkpoints,
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 0,
            has_upper_bound: true,
        },
        None,
        ThetaKeyOnlySplit {
            enabled: !ko_slots.is_empty(),
            key_only_slots: ko_slots,
            cryptosafe_padded_bound: Some(64),
        },
        true,
        None,
        Span::synthetic(),
        &interner,
    );
    (plan, interner)
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestResult {
    eprintln!(
        "[theta_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn zir_theta_hardware_pmu_scaling_suite() -> TestResult {
    // 1. Validation + α-invariant BLAKE3 digest (`64 -> 512` gen-vars, locals, checkpoints).
    let rep_val = check_scaling(
        "theta_validate_and_hash_64_to_512",
        64,
        3,
        build_scaled_plan,
        |(plan, interner)| {
            assert!(validate_theta_plan(plan).is_ok());
            let d = compute_theta_plan_digest(plan, interner);
            assert_eq!(d, plan.digest);
            black_box(d)
        },
    )?;
    assert_report(
        &rep_val,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2. Binary codec round-trip (`32 -> 256` slots).
    let rep_codec = check_scaling_fresh(
        "theta_codec_roundtrip_32_to_256",
        32,
        3,
        |n| {
            let (plan, interner) = build_scaled_plan(n);
            (plan, interner, Interner::new())
        },
        |(plan, interner, mut dec_int)| {
            let bytes = encode_theta_plan(&plan, &interner);
            let dec = decode_theta_plan(&bytes, &mut dec_int);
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
        "theta_lower_validate_rc_16_to_128",
        16,
        3,
        |n| {
            let (plan, interner) = build_scaled_plan(n);
            (plan, interner, ZirModule::new())
        },
        |(plan, mut interner, mut module)| {
            let res = lower_theta_plan_to_zir(&mut module, &plan, &mut interner);
            assert!(res.is_ok());
            black_box((res, module, interner, plan))
        },
    )?;
    assert_report(
        &rep_lower,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 4. Reference vs lowered RVSDG ZIR parity execution (`128 -> 1024` steps).
    let rep_eval = check_scaling(
        "theta_eval_parity_128_to_1024",
        128,
        3,
        |steps| {
            let (plan, mut interner) = build_scaled_plan(2);
            let mut module = ZirModule::new();
            let lowered = lower_theta_plan_to_zir(&mut module, &plan, &mut interner);
            let input = ThetaEvalInput::for_plan(&plan, i64::try_from(steps).unwrap_or(0));
            (module, lowered, input)
        },
        |(module, lowered, input)| {
            if let Ok(low) = lowered {
                let r1 = eval_theta_plan_ref(&low.plan, input);
                let r2 = eval_lowered_theta_zir(module, low, input);
                assert_eq!(
                    r1.as_ref().ok().map(|x| x.steps_executed),
                    r2.as_ref().ok().map(|x| x.steps_executed)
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

    // 5. Zero-allocation queries (`4096 -> 32768`, strictly 0 heap bytes!).
    let rep_zero = check_scaling(
        "theta_zero_alloc_queries_4096_to_32768",
        4096,
        3,
        |n| {
            let (plan, _) = build_scaled_plan(4);
            (plan, n)
        },
        |(plan, n)| {
            let mut acc = 0u64;
            for i in 0..*n {
                acc = acc.wrapping_add(u64::from(plan.max_checkpoint_level()));
                acc = acc.wrapping_add(u64::from(plan.may_run_zero_steps()));
                acc =
                    acc.wrapping_add(u64::from(plan.gen_vars[i & 3].retention.covers_lookback(0)));
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 6. Quadratic negative control: MUST reject O(n^2) with WorkLimitExceeded!
    let neg = check_scaling(
        "theta_quadratic_negative_control",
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
            black_box(sum);
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("theta_quadratic_negative_control: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
