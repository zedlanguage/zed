//! Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x` scaling
//! benchmarks (`<= 9.0x`) for `zed-zir::patch` (`R4-01b/patch-splice`):
//! validate+hash, binary codec round-trip, RVSDG lowering with `validate_module`
//! and `verify_rc_balance`, deterministic parity evaluation, zero-alloc queries,
//! and explicit quadratic negative control.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    PatchDomainPrune, PatchEditSpec, PatchEvalAtoms, PatchEvalInput, PatchEvalVal,
    PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp, SplicePlan,
    ZirModule, ZirType, compute_patch_plan_digest, decode_patch_plan, encode_patch_plan,
    eval_patch_plan, eval_splice_plan, lower_patch_plan_to_zir, lower_splice_plan_to_zir,
    validate_patch_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn build_scaled_map_plan(n: usize) -> (PatchPlan, Interner) {
    let interner = Interner::new();
    let mut edits = Vec::with_capacity(n);
    for i in 0..n {
        let slot = u32::try_from(i).unwrap_or(u32::MAX);
        let key = i as i64 * 2;
        let e = match i % 4 {
            0 => PatchEditSpec::set(slot, key, 0, key + 1, PatchKeyPresence::Dynamic),
            1 => PatchEditSpec::insert(slot, key, 0, key + 2, PatchKeyPresence::Dynamic),
            2 => PatchEditSpec::delete(slot, key, 0, PatchKeyPresence::Dynamic),
            _ => PatchEditSpec::update(
                slot,
                key,
                0,
                PatchUpdateOp::AddConst(3),
                PatchKeyPresence::Dynamic,
            ),
        };
        edits.push(e);
    }
    let plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        edits,
        None,
        Span::synthetic(),
        &interner,
    );
    (plan, interner)
}

fn build_scaled_splice_plan(n: usize) -> (SplicePlan, Interner) {
    let interner = Interner::new();
    let mut edits = Vec::with_capacity(n);
    for i in 0..n {
        let slot = u32::try_from(i).unwrap_or(u32::MAX);
        let idx = (i / 2) as i64;
        let e = if i % 2 == 0 {
            PatchEditSpec::set(slot, idx, 0, idx * 5, PatchKeyPresence::GuaranteedPresent)
        } else {
            PatchEditSpec::insert(slot, idx, 1, idx + 7, PatchKeyPresence::GuaranteedPresent)
        };
        edits.push(e);
    }
    let plan = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(n as u64),
        PatchDomainPrune::pruned_all(),
        edits,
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
        "[zir_patch_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn zir_patch_splice_hardware_pmu_scaling_suite() -> TestResult {
    let atoms = PatchEvalAtoms::canonical();

    // 1a. Validate-only (`128 -> 1024` edits, strictly 0 heap bytes = ExpectZero!).
    let rep_val_zero = check_scaling(
        "patch_validate_zero_alloc_128_to_1024",
        128,
        3,
        build_scaled_map_plan,
        |(plan, _)| {
            let res = validate_patch_plan(plan);
            assert!(res.is_ok());
            black_box(res.is_ok())
        },
    )?;
    assert_report(
        &rep_val_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 1b. Validate + α-invariant BLAKE3 digest (`128 -> 1024` edits).
    let rep_val = check_scaling(
        "patch_validate_and_hash_128_to_1024",
        128,
        3,
        build_scaled_map_plan,
        |(plan, interner)| {
            assert!(validate_patch_plan(plan).is_ok());
            let d = compute_patch_plan_digest(plan, interner);
            assert_eq!(d, plan.digest);
            black_box(d)
        },
    )?;
    assert_report(
        &rep_val,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2. Binary codec round-trip (`64 -> 512` edits).
    let rep_codec = check_scaling_fresh(
        "patch_codec_roundtrip_64_to_512",
        64,
        3,
        |n| {
            let (plan, interner) = build_scaled_map_plan(n);
            (plan, interner, Interner::new())
        },
        |(plan, interner, mut dec_int)| {
            let bytes = encode_patch_plan(&plan, &interner);
            let dec = decode_patch_plan(&bytes, &mut dec_int);
            assert!(dec.is_ok());
            black_box((bytes, dec, dec_int, plan, interner))
        },
    )?;
    assert_report(
        &rep_codec,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 3. Full RVSDG lowering + validate_module + plan_module_rc + verify_rc_balance (`32 -> 256`).
    let rep_lower_map = check_scaling_fresh(
        "patch_lower_map_rc_32_to_256",
        32,
        3,
        |n| {
            let (plan, interner) = build_scaled_map_plan(n);
            (plan, interner, ZirModule::new())
        },
        |(plan, mut interner, mut module)| {
            let res = lower_patch_plan_to_zir(&mut module, &plan, &mut interner);
            assert!(res.is_ok());
            black_box((res, module, interner, plan))
        },
    )?;
    assert_report(
        &rep_lower_map,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 4. Full RVSDG SplicePlan lowering + RC verification (`32 -> 256`).
    let rep_lower_sp = check_scaling_fresh(
        "splice_lower_rank_rc_32_to_256",
        32,
        3,
        |n| {
            let (plan, interner) = build_scaled_splice_plan(n);
            (plan, interner, ZirModule::new())
        },
        |(plan, mut interner, mut module)| {
            let res = lower_splice_plan_to_zir(&mut module, &plan, &mut interner);
            assert!(res.is_ok());
            black_box((res, module, interner, plan))
        },
    )?;
    assert_report(
        &rep_lower_sp,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 5. Parity evaluation scaling (`256 -> 2048` entries/edits for map patch & rank splice).
    let rep_eval = check_scaling_fresh(
        "patch_splice_eval_parity_256_to_2048",
        256,
        3,
        |n| {
            let (m_plan, _) = build_scaled_map_plan(n);
            let (s_plan, _) = build_scaled_splice_plan(n);
            let base_map: BTreeMap<i64, PatchEvalVal> = (0..n as i64)
                .map(|k| (k * 2, PatchEvalVal::Int(k)))
                .collect();
            let base_arr: Vec<PatchEvalVal> = (0..n as i64).map(PatchEvalVal::Int).collect();
            (
                m_plan,
                s_plan,
                PatchEvalInput::Map(base_map),
                PatchEvalInput::RankArray(base_arr),
            )
        },
        |(m_plan, s_plan, m_in, s_in)| {
            let r1 = eval_patch_plan(&m_plan, &m_in, atoms);
            let r2 = eval_splice_plan(&s_plan, &s_in, atoms);
            assert!(r1.is_ok() && r2.is_ok());
            black_box((r1, r2, m_plan, s_plan, m_in, s_in))
        },
    )?;
    assert_report(
        &rep_eval,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 6. Quadratic negative control: MUST fail with WorkLimitExceeded!
    let neg = check_scaling(
        "zir_patch_quadratic_negative_control",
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
            eprintln!("zir_patch_quadratic_negative_control: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
