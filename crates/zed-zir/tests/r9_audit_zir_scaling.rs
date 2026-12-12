//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`) and
//! negative controls proving `zed-zir` audit complexity fixes scale `<= 9.0x`:
//! 1. `eval_theta_plan_ref` with `FixedRing(n)` + `n` break triggers (`O(n)` vs old `O(n^2)`).
//! 2. `detect_trmc_candidates` with `n` `@cryptosafe` functions (`O(n)` vs old `O(n^2)`).
//! 3. `tangent_zir_type` on `n`-arm nested `ZirType::Union` (`O(n)` vs old `O(n^2)`).
//! 4. Negative controls: `WorkLimitExceeded` (`O(n^2)`) & `UnexpectedAllocation` (`ExpectZero`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ThetaBreakTrigger, ThetaCheckpointSlot, ThetaEvalInput,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind, ThetaStopSpec, ZirModule, ZirType,
    detect_trmc_candidates, eval_theta_plan_ref, tangent_zir_type,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r9_audit_zir_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn build_ring_plan(n: usize) -> (ThetaLoopPlan, ThetaEvalInput) {
    let interner = Interner::new();
    let cap = u32::try_from(n).unwrap_or(u32::MAX);
    let plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: cap,
            retention: ThetaRetentionSpec::FixedRing(cap),
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![ThetaStepLocalSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(1),
            skippable: false,
            skipped_sentinel_atom: None,
            key_only: false,
            debug_name: None,
        }],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        }],
        vec![ThetaCheckpointSlot {
            level: 1,
            break_count: 1,
            new_step_locals: vec![0],
            depends_on_levels: Vec::new(),
            reads_primed: false,
        }],
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        Some(cap),
        ThetaKeyOnlySplit::default(),
        true,
        None,
        Span::synthetic(),
        &interner,
    );
    let mut input = ThetaEvalInput::for_plan(&plan, (n * 2) as i64);
    input.break_triggers = (0..n)
        .map(|i| ThetaBreakTrigger {
            step: (n * 10 + i) as u64,
            level: 1,
        })
        .collect();
    (plan, input)
}

fn build_cryptosafe_module(n: usize) -> ZirModule {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        if let Ok((fid, body, _)) =
            b.begin_function(interner.intern(&format!("cs_{i}")), &[], true, sp)
            && let Ok((_, c)) =
                b.emit_const(body, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)
        {
            let _ = b.set_region_results(body, &[c]);
            b.record_cryptosafe(fid);
        }
    }
    b.finish()
}

fn build_nested_union_type(n: usize) -> ZirType {
    let arms: Vec<ZirType> = (0..n)
        .map(|i| {
            ZirType::Tuple(vec![
                ZirType::F64,
                ZirType::Record(vec![(zed_intern::SymId(i as u32), ZirType::F32)]),
            ])
        })
        .collect();
    ZirType::Union(arms)
}

#[test]
fn zed_zir_audit_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `eval_theta_plan_ref` ring buffer + break triggers (was O(n^2), now O(n)).
    let r_theta = check_scaling_allocating(
        "theta_eval_ring_buffer_and_breaks",
        256,
        3,
        build_ring_plan,
        |(plan, input)| {
            let out = eval_theta_plan_ref(black_box(plan), black_box(input));
            let len = out.map_or(0, |r| r.retained_frames.len());
            let _ = black_box(len);
        },
    )?;
    assert_scaling(
        &r_theta,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. `detect_trmc_candidates` with N `@cryptosafe` functions (was O(n^2), now O(n)).
    let r_trmc = check_scaling_allocating(
        "detect_trmc_cryptosafe_mask",
        256,
        3,
        build_cryptosafe_module,
        |m| {
            let cands = detect_trmc_candidates(black_box(m));
            let _ = black_box(cands.len());
        },
    )?;
    assert_scaling(
        &r_trmc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. `tangent_zir_type` union collapse with N distinct arms (was O(n^2), now O(n)).
    let r_union = check_scaling_allocating(
        "ad_jvp_collapse_union_types",
        256,
        3,
        build_nested_union_type,
        |ty| {
            let out = tangent_zir_type(black_box(ty));
            keep(&out);
        },
    )?;
    assert_scaling(
        &r_union,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 4. Negative control A: quadratic O(n^2) work must fail closed with WorkLimitExceeded.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_zir",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // 5. Negative control B: ExpectZero must fail closed on heap allocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_zir",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    Ok(())
}
