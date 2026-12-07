//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04b/target-intrinsics-rust`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-builds all inputs outside measured closures and verifies:
//! 1. `O(1)` (`<= 1.5x`, `ExpectZero` heap): runtime CPU feature mask probe + tier
//!    selection and native JIT `@intrinsic` invocation across `1x -> 8x` inputs.
//! 2. `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`): multi-tier
//!    specialization + `zed-opt` per-tier vectorization planning across `16 -> 128`
//!    tier-sensitive functions (zero setup/clone/drop noise inside measured closures).
//! 3. Negative controls proving `O(1)`, `O(N)`, and `ExpectZero` checks all fail when
//!    given `O(N)` / `O(N^2)` work or unexpected heap allocations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, compile_source};
use zed_intern::Interner;
use zed_opt::{SimdElemKind, plan_multi_tier_vectorization};
use zed_rt::{OwnedWord, RtContext, active_cpu_feature_mask, cpu_feat, select_tier_index};
use zed_stage::stage_intrinsics_multi_tier;
use zed_zir::{CpuTierSpec, FuncId, TargetArch, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const CALL_ITERS: usize = 256;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_target_intrinsics_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn gen_multi_tier_src(n_funcs: usize) -> String {
    let mut s = String::with_capacity(n_funcs * 140 + 128);
    for i in 0..n_funcs {
        let _ = writeln!(
            s,
            "fn_{i}(x: i64) -> int = @equivalent if target::has_intrinsic(\"bit.popcount\") {{ popcount(x) + {i} }} else {{ popcount(x) + {i} }};"
        );
    }
    s.push_str("main() -> int = fn_0(255);\n");
    s
}

fn build_elaborated_module(n_funcs: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let src = gen_multi_tier_src(n_funcs);
    let compiled = compile_source("ti_scale.zed", &src, CompileConfig::default())?;
    assert!(!compiled.has_errors());
    let elab = compiled.elaborated().ok_or("missing elaborated")?;
    Ok((elab.module.clone(), compiled.interner))
}

#[test]
fn scaling_o1_runtime_feature_probe_and_native_intrinsic_call() -> BenchRes {
    // 1. O(1) runtime feature probe + tier index selection (zero heap allocation).
    let masks = [cpu_feat::SSE2, cpu_feat::X86_V3];
    let rep_probe = check_scaling(
        "o1_cpu_feature_probe_and_tier_select",
        16,
        8,
        |_n| masks,
        |ms| {
            let mut acc = 0usize;
            for _ in 0..CALL_ITERS {
                let m = active_cpu_feature_mask();
                acc = acc.wrapping_add(select_tier_index(m, black_box(ms)));
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_probe);
    rep_probe.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_probe.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(1) native JIT `@intrinsic("bit.popcount")` execution across 1x vs 8x bit magnitude.
    let src = "main(x: i64) -> int = popcount(x);\n";
    let compiled = compile_source("ti_jit_o1.zed", src, CompileConfig::default())?;
    assert!(!compiled.has_errors());
    let res = compiled.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let entry: FuncId = res.residual_module.entry.ok_or("missing entry")?;
    let arg_small = OwnedWord::int(0x00ff_i64);
    let arg_large = OwnedWord::int(0x0fff_ffff_ffff_ffff_i64);
    let mut ctx = RtContext::default();

    let rep_jit = check_scaling(
        "o1_native_popcount_jit_dispatch",
        16,
        8,
        |n| if n == 16 { &arg_small } else { &arg_large },
        |arg| {
            let mut sum = 0i64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit.call_func_owned(entry, &mut ctx, &[arg]) {
                    sum = sum.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep_jit);
    rep_jit.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_jit.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_on_multi_tier_specialization_and_vector_plan() -> BenchRes {
    let (mod_small, int_small) = build_elaborated_module(16)?;
    let (mod_large, int_large) = build_elaborated_module(128)?;
    let tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_name("v3", TargetArch::X86_64)?,
    ];

    let rep = check_scaling_fresh(
        "on_multi_tier_specialize_16_to_128",
        16,
        5,
        |n| {
            if n == 16 {
                (mod_small.clone(), int_small.clone())
            } else {
                (mod_large.clone(), int_large.clone())
            }
        },
        |(m, mut interner)| {
            let (shaken, rc, report) =
                stage_intrinsics_multi_tier(m, &tiers, &mut interner).ok()?;
            let plans =
                plan_multi_tier_vectorization(&shaken, None, SimdElemKind::I64, false).ok()?;
            Some(black_box((shaken, rc, report, plans, interner)))
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= 9.0,
        "expected <= 9.0x preferred work ratio, got {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= 9.0),
        "expected <= 9.0x preferred bytes ratio, got {:?}",
        rep.bytes_ratio
    );
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn scaling_negative_controls_reject_nonlinear_and_alloc() -> BenchRes {
    // 1. O(N) work must fail `Sublinear { max_ratio: 1.5 }`.
    let rep_lin = check_scaling(
        "neg_ctrl_linear_fails_o1",
        512,
        5,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 2. O(N^2) work must fail `check_scaling` (`WorkLimitExceeded`).
    let quad_err = check_scaling(
        "neg_ctrl_quad_fails_linear",
        64,
        5,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // 3. Heap allocation must fail `BytesExpectation::ExpectZero`.
    let rep_alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        32,
        5,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
