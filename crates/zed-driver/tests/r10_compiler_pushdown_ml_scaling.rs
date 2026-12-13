#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the Step 9B
//! compiler-pushdown passes and their fused runtime kernels:
//! 1. `quant_gemm_fuse`, `online_reduce_fuse`, `vmap_batch_lift`, and scan
//!    checkpoint planning over `N -> 8N` real compiled functions (linear work,
//!    `MustAllocate`, `<= 9.0x`).
//! 2. Fused quantized GEMV rows (`O(N)` work and bytes) and single-token
//!    decode attention (`O(N)` work, `O(1)` bytes `<= 1.5x`).
//! 3. Revolve-checkpointed scan VJP (`O(log T)` bytes `<= 2.0x`, `O(T log T)`
//!    work under the hard ceiling, `RUST_STANDARDS.md` §4).
//! 4. Prefill memory: fused attention / quantized GEMV heap bytes scale
//!    `O(N)` (`<= 9.0x`) while the unfused references scale `O(N^2)`.
//! 5. Negative controls proving every check can fail (`WorkLimitExceeded`,
//!    `UnexpectedAllocation`, `SublinearLimitExceeded`, and the `O(1)`,
//!    `O(log n)`, and `O(N)`-memory ceilings).
//!
//! Run: `ZED_BENCH_REQUIRE_PMU=1 flock /tmp/zed_pmu.lock taskset -c 0
//! <bench-test-binary> --test-threads=1` (`--profile bench-test`).

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r10_compiler_pushdown_ml/helpers.rs"]
mod helpers;
#[expect(
    dead_code,
    reason = "shared program catalog; the epilogue program is parity-only"
)]
#[path = "r10_compiler_pushdown_ml/programs.rs"]
mod programs;
#[path = "r10_compiler_pushdown_ml/scaling_kernels.rs"]
mod scaling_kernels;

use helpers::{QUANT_SRC, Res, TestRes, elaborate};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::quant_gemm_fuse::{QuantFuseConfig, plan_quant_kernels};
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts, plan_scan_checkpoints};
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

/// Concatenates `n` renamed copies of `src` (every `names` entry suffixed).
fn replicate(src: &str, names: &[&str], n: usize) -> String {
    (0..n)
        .map(|i| {
            names.iter().fold(src.to_owned(), |s, name| {
                s.replace(name, &format!("{name}_{i}"))
            })
        })
        .collect::<Vec<_>>()
        .join("\n")
}

pub(crate) fn log_report(rep: &ScalingReport) {
    println!(
        "[r10_pushdown_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Asserts linear work, mandatory allocation, and the preferred `9.0x` goal.
pub(crate) fn assert_linear(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x",
            rep.name,
            rep.work_ratio
        );
        let bytes = rep.bytes_ratio.unwrap_or(f64::INFINITY);
        assert!(bytes <= PREFERRED_RATIO, "{} bytes {bytes:.2}x", rep.name);
    }
    Ok(())
}

fn pass_scaling(
    name: &str,
    src: &'static str,
    names: &'static [&'static str],
    run: fn(&ZirModule) -> usize,
) -> TestRes {
    let rep = check_scaling(
        name,
        4,
        5,
        |n| elaborate(&replicate(src, names, n)),
        |m: &Res<ZirModule>| {
            m.as_ref()
                .map(|m| black_box(run(black_box(m))))
                .unwrap_or(0)
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn quant_gemm_fuse_pass_scales_linearly() -> TestRes {
    pass_scaling("quant_gemm_fuse", QUANT_SRC, &["q4_gemv", "q8_gemv"], |m| {
        plan_quant_kernels(m, &QuantFuseConfig::default()).map_or(0, |r| {
            assert!(!r.kernels.is_empty(), "no kernels planned");
            r.kernels.len()
        })
    })
}

#[test]
fn online_reduce_fuse_pass_scales_linearly() -> TestRes {
    pass_scaling(
        "online_reduce_fuse",
        programs::ATTN_SRC,
        &["attend_head", "exp_probe"],
        |m| {
            plan_reduce_fusion(m, None, &ReduceFuseConfig::default()).map_or(0, |r| {
                assert!(!r.plans.is_empty(), "no reduce plans");
                r.plans.len()
            })
        },
    )
}

#[test]
fn vmap_batch_lift_pass_scales_linearly() -> TestRes {
    pass_scaling(
        "vmap_batch_lift",
        programs::VMAP_SRC,
        &["vmap_contract"],
        |m| {
            plan_batch_lifts(m, &BatchLiftConfig::default()).map_or(0, |r| {
                assert!(!r.plans.is_empty(), "no lift plans");
                r.plans.len()
            })
        },
    )
}

#[test]
fn scan_checkpoint_pass_scales_linearly() -> TestRes {
    pass_scaling(
        "scan_checkpoint",
        programs::SCAN_SRC,
        &["ssm_run", "ssm_grad"],
        |m| {
            plan_scan_checkpoints(m, &BatchLiftConfig::default(), &[]).map_or(0, |r| {
                assert!(!r.plans.is_empty(), "no scan plans");
                r.plans.len()
            })
        },
    )
}

#[test]
fn negative_control_pass_reports_can_fail() -> TestRes {
    let rep = check_scaling(
        "neg_pass_sublinear",
        4,
        3,
        |n| elaborate(&replicate(programs::VMAP_SRC, &["vmap_contract"], n)),
        |m: &Res<ZirModule>| {
            m.as_ref()
                .map(|m| {
                    plan_batch_lifts(black_box(m), &BatchLiftConfig::default())
                        .map_or(0, |r| r.plans.len())
                })
                .unwrap_or(0)
        },
    )?;
    assert!(matches!(
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
