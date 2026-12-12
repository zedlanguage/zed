//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R9-04b` (`intrinsic_vec`
//! multi-tier vectorization & `O(1)` tier lookup) and `R9-04c` (typed `?` holes &
//! `query_typed_holes`) (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Multi-tier `plan_multi_tier_vectorization` (`16 -> 128` functions, 4 tiers:
//!    `baseline,v3,v4,v4+`, linear `<= 9.0x` work & heap bytes, `MustAllocate`).
//! 2. Typed `?` hole resolution & `query_typed_holes` (`16 -> 128` functions with
//!    expression holes, type holes, and in-scope candidates, linear `<= 9.0x` work & bytes).
//! 3. `O(1)` `ExpectZero` (`0 -> 0 B`, `<= 1.5x`) `simd_target_for_tier` +
//!    `tier_wrapper_tile_and_unroll` + `CpuTierSpec::from_name` tier lookup.
//! 4. Three explicit negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`) using `black_box` barriers.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::{
    CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_cpu_tiers, parse_cpu_tiers_flag,
    query_typed_holes,
};
use zed_opt::{
    SimdElemKind, plan_multi_tier_vectorization, simd_target_for_tier, tier_wrapper_tile_and_unroll,
};
use zed_zir::{CpuTierSpec, TargetArch, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LOOKUP_ITERS: usize = 512;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_intrinsics_holes_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_multi_tier_zir(n_funcs: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut src = String::with_capacity(n_funcs * 128 + 64);
    for i in 0..n_funcs {
        let _ = writeln!(
            src,
            "fn_{i}(x: i64) -> int = @equivalent if target::has_intrinsic(\"bit.popcount\") {{ popcount(x) + {i} }} else {{ popcount(x) + {i} }};"
        );
    }
    src.push_str("main() -> int = fn_0(255);\n");
    let tiers = parse_cpu_tiers_flag("baseline,v3,v4,v4+")?;
    let out = compile_source_with_cpu_tiers(
        "mt_scale.zed",
        &src,
        &tiers,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(!out.unit.has_errors());
    Ok(out
        .unit
        .residual()
        .ok_or("missing residual module")?
        .residual_module
        .clone())
}

fn gen_typed_holes_src(n_funcs: usize) -> String {
    let mut src = String::with_capacity(n_funcs * 128 + 64);
    for i in 0..n_funcs {
        let _ = writeln!(
            src,
            "t_{i}(x: int) -> ? = x + {i};\n\
             e_{i}(a: int, b: Utf8String) -> int {{ c = a + {i}; ? }}"
        );
    }
    src
}

#[test]
fn b1_multi_tier_plan_vectorization_scales_linearly_1x_to_8x() -> BenchRes {
    let mod_small = build_multi_tier_zir(16)?;
    let mod_large = build_multi_tier_zir(128)?;

    let rep = check_scaling(
        "multi_tier_plan_vectorization_16_to_128",
        16,
        5,
        |n| if n == 16 { &mod_small } else { &mod_large },
        |zir| {
            let plans =
                plan_multi_tier_vectorization(black_box(zir), None, SimdElemKind::I64, false)
                    .ok()?;
            black_box(Some(plans))
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "expected <= 9.0x work ratio, got {:.2}x",
        rep.work_ratio
    );
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= 9.0, "expected <= 9.0x bytes ratio, got {br:.2}x");
    Ok(())
}

#[test]
fn b2_typed_holes_query_scales_linearly_1x_to_8x() -> BenchRes {
    let src_small = gen_typed_holes_src(32);
    let src_large = gen_typed_holes_src(256);

    // Pre-verify outside measured closure.
    let probe = query_typed_holes("probe.zed", &src_small, SyntaxMode::DotAssign)?;
    assert_eq!(probe.holes.len(), 64);

    let rep = check_scaling_fresh(
        "typed_holes_query_32_to_256",
        32,
        5,
        |n| {
            if n == 32 {
                src_small.as_str()
            } else {
                src_large.as_str()
            }
        },
        |src| {
            let out =
                query_typed_holes("holes_scale.zed", black_box(src), SyntaxMode::DotAssign).ok()?;
            black_box(Some(out))
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "expected <= 9.0x work ratio, got {:.2}x",
        rep.work_ratio
    );
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= 9.0, "expected <= 9.0x bytes ratio, got {br:.2}x");
    Ok(())
}

#[test]
fn b3_o1_tier_lookup_simd_target_and_tile_unroll_expect_zero() -> BenchRes {
    let tiers_small = [
        CpuTierSpec::from_name("baseline", TargetArch::X86_64)?,
        CpuTierSpec::from_name("v3", TargetArch::X86_64)?,
        CpuTierSpec::from_name("v4", TargetArch::X86_64)?,
        CpuTierSpec::from_name("sve2", TargetArch::Aarch64)?,
    ];
    let tiers_large = [
        CpuTierSpec::from_name("v4+", TargetArch::X86_64)?,
        CpuTierSpec::from_name("crypto", TargetArch::X86_64)?,
        CpuTierSpec::from_name("sve2", TargetArch::Aarch64)?,
        CpuTierSpec::from_name("baseline", TargetArch::X86_64)?,
    ];

    // Zero-alloc O(1) lookup for `simd_target_for_tier` + `tier_wrapper_tile_and_unroll`.
    let rep_zero = check_scaling(
        "o1_simd_target_and_tile_unroll_zero_alloc",
        16,
        8,
        |n| if n == 16 { &tiers_small } else { &tiers_large },
        |ts| {
            let mut acc = 0u64;
            for i in 0..LOOKUP_ITERS {
                let t = black_box(&ts[i & 3]);
                let simd = simd_target_for_tier(t);
                let (tile, unroll) = tier_wrapper_tile_and_unroll(t);
                acc = acc.wrapping_add(
                    u64::from(simd.vector_bits) ^ u64::from(tile) ^ u64::from(unroll),
                );
            }
            black_box(acc)
        },
    )?;
    log_report(&rep_zero);
    rep_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;

    // O(1) `CpuTierSpec::from_name` + `simd_target_for_tier` + `tier_wrapper_tile_and_unroll`.
    let slugs_small = [
        ("baseline", TargetArch::X86_64),
        ("v3", TargetArch::X86_64),
        ("v4", TargetArch::X86_64),
        ("sve2", TargetArch::Aarch64),
    ];
    let slugs_large = [
        ("v4+", TargetArch::X86_64),
        ("crypto", TargetArch::X86_64),
        ("sve2", TargetArch::Aarch64),
        ("v2+", TargetArch::X86_64),
    ];
    let rep_from = check_scaling(
        "o1_cpu_tier_from_name_and_simd_lookup",
        16,
        8,
        |n| if n == 16 { &slugs_small } else { &slugs_large },
        |slugs| {
            let mut acc = 0u64;
            for i in 0..LOOKUP_ITERS {
                let (name, arch) = black_box(slugs[i & 3]);
                if let Ok(tier) = CpuTierSpec::from_name(name, arch) {
                    let simd = simd_target_for_tier(&tier);
                    let (tile, unroll) = tier_wrapper_tile_and_unroll(&tier);
                    acc = acc.wrapping_add(
                        u64::from(simd.vector_bits) ^ u64::from(tile) ^ u64::from(unroll),
                    );
                }
            }
            black_box(acc)
        },
    )?;
    log_report(&rep_from);
    rep_from.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_from.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep_from.bytes_ratio {
        assert!(br <= 1.5, "from_name lookup bytes ratio {br:.2}x > 1.5x");
    }
    Ok(())
}

#[test]
fn b4_negative_controls_work_alloc_and_sublinear_fail_closed() -> BenchRes {
    // 1. Quadratic O(n^2) loop MUST fail closed with `WorkLimitExceeded`.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        5,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_res:?}"
    );

    // 2. Hidden heap allocation MUST fail `BytesExpectation::ExpectZero` with `UnexpectedAllocation`.
    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n as u64)).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear O(n) loop MUST fail `WorkExpectation::Sublinear { max_ratio: 1.5 }` with
    //    `SublinearLimitExceeded`.
    let lin = check_scaling(
        "neg_ctrl_sublinear_violation",
        1024,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded, got {:.2}x",
        lin.work_ratio
    );
    Ok(())
}
