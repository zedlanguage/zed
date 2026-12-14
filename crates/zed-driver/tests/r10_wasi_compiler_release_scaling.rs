//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) + fail-closed negative controls for pre-`v0.0.1` target-alias
//! resolution (`ExpectZero` `0 -> 0 B`) and `BuildEnv::inject_s0_constants` (`MustAllocate`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkMetric, black_box, check_scaling,
};
use zed_driver::{BuildEnv, ReleaseTargetTriple, parse_release_target_triple};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const ALIAS_RING: [&str; 16] = [
    "x86_64-linux",
    "linux-x86_64",
    "aarch64-linux",
    "linux-arm64",
    "arm64-linux",
    "x86_64-macos",
    "x86_64-apple-darwin",
    "aarch64-macos",
    "macos-arm64",
    "arm64-apple-darwin",
    "x86_64-windows",
    "windows-x86_64",
    "aarch64-windows",
    "windows-arm64",
    "wasm32-wasip1",
    "wasm32-unknown-unknown",
];

fn assert_scaling(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_wasi_compiler_release_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "work ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {br:.2}x > {max_bytes:.2}x in `{}`",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn b01_parse_release_target_triple_33_aliases_linear_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "parse_release_target_triple_33_aliases",
        2_000,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                let s = ALIAS_RING[i & 15];
                if let Some(t) = parse_release_target_triple(black_box(s)) {
                    acc = acc.wrapping_add(usize::from(t.index()) + 1);
                }
            }
            black_box(acc)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0)
}

#[test]
fn b02_build_env_s0_constant_injection_wasi_linear_must_allocate() -> BenchRes {
    let env = BuildEnv::for_triple(ReleaseTargetTriple::Wasm32Wasi);
    let rep = check_scaling(
        "build_env_inject_s0_constants_wasi",
        200,
        5,
        |n| {
            let mut src = String::with_capacity(n * 32 + 64);
            for i in 0..n {
                src.push_str(&format!("f_{i}() -> int = {i};\n"));
            }
            src.push_str("main() -> Utf8String = ZED_TARGET_TRIPLE;\n");
            src
        },
        |src| {
            let aug = env.inject_s0_constants(black_box(src.as_str()));
            black_box(aug.map_or(0, |s| s.len()))
        },
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn b03_negative_controls_prove_scaling_and_alloc_checks_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_work",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(black_box(b)));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic kernel, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v = vec![black_box(1u8); n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
