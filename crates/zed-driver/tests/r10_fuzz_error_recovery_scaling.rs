//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative
//! controls proving adversarial parser/checker error recovery, deeply nested
//! widening loops, DAG type-alias lowering/printing, and repeated-squaring
//! BigInt staging all scale linearly (`<= 9.0x` preferred / `< 10.5x` hard cap).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r10_fuzz_error_recovery_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};
const O1_WORK_CAP: f64 = 1.5;

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_fuzz_error_recovery_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "{} work {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "{} bytes {:.2}x > {HARD_LIMIT_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn gen_adversarial_error_recovery(n: usize) -> String {
    let mut out = String::with_capacity(n * 48);
    for i in 0..n {
        match i % 4 {
            0 => {
                let _ = writeln!(out, "bad_syn_{i}(x: int -> int = (x + );");
            }
            1 => {
                let _ = writeln!(out, "bad_res_{i}(x: int) -> int = missing_{i} + x;");
            }
            2 => {
                let _ = writeln!(out, "bad_ty_{i}(x: int) -> Utf8String = x + {i};");
            }
            _ => {
                let _ = writeln!(out, "ok_fn_{i}(x: int) -> int = x + {i};");
            }
        }
    }
    out
}

fn gen_nested_widening_loops(depth: usize) -> String {
    format!(
        "f() -> int = {}\"x\"{};\n",
        "loop { initial .a = 0; while false; a' = ".repeat(depth),
        "; }.a".repeat(depth),
    )
}

fn gen_type_alias_diamond(depth: usize) -> String {
    let mut out = String::from("type T0 = (int, int);\n");
    for i in 1..=depth {
        let _ = writeln!(out, "type T{i} = (T{}, T{});", i - 1, i - 1);
    }
    let _ = writeln!(out, "f(x: T{depth}) -> int = x;");
    out
}

fn gen_bigint_squaring(steps: usize) -> String {
    let mut out = String::from("main() -> int = {\n  a0 = 2;\n");
    for i in 1..steps {
        let _ = writeln!(out, "  a{i} = a{} * a{};", i - 1, i - 1);
    }
    let _ = writeln!(out, "  a{}\n}};", steps - 1);
    out
}

fn compile_no_prelude(name: &str, src: &str) -> usize {
    let cfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    match compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign) {
        Ok(unit) => {
            let rendered = unit.render_diagnostics(DiagFormat::Plain);
            black_box(rendered.len())
        }
        Err(_) => 0,
    }
}

#[test]
fn scaling_01_adversarial_parser_checker_error_recovery_is_linear() -> BenchRes {
    let rep = check_scaling(
        "adversarial_error_recovery_64_to_512",
        64,
        3,
        gen_adversarial_error_recovery,
        |src| compile_no_prelude("err_recovery.zed", src),
    )?;
    assert_linear(&rep)
}

#[test]
fn scaling_02_nested_widening_loops_are_linear() -> BenchRes {
    let rep = check_scaling(
        "nested_widening_loops_16_to_128",
        16,
        3,
        gen_nested_widening_loops,
        |src| compile_no_prelude("nested_loops.zed", src),
    )?;
    assert_linear(&rep)
}

#[test]
fn scaling_03_type_alias_diamond_lowering_and_printing_are_linear() -> BenchRes {
    let rep = check_scaling(
        "type_alias_diamond_16_to_128",
        16,
        3,
        gen_type_alias_diamond,
        |src| compile_no_prelude("type_diamond.zed", src),
    )?;
    assert_linear(&rep)
}

#[test]
fn scaling_04_repeated_squaring_bigint_staging_is_linear() -> BenchRes {
    let rep = check_scaling(
        "bigint_squaring_staging_32_to_256",
        32,
        3,
        gen_bigint_squaring,
        |src| compile_no_prelude("bigint_sq.zed", src),
    )?;
    assert_linear(&rep)
}

#[test]
fn scaling_05_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "fuzz_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "fuzz_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "fuzz_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
