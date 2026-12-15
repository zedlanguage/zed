//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls for
//! `R7-00` (`strategy_driver` + `proof_catalog`) and `R7-02a` (`egraph_pass` +
//! `newton_fix` + `zed_verify::egraph_verify`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r7_strat_egraph_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_driver::middle_end::{optimize_residual, optimize_residual_with_certs};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source};
use zed_intern::Interner;
use zed_zir::{FuncId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct Prepared {
    module: ZirModule,
    interner: Interner,
    source: String,
    funcs: usize,
}

fn algebraic_program(n: usize) -> String {
    let mut src = String::with_capacity(n * 80 + 32);
    for i in 0..n {
        let _ = writeln!(
            src,
            "alg_{i}(a: int, b: int) -> int = (-(-a)) + bitXor(b, b) + b + {i};"
        );
    }
    src.push_str("main() -> int = alg_0(20, 22);\n");
    src
}

fn prepare(n: usize, mark_cryptosafe: bool) -> Result<Prepared, Box<dyn Error>> {
    let source = algebraic_program(n);
    let cfg = CompileConfig {
        use_prelude: false,
        middle_end: MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let unit = compile_source("r7_strat_eg_bench.zed", &source, cfg)?;
    assert!(
        !unit.has_errors(),
        "bench setup compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut module = unit
        .residual()
        .ok_or("missing residual module")?
        .residual_module
        .clone();
    // Drop post-middle-end `ddg_ranks` so `module` matches middle-end input.
    module.ddg_ranks.clear();
    if mark_cryptosafe {
        for idx in 0..module.funcs.len() {
            module.cryptosafe_funcs.push(FuncId(idx as u32));
        }
    }
    let funcs = module.funcs.len();
    assert!(funcs >= n, "expected at least {n} functions, got {funcs}");
    Ok(Prepared {
        module,
        interner: unit.interner,
        source,
        funcs,
    })
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r7_strat_egraph_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn release_strategy_egraph_newton_verify_1x_to_8x_pmu_scaling() -> BenchRes {
    let small = prepare(16, false)?;
    let large = prepare(128, false)?;

    // Verify outside the measured closure that strategy, e-graph, newton_fix,
    // and egraph_verify genuinely fire and scale cleanly with function count.
    let out_s =
        optimize_residual_with_certs(&small.module, &small.interner, MiddleEndLevel::Release)?;
    let out_l =
        optimize_residual_with_certs(&large.module, &large.interner, MiddleEndLevel::Release)?;
    let (rep_s, certs_s) = (out_s.report, out_s.egraph_certs);
    let (rep_l, certs_l) = (out_l.report, out_l.egraph_certs);
    assert!(rep_s.applied && rep_l.applied);
    assert_ne!(rep_s.strategy_digest, [0u8; 32]);
    assert!(rep_s.egraph_funcs >= 16 && rep_l.egraph_funcs >= 128);
    assert!(rep_s.egraph_merges >= 16 && rep_l.egraph_merges >= 128);
    assert!(rep_s.egraph_newton_sccs > 0 && rep_l.egraph_newton_sccs > rep_s.egraph_newton_sccs);
    assert_eq!(certs_s.len(), rep_s.egraph_certs_verified);
    assert_eq!(certs_l.len(), rep_l.egraph_certs_verified);
    assert!(certs_l.len() >= certs_s.len() * 7);

    let rep = check_scaling(
        "r7_release_strategy_egraph_verify_16_to_128",
        16,
        3,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = optimize_residual_with_certs(
                black_box(&p.module),
                &p.interner,
                MiddleEndLevel::Release,
            );
            assert!(out.is_ok(), "release middle-end failed");
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn full_compile_source_release_strategy_egraph_ddg_1x_to_8x_pmu_scaling() -> BenchRes {
    let small = prepare(8, false)?;
    let large = prepare(64, false)?;
    let cfg = CompileConfig {
        use_prelude: false,
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };

    let us = compile_source("s.zed", &small.source, cfg)?;
    let ul = compile_source("l.zed", &large.source, cfg)?;
    let rs = us.middle_end.ok_or("missing small report")?;
    let rl = ul.middle_end.ok_or("missing large report")?;
    assert!(rs.egraph_funcs >= 8 && rl.egraph_funcs >= 64);
    assert!(rs.ddg_vectorizable > 0 && rl.ddg_vectorizable > rs.ddg_vectorizable * 5);

    let rep = check_scaling(
        "r7_full_compile_source_release_8_to_64",
        8,
        3,
        |n| n == 64,
        |&is_large| {
            let src = if is_large {
                large.source.as_str()
            } else {
                small.source.as_str()
            };
            let out = compile_source("bench.zed", black_box(src), cfg);
            assert!(out.is_ok(), "compile_source release failed");
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn opt_off_skip_fast_path_o1_zero_alloc_pmu_scaling() -> BenchRes {
    let small = prepare(16, false)?;
    let large = prepare(128, false)?;
    assert!(large.funcs >= small.funcs * 7);

    let rep = check_scaling(
        "r7_opt_off_skip_fast_path_16_to_128",
        16,
        7,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = optimize_residual(black_box(&p.module), &p.interner, MiddleEndLevel::Off);
            assert!(out.is_ok());
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn cryptosafe_skip_fast_path_o1_zero_alloc_pmu_scaling() -> BenchRes {
    let small = prepare(16, true)?;
    let large = prepare(128, true)?;
    let (opt_s, rep_s) =
        optimize_residual(&small.module, &small.interner, MiddleEndLevel::Release)?;
    assert!(opt_s.is_none());
    assert_eq!(rep_s.skipped, Some("cryptosafe_funcs"));
    assert_ne!(rep_s.strategy_digest, [0u8; 32]);
    assert_ne!(rep_s.codegen_strategy_digest, [0u8; 32]);
    assert!(rep_s.proof_unlocks > 0);

    let rep = check_scaling(
        "r7_cryptosafe_skip_fast_path_16_to_128",
        16,
        7,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = optimize_residual(black_box(&p.module), &p.interner, MiddleEndLevel::Release);
            assert!(out.is_ok());
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r7_strat_egraph_negative_controls_3_of_3() -> BenchRes {
    // 1. Quadratic O(N^2) workload must fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "r7_strat_eg_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Unexpected heap allocation under ExpectZero must fail closed.
    let alloc_rep = check_scaling(
        "r7_strat_eg_neg_alloc_under_expect_zero",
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

    // 3. Linear O(N) work under Sublinear O(1) expectation must fail closed.
    let lin_rep = check_scaling(
        "r7_strat_eg_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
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
