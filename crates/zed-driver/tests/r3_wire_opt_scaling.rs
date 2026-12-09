//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls for
//! the wired zed-opt middle end (`zed_driver::middle_end`).
//!
//! The input is a generated program with `n` vs `8n` functions, each holding
//! shapes the structural algebra laws rewrite. Compilation (front end, staging, PE) runs at
//! `MiddleEndLevel::Off` in setup, outside the measured closure; only the
//! middle end itself is measured.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r3_wire_opt_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_driver::middle_end::{optimize_residual, unsupported_table};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source};
use zed_intern::Interner;
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Unoptimized residual module plus the interner it was compiled with.
struct Prepared {
    module: ZirModule,
    interner: Interner,
    funcs: usize,
}

/// `n` functions, each with a dynamic identity `Map.reindex`, an indexed read
/// with `else` recovery, and a conditional whose branches share an operation:
/// shapes the structural algebraic laws (Law 1 identity reindex, failure
/// bubbling, `else` recovery, conditional commuting) rewrite even after real
/// `mix` partial-evaluation DCE has run.
fn program(n: usize) -> String {
    let mut src = String::new();
    for i in 0..n {
        let _ = writeln!(
            src,
            "g{i}(xs: [int], m: Map(int, int), k: int) -> int = {{
    local m2 = m.reindex(x -> x);
    local a = xs[k] else #outOfBounds -> {i};
    local b = m2[k] else #notFound -> a;
    if k > {i} {{ b + 1 }} else {{ b + 2 }}
}};"
        );
    }
    src.push_str("main() -> int = 0;\n");
    src
}

fn prepare(n: usize) -> Result<Prepared, Box<dyn Error>> {
    let src = program(n);
    let cfg = CompileConfig::at(MiddleEndLevel::Off);
    let unit = compile_source("wire_opt_bench.zed", &src, cfg)?;
    assert!(
        !unit.has_errors(),
        "bench compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut module = unit
        .residual()
        .ok_or("no residual module")?
        .residual_module
        .clone();
    // `attach_compiled_ddg_certs` derives `ddg_ranks` after the middle end;
    // drop it so the module matches what the middle end sees in the pipeline.
    module.ddg_ranks.clear();
    let funcs = module.funcs.len();
    assert!(funcs >= n, "residual kept {funcs} of {n} functions");
    Ok(Prepared {
        module,
        interner: unit.interner,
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
        "[r3_wire_opt_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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

/// Measures one middle-end level and checks that rewrites grow with input.
fn linear_level(name: &str, level: MiddleEndLevel) -> BenchRes {
    let small = prepare(16)?;
    let large = prepare(128)?;
    let rewrites = |p: &Prepared| -> Result<usize, Box<dyn Error>> {
        let (_, rep) = optimize_residual(&p.module, &p.interner, level)?;
        assert!(rep.applied, "middle end skipped: {rep}");
        Ok(rep.law_rewrites)
    };
    let (rw_small, rw_large) = (rewrites(&small)?, rewrites(&large)?);
    eprintln!(
        "[r3_wire_opt_scaling] {name}: funcs {}->{} law_rewrites {rw_small}->{rw_large}",
        small.funcs, large.funcs
    );
    assert!(rw_large >= rw_small * 7, "rewrites did not scale");
    if level == MiddleEndLevel::Release {
        assert!(rw_small > 0, "no law rewrites at Release");
    }
    let rep = check_scaling(
        name,
        16,
        3,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = optimize_residual(&p.module, &p.interner, level);
            assert!(out.is_ok(), "middle end failed");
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

/// Builds one two-parameter scalar function chaining `n` `Add(v, y)` ops so
/// e-graph AC-flattening is stressed on a single growing function (`1x -> 8x`).
fn prepare_add_chain(n: usize) -> Result<Prepared, Box<dyn Error>> {
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType};

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let sp = Span::synthetic();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("add_chain"),
        &[ParamSpec::new(f_int.clone()), ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut v = ps[0];
    for _ in 0..n {
        let (_, nv) = b.emit_prim(rid, PrimOp::Add, &[v, ps[1]], f_int.clone(), sp)?;
        v = nv;
    }
    b.set_region_results(rid, &[v])?;
    let module = b.finish();
    Ok(Prepared {
        funcs: module.funcs.len(),
        module,
        interner,
    })
}

/// Builds `n` distinct functions each rewritten in one batched law pass,
/// stressing `incremental_commit` region/function deduplication (`1x -> 8x`).
fn prepare_wide_batch(n: usize) -> Result<Prepared, Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..n {
        let _ = writeln!(
            src,
            "w{i}(m: Map(int, int)) -> Map(int, int) = m.reindex(k -> k);"
        );
    }
    src.push_str("main() -> int = 0;\n");
    let cfg = CompileConfig::at(MiddleEndLevel::Off);
    let unit = compile_source("wide_batch.zed", &src, cfg)?;
    assert!(
        !unit.has_errors(),
        "wide batch compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut module = unit
        .residual()
        .ok_or("no residual module")?
        .residual_module
        .clone();
    module.ddg_ranks.clear();
    let funcs = module.funcs.len();
    Ok(Prepared {
        module,
        interner: unit.interner,
        funcs,
    })
}

fn run_add_chain_scaling(name: &str, small_n: usize) -> BenchRes {
    let large_n = small_n * 8;
    let small = prepare_add_chain(small_n)?;
    let large = prepare_add_chain(large_n)?;
    let (_, rep_s) = optimize_residual(&small.module, &small.interner, MiddleEndLevel::Release)?;
    let (_, rep_l) = optimize_residual(&large.module, &large.interner, MiddleEndLevel::Release)?;
    assert!(rep_s.applied && rep_l.applied, "{rep_s} / {rep_l}");
    assert!(
        rep_s.egraph_funcs >= 1 && rep_l.egraph_funcs >= 1,
        "expected e-graph convergence on add chain: {rep_s} / {rep_l}"
    );
    let rep = check_scaling(
        name,
        small_n,
        3,
        |n| n == large_n,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = optimize_residual(&p.module, &p.interner, MiddleEndLevel::Release);
            assert!(out.is_ok(), "add chain optimize_residual failed");
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 3.5 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn r3_wire_opt_single_func_add_chain_32_to_256_pmu_scaling() -> BenchRes {
    run_add_chain_scaling("r3_wire_opt_add_chain_32_to_256", 32)
}

#[test]
fn r3_wire_opt_single_func_add_chain_64_to_512_pmu_scaling() -> BenchRes {
    run_add_chain_scaling("r3_wire_opt_add_chain_64_to_512", 64)
}

#[test]
fn r3_wire_opt_wide_replay_batch_32_to_256_pmu_scaling() -> BenchRes {
    let small = prepare_wide_batch(32)?;
    let large = prepare_wide_batch(256)?;
    let (_, rep_s) = optimize_residual(&small.module, &small.interner, MiddleEndLevel::Release)?;
    let (_, rep_l) = optimize_residual(&large.module, &large.interner, MiddleEndLevel::Release)?;
    assert!(
        rep_s.law_rewrites >= 32 && rep_l.law_rewrites >= 256,
        "expected wide batch rewrites: {rep_s} / {rep_l}"
    );
    let rep = check_scaling(
        "r3_wire_opt_wide_replay_batch_32_to_256",
        32,
        3,
        |n| n == 256,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = optimize_residual(&p.module, &p.interner, MiddleEndLevel::Release);
            assert!(out.is_ok(), "wide batch optimize_residual failed");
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
fn r3_wire_opt_release_middle_end_pmu_scaling() -> BenchRes {
    linear_level(
        "r3_wire_opt_release_16_to_128_funcs",
        MiddleEndLevel::Release,
    )
}

#[test]
fn r3_wire_opt_debug_middle_end_pmu_scaling() -> BenchRes {
    linear_level("r3_wire_opt_debug_16_to_128_funcs", MiddleEndLevel::Debug)
}

#[test]
fn r3_wire_opt_unsupported_table_probe_o1_pmu_scaling() -> BenchRes {
    let small = prepare(16)?;
    let large = prepare(128)?;
    let rep = check_scaling(
        "r3_wire_opt_unsupported_table_16_to_128_funcs",
        16,
        7,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let hit = unsupported_table(black_box(&p.module));
            assert!(hit.is_none(), "plain module hit table {hit:?}");
            black_box(hit)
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
fn r3_wire_opt_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r3_wire_opt_neg_quadratic",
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

    let alloc_rep = check_scaling(
        "r3_wire_opt_neg_alloc_under_expect_zero",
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
        "r3_wire_opt_neg_linear_under_sublinear",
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
