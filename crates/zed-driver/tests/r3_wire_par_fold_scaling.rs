//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for wired
//! `R3-04/par-fold` (`PrimOp::ParFold` -> `zed_rt_par_fold_seq_*`).
//!
//! All compilation, fixture allocation, and scheduler warmup run strictly OUTSIDE
//! measured closures. Measured closures invoke native Cranelift JIT functions
//! with `ctx.set_par_fold_workers(Some(1))` so PMU retired instructions and
//! `CountingAllocator` bytes reflect exact algorithmic complexity with zero noise.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r3_wire_par_fold_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const SMALL_N: usize = 256;
const LARGE_N: usize = SMALL_N * 8;
const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PAR_FOLD_BENCH_SRC: &str = r#"
f64_canon(xs: Vec(f64)) -> f64 = @canonicalTree xs >< (+) else #empty -> -0.0;
f64_comp(xs: Vec(f64)) -> f64 = @compensated xs >< (+) else #empty -> -0.0;
f64_exact(xs: Vec(f64)) -> f64 = @exact xs >< (+) else #empty -> -0.0;
make_pam(n: int) -> Vec(int) = (1..=n).orderedValues;
pam_sum(xs: Vec(int)) -> int = xs >< (+) else #empty -> 0;
main() -> int = 0;
"#;

struct CompiledBench {
    jit: JitModule,
    f64_canon: SymId,
    f64_comp: SymId,
    f64_exact: SymId,
    make_pam: SymId,
    pam_sum: SymId,
}

fn compile_par_fold_bench() -> Result<CompiledBench, Box<dyn Error>> {
    let unit = compile_source(
        "par_fold_bench.zed",
        PAR_FOLD_BENCH_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert!(
        !unit.has_errors(),
        "bench compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let pf_count = res
        .residual_module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ParFold)))
        .count();
    assert!(
        pf_count >= 4,
        "expected >= 4 PrimOp::ParFold nodes, got {pf_count}"
    );
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |name| {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing {name}"))
    };
    Ok(CompiledBench {
        jit,
        f64_canon: sym("f64_canon")?,
        f64_comp: sym("f64_comp")?,
        f64_exact: sym("f64_exact")?,
        make_pam: sym("make_pam")?,
        pam_sum: sym("pam_sum")?,
    })
}

fn build_f64_array(ctx: &mut RtContext, n: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = (0..n)
        .map(|i| {
            let v = match i % 4 {
                0 => 1e12 + (i as f64) * 0.25,
                1 => 0.125,
                2 => -1e12,
                _ => 0.375,
            };
            OwnedWord::f64(v)
        })
        .collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    Ok(ctx.heap.alloc_array_owned(&refs)?)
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
        "[r3_wire_par_fold_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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

fn run_f64_policy_scaling(name: &str, bench: &CompiledBench, fn_sym: SymId) -> BenchRes {
    let mut ctx = RtContext::default();
    ctx.set_par_fold_workers(Some(1));
    let small = build_f64_array(&mut ctx, SMALL_N)?;
    let large = build_f64_array(&mut ctx, LARGE_N)?;

    // Warm up per-context scheduler cache outside measured closure (`0 -> 0 B` inside).
    let warm = bench.jit.call_by_name_owned(fn_sym, &mut ctx, &[&small])?;
    assert!(warm.as_f64().is_some());
    ctx.heap.release(warm).map_err(|e| format!("{e:?}"))?;

    let rep = check_scaling(
        name,
        SMALL_N,
        5,
        |n| n == LARGE_N,
        |&is_large| {
            let arg = if is_large { &large } else { &small };
            let Ok(out) = bench
                .jit
                .call_by_name_owned(fn_sym, &mut ctx, &[black_box(arg)])
            else {
                unreachable!("JIT f64 par_fold call must succeed");
            };
            let bits = out.as_f64().map_or(0, f64::to_bits);
            let _ = ctx.heap.release(out);
            black_box(bits)
        },
    )?;

    for w in [small, large] {
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r3_par_fold_compiled_f64_canonical_compensated_exact_1x_8x_pmu() -> BenchRes {
    let bench = compile_par_fold_bench()?;
    run_f64_policy_scaling(
        "r3_par_fold_f64_canonical_256_to_2048",
        &bench,
        bench.f64_canon,
    )?;
    run_f64_policy_scaling(
        "r3_par_fold_f64_compensated_256_to_2048",
        &bench,
        bench.f64_comp,
    )?;
    run_f64_policy_scaling("r3_par_fold_f64_exact_256_to_2048", &bench, bench.f64_exact)?;
    Ok(())
}

#[test]
fn r3_par_fold_pam_cached_and_empty_o1_fast_paths_pmu() -> BenchRes {
    let bench = compile_par_fold_bench()?;
    let mut ctx = RtContext::default();
    ctx.set_par_fold_workers(Some(1));

    let n_small = OwnedWord::int(SMALL_N as i64);
    let n_large = OwnedWord::int(LARGE_N as i64);
    let pam_small = bench
        .jit
        .call_by_name_owned(bench.make_pam, &mut ctx, &[&n_small])?;
    let pam_large = bench
        .jit
        .call_by_name_owned(bench.make_pam, &mut ctx, &[&n_large])?;
    let empty_arr = ctx.heap.alloc_array_owned(&[])?;

    // Verify exact cached sums and warm up scheduler outside measurement.
    let w_s = bench
        .jit
        .call_by_name_owned(bench.pam_sum, &mut ctx, &[&pam_small])?;
    let w_l = bench
        .jit
        .call_by_name_owned(bench.pam_sum, &mut ctx, &[&pam_large])?;
    assert_eq!(w_s.as_int(), Some((SMALL_N * (SMALL_N + 1) / 2) as i64));
    assert_eq!(w_l.as_int(), Some((LARGE_N * (LARGE_N + 1) / 2) as i64));
    for w in [w_s, w_l] {
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }

    // 1. PamSeq cached Int + O(1) root-summary fast path (`<= 1.5x`, `0 -> 0 B`).
    let pam_rep = check_scaling(
        "r3_par_fold_pam_cached_int_sum_256_to_2048",
        SMALL_N,
        9,
        |n| n == LARGE_N,
        |&is_large| {
            let arg = if is_large { &pam_large } else { &pam_small };
            let Ok(out) = bench
                .jit
                .call_by_name_owned(bench.pam_sum, &mut ctx, &[black_box(arg)])
            else {
                unreachable!("JIT pam_sum call must succeed");
            };
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    assert_report(
        &pam_rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    // 2. Empty-array O(1) fast path (`<= 1.5x`, `0 -> 0 B`).
    let empty_rep = check_scaling(
        "r3_par_fold_empty_array_o1",
        SMALL_N,
        9,
        |n| n == LARGE_N,
        |&_is_large| {
            let Ok(out) =
                bench
                    .jit
                    .call_by_name_owned(bench.pam_sum, &mut ctx, &[black_box(&empty_arr)])
            else {
                unreachable!("JIT empty par_fold call must succeed");
            };
            let v = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    assert_report(
        &empty_rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    for w in [pam_small, pam_large, empty_arr] {
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r3_par_fold_scaling_negative_controls_fail_closed() -> BenchRes {
    // 1. Quadratic O(N^2) loop MUST fail closed with `WorkLimitExceeded`.
    let quad = check_scaling(
        "r3_par_fold_neg_quadratic",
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

    // 2. Unexpected heap allocation under `ExpectZero` MUST fail closed.
    let alloc_rep = check_scaling(
        "r3_par_fold_neg_alloc_under_expect_zero",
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

    // 3. Linear work under `Sublinear` cap MUST fail closed.
    let lin_rep = check_scaling(
        "r3_par_fold_neg_linear_under_sublinear",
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
