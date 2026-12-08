//! Pinned hardware-PMU `1x -> 8x` scaling for the unboxed register hot loops
//! enabled by pure short-circuit `ParBool` inlining and exhaustive typed-atom
//! `ElseHandle` unboxing (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test
//! --all-features -- --test-threads=1`):
//! 1. `perf_unbox_par_bool_loop_1024_to_8192`: `(p > 3 &&& p < 100) ||| p == 7`
//!    inside a self-tail-recursive JIT loop (`<= 9.0x` work, **`ExpectZero`**).
//! 2. `perf_unbox_typed_else_loop_1024_to_8192`: `get(p) else #outOfBounds -> 32`
//!    over a typed atom-union helper (`<= 9.0x` work, **`ExpectZero`**).
//! 3. Negative controls: quadratic work (`WorkLimitExceeded`), allocating
//!    closure under `ExpectZero` (`UnexpectedAllocation`), and the linear JIT
//!    loop rejected under a `Sublinear { max_ratio: 2.0 }` expectation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, compile_source};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SMALL: usize = 1_024;
const LARGE: usize = 8_192;

fn par_src(n: usize) -> String {
    format!(
        "\
scan_par(pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos {{ acc }} else {{
        local np = if pos < 1000000 then pos + 1 else 1000000;
        local hit = (pos > 3 &&& pos < 100) ||| pos == 7;
        scan_par(np, end_pos, if hit then (acc + 1) mod 256 else acc)
    }};

main() -> int = scan_par(0, {n}, 0);
"
    )
}

fn typed_src(n: usize) -> String {
    format!(
        "\
get_at(i: int[0..=1000000]) -> int[0..=255] | #outOfBounds =
    if i mod 7 == 3 then #outOfBounds else i mod 256;

scan_typed(pos: int[0..=1000000], end_pos: int[0..=1000000], acc: int[0..=255]) -> int[0..=255] =
    if pos >= end_pos {{ acc }} else {{
        local b = get_at(pos) else #outOfBounds -> 32;
        local np = if pos < 1000000 then pos + 1 else 1000000;
        scan_typed(np, end_pos, (acc + b) mod 256)
    }};

main() -> int = scan_typed(0, {n}, 0);
"
    )
}

fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let unit = compile_source("perf_scaling.zed", src, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(unit
            .render_diagnostics(zed_driver::DiagFormat::Plain)
            .into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok(jit)
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

fn assert_linear_zero_alloc(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(!rep.above_preferred, "{} above preferred", rep.name);
    Ok(())
}

/// Measures `main()` of `src(SMALL)` vs `src(LARGE)` and checks `expected`.
fn measure_loop(
    name: &str,
    src: fn(usize) -> String,
    expected: [i64; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let jit_small = compile_jit(&src(SMALL))?;
    let jit_large = compile_jit(&src(LARGE))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    for (jit, want) in [(&jit_small, expected[0]), (&jit_large, expected[1])] {
        let w = jit.call_entry_owned(&mut rt)?;
        assert_eq!(w.as_int(), Some(want), "{name} result");
    }
    let rep = check_scaling(
        name,
        SMALL,
        5,
        |n| if n == SMALL { &jit_small } else { &jit_large },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "{name} JIT execution failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "{name} leaked heap objects");
    Ok(rep)
}

fn par_expected(n: usize) -> i64 {
    let hits = (0..n).filter(|&p| (p > 3 && p < 100) || p == 7).count();
    (hits % 256) as i64
}

fn typed_expected(n: usize) -> i64 {
    let mut acc = 0usize;
    for p in 0..n {
        let b = if p % 7 == 3 { 32 } else { p % 256 };
        acc = (acc + b) % 256;
    }
    acc as i64
}

#[test]
fn perf_unbox_hot_loops_scale_linearly_with_zero_heap_and_negative_controls() -> TestRes {
    let par = measure_loop(
        "perf_unbox_par_bool_loop_1024_to_8192",
        par_src,
        [par_expected(SMALL), par_expected(LARGE)],
    )?;
    assert_linear_zero_alloc(&par)?;
    let typed = measure_loop(
        "perf_unbox_typed_else_loop_1024_to_8192",
        typed_src,
        [typed_expected(SMALL), typed_expected(LARGE)],
    )?;
    assert_linear_zero_alloc(&typed)?;

    // Negative control 1: the linear JIT loop must fail a sublinear (`O(log n)`) expectation.
    let sub = typed.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 });
    assert!(
        sub.is_err(),
        "linear loop must not satisfy a 2.0x sublinear bound"
    );

    // Negative control 2: O(N^2) work must be rejected by WorkLimitExceeded.
    let quad = check_scaling(
        "perf_unbox_neg_quadratic",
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
        "expected WorkLimitExceeded on O(N^2) control, got {quad:?}"
    );

    // Negative control 3: heap-allocating closure under ExpectZero must be rejected.
    let alloc = check_scaling(
        "perf_unbox_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc);
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
