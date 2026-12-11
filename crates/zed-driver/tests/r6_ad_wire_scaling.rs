//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for end-to-end wired
//! surface AD & symbolic differentiation (`R6-02b`,
//! `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`):
//! 1. `r6_ad_wire_compile_jvp_grad_16_to_128`: `O(N)` full `compile_source`
//!    pipeline over `16 -> 128` real `.zed` functions with `jvp` & `grad`
//!    (`MustAllocate`, `<= 9.0x` work & bytes, returning `black_box(unit)`).
//! 2. `r6_ad_wire_runtime_grad_theta_64_to_512`: `O(N)` compiled real-`.zed`
//!    reverse-mode `grad` on a nonlinear `loop` (`Theta`) across `64 -> 512`
//!    iterations (`MustAllocate`, `<= 9.0x` work & bytes, `live_objects() == 0`).
//! 3. `r6_ad_wire_runtime_sym_diff_zero_alloc_1024_to_8192`: `O(N)` compiled
//!    real-`.zed` `diff(f, axis: 0, s)` inside a scalar `loop` (`1,024 -> 8,192`,
//!    strictly **`ExpectZero` `0 -> 0 B`**, `<= 9.0x` work, `live_objects() == 0`).
//! 4. Quadratic (`WorkLimitExceeded`) & allocating-in-`ExpectZero`
//!    (`UnexpectedAllocation`) negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;

fn assert_linear_alloc(rep: &ScalingReport) {
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x < 4.0x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!rep.above_preferred, "{} above preferred", rep.name);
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

fn compile_jit_ok(name: &str, src: &str) -> Res<(CompiledUnit, JitModule)> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(format!(
            "compile failed ({name}):\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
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
    Ok((unit, jit))
}

fn build_ad_program(n: usize) -> String {
    let mut s = String::with_capacity(n * 160 + 64);
    for i in 0..n {
        let k = (i % 7) + 1;
        let _ = writeln!(s, "ad_f{i}(x: f64) -> f64 = x * x * {k}.0 + x * 0.5;");
        let _ = writeln!(
            s,
            "ad_g{i}(x: f64) -> f64 = {{ local _, dy = jvp(ad_f{i}, x, 1.0); grad(ad_f{i}, x) + dy }};"
        );
    }
    let _ = writeln!(s, "main() -> f64 = ad_g0(1.0);");
    s
}

#[test]
fn r6_ad_wire_compile_scaling_16_to_128() -> TestRes {
    let rep = check_scaling_allocating(
        "r6_ad_wire_compile_jvp_grad_16_to_128",
        16,
        5,
        build_ad_program,
        |src| {
            let unit = compile_source("ad_scale.zed", src, CompileConfig::default());
            assert!(
                unit.as_ref().is_ok_and(|u| !u.has_errors()),
                "ad_scale compile failed: {:?}",
                unit.as_ref()
                    .map(|u| u.render_diagnostics(DiagFormat::Plain))
            );
            black_box(unit)
        },
    )?;
    log_report(&rep);
    assert_linear_alloc(&rep);
    Ok(())
}

struct ThetaBenchCtx {
    rt: RtContext,
    wx: OwnedWord,
    wn: OwnedWord,
}

fn build_theta_ctx(n: usize) -> RefCell<ThetaBenchCtx> {
    RefCell::new(ThetaBenchCtx {
        rt: RtContext::new(DEFAULT_STACK_LIMIT),
        wx: OwnedWord::f64(0.35),
        wn: OwnedWord::int(n as i64),
    })
}

#[test]
fn r6_ad_wire_runtime_grad_theta_and_sym_zero_alloc() -> TestRes {
    let grad_src = r#"
step_fn(x: f64, n: int) -> f64 = loop k {
    while k < n;
    initial s = x;
    s' = s * 0.75 + 0.05 * s * s + 0.1;
}.s;

run_grad(x: f64, n: int) -> (f64, ()) = grad(step_fn, x, n);
"#;
    let (g_unit, g_jit) = compile_jit_ok("ad_scale_grad.zed", grad_src)?;
    let g_sym = g_unit.interner.get("run_grad").ok_or("missing run_grad")?;
    let rep_grad = check_scaling(
        "r6_ad_wire_runtime_grad_theta_64_to_512",
        64,
        7,
        build_theta_ctx,
        |cell| {
            let mut guard = cell.borrow_mut();
            let st = &mut *guard;
            let args = [&st.wx, &st.wn];
            let Ok(out) = g_jit.call_by_name_owned(g_sym, &mut st.rt, &args) else {
                return black_box(0u64);
            };
            let _ = st.rt.heap.release(out);
            assert_eq!(st.rt.heap.live_objects(), 0);
            black_box(1u64)
        },
    )?;
    log_report(&rep_grad);
    assert_linear_alloc(&rep_grad);

    let sym_src = r#"
poly(x: f64) -> f64 = x * x * x - 0.5 * x * x + 0.25 * x;

run_sym_loop(s: f64, n: int) -> f64 =
    if n <= 0 { s } else { run_sym_loop(s * 0.999 + 0.0001 * diff(poly, axis: 0, s), n - 1) };
"#;
    let (s_unit, s_jit) = compile_jit_ok("ad_scale_sym.zed", sym_src)?;
    let s_sym = s_unit
        .interner
        .get("run_sym_loop")
        .ok_or("missing run_sym_loop")?;
    let rep_sym = check_scaling(
        "r6_ad_wire_runtime_sym_diff_zero_alloc_1024_to_8192",
        1_024,
        7,
        build_theta_ctx,
        |cell| {
            let mut guard = cell.borrow_mut();
            let st = &mut *guard;
            let args = [&st.wx, &st.wn];
            let Ok(out) = s_jit.call_by_name_owned(s_sym, &mut st.rt, &args) else {
                return black_box(0u64);
            };
            let bits = out
                .as_ref(&st.rt.heap)
                .ok()
                .and_then(|w| w.as_f64())
                .map_or(0u64, f64::to_bits);
            assert_ne!(bits, 0u64, "sym loop must return non-zero f64");
            let _ = st.rt.heap.release(out);
            assert_eq!(st.rt.heap.live_objects(), 0);
            black_box(bits)
        },
    )?;
    log_report(&rep_sym);
    assert!(rep_sym.work_ratio <= PREFERRED_RATIO);
    assert!(
        rep_sym
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep_sym.assert_bytes(BytesExpectation::ExpectZero).is_ok());
    Ok(())
}

#[test]
fn r6_ad_wire_scaling_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "r6_ad_wire_neg_quadratic_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) & 15);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "r6_ad_wire_neg_alloc_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero"
    );
    Ok(())
}
