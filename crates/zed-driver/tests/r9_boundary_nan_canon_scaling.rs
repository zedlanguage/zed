//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! Track 2 Phase 1 (Boundary-Only IEEE-754 NaN Canonicalization):
//!
//! 1. Unboxed `f64` hot-loop steady-state JIT execution (`N = 4_096 -> 32_768`,
//!    `BytesExpectation::ExpectZero`, `0 -> 0 B`, linear `RetiredInstructions`
//!    `<= 9.0x`, tight instructions/iteration proving zero per-op NaN
//!    canonicalization overhead in the hot loop).
//! 2. Unboxed prelude `copysign` boundary-canonicalizing loop steady-state JIT
//!    execution (`N = 4_096 -> 32_768`, `ExpectZero`, linear `<= 9.0x`).
//! 3. Explicit negative control proving an `O(n^2)` float loop triggers
//!    `BenchError::WorkLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_boundary_nan_canon_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn compile_jit(tag: &str, src: &str) -> Result<(JitModule, CompiledUnit), Box<dyn Error>> {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, unit))
}

fn find_func(jit: &JitModule, unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled function `{name}`").into())
}

fn call_f64_bits(jit: &JitModule, fid: FuncId, rt: &mut RtContext, arg: &OwnedWord) -> u64 {
    let w = jit.call_func_owned(fid, rt, &[black_box(arg)]).ok();
    let bits = w
        .as_ref()
        .and_then(|ow| ow.as_ref(&rt.heap).ok().map(|r| r.payload_bits()))
        .unwrap_or(0);
    if let Some(ow) = w {
        let _ = rt.heap.release(ow);
    }
    black_box(bits)
}

#[test]
fn s01_unboxed_f64_hot_loop_pmu_scaling_and_zero_alloc() -> TestRes {
    let src = r#"
nbody_kernel(n: int[0..=1000000]) -> f64 = loop i {
    initial x = 1.25;
    initial y = -0.75;
    initial vx = 0.01;
    while i < n;
    d2 = fma(x, x, y * y) + 0.25;
    inv = 1.0 / sqrt(d2);
    f = inv * inv * inv;
    vx' = vx - x * f * 0.001;
    x' = x + vx' * 0.001;
    y' = y - (-x) * f * 0.0005;
    x'
};

main() -> f64 = nbody_kernel(4);
"#;
    let (jit, unit) = compile_jit("nbody_kernel", src)?;
    let fid = find_func(&jit, &unit, "nbody_kernel")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let warm_arg = OwnedWord::int(64);
    let warmup = jit.call_func_owned(fid, &mut rt, &[&warm_arg])?;
    rt.heap.release(warmup)?;

    let rep = check_scaling(
        "unboxed_f64_hot_loop_boundary_nan",
        4_096,
        7,
        |n| OwnedWord::int(n as i64),
        |arg| call_f64_bits(&jit, fid, &mut rt, arg),
    )?;
    log_report(&rep);
    assert_eq!(rt.heap.live_objects(), 0);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.work_ratio
    );
    if rep.metric == WorkMetric::RetiredInstructions {
        let insns_per_iter = rep.work_large as f64 / (4_096.0 * 8.0);
        println!(
            "[r9_boundary_nan_canon_scaling] nbody_kernel insns/iter = {:.2}",
            insns_per_iter
        );
        assert!(
            insns_per_iter < 40.0,
            "expected tight unboxed float loop (<40 insns/iter), got {insns_per_iter:.2}"
        );
    }
    Ok(())
}

#[test]
fn s02_copysign_boundary_loop_pmu_scaling_and_zero_alloc() -> TestRes {
    let src = r#"
copysign_loop(n: int[0..=1000000]) -> f64 = loop i {
    initial acc = 1.0;
    while i < n;
    sign = if i mod 2 == 0 then 1.0 else -1.0;
    acc' = copysign(acc + 0.125, sign);
    acc'
};

main() -> f64 = copysign_loop(4);
"#;
    let (jit, unit) = compile_jit("copysign_loop", src)?;
    let fid = find_func(&jit, &unit, "copysign_loop")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let warm_arg = OwnedWord::int(64);
    let warmup = jit.call_func_owned(fid, &mut rt, &[&warm_arg])?;
    rt.heap.release(warmup)?;

    let rep = check_scaling(
        "copysign_boundary_loop",
        4_096,
        7,
        |n| OwnedWord::int(n as i64),
        |arg| call_f64_bits(&jit, fid, &mut rt, arg),
    )?;
    log_report(&rep);
    assert_eq!(rt.heap.live_objects(), 0);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn s03_negative_control_quadratic_float_loop_rejected() -> TestRes {
    let src = r#"
quad_f64(n: int) -> f64 = loop i {
    initial acc = 0.0;
    while i < n;
    row = loop j {
        initial s = 0.0;
        while j < n;
        s' = s + 0.5;
        s'
    };
    acc' = acc + row;
    acc'
};

main() -> f64 = quad_f64(2);
"#;
    let (jit, unit) = compile_jit("quad_f64", src)?;
    let fid = find_func(&jit, &unit, "quad_f64")?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let warm_arg = OwnedWord::int(8);
    let warmup = jit.call_func_owned(fid, &mut rt, &[&warm_arg])?;
    rt.heap.release(warmup)?;

    let res = check_scaling(
        "neg_ctrl_quadratic_f64",
        64,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| call_f64_bits(&jit, fid, &mut rt, arg),
    );
    let err = match res {
        Ok(rep) => {
            log_report(&rep);
            rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
                .err()
        }
        Err(e) => Some(e),
    };
    assert!(
        matches!(err, Some(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) float loop, got {err:?}"
    );
    Ok(())
}
