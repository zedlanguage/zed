//! Soundness, 4-way differential parity, and pinned Core-0 hardware-PMU
//! `1x -> 8x` scaling proof for `Theta` LICM hoisting (`ArrayLen`, `RecordGet`,
//! `f64` reciprocal `Div`, and invariant scalar stride/offset expressions).
//!
//! Run Core-0 hardware PMU verification with:
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 ZED_RT_ASSERT_UNIQUE=1 taskset -c 0 cargo test --profile bench-test \`
//! `  -p zed-driver --test perf_theta_licm_hoist_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_zir_jit, verify_differential,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[perf_theta_licm_hoist_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, FuncId, usize), Box<dyn Error>> {
    let compiled = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{name} compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual")?;
    let theta_div_count = res
        .residual_module
        .nodes
        .values()
        .filter(|n| {
            matches!(n.kind, NodeKind::Prim(PrimOp::Div))
                && res
                    .residual_module
                    .regions
                    .get(n.region)
                    .is_some_and(|r| r.kind == zed_zir::RegionKind::ThetaBody)
        })
        .count();
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    Ok((jit, entry, theta_div_count))
}

#[test]
fn theta_licm_4way_differential_parity_and_edge_cases() -> TestRes {
    let src = r#"
@cryptosafe
ct_mix(n: int, k: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + (k * 3 + 1);
}.acc;

zero_trip_div(n: int, d: int) -> int | #divByZero = loop i {
    initial .acc = 42;
    while i < n;
    acc' = acc + (100 div d);
}.acc;

zero_trip_idx(xs: [int]) -> int | #outOfBounds = loop i {
    initial .acc = 7;
    while i < xs.len;
    acc' = acc + xs[i];
}.acc;

mutating_len(n: int) -> int = loop i {
    initial .arr: [int] = [];
    initial .acc = 0;
    while i < n;
    arr' = arr.push(i);
    acc' = acc + arr.len;
}.acc;

hoist_invariants(xs: [int], cfg: { stride: int, offset: int, scale: f64 }) -> (int, int) = {
    s_int = loop i {
        initial .acc = 0;
        while i < xs.len;
        step = cfg.stride * 2 + cfg.offset + xs.len;
        acc' = acc + step + (xs[i] else #outOfBounds -> 0);
    }.acc;
    s_f64 = loop i {
        initial .acc = 0.0;
        while i < xs.len;
        inv = 1.0 / cfg.scale;
        acc' = acc + inv;
    }.acc;
    (s_int, int(s_f64 * 100.0) else #notFinite -> -1)
};

main() -> (int, int, int, int, int, int) = {
    xs = [10, 20, 30, 40];
    cfg = { .stride = 3; .offset = 5; .scale = 4.0; };
    (hi_i, hi_f) = hoist_invariants(xs, cfg);
    zt_d = zero_trip_div(0, 0) else #divByZero -> -99;
    empty_xs: [int] = [];
    zt_i = zero_trip_idx(empty_xs) else #outOfBounds -> -88;
    ml = mutating_len(5);
    ct = ct_mix(4, 2);
    (hi_i, hi_f, zt_d, zt_i, ml, ct)
};
"#;
    let want = "tuple:(int:160,int:100,int:42,int:7,int:10,int:28)";
    let rep = verify_differential("theta_licm_parity.zed", src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, want, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF exceeded 1 MB: {} bytes",
        rep.aot_size_bytes
    );
    assert!(rep.max_check_executions <= 1);

    let compiled = compile_source("theta_licm_rc.zed", src, CompileConfig::default())?;
    let res = compiled.residual().ok_or("missing residual")?;
    let jit_out = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        &compiled.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0, "RC leak in theta_licm parity test");
    assert_eq!(jit_out.canonical, want);
    Ok(())
}

#[test]
fn theta_licm_hardware_pmu_linear_1x_to_8x_scaling() -> TestRes {
    let src = r#"
main(n: int, denom: f64, stride: int, offset: int) -> f64 = loop i {
    initial .acc = 0.0;
    while i < n;
    inv = 1.0 / denom;
    step = f64(stride * 3 + offset);
    acc' = acc + inv * step;
}.acc;
"#;
    let (jit, entry, theta_div_count) = compile_jit("theta_licm_pmu.zed", src)?;
    assert_eq!(
        theta_div_count, 0,
        "expected f64 reciprocal Div to be hoisted out of ThetaBody"
    );

    let ctx = RefCell::new(RtContext::default());
    let n_small = OwnedWord::int(2_048);
    let n_large = OwnedWord::int(16_384);
    let denom = OwnedWord::f64(4.0);
    let stride = OwnedWord::int(3);
    let offset = OwnedWord::int(5);

    {
        let mut c = ctx.borrow_mut();
        let out = jit.call_func_owned(entry, &mut c, &[&n_small, &denom, &stride, &offset])?;
        assert!(
            (out.as_f64().unwrap_or(0.0) - 7_168.0).abs() < 1e-6,
            "unexpected f64 loop result"
        );
        c.heap.release(out)?;
    }

    let rep_linear = check_scaling(
        "theta_licm_hoisted_f64_loop_2k_to_16k",
        2_048,
        8,
        |n| if n == 2_048 { &n_small } else { &n_large },
        |n_word| {
            let mut c = ctx.borrow_mut();
            let mut acc = 0u64;
            for _ in 0..8 {
                if let Ok(out) =
                    jit.call_func_owned(entry, &mut c, &[n_word, &denom, &stride, &offset])
                {
                    acc = acc.wrapping_add(out.payload_bits());
                    let _ = c.heap.release(out);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_linear);
    rep_linear.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_linear.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_linear.work_ratio <= 9.0,
        "expected linear work <= 9.0x, got {:.2}x",
        rep_linear.work_ratio
    );
    assert_eq!(ctx.borrow().heap.live_objects(), 0, "RC leak after PMU run");

    // Fail-closed negative control (neg_sub): O(n) LCG must fail Sublinear.
    let rep_sub = check_scaling(
        "neg_ctrl_sublinear_lcg",
        4_096,
        8,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        rep_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "neg_sub control was not rejected: ratio={:.2}x",
        rep_sub.work_ratio
    );

    // Fail-closed negative control (neg_sup): O(n^2) must fail Linear.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        8,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    let quad_rejected = match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => true,
        Ok(rep) => matches!(
            rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
            Err(BenchError::WorkLimitExceeded { .. })
        ),
        Err(other) => return Err(format!("unexpected quadratic error: {other:?}").into()),
    };
    assert!(quad_rejected, "neg_sup quadratic control was not rejected");

    // Fail-closed negative control (neg_zero): heap alloc must fail ExpectZero.
    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_zero unexpected allocation control was not rejected"
    );
    Ok(())
}
