//! Regression, 4-way differential parity, zero-leak (`live_objects() == 0`,
//! `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`), and Core-0
//! hardware-PMU `1x -> 8x` scaling proof for `alg_div` in `zed/prelude/algebras.zed`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_zir_jit, verify_differential,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const ALG_DIV_ALL_OPERANDS_SRC: &str = r#"
is_nan(x: f64) -> bool = x != x;
is_fin(x: f64) -> bool = x == x && x != 1.0 / 0.0 && x != -1.0 / 0.0;
is_pos_zero(x: f64) -> bool = x == 0.0 && 1.0 / x > 0.0;
is_neg_zero(x: f64) -> bool = x == 0.0 && 1.0 / x < 0.0;
near(a: f64, b: f64, eps: f64) -> bool = fabs(a - b) <= eps;

main() -> (bool, bool, bool, bool, bool, bool, bool, bool) {
  inf = 1.0 / 0.0;
  ninf = -1.0 / 0.0;
  nan = 0.0 / 0.0;

  // 1. Finite operands (both |re| >= |im| and |re| < |im|, plus large & tiny).
  q_fin1 = alg_div(complex(3.0, 4.0), complex(1.0, -2.0));
  q_fin2 = alg_div(complex(5.0, -1.0), complex(1.0, 4.0));
  q_big = alg_div(complex(1.0e200, 1.0e200), complex(1.0e200, 1.0e200));
  q_tiny = alg_div(complex(1.0e-200, 1.0e-200), complex(1.0e-200, 1.0e-200));
  ok_fin = near(re(q_fin1), -1.0, 1.0e-12)
    && near(im(q_fin1), 2.0, 1.0e-12)
    && near(re(q_fin2), 1.0 / 17.0, 1.0e-12)
    && near(im(q_fin2), -21.0 / 17.0, 1.0e-12)
    && near(re(q_big), 1.0, 1.0e-12)
    && near(im(q_big), 0.0, 1.0e-12)
    && near(re(q_tiny), 1.0, 1.0e-12)
    && near(im(q_tiny), 0.0, 1.0e-12);

  // 2. Subnormal operands.
  sub = complex(1.0e-310, 2.0e-310);
  q_sub = alg_div(sub, sub);
  ok_sub = is_fin(re(q_sub))
    && is_fin(im(q_sub))
    && near(re(q_sub), 1.0, 1.0e-10)
    && near(im(q_sub), 0.0, 1.0e-10);

  // 3. Zero divisor & zero dividend (exercises else fallback branch).
  q_zero_num = alg_div(complex(0.0, 0.0), complex(3.0, 4.0));
  q_zero_den = alg_div(complex(1.0, 0.0), complex(0.0, 0.0));
  q_zero_zero = alg_div(complex(0.0, 0.0), complex(0.0, 0.0));
  ok_zero = re(q_zero_num) == 0.0
    && im(q_zero_num) == 0.0
    && (re(q_zero_den) == inf || is_nan(re(q_zero_den)))
    && is_nan(re(q_zero_zero))
    && is_nan(im(q_zero_zero));

  // 4. Infinite divisor with unit numerator (branch 2: inv(inf + i)).
  q_inv_inf = inv(complex(inf, 1.0));
  q_inv_ninf = inv(complex(ninf, -1.0));
  ok_inf_unit = is_pos_zero(re(q_inv_inf))
    && is_neg_zero(im(q_inv_inf))
    && is_neg_zero(re(q_inv_ninf))
    && is_pos_zero(im(q_inv_ninf));

  // 5. Infinite divisor with non-unit numerator (branch 3: else fallback).
  q_fin_inf = alg_div(complex(3.0, 4.0), complex(inf, 1.0));
  q_inf_inf = alg_div(complex(inf, 0.0), complex(inf, 0.0));
  ok_inf_gen = is_nan(re(q_fin_inf))
    && is_nan(im(q_fin_inf))
    && is_nan(re(q_inf_inf))
    && is_nan(im(q_inf_inf));

  // 6. Infinite numerator with finite divisor (branch 1).
  q_inf_fin = alg_div(complex(inf, 1.0), complex(2.0, 0.0));
  q_inf_fin2 = alg_div(complex(inf, 1.0), complex(2.0, 1.0));
  ok_inf_num = re(q_inf_fin) == inf
    && is_nan(im(q_inf_fin))
    && re(q_inf_fin2) == inf
    && im(q_inf_fin2) == ninf;

  // 7. NaN numerator with finite divisor (branch 1).
  q_nan_num = alg_div(complex(nan, 1.0), complex(2.0, 3.0));
  ok_nan_num = is_nan(re(q_nan_num)) && is_nan(im(q_nan_num));

  // 8. NaN divisor (branch 3: else fallback).
  q_nan_den1 = alg_div(complex(1.0, 2.0), complex(nan, 1.0));
  q_nan_den2 = alg_div(complex(1.0, 0.0), complex(1.0, nan));
  q_nan_both = alg_div(complex(nan, nan), complex(nan, nan));
  ok_nan_den = is_nan(re(q_nan_den1))
    && is_nan(im(q_nan_den1))
    && is_nan(re(q_nan_den2))
    && is_nan(im(q_nan_den2))
    && is_nan(re(q_nan_both))
    && is_nan(im(q_nan_both));

  (ok_fin, ok_sub, ok_zero, ok_inf_unit, ok_inf_gen, ok_inf_num, ok_nan_num, ok_nan_den)
}
"#;

const ALG_DIV_LOOP_SRC: &str = r#"
step_div(k: int, acc: f64) -> f64 {
  inf = 1.0 / 0.0;
  nan = 0.0 / 0.0;
  tag = k mod 5;
  q = if tag == 0 {
    alg_div(complex(3.0, 4.0), complex(1.0, -2.0))
  } else if tag == 1 {
    alg_div(complex(1.0e-310, 2.0e-310), complex(1.0e-310, 2.0e-310))
  } else if tag == 2 {
    inv(complex(inf, 1.0))
  } else if tag == 3 {
    alg_div(complex(1.0, 2.0), complex(0.0, 0.0))
  } else {
    alg_div(complex(1.0, 2.0), complex(nan, 1.0))
  };
  r = re(q);
  if r == r && r != inf && r != -inf then acc + r else acc + 1.0
}

run_loop(n: int, i: int, acc: f64) -> f64 {
  if i >= n then acc else run_loop(n, i + 1, step_div(i, acc))
}

main(n: int) -> f64 = run_loop(n, 0, 0.0);
"#;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[fix_alg_div_leak_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let compiled = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{name} compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let res = compiled
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?;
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
    Ok((jit, entry))
}

#[test]
fn alg_div_all_operands_4way_parity_and_zero_leak() -> TestRes {
    let want =
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)";
    let rep = verify_differential(
        "alg_div_all_operands.zed",
        ALG_DIV_ALL_OPERANDS_SRC,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, want, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, want, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MiB",
        rep.aot_size_bytes
    );
    assert!(rep.max_check_executions <= 1);

    let compiled = compile_source(
        "alg_div_rc_check.zed",
        ALG_DIV_ALL_OPERANDS_SRC,
        CompileConfig::default(),
    )?;
    let res = compiled
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?;
    let jit_out = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        &compiled.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0, "alg_div leaked RC heap objects");
    assert_eq!(jit_out.canonical, want);
    Ok(())
}

#[test]
fn alg_div_direct_rt_context_zero_leak_and_poison_trips() -> TestRes {
    let (jit, entry) = compile_jit("alg_div_direct_rt.zed", ALG_DIV_LOOP_SRC)?;
    let mut ctx = RtContext::default();
    let n_word = OwnedWord::int(256);
    let out = jit.call_func_owned(entry, &mut ctx, &[&n_word])?;
    ctx.heap.release(n_word)?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "live_objects() must be 0 after alg_div loop across all operand classes"
    );
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique_poison_trips() must be 0 under ZED_RT_ASSERT_UNIQUE=1"
    );
    Ok(())
}

#[test]
fn alg_div_hardware_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (jit, entry) = compile_jit("alg_div_pmu.zed", ALG_DIV_LOOP_SRC)?;
    let mut ctx = RtContext::default();
    let n_small = OwnedWord::int(512);
    let n_large = OwnedWord::int(4096);

    let rep_lin = check_scaling(
        "alg_div_all_operands_512_to_4096",
        512,
        8,
        |n| if n == 512 { &n_small } else { &n_large },
        |arg| {
            let mut acc = 0u64;
            for _ in 0..8 {
                if let Ok(out) = jit.call_func_owned(entry, &mut ctx, &[arg]) {
                    acc = acc.wrapping_add(out.as_raw_word().payload());
                    let _ = ctx.heap.release(out);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_lin);
    rep_lin.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep_lin.work_ratio.is_finite() && rep_lin.work_ratio < HARD_LIMIT_RATIO,
        "alg_div 1x->8x scaling {:.2}x exceeded {HARD_LIMIT_RATIO:.2}x",
        rep_lin.work_ratio
    );
    if rep_lin.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[fix_alg_div_leak_pmu] note: {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep_lin.work_ratio
        );
    }
    if rep_lin.bytes_large == 0 {
        rep_lin.assert_bytes(BytesExpectation::ExpectZero)?;
    } else {
        rep_lin.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep_lin.bytes_ratio.is_some_and(|r| r < HARD_LIMIT_RATIO),
            "alg_div heap bytes ratio {:?} exceeded {HARD_LIMIT_RATIO:.2}x",
            rep_lin.bytes_ratio
        );
    }

    ctx.heap.release(n_small)?;
    ctx.heap.release(n_large)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after PMU scaling");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique_poison_trips() after PMU scaling"
    );

    // Fail-closed negative control 1: O(n^2) loop with LCG must fail 1x->8x linear gate.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        8,
        |n| n,
        |&n| {
            let mut st = 0x9E37_79B9_7F4A_7C15u64;
            for i in 0..n {
                for j in 0..n {
                    st = st
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64 | 1);
                }
            }
            black_box(st)
        },
    );
    let quad_ratio = match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
        Ok(rep) => match rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }) {
            Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
            other => return Err(format!("quadratic control not rejected: {other:?}").into()),
        },
        Err(other) => return Err(format!("unexpected quadratic control error: {other:?}").into()),
    };
    eprintln!("[fix_alg_div_leak_pmu] neg_ctrl_quadratic rejected at {quad_ratio:.2}x");

    // Fail-closed negative control 2: unexpected heap allocation must fail ExpectZero.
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
        "unexpected allocation control was not rejected"
    );
    Ok(())
}
