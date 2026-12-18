//! P0 Soundness Regression, Bisect & Core-0 PMU Suite for
//! `f64_floor_int(log10_safe(r))` under `--opt release`.
//!
//! Reproduces and isolates the `libzed` (`6ebc9c8:src/charting/scale.zed`)
//! Heckbert `nice_number` divergence where `f64_floor_int(log10_safe(r))`
//! evaluates to `100.0` / `0.5` / `20.0` / `0.1` under `--interp`,
//! `--opt off`, and `--opt debug`, but miscompiles to `10000.0` / `0.1` /
//! `1000.0` / `0.01` under `--opt release` inside `zed_opt::inline_small_helpers`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, MiddleEndLevel, OracleConfig, RunConfig, compile_source_with_mode, run_jit,
    verify_differential_with_mode,
};
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const SCALE_MAP_REPRO: &str = r#"
SCALE_CFG = { #intSearchBound -> 1000000000000, #maxPow10Exp -> 30 };
SCALE_F64 = {
  #scaleEps -> 0.000000001,
  #ln10 -> 2.302585092994046,
  #niceT1 -> 1.5,
  #niceT2 -> 3.0,
  #niceT3 -> 7.0,
};

local f64_is_nan(x: f64) -> bool = x != x;
local f64_is_inf(x: f64) -> bool = x == x && (x - x) != 0.0;
local exact_u53_to_f64(n: int) -> f64 = loop {
  initial rem = n;
  initial bit_val = 1.0;
  initial .acc = 0.0;
  while rem > 0;
  if rem mod 2 != 0 { acc' = acc + bit_val; };
  bit_val' = bit_val * 2.0;
  rem' = rem div 2;
}.acc;
local int_to_f64(n: int) -> f64 = if n == 0 { 0.0 } else if n < 0 {
  -exact_u53_to_f64(-n)
} else {
  exact_u53_to_f64(n)
};

f64_floor_int(x: f64) -> int = if f64_is_nan(x) || f64_is_inf(x) { 0 } else if x
  <= int_to_f64(-SCALE_CFG[#intSearchBound]) { -SCALE_CFG[#intSearchBound] } else if x
  >= int_to_f64(SCALE_CFG[#intSearchBound]) { SCALE_CFG[#intSearchBound] } else {
  loop {
    initial .lo = -SCALE_CFG[#intSearchBound];
    initial .hi = SCALE_CFG[#intSearchBound];
    while lo < hi;
    mid = lo + (hi - lo + 1) div 2;
    lo' = if int_to_f64(mid) <= x { mid } else { lo };
    hi' = if int_to_f64(mid) <= x { hi } else { mid - 1 };
  }.lo
};

pow10_f64(exp: int) -> f64 {
  clamped = clamp(exp, -SCALE_CFG[#maxPow10Exp], SCALE_CFG[#maxPow10Exp]);
  if clamped >= 0 {
    loop {
      initial i = 0;
      initial .acc = 1.0;
      while i < clamped;
      acc' = acc * 10.0;
      i' = i + 1;
    }.acc
  } else {
    denom = loop {
      initial i = 0;
      initial .acc = 1.0;
      while i < -clamped;
      acc' = acc * 10.0;
      i' = i + 1;
    }.acc;
    1.0 / denom
  }
}

local finite_or(x: f64, fallback: f64) -> f64 = if f64_is_nan(x) || f64_is_inf(x) {
  fallback
} else {
  x
};

log10_safe(x: f64) -> f64 {
  fx = finite_or(x, SCALE_F64[#scaleEps]);
  v = if fx <= SCALE_F64[#scaleEps] { SCALE_F64[#scaleEps] } else { fx };
  log(v) / SCALE_F64[#ln10]
}

exp_of(range: f64) -> int {
  fr = finite_or(range, 1.0);
  r = if fr <= SCALE_F64[#scaleEps] { 1.0 } else { fr };
  f64_floor_int(log10_safe(r))
}

nice_number(range: f64, round_nearest: bool) -> f64 {
  fr = finite_or(range, 1.0);
  r = if fr <= SCALE_F64[#scaleEps] { 1.0 } else { fr };
  exp_val = f64_floor_int(log10_safe(r));
  p10 = pow10_f64(exp_val);
  frac = r / p10;
  nice_frac = if round_nearest {
    if frac < SCALE_F64[#niceT1] { 1.0 } else if frac < SCALE_F64[#niceT2] { 2.0 } else if frac
      < SCALE_F64[#niceT3] { 5.0 } else { 10.0 }
  } else if frac <= 1.0 { 1.0 } else if frac <= 2.0 { 2.0 } else if frac <= 5.0 {
    5.0
  } else {
    10.0
  };
  nice_frac * p10
}
"#;

const SCALE_LITERAL_SAFE: &str = r#"
local f64_is_nan(x: f64) -> bool = x != x;
local f64_is_inf(x: f64) -> bool = x == x && (x - x) != 0.0;
local exact_u53_to_f64(n: int) -> f64 = loop {
  initial rem = n;
  initial bit_val = 1.0;
  initial .acc = 0.0;
  while rem > 0;
  if rem mod 2 != 0 { acc' = acc + bit_val; };
  bit_val' = bit_val * 2.0;
  rem' = rem div 2;
}.acc;
local int_to_f64(n: int) -> f64 = if n == 0 { 0.0 } else if n < 0 {
  -exact_u53_to_f64(-n)
} else {
  exact_u53_to_f64(n)
};

f64_floor_int(x: f64) -> int = if f64_is_nan(x) || f64_is_inf(x) { 0 } else if x
  <= -1000000.0 { -1000000 } else if x >= 1000000.0 { 1000000 } else {
  loop {
    initial .lo = -1000000;
    initial .hi = 1000000;
    while lo < hi;
    mid = lo + (hi - lo + 1) div 2;
    lo' = if int_to_f64(mid) <= x { mid } else { lo };
    hi' = if int_to_f64(mid) <= x { hi } else { mid - 1 };
  }.lo
};

pow10_f64(exp: int) -> f64 {
  clamped = clamp(exp, -30, 30);
  if clamped >= 0 {
    loop {
      initial i = 0;
      initial .acc = 1.0;
      while i < clamped;
      acc' = acc * 10.0;
      i' = i + 1;
    }.acc
  } else {
    denom = loop {
      initial i = 0;
      initial .acc = 1.0;
      while i < -clamped;
      acc' = acc * 10.0;
      i' = i + 1;
    }.acc;
    1.0 / denom
  }
}

local finite_or(x: f64, fallback: f64) -> f64 = if f64_is_nan(x) || f64_is_inf(x) {
  fallback
} else {
  x
};

log10_safe(x: f64) -> f64 {
  fx = finite_or(x, 0.000000001);
  v = if fx <= 0.000000001 { 0.000000001 } else { fx };
  log(v) / 2.302585092994046
}

nice_number(range: f64, round_nearest: bool) -> f64 {
  fr = finite_or(range, 1.0);
  r = if fr <= 0.000000001 { 1.0 } else { fr };
  exp_val = f64_floor_int(log10_safe(r));
  p10 = pow10_f64(exp_val);
  frac = r / p10;
  nice_frac = if round_nearest {
    if frac < 1.5 { 1.0 } else if frac < 3.0 { 2.0 } else if frac < 7.0 { 5.0 } else { 10.0 }
  } else if frac <= 1.0 { 1.0 } else if frac <= 2.0 { 2.0 } else if frac <= 5.0 {
    5.0
  } else {
    10.0
  };
  nice_frac * p10
}

batch_nice_sum(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = int_to_f64((i mod 97) + 1);
  nv = nice_number(v, i mod 2 == 0);
  acc' = acc + f64_floor_int(nv);
}.acc;
"#;

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: n as i64,
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn eval_entry_i64(m: &ZirModule, atoms: zed_codegen::AtomTable) -> Result<u64, Box<dyn Error>> {
    let rc = zed_zir::plan_module_rc(m)?;
    let jit = JitModule::compile(
        m,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w = jit.call_entry_owned(&mut ctx)?;
    let out = w.as_raw_word().payload();
    ctx.heap.release(w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT leaked heap objects");
    Ok(out)
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[audit_log10_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

const CORE_MAIN_BODY: &str = "\nmain() -> int {\n\
  a = f64_floor_int(nice_number(97.0, false) * 100.0 + 0.5);\n\
  b = f64_floor_int(nice_number(0.31, false) * 100.0 + 0.5);\n\
  c = f64_floor_int(nice_number(25.0, true) * 100.0 + 0.5);\n\
  d = f64_floor_int(nice_number(0.1, true) * 100.0 + 0.5);\n\
  a * 1000000 + b * 10000 + c * 10 + d\n\
}\n";

#[test]
fn p0_repro_bisects_single_pass_inline_small_helpers() -> TestRes {
    let src = format!("{SCALE_MAP_REPRO}\nmain() -> int {{ exp_of(97.0) }}\n");
    let off_u = compile_source_with_mode(
        "bisect_off",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let dbg_u = compile_source_with_mode(
        "bisect_dbg",
        &src,
        CompileConfig::at(MiddleEndLevel::Debug),
        DotAssign,
    )?;
    let off_out = run_jit(&off_u, &RunConfig::default(), None)?;
    let dbg_out = run_jit(&dbg_u, &RunConfig::default(), None)?;
    assert_eq!(off_out.canonical, "int:1");
    assert_eq!(dbg_out.canonical, "int:1");
    assert_eq!(off_out.live_objects, 0);

    let base = off_u
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let cfg = zed_opt::PipelineOptConfig::release();
    let after_opt = zed_opt::optimize_module(&base, &off_u.interner, &cfg)?.module;
    assert_eq!(eval_entry_i64(&after_opt, off_u.atoms)?, 1);

    let mut after_no_gamma = after_opt.clone();
    let _ = inline_small_helpers(
        &mut after_no_gamma,
        &InlineSmallConfig {
            max_gamma_nodes: 0,
            ..InlineSmallConfig::default()
        },
    );
    assert_eq!(eval_entry_i64(&after_no_gamma, off_u.atoms)?, 1);

    let mut after_inline = after_opt;
    let st = inline_small_helpers(&mut after_inline, &InlineSmallConfig::default());
    assert!(st.inlined_calls > 0);
    zed_zir::validate_module(&after_inline)?;
    let got = eval_entry_i64(&after_inline, off_u.atoms)?;
    eprintln!("[p0_bisect] pre_inline=1, no_gamma_inline=1, post_inline_small_helpers={got}");
    assert_eq!(got, 1, "post-inline_small_helpers diverged (got {got})");
    let map_rep = verify_differential_with_mode(
        "nice_number_4way_const_map",
        &format!("{SCALE_MAP_REPRO}{CORE_MAIN_BODY}"),
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(map_rep.kernel_canonical, "int:10000520010");
    assert_eq!(map_rep.jit_post_pe_canonical, "int:10000520010");
    assert_eq!(map_rep.aot_canonical, "int:10000520010");
    assert!(map_rep.aot_size_bytes < 1_048_576);
    Ok(())
}

#[test]
fn four_way_differential_parity_safe_literal_scale_and_edge_cases() -> TestRes {
    let core_src = format!("{SCALE_LITERAL_SAFE}{CORE_MAIN_BODY}");
    let rep = verify_differential_with_mode(
        "nice_number_4way_core",
        &core_src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:10000520010");
    assert_eq!(rep.jit_pre_pe_canonical, "int:10000520010");
    assert_eq!(rep.jit_post_pe_canonical, "int:10000520010");
    assert_eq!(rep.aot_canonical, "int:10000520010");
    assert!(
        rep.aot_size_bytes < 1_048_576,
        "AOT ELF {} bytes >= 1 MiB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[4way_core] canonical={} aot_size_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );

    let edge_src = format!(
        "{SCALE_LITERAL_SAFE}\n\
         main() -> int {{\n\
           e1 = f64_floor_int(nice_number(0.001, false) * 1000.0 + 0.5);\n\
           e2 = f64_floor_int(nice_number(1.0, false) * 10.0 + 0.5);\n\
           e3 = f64_floor_int(nice_number(9.999, false) * 10.0 + 0.5);\n\
           e4 = f64_floor_int(nice_number(10.0, false) * 10.0 + 0.5);\n\
           e5 = f64_floor_int(nice_number(-5.0, false) * 10.0 + 0.5);\n\
           e6 = f64_floor_int(nice_number(0.0 / 0.0, false) * 10.0 + 0.5);\n\
           e7 = f64_floor_int(nice_number(1.0 / 0.0, false) * 10.0 + 0.5);\n\
           e1 + e2 * 10 + e3 * 100 + e4 * 1000 + e5 * 10000 + e6 * 100000 + e7 * 1000000\n\
         }}\n"
    );
    let edge_rep = verify_differential_with_mode(
        "nice_number_4way_edges",
        &edge_src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(edge_rep.aot_canonical, "int:11210101");
    assert!(edge_rep.aot_size_bytes < 1_048_576);
    eprintln!(
        "[4way_edges] canonical={} aot_size_bytes={}",
        edge_rep.aot_canonical, edge_rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn pmu_core0_scaling_1x_to_8x_zero_alloc_and_negative_controls() -> TestRes {
    let src = format!("{SCALE_LITERAL_SAFE}\nmain() -> int {{ batch_nice_sum(8) }}\n");
    let unit = compile_source_with_mode(
        "nice_number_pmu",
        &src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit
        .interner
        .get("batch_nice_sum")
        .ok_or("missing batch_nice_sum")?;

    let report = check_scaling(
        "nice_number_batch_0B_16_to_128",
        16,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT call failed");
                    return 0;
                }
            };
            let val = out.as_raw_word().payload();
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0, "heap leak during PMU scaling");
            assert!(val > 0, "unexpected non-positive sum {val}");
            black_box(val)
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&report, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    assert!(report.assert_bytes(BytesExpectation::MustAllocate).is_err());

    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().iter().sum::<u64>()),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
