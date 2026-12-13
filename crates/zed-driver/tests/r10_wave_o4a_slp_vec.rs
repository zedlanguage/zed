//! Wave O4-A (`P1-1`) Strict-IEEE Horizontal SLP Vectorizer & Live Cranelift
//! 128-bit SIMD Verification Suite (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost opt test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use std::error::Error;
use std::fmt::Write as _;
use std::process::Command;
use std::time::Instant;

use zed_codegen::{
    AotConfig, BackendKernelBundle, LinkConfig, OptLevel, dump_module_clif,
    emit_module_object_with_backends, link_executable,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_opt::{SimdElemKind, SimdTargetSpec, SlpConfig, SlpOp, plan_strict_ieee_slp};

type TestRes = Result<(), Box<dyn Error>>;

const NBODY_STEP_SRC: &str = r#"
step(
  x0: f64, y0: f64, z0: f64,
  x1: f64, y1: f64, z1: f64,
  vx0: f64, vy0: f64, vz0: f64,
  m1: f64, dt: f64,
) -> f64 {
  dx = x0 - x1;
  dy = y0 - y1;
  dz = z0 - z1;
  d2 = dx * dx + dy * dy + dz * dz + 0.01;
  mag = dt / (d2 * d2);
  fx = dx * mag;
  fy = dy * mag;
  fz = dz * mag;
  nvx = vx0 - fx * m1;
  nvy = vy0 - fy * m1;
  nvz = vz0 - fz * m1;
  nx = x0 + nvx * dt;
  ny = y0 + nvy * dt;
  nz = z0 + nvz * dt;
  nx + ny + nz
}

main() -> f64 = step(1.5, -2.25, 0.75, -0.5, 1.25, -0.25, 0.1, -0.2, 0.3, 0.5, 0.01);
"#;

const MANDEL_2LANE_SRC: &str = r#"
mandel_pair(
  zr0: f64, zi0: f64, cr0: f64, ci0: f64,
  zr1: f64, zi1: f64, cr1: f64, ci1: f64,
) -> f64 {
  r2_0 = zr0 * zr0;
  i2_0 = zi0 * zi0;
  r2_1 = zr1 * zr1;
  i2_1 = zi1 * zi1;
  nr0 = (r2_0 - i2_0) + cr0;
  ni0 = (zr0 * zi0 + zr0 * zi0) + ci0;
  nr1 = (r2_1 - i2_1) + cr1;
  ni1 = (zr1 * zi1 + zr1 * zi1) + ci1;
  (nr0 * nr0 + ni0 * ni0) + (nr1 * nr1 + ni1 * ni1)
}

main() -> f64 = mandel_pair(0.25, -0.5, 0.1, 0.2, -0.3, 0.4, -0.15, 0.25);
"#;

const NO_FMA_CONTRACTION_SRC: &str = r#"
pair_mul_add(a0: f64, b0: f64, c0: f64, a1: f64, b1: f64, c1: f64) -> f64 {
  p0 = a0 * b0;
  p1 = a1 * b1;
  s0 = p0 + c0;
  s1 = p1 + c1;
  q0 = s0 * s0;
  q1 = s1 * s1;
  q0 + q1
}

main() -> int {
  eps = 1.0 / 134217728.0;
  a = 1.0 + eps;
  b = 1.0 - eps;
  res = pair_mul_add(a, b, -1.0, a, b, -1.0);
  if res == 0.0 { 1 } else { 0 }
}
"#;

const IEEE_SPECIALS_SRC: &str = r#"
check_specials() -> int {
  nz0 = -0.0;
  nz1 = -0.0;
  s0 = nz0 + nz1;
  s1 = nz0 + nz1;
  neg_zero_ok = if (1.0 / s0) < 0.0 && (1.0 / s1) < 0.0 { 1 } else { 0 };
  inf0 = 1.0 / 0.0;
  inf1 = 1.0 / 0.0;
  inf_sum0 = inf0 + inf1;
  inf_sum1 = inf0 + inf1;
  inf_ok = if inf_sum0 > 1.0e300 && inf_sum1 > 1.0e300 { 1 } else { 0 };
  nan0 = 0.0 / 0.0;
  nan1 = 0.0 / 0.0;
  ns0 = nan0 + 1.0;
  ns1 = nan1 + 1.0;
  nan_ok = if ns0 != ns0 && ns1 != ns1 { 1 } else { 0 };
  sub0 = 1.0e-310;
  sub1 = 1.0e-310;
  sd0 = (sub0 + sub0) + sub0;
  sd1 = (sub1 + sub1) + sub1;
  sub_ok = if sd0 > 0.0 && sd1 > 0.0 { 1 } else { 0 };
  neg_zero_ok * 1000 + inf_ok * 100 + nan_ok * 10 + sub_ok
}

main() -> int = check_specials();
"#;

const UNBOUNDED_I64_SRC: &str = r#"
unbounded_pair(a0: int, b0: int, a1: int, b1: int) -> int {
  x0 = a0 + b0;
  x1 = a1 + b1;
  y0 = x0 + a0;
  y1 = x1 + a1;
  z0 = y0 + b0;
  z1 = y1 + b1;
  z0 + z1
}

main() -> int = unbounded_pair(10, 20, 30, 40);
"#;

const SHALLOW_1OP_SRC: &str = r#"
shallow_pair(a0: f64, b0: f64, a1: f64, b1: f64) -> f64 {
  x0 = a0 + b0;
  x1 = a1 + b1;
  x0 * x1
}

main() -> f64 = shallow_pair(1.5, 2.5, 3.5, 4.5);
"#;

const BENCH_NBODY_LOOP_SRC: &str = r#"
run_bench(iters: int, zr0: f64, zi0: f64, zr1: f64, zi1: f64, acc: f64) -> f64 {
  if iters <= 0 {
    acc
  } else {
    a0 = zr0 * zr0 - zi0 * zi0 + 0.12;
    b0 = zr0 * zi0 + zr0 * zi0 + 0.21;
    a1 = zr1 * zr1 - zi1 * zi1 - 0.14;
    b1 = zr1 * zi1 + zr1 * zi1 + 0.19;
    c0 = a0 * a0 - b0 * b0 + 0.12;
    d0 = a0 * b0 + a0 * b0 + 0.21;
    c1 = a1 * a1 - b1 * b1 - 0.14;
    d1 = a1 * b1 + a1 * b1 + 0.19;
    e0 = c0 * c0 - d0 * d0 + 0.12;
    f0 = c0 * d0 + c0 * d0 + 0.21;
    e1 = c1 * c1 - d1 * d1 - 0.14;
    f1 = c1 * d1 + c1 * d1 + 0.19;
    g0 = e0 * e0 - f0 * f0 + 0.12;
    h0 = e0 * f0 + e0 * f0 + 0.21;
    g1 = e1 * e1 - f1 * f1 - 0.14;
    h1 = e1 * f1 + e1 * f1 + 0.19;
    run_bench(iters - 1, g0 * 0.5, h0 * 0.5, g1 * 0.5, h1 * 0.5, acc + (g0 + g1) * 1.0e-7)
  }
}

main() -> f64 = run_bench(1000000, 0.2, -0.3, -0.25, 0.15, 0.0);
"#;

fn assert_4way(tag: &str, src: &str, want: Option<&str>) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE vs post-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE vs AOT"
    );
    if let Some(expected) = want {
        assert_eq!(
            rep.aot_canonical, expected,
            "{tag}: unexpected canonical result"
        );
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = zed_driver::compile_source_with_mode(
        tag,
        src,
        CompileConfig::default(),
        zed_driver::SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{tag}: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: RC leak detected");
    Ok(())
}

fn compile_clif(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = zed_driver::compile_source_with_mode(
        tag,
        src,
        CompileConfig::default(),
        zed_driver::SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{tag}: {:?}",
        unit.diagnostics.as_slice()
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?)
}

fn build_scaling_source(pairs: usize) -> String {
    let mut s = String::from("scale_fn(a: f64, b: f64) -> f64 {\n  x0_0 = a;\n  x1_0 = b;\n");
    for i in 0..pairs {
        let j = i + 1;
        let _ = writeln!(s, "  u{i} = x0_{i} * 1.0001;\n  v{i} = x1_{i} * 0.9999;");
        let _ = writeln!(s, "  x0_{j} = u{i} + 0.25;\n  x1_{j} = v{i} + 0.75;");
    }
    let _ = writeln!(
        s,
        "  x0_{pairs} + x1_{pairs}\n}}\nmain() -> f64 = scale_fn(1.0, 2.0);"
    );
    s
}

#[test]
fn clif_ir_emits_128bit_simd_on_nbody_and_mandelbrot() -> TestRes {
    let nbody_clif = compile_clif("nbody_slp_clif.zed", NBODY_STEP_SRC)?;
    assert!(
        nbody_clif.contains("splat.f64x2")
            && nbody_clif.contains("insertlane")
            && nbody_clif.contains("extractlane")
            && nbody_clif.contains("= fsub ")
            && nbody_clif.contains("= fmul ")
            && nbody_clif.contains("= fadd "),
        "nbody CLIF must emit chained f64x2 SIMD arithmetic:\n{nbody_clif}"
    );
    assert!(
        !nbody_clif.contains("fma"),
        "strict-IEEE SLP must NEVER emit FMA"
    );

    let mandel_clif = compile_clif("mandel_slp_clif.zed", MANDEL_2LANE_SRC)?;
    assert!(
        mandel_clif.contains("splat.f64x2")
            && mandel_clif.contains("insertlane")
            && mandel_clif.contains("extractlane")
            && mandel_clif.contains("= fmul ")
            && mandel_clif.contains("= fadd "),
        "mandelbrot CLIF must emit chained f64x2 SIMD arithmetic:\n{mandel_clif}"
    );
    assert!(
        !mandel_clif.contains("fma"),
        "strict-IEEE SLP must NEVER emit FMA"
    );
    Ok(())
}

#[test]
fn negative_controls_strict_ieee_no_fma_no_bigint_no_unprofitable_no_cryptosafe() -> TestRes {
    // 1. Strict-IEEE 1-ULP no-FMA-contraction check (4-way + CLIF audit).
    let no_fma_clif = compile_clif("no_fma_clif.zed", NO_FMA_CONTRACTION_SRC)?;
    assert!(
        !no_fma_clif.contains("fma"),
        "CLIF must contain zero fma instructions"
    );
    assert_4way(
        "no_fma_contraction_4way.zed",
        NO_FMA_CONTRACTION_SRC,
        Some("int:1"),
    )?;

    let cfg = SlpConfig::for_target(SimdTargetSpec::neon());

    // 2. Unbounded i64 (no elide_overflow proof) must NOT pack Add/Sub/Mul.
    let u_i64 = compile_source(
        "unbounded_i64.zed",
        UNBOUNDED_I64_SRC,
        CompileConfig::default(),
    )?;
    let res_i64 = u_i64.residual().ok_or("missing residual")?;
    let plan_i64 = plan_strict_ieee_slp(&res_i64.residual_module, &cfg)?;
    assert_eq!(plan_i64.packs.len(), 0, "unbounded i64 Add must not pack");
    assert!(
        plan_i64.rejected_overflow > 0,
        "expected rejected_overflow > 0"
    );

    // 3. Unprofitable 1-op shallow Add pair must be rejected by profitability floor.
    let u_shallow = compile_source("shallow_1op.zed", SHALLOW_1OP_SRC, CompileConfig::default())?;
    let res_shallow = u_shallow.residual().ok_or("missing residual")?;
    let plan_shallow = plan_strict_ieee_slp(&res_shallow.residual_module, &cfg)?;
    assert_eq!(
        plan_shallow.packs.len(),
        0,
        "1-op Add pack is unprofitable and must reject"
    );

    // 4. @cryptosafe excludes all float/div/sqrt trees; #secret excludes tainted values.
    let u_nbody = compile_source("nbody_crypto.zed", NBODY_STEP_SRC, CompileConfig::default())?;
    let res_nbody = u_nbody.residual().ok_or("missing residual")?;
    let plan_ok = plan_strict_ieee_slp(&res_nbody.residual_module, &cfg)?;
    assert!(
        !plan_ok.packs.is_empty(),
        "nbody step must produce profitable f64x2 SLP packs"
    );
    assert!(plan_ok.packs.iter().all(|p| p.elem == SimdElemKind::F64));
    assert!(
        plan_ok
            .packs
            .iter()
            .any(|p| p.op == SlpOp::Mul || p.op == SlpOp::Sub)
    );

    let mut crypto_cfg = cfg.clone();
    crypto_cfg.is_cryptosafe = true;
    let plan_crypto = plan_strict_ieee_slp(&res_nbody.residual_module, &crypto_cfg)?;
    assert_eq!(
        plan_crypto.packs.len(),
        0,
        "@cryptosafe must reject float SLP packs"
    );
    assert!(
        plan_crypto.rejected_cryptosafe > 0,
        "expected rejected_cryptosafe > 0"
    );

    let mut secret_cfg = cfg;
    for (vid, _) in res_nbody.residual_module.values.iter_enumerated() {
        secret_cfg.secret_values.insert(vid);
    }
    let plan_secret = plan_strict_ieee_slp(&res_nbody.residual_module, &secret_cfg)?;
    assert_eq!(
        plan_secret.packs.len(),
        0,
        "#secret operands must reject SLP packs"
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_ieee_specials_and_nbody_mandelbrot() -> TestRes {
    assert_4way("nbody_step_4way.zed", NBODY_STEP_SRC, None)?;
    assert_4way("mandel_2lane_4way.zed", MANDEL_2LANE_SRC, None)?;
    assert_4way(
        "ieee_specials_4way.zed",
        IEEE_SPECIALS_SRC,
        Some("int:1111"),
    )?;
    Ok(())
}

#[test]
fn slp_planner_linear_o_v_plus_e_scaling() -> TestRes {
    let cfg = SlpConfig::for_target(SimdTargetSpec::neon());
    let mut times_us = Vec::new();
    for pairs in [16usize, 64, 256, 512] {
        let src = build_scaling_source(pairs);
        let unit = compile_source("slp_scale.zed", &src, CompileConfig::default())?;
        assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
        let res = unit.residual().ok_or("missing residual")?;
        let t0 = Instant::now();
        let plan = plan_strict_ieee_slp(&res.residual_module, &cfg)?;
        let dt_us = t0.elapsed().as_micros().max(1);
        assert!(
            plan.packs.len() >= pairs,
            "expected linear pack discovery for pairs={pairs}"
        );
        times_us.push((pairs, dt_us, plan.packs.len()));
    }
    let ratio = times_us[3].1 as f64 / times_us[0].1 as f64;
    eprintln!("SLP scaling (pairs, us, packs): {times_us:?}, ratio_32x={ratio:.2}");
    assert!(
        ratio < 160.0,
        "expected near-linear O(V+E) scaling, got 32x ratio {ratio:.2}"
    );
    Ok(())
}

fn compile_and_time_aot(
    tag: &str,
    src: &str,
    disable_slp: bool,
) -> Result<(String, u64, u128), Box<dyn Error>> {
    let unit = zed_driver::compile_source_with_mode(
        tag,
        src,
        CompileConfig::default(),
        zed_driver::SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{tag}: {:?}",
        unit.diagnostics.as_slice()
    );
    let res = unit.residual().ok_or("missing residual")?;
    let backends = BackendKernelBundle {
        disable_slp,
        ..BackendKernelBundle::default()
    };
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        ..AotConfig::default()
    };
    let (obj, _summary) = emit_module_object_with_backends(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &aot_cfg,
        &backends,
    )?;
    let bin_path = std::env::temp_dir().join(format!("zed_{tag}_{}.elf", std::process::id()));
    let linked = link_executable(&obj, &LinkConfig::new(&bin_path))?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );

    let mut samples = Vec::new();
    let mut stdout_val = String::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        let out = Command::new(&bin_path).output()?;
        let elapsed_us = t0.elapsed().as_micros();
        assert!(
            out.status.success(),
            "{tag}: AOT binary exited with {:?}",
            out.status
        );
        stdout_val = String::from_utf8_lossy(&out.stdout).trim().to_string();
        samples.push(elapsed_us);
    }
    let _ = std::fs::remove_file(&bin_path);
    samples.sort_unstable();
    Ok((stdout_val, linked.size_bytes, samples[samples.len() / 2]))
}

#[test]
fn aot_before_vs_after_slp_timing_and_bit_exact_parity() -> TestRes {
    let (out_off, sz_off, us_off) =
        compile_and_time_aot("slp_bench_off", BENCH_NBODY_LOOP_SRC, true)?;
    let (out_on, sz_on, us_on) = compile_and_time_aot("slp_bench_on", BENCH_NBODY_LOOP_SRC, false)?;
    assert_eq!(
        out_off, out_on,
        "AOT SLP on vs off must be bit-exact identical"
    );
    eprintln!(
        "AOT mandelbrot-2lane-4M-step benchmark: disable_slp=true ({us_off} us, {sz_off} B) vs disable_slp=false ({us_on} us, {sz_on} B), out={out_on}"
    );
    Ok(())
}

#[test]
fn selfhost_slp_vec_mirror_runtime_parity() -> TestRes {
    let glue = r#"
import opt.slp_vec.{slp_target_lanes, slp_op_is_legal, slp_cost_new};

main() -> int {
  l64 = slp_target_lanes(128, #f64, true);
  l32 = slp_target_lanes(128, #f32, true);
  no_fma = if !slp_op_is_legal(#mul, #f64, false, false, false, true) { 1 } else { 0 };
  no_crypto = if !slp_op_is_legal(#add, #f64, true, false, false, false) { 1 } else { 0 };
  no_i64 = if !slp_op_is_legal(#add, #i64, false, false, false, false) { 1 } else { 0 };
  ok_i64 = if slp_op_is_legal(#add, #i64, false, false, true, false) { 1 } else { 0 };
  c = slp_cost_new(16, 4, 2, 2);
  sav = if c.net_savings == 8 { 1 } else { 0 };
  l64 * 100000 + l32 * 10000 + no_fma * 1000 + no_crypto * 100 + no_i64 * 10 + ok_i64 + sav
}
"#;
    let got = helpers::run_staged_jit("slp_selfhost_parity", glue)?;
    assert_eq!(got, "241112");
    Ok(())
}
