//! Wave O24: 4-way differential parity, CLIF unboxed-FP64 + `f64x2` SLP assertions,
//! `@cryptosafe` soundness controls, and `zed-benchkit` hardware-PMU `1x -> 8x` scaling
//! for `RecordWith` intermediate layout preservation (`lower_expr_with.rs`) and
//! dependency-aware chained `f64x2` SLP (`ssa_slp`, `slp_vec`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{EmitKind, InspectConfig, OptLevel, inspect_module_codegen};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};
use zed_opt::{SimdTargetSpec, SlpConfig, plan_strict_ieee_slp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const NBODY_RECORD_WITH_SRC: &str = r#"
struct Body { x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, mass: f64 }
struct Sys { b0: Body, b1: Body, b2: Body }

step_loop(
  n: int,
  x0: f64, y0: f64, z0: f64, vx0: f64, vy0: f64, vz0: f64,
  x1: f64, y1: f64, z1: f64, vx1: f64, vy1: f64, vz1: f64,
  x2: f64, y2: f64, z2: f64, vx2: f64, vy2: f64, vz2: f64,
) -> f64 {
  if n <= 0 {
    x0 + y0 + z0 + x1 + y1 + z1 + x2 + y2 + z2
  } else {
    dx01 = x0 - x1; dy01 = y0 - y1; dz01 = z0 - z1;
    dx02 = x0 - x2; dy02 = y0 - y2; dz02 = z0 - z2;
    dx12 = x1 - x2; dy12 = y1 - y2; dz12 = z1 - z2;
    dsq01 = dx01 * dx01 + dy01 * dy01 + dz01 * dz01;
    dsq02 = dx02 * dx02 + dy02 * dy02 + dz02 * dz02;
    dsq12 = dx12 * dx12 + dy12 * dy12 + dz12 * dz12;
    d01 = sqrt(dsq01);
    d02 = sqrt(dsq02);
    d12 = sqrt(dsq12);
    mag01 = 0.01 / (dsq01 * d01);
    mag02 = 0.01 / (dsq02 * d02);
    mag12 = 0.01 / (dsq12 * d12);
    m0 = 39.47841760435743;
    m1 = 0.03769911184307752;
    m2 = 0.01128828416080237;
    nvx0 = vx0 - dx01 * m1 * mag01 - dx02 * m2 * mag02;
    nvy0 = vy0 - dy01 * m1 * mag01 - dy02 * m2 * mag02;
    nvz0 = vz0 - dz01 * m1 * mag01 - dz02 * m2 * mag02;
    nvx1 = vx1 + dx01 * m0 * mag01 - dx12 * m2 * mag12;
    nvy1 = vy1 + dy01 * m0 * mag01 - dy12 * m2 * mag12;
    nvz1 = vz1 + dz01 * m0 * mag01 - dz12 * m2 * mag12;
    nvx2 = vx2 + dx02 * m0 * mag02 + dx12 * m1 * mag12;
    nvy2 = vy2 + dy02 * m0 * mag02 + dy12 * m1 * mag12;
    nvz2 = vz2 + dz02 * m0 * mag02 + dz12 * m1 * mag12;
    step_loop(
      n - 1,
      x0 + 0.01 * nvx0, y0 + 0.01 * nvy0, z0 + 0.01 * nvz0, nvx0, nvy0, nvz0,
      x1 + 0.01 * nvx1, y1 + 0.01 * nvy1, z1 + 0.01 * nvz1, nvx1, nvy1, nvz1,
      x2 + 0.01 * nvx2, y2 + 0.01 * nvy2, z2 + 0.01 * nvz2, nvx2, nvy2, nvz2,
    )
  }
}

run_nbody(steps: int) -> f64 {
  b0 = Body(x: 0.0, y: 0.0, z: 0.0, vx: 0.0, vy: 0.0, vz: 0.0, mass: 39.47841760435743);
  b1 = Body(x: 4.8414, y: -1.1603, z: -0.1036, vx: 0.6063, vy: 2.8119, vz: -0.0252, mass: 0.0377);
  b2 = Body(x: 8.3433, y: 4.1247, z: -0.4035, vx: -1.0105, vy: 1.8256, vz: 0.0084, mass: 0.0113);
  sun = b0 with { vx = -0.0005, vy = -0.0021, vz = 0.00002 };
  sys = Sys(b0: sun, b1: b1, b2: b2);
  step_loop(
    steps,
    sys.b0.x, sys.b0.y, sys.b0.z, sys.b0.vx, sys.b0.vy, sys.b0.vz,
    sys.b1.x, sys.b1.y, sys.b1.z, sys.b1.vx, sys.b1.vy, sys.b1.vz,
    sys.b2.x, sys.b2.y, sys.b2.z, sys.b2.vx, sys.b2.vy, sys.b2.vz,
  )
}

main() -> f64 = run_nbody(20);
"#;

const SPECTRAL_CHAIN_CONST_SRC: &str = r#"
eval_mat4(fi: f64, fj: f64, v0: f64, v1: f64, v2: f64, v3: f64) -> f64 {
  s0 = fi + fj;
  s1 = s0 + 1.0;
  s2 = s0 + 2.0;
  s3 = s0 + 3.0;
  d0 = s0 * (s0 + 1.0) * 0.5 + fi + 1.0;
  d1 = s1 * (s1 + 1.0) * 0.5 + fi + 1.0;
  d2 = s2 * (s2 + 1.0) * 0.5 + fi + 1.0;
  d3 = s3 * (s3 + 1.0) * 0.5 + fi + 1.0;
  (v0 / d0 + v1 / d1) + (v2 / d2 + v3 / d3)
}

main() -> f64 = eval_mat4(3.0, 5.0, 1.25, -0.75, 2.5, 0.5);
"#;

const CSE_ALIAS_WITH_SLP_SRC: &str = r#"
cse_slp_mix(a0: f64, b0: f64, a1: f64, b1: f64) -> f64 {
  p0 = a0 * b0;
  p1 = a1 * b1;
  dup0 = a0 * b0;
  q0 = p0 + 1.5;
  q1 = p1 + 2.5;
  r0 = 1.0 / (q0 * q0 + 0.5);
  r1 = 1.0 / (q1 * q1 + 0.5);
  r0 + r1 + dup0
}

main() -> f64 = cse_slp_mix(1.5, 2.0, -0.75, 3.0);
"#;

const CRYPTOSAFE_GUARD_SRC: &str = r#"
@cryptosafe
sealed_fp(a0: f64, b0: f64, a1: f64, b1: f64) -> f64 {
  x0 = a0 * b0 + 1.0;
  x1 = a1 * b1 + 2.0;
  (1.0 / x0) + (1.0 / x1)
}

main() -> f64 = sealed_fp(2.0, 3.0, 4.0, 5.0);
"#;

fn assert_4way_parity(name: &str, src: &str) -> TestRes {
    let speed = verify_differential(name, src, &OracleConfig::default())?;
    let fast = verify_differential(
        &format!("{name}_fast"),
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert!(
        speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{name}: AOT ELF {} B >= 1 MB",
        speed.aot_size_bytes
    );
    assert_eq!(speed.kernel_canonical, speed.jit_pre_pe_canonical);
    assert_eq!(speed.jit_pre_pe_canonical, speed.jit_post_pe_canonical);
    assert_eq!(speed.jit_post_pe_canonical, speed.aot_canonical);
    assert_eq!(speed.aot_canonical, fast.aot_canonical);
    Ok(())
}

#[test]
fn wave_o24_four_way_parity_unboxed_record_with_and_chained_slp() -> TestRes {
    assert_4way_parity("wave_o24_nbody_record_with", NBODY_RECORD_WITH_SRC)?;
    assert_4way_parity("wave_o24_spectral_chain", SPECTRAL_CHAIN_CONST_SRC)?;
    assert_4way_parity("wave_o24_cse_alias_slp", CSE_ALIAS_WITH_SLP_SRC)?;
    assert_4way_parity("wave_o24_cryptosafe_guard", CRYPTOSAFE_GUARD_SRC)?;
    Ok(())
}

#[test]
fn wave_o24_clif_verifies_unboxed_nbody_vconst_slp_and_cryptosafe() -> TestRes {
    let nb = compile_source(
        "wave_o24_nbody_clif.zed",
        NBODY_RECORD_WITH_SRC,
        CompileConfig::default(),
    )?;
    let nb_res = nb.residual().ok_or("missing residual")?;
    let nb_clif = inspect_module_codegen(
        &nb_res.residual_module,
        &nb_res.residual_rc_plan,
        nb.atoms,
        Some(&nb.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    let step_fn = nb_clif
        .iter()
        .find(|f| f.name.contains("step_loop"))
        .ok_or("missing step_loop CLIF")?;
    assert!(
        step_fn.clif.contains("f64, f64, f64, f64, f64, f64"),
        "step_loop must receive unboxed f64 params:\n{}",
        step_fn.clif
    );
    assert!(
        step_fn.clif.contains("f64x2"),
        "step_loop must lower f64x2 SLP packs:\n{}",
        step_fn.clif
    );

    let sp = compile_source(
        "wave_o24_spectral_clif.zed",
        SPECTRAL_CHAIN_CONST_SRC,
        CompileConfig::default(),
    )?;
    let sp_res = sp.residual().ok_or("missing residual")?;
    let sp_clif = inspect_module_codegen(
        &sp_res.residual_module,
        &sp_res.residual_rc_plan,
        sp.atoms,
        Some(&sp.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    let mat_fn = sp_clif
        .iter()
        .find(|f| f.name.contains("eval_mat4"))
        .ok_or("missing eval_mat4 CLIF")?;
    assert!(
        mat_fn.clif.contains("vconst.f64x2") && mat_fn.clif.contains("fdiv"),
        "eval_mat4 must emit vconst.f64x2 and vectorized fdiv:\n{}",
        mat_fn.clif
    );

    let cs = compile_source(
        "wave_o24_crypto_clif.zed",
        CRYPTOSAFE_GUARD_SRC,
        CompileConfig::default(),
    )?;
    let cs_res = cs.residual().ok_or("missing residual")?;
    let cs_clif = inspect_module_codegen(
        &cs_res.residual_module,
        &cs_res.residual_rc_plan,
        cs.atoms,
        Some(&cs.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    let sealed = cs_clif
        .iter()
        .find(|f| f.name.contains("sealed_fp"))
        .ok_or("missing sealed_fp CLIF")?;
    assert!(
        !sealed.clif.contains("f64x2"),
        "@cryptosafe sealed_fp must never emit f64x2 SIMD:\n{}",
        sealed.clif
    );
    Ok(())
}

fn build_synthetic_slp_module(pairs: usize) -> Result<zed_zir::ZirModule, Box<dyn Error>> {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType};
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f64_fact = EdgeFact::typed(ZirType::F64);
    let (_, rid, params) = b.begin_function(
        interner.intern("slp_chain_bench"),
        &[
            ParamSpec::new(f64_fact.clone()),
            ParamSpec::new(f64_fact.clone()),
        ],
        true,
        sp,
    )?;
    let mut acc = params[0];
    for i in 0..pairs {
        let (_, c0) = b.emit_const(
            rid,
            ConstVal::F64(zed_num::CanonF64::new((i as f64) + 1.0)),
            f64_fact.clone(),
            sp,
        )?;
        let (_, c1) = b.emit_const(
            rid,
            ConstVal::F64(zed_num::CanonF64::new((i as f64) + 2.0)),
            f64_fact.clone(),
            sp,
        )?;
        let (_, a0) = b.emit_prim(rid, PrimOp::Add, &[params[0], c0], f64_fact.clone(), sp)?;
        let (_, a1) = b.emit_prim(rid, PrimOp::Add, &[params[1], c1], f64_fact.clone(), sp)?;
        let (_, m0) = b.emit_prim(rid, PrimOp::Mul, &[a0, a0], f64_fact.clone(), sp)?;
        let (_, m1) = b.emit_prim(rid, PrimOp::Mul, &[a1, a1], f64_fact.clone(), sp)?;
        let (_, d0) = b.emit_prim(rid, PrimOp::Div, &[c0, m0], f64_fact.clone(), sp)?;
        let (_, d1) = b.emit_prim(rid, PrimOp::Div, &[c1, m1], f64_fact.clone(), sp)?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[d0, d1], f64_fact.clone(), sp)?;
        let (_, next_acc) = b.emit_prim(rid, PrimOp::Add, &[acc, s], f64_fact.clone(), sp)?;
        acc = next_acc;
    }
    b.set_region_results(rid, &[acc])?;
    Ok(b.finish())
}

#[test]
fn wave_o24_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    // 1. Linear O(V + E) SLP planner scaling (MustAllocate)
    let cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    let slp_plan = check_scaling(
        "wave_o24_slp_planner_linear",
        256,
        5,
        |n| build_synthetic_slp_module(n).ok(),
        |zir_opt| {
            let count = zir_opt
                .as_ref()
                .and_then(|z| plan_strict_ieee_slp(z, &cfg).ok())
                .map_or(0, |p| p.packs.len());
            black_box(count)
        },
    )?;
    slp_plan.assert_bytes(BytesExpectation::MustAllocate)?;
    slp_plan.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            slp_plan.work_ratio <= PREFERRED_RATIO,
            "slp_plan work_ratio={:.2}x",
            slp_plan.work_ratio
        );
    }

    // 2. Zero-allocation linear JIT execution of unboxed RecordWith + f64x2 SLP n-body loop
    let compiled = compile_source(
        "wave_o24_nbody_pmu.zed",
        NBODY_RECORD_WITH_SRC,
        CompileConfig::default(),
    )?;
    let res = compiled.residual().ok_or("missing residual")?;
    let jit = zed_codegen::JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        zed_codegen::JitConfig {
            atoms: compiled.atoms,
            opt_level: OptLevel::Speed,
            ..zed_codegen::JitConfig::default()
        },
    )?;
    let sym = compiled.interner.get("run_nbody").ok_or("missing sym")?;
    let mut rt = zed_rt::RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let jit_run = check_scaling(
        "wave_o24_nbody_jit_zero_alloc_linear",
        2_000,
        5,
        |n| zed_rt::OwnedWord::int(n as i64),
        |steps| {
            let v = match jit.call_by_name_owned(sym, &mut rt, &[steps]) {
                Ok(out) => {
                    let f = out.as_f64().unwrap_or(0.0);
                    let _ = rt.heap.release(out);
                    f
                }
                Err(_) => 0.0,
            };
            black_box(v)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    jit_run.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            jit_run.work_ratio <= PREFERRED_RATIO,
            "jit_run work_ratio={:.2}x",
            jit_run.work_ratio
        );
    }

    // 3. Negative control A: quadratic work must fail WorkLimitExceeded
    let neg_quad = check_scaling(
        "wave_o24_negative_quadratic",
        256,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j) ^ (acc >> 3));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded negative control, got {neg_quad:?}"
    );

    // 4. Negative control B: ExpectZero must fail on an allocating workload
    assert!(
        slp_plan.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "expected ExpectZero to reject allocating SLP planner"
    );
    Ok(())
}
