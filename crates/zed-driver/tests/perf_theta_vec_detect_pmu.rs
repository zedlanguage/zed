//! Pure-Zed `Theta` SIMD loop recognition (`zed_opt::theta_vec_detect`) ->
//! `zed_codegen::simd::SimdKernelPlan` 256-bit SIMD JIT bridge:
//! - Remainder parity across `0..=33` elements (`dot_f64`, `sum_i64`, `xor_i64`, `axpy_f64`)
//! - 4-way `< 1 MB` stripped ELF parity (`ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`)
//! - Core-0 PMU `1x -> 8x` `ExpectZero` speedup + all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::simd::{
    SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode, compile_simd_kernel_jit,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_opt::theta_vec_detect::{
    DetectedSimdElem, DetectedSimdLoop, DetectedSimdPattern, SimdRejectReason,
    detect_simd_theta_loops,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PURE_ZED_SIMD_SRC: &str = r#"
make_f64(n: int, bias: f64) -> [f64] = loop i {
  initial out: [f64] = [];
  while i < n;
  v = if (i mod 3) == 0 then bias + 0.5 else bias - 0.25;
  out' = out.push(v);
  out'
};
make_i64(n: int, seed: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  v = (i * 17 + seed) mod 997;
  out' = out.push(v);
  out'
};
dot_f64(xs: [f64], ys: [f64]) -> f64 {
  n = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial acc = 0.0;
    while i < n;
    x = xs[i] else #outOfBounds -> 0.0;
    y = ys[i] else #outOfBounds -> 0.0;
    acc' = acc + x * y;
    acc'
  }
}
sum_i64(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  x = xs[i] else #outOfBounds -> 0;
  acc' = acc + x;
  acc'
};
xor_i64(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  x = xs[i] else #outOfBounds -> 0;
  acc' = bitXor(acc, x);
  acc'
};
axpy_f64(a: f64, xs: [f64], ys: [f64]) -> [f64] {
  n = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial out = ys;
    while i < n;
    x = xs[i] else #outOfBounds -> 0.0;
    y = out[i] else #outOfBounds -> 0.0;
    out' = out.set(i, a * x + y) else #outOfBounds -> out;
    out'
  }
}
@cryptosafe
cs_dot_f64(xs: [f64], ys: [f64]) -> f64 {
  n = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial acc = 0.0;
    while i < n;
    x = xs[i] else #outOfBounds -> 0.0;
    y = ys[i] else #outOfBounds -> 0.0;
    acc' = acc + x * y;
    acc'
  }
}
strided_sum_i64(xs: [int]) -> int {
  n = xs.len div 2;
  loop i {
    initial acc = 0;
    while i < n;
    x = xs[i * 2] else #outOfBounds -> 0;
    acc' = acc + x;
    acc'
  }
}
main() -> f64 {
  xf = make_f64(25, 1.0);
  yf = make_f64(25, 0.5);
  xi = make_i64(25, 7);
  d = dot_f64(xf, yf);
  s = sum_i64(xi);
  x = xor_i64(xi);
  ax = axpy_f64(2.0, xf, yf);
  c = cs_dot_f64(xf, yf);
  st = strided_sum_i64(xi);
  d + c + (ax[0] else #outOfBounds -> 0.0) + (if s + x + st != 0 then 1.0 else 0.0)
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    let cu = compile_source_with_mode(name, src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn compile_jit(cu: &CompiledUnit, opt: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level: opt,
        atoms: cu.atoms,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let sym = cu
        .interner
        .get(name)
        .ok_or_else(|| format!("missing `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn host_target() -> TargetKind {
    if cfg!(target_arch = "aarch64") {
        TargetKind::Arm64Neon
    } else {
        TargetKind::X86_64Avx2
    }
}

fn map_elem(e: DetectedSimdElem) -> SimdElem {
    match e {
        DetectedSimdElem::F64 => SimdElem::F64,
        DetectedSimdElem::F32 => SimdElem::F32,
        DetectedSimdElem::I64 => SimdElem::I64,
        DetectedSimdElem::I32 => SimdElem::I32,
    }
}

fn plan_from_detected(lp: &DetectedSimdLoop, sym: &str) -> Result<SimdKernelPlan, Box<dyn Error>> {
    let op = match lp.pattern {
        DetectedSimdPattern::DotProduct { elem, .. } => SimdKernelOp::DotProduct {
            elem: map_elem(elem),
        },
        DetectedSimdPattern::ReduceSumFast { elem, .. } => SimdKernelOp::ReduceSumFast {
            elem: map_elem(elem),
        },
        DetectedSimdPattern::ReduceXorInt { elem_is_i64, .. } => {
            SimdKernelOp::ReduceXorInt { elem_is_i64 }
        }
        DetectedSimdPattern::MapAffine {
            elem,
            scale_bits,
            bias_bits,
            ..
        } => SimdKernelOp::MapAffine {
            elem: map_elem(elem),
            scale_bits,
            bias_bits,
            tail: SimdTailMode::ScalarEpilogue,
        },
        DetectedSimdPattern::Axpy { elem, .. } => SimdKernelOp::Axpy {
            elem: map_elem(elem),
            tail: SimdTailMode::ScalarEpilogue,
        },
    };
    Ok(SimdKernelPlan::new(
        sym,
        host_target(),
        op,
        lp.is_cryptosafe,
        lp.is_affine_layout,
    )?)
}

#[test]
fn theta_vec_detect_end_to_end_and_remainder_parity_0_to_33() -> TestRes {
    let cu = compile_unit("theta_vec_rel", PURE_ZED_SIMD_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let rep = detect_simd_theta_loops(&res.residual_module)?;

    let (f_dot, f_sum, f_xor, f_axpy, f_cs, f_stride) = (
        find_func(&cu, "dot_f64")?,
        find_func(&cu, "sum_i64")?,
        find_func(&cu, "xor_i64")?,
        find_func(&cu, "axpy_f64")?,
        find_func(&cu, "cs_dot_f64")?,
        find_func(&cu, "strided_sum_i64")?,
    );
    let lp_of = |f, n: &'static str| rep.loops.iter().find(|l| l.func == f).ok_or(n);
    let (lp_dot, lp_sum, lp_xor, lp_axpy) = (
        lp_of(f_dot, "dot_f64")?,
        lp_of(f_sum, "sum_i64")?,
        lp_of(f_xor, "xor_i64")?,
        lp_of(f_axpy, "axpy_f64")?,
    );

    assert!(rep.rejected.iter().any(|r| {
        r.func == Some(f_cs) && r.reason == SimdRejectReason::CryptosafeFloatForbidden
    }));
    assert!(
        rep.rejected.iter().any(|r| {
            r.func == Some(f_stride) && r.reason == SimdRejectReason::NonContiguousIndex
        })
    );

    let jit_dot =
        compile_simd_kernel_jit(&plan_from_detected(lp_dot, "tv_dot_f64")?, OptLevel::Speed)?;
    let jit_sum =
        compile_simd_kernel_jit(&plan_from_detected(lp_sum, "tv_sum_i64")?, OptLevel::Speed)?;
    let jit_xor =
        compile_simd_kernel_jit(&plan_from_detected(lp_xor, "tv_xor_i64")?, OptLevel::Speed)?;
    let jit_axpy = compile_simd_kernel_jit(
        &plan_from_detected(lp_axpy, "tv_axpy_f64")?,
        OptLevel::Speed,
    )?;

    for len in 0usize..=33 {
        let xf: Vec<f64> = (0..len)
            .map(|i| ((i % 7) as i32 - 3) as f64 * 0.5)
            .collect();
        let yf: Vec<f64> = (0..len)
            .map(|i| ((i % 5) as i32 - 2) as f64 * 0.25)
            .collect();
        let xi: Vec<i64> = (0..len)
            .map(|i| (i as i64).wrapping_mul(17) ^ 0x55AA_1234)
            .collect();

        let ref_dot: f64 = xf.iter().zip(&yf).map(|(a, b)| a * b).sum();
        let got_dot = jit_dot.exec_dot_f64(&xf, &yf)?;
        assert!(got_dot.to_bits() == ref_dot.to_bits() || (got_dot == 0.0 && ref_dot == 0.0));
        assert_eq!(
            jit_sum.exec_reduce_i64(&xi)?,
            xi.iter().copied().fold(0i64, i64::wrapping_add)
        );
        assert_eq!(
            jit_xor.exec_reduce_xor_i64(&xi)?,
            xi.iter().copied().fold(0i64, |a, b| a ^ b)
        );

        let mut got_ax = vec![0.0f64; len];
        jit_axpy.exec_axpy_f64(2.0, &xf, &yf, &mut got_ax)?;
        for i in 0..len {
            assert_eq!(got_ax[i].to_bits(), (2.0 * xf[i] + yf[i]).to_bits());
        }
    }
    Ok(())
}

#[test]
fn theta_vec_detect_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_tvd_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let name = "theta_vec_detect";
    let rep = verify_differential_with_mode(
        name,
        PURE_ZED_SIMD_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    for (me, cg) in [
        (MiddleEndLevel::Off, OptLevel::Fast),
        (MiddleEndLevel::Release, OptLevel::Speed),
    ] {
        let cu = compile_unit(name, PURE_ZED_SIMD_SRC, me)?;
        let fid = find_func(&cu, "main")?;
        let jit = compile_jit(&cu, cg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_func_owned(fid, &mut ctx, &[])?;
        assert!(out.as_f64().is_some());
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let cu = compile_unit(name, PURE_ZED_SIMD_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let exe_path = out_dir.join("theta_vec_detect_bin");
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied));
        }
    }
    let run_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run_out.status.success());
    assert_eq!(
        String::from_utf8(run_out.stdout)?.trim(),
        rep.kernel_canonical
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn theta_vec_detect_core0_pmu_1x_to_8x_speedup_and_negative_controls() -> TestRes {
    let cu = compile_unit("theta_vec_pmu", PURE_ZED_SIMD_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let rep = detect_simd_theta_loops(&res.residual_module)?;

    let f_dot = find_func(&cu, "dot_f64")?;
    let lp_dot = rep.loops.iter().find(|l| l.func == f_dot).ok_or("dot")?;
    let lp_sum = rep
        .loops
        .iter()
        .find(|l| matches!(l.pattern, DetectedSimdPattern::ReduceSumFast { .. }))
        .ok_or("sum")?;
    let lp_xor = rep
        .loops
        .iter()
        .find(|l| matches!(l.pattern, DetectedSimdPattern::ReduceXorInt { .. }))
        .ok_or("xor")?;

    let jit_dot =
        compile_simd_kernel_jit(&plan_from_detected(lp_dot, "pmu_dot_f64")?, OptLevel::Speed)?;
    let jit_sum =
        compile_simd_kernel_jit(&plan_from_detected(lp_sum, "pmu_sum_i64")?, OptLevel::Speed)?;
    let jit_xor =
        compile_simd_kernel_jit(&plan_from_detected(lp_xor, "pmu_xor_i64")?, OptLevel::Speed)?;

    let mk_dot = |n: usize| {
        let x: Vec<f64> = (0..n).map(|i| ((i % 7) as f64) * 0.25).collect();
        let y: Vec<f64> = (0..n).map(|i| ((i % 5) as f64) * 0.5).collect();
        (x, y)
    };
    let rep_dot = check_scaling("theta_vec_dot_f64_simd", 4_096, 5, mk_dot, |(x, y)| {
        black_box(jit_dot.exec_dot_f64(x, y).unwrap_or(0.0).to_bits())
    })?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep_dot.metric, WorkMetric::RetiredInstructions);
    }
    rep_dot.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_dot.work_ratio <= 9.0);
    rep_dot.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_scalar = check_scaling("theta_vec_dot_f64_scalar", 4_096, 5, mk_dot, |(x, y)| {
        let mut acc = 0.0f64;
        for (&a, &b) in x.iter().zip(y.iter()) {
            acc += black_box(a) * black_box(b);
        }
        black_box(acc.to_bits())
    })?;
    assert!(rep_dot.work_large < rep_scalar.work_large);

    let rep_sum = check_scaling(
        "theta_vec_sum_i64_simd",
        4_096,
        5,
        |n| {
            (0..n)
                .map(|i| (i as i64).wrapping_mul(13))
                .collect::<Vec<_>>()
        },
        |xs| black_box(jit_sum.exec_reduce_i64(xs).unwrap_or(0) as u64),
    )?;
    rep_sum.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_sum.work_ratio <= 9.0);
    rep_sum.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_xor = check_scaling(
        "theta_vec_xor_i64_simd",
        4_096,
        5,
        |n| (0..n).map(|i| (i as i64) ^ 0x55AA_1234).collect::<Vec<_>>(),
        |xs| black_box(jit_xor.exec_reduce_xor_i64(xs).unwrap_or(0) as u64),
    )?;
    rep_xor.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_xor.work_ratio <= 9.0);
    rep_xor.assert_bytes(BytesExpectation::ExpectZero)?;

    let neg_super = check_scaling(
        "neg_super",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(neg_super.is_err());

    let neg_sub = check_scaling(
        "neg_sub",
        2_048,
        5,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_add(1);
            for _ in 0..64 {
                x = x
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(x)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 1.5 })
            .is_err()
    );

    let neg_alloc = check_scaling(
        "neg_alloc",
        512,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().len() as u64),
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    neg_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
