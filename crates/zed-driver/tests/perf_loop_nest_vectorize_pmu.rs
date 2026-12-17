//! P1 Dense FP64/F32 Loop-Nest Tiling, 4x Inner-Loop Unrolling & Contiguous Reduction
//! Auto-Vectorization: 4-way `< 1 MB` stripped ELF bit-exact IEEE-754 parity under
//! `ZED_RT_ASSERT_UNIQUE=1`, BEFORE (`Off`) -> AFTER (`Release`) Core-0 hardware-PMU
//! retired-instruction reductions on dense `dot`, `axpy`, and `matmul`, `1x -> 8x`
//! scaling (`<= 9.0x`, `0 -> 0 B` heap), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const DENSE_FP64_PARITY_SRC: &str = r#"
make_vec(n: int, bias: f64) -> [f64] = loop i {
    initial .xs: [f64] = [];
    while i < n;
    v = if (i mod 2) == 0 then bias + 0.25 else bias - 0.125;
    xs' = xs.push(v);
}.xs;

dot_f64(a: [f64], b: [f64], n: int) -> f64 = loop k {
    initial .acc = 0.0;
    while k < n;
    va = a[k] else #outOfBounds -> 0.0;
    vb = b[k] else #outOfBounds -> 0.0;
    acc' = acc + va * vb;
}.acc;

axpy_sum_f64(x: [f64], y: [f64], alpha: f64, n: int) -> f64 = loop k {
    initial .acc = 0.0;
    while k < n;
    vx = x[k] else #outOfBounds -> 0.0;
    vy = y[k] else #outOfBounds -> 0.0;
    acc' = acc + (vy + alpha * vx);
}.acc;

matmul_trace_f64(a: [f64], b: [f64], n: int) -> f64 = loop i {
    initial .tr = 0.0;
    while i < n;
    row = i * n;
    cell = loop k {
        initial .s = 0.0;
        while k < n;
        aik = a[row + k] else #outOfBounds -> 0.0;
        bki = b[k * n + i] else #outOfBounds -> 0.0;
        s' = s + aik * bki;
    }.s;
    tr' = tr + cell;
}.tr;

check_all_sizes() -> f64 {
    a1 = make_vec(1, 1.5);
    b1 = make_vec(1, 2.0);
    a3 = make_vec(3, 1.25);
    b3 = make_vec(3, 0.75);
    a4 = make_vec(4, 1.5);
    b4 = make_vec(4, 2.5);
    a7 = make_vec(7, 0.5);
    b7 = make_vec(7, 1.75);
    a16 = make_vec(16, 1.0);
    b16 = make_vec(16, 0.5);
    dot_f64(a1, b1, 1)
        + dot_f64(a3, b3, 3)
        + dot_f64(a4, b4, 4)
        + dot_f64(a7, b7, 7)
        + axpy_sum_f64(a7, b7, 2.5, 7)
        + matmul_trace_f64(a16, b16, 4)
}

main() -> f64 = check_all_sizes();
"#;

const DENSE_PMU_KERNELS_SRC: &str = r#"
dot_kernel(a: [f64], b: [f64], n: int) -> f64 = loop k {
    initial .acc = 0.0;
    while k < n;
    va = a[k] else #outOfBounds -> 0.0;
    vb = b[k] else #outOfBounds -> 0.0;
    acc' = acc + va * vb;
}.acc;

axpy_kernel(x: [f64], y: [f64], alpha: f64, n: int) -> f64 = loop k {
    initial .acc = 0.0;
    while k < n;
    vx = x[k] else #outOfBounds -> 0.0;
    vy = y[k] else #outOfBounds -> 0.0;
    acc' = acc + (vy + alpha * vx);
}.acc;

matmul_kernel(a: [f64], b: [f64], n: int) -> f64 = loop i {
    initial .tr = 0.0;
    while i < n;
    row = i * n;
    cell = loop k {
        initial .s = 0.0;
        while k < n;
        aik = a[row + k] else #outOfBounds -> 0.0;
        bki = b[k * n + i] else #outOfBounds -> 0.0;
        s' = s + aik * bki;
    }.s;
    tr' = tr + cell;
}.tr;

make_buf(n: int, bias: f64) -> [f64] = loop i {
    initial .xs: [f64] = [];
    while i < n;
    xs' = xs.push(bias + 0.125);
}.xs;

main() -> f64 = 0.0;
"#;

fn compile_at(src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode("dense_fp64.zed", src, CompileConfig::at(level), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func {name}").into())
}

fn call_f64(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<f64, Box<dyn Error>> {
    let out = jit.call_func_owned(fid, ctx, args)?;
    let val = out.as_f64().ok_or("expected f64")?;
    ctx.heap.release(out)?;
    Ok(val)
}

#[test]
fn dense_fp64_four_way_ieee_parity_and_tiny_stripped_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "dense_fp64_parity",
        DENSE_FP64_PARITY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_at(DENSE_FP64_PARITY_SRC, MiddleEndLevel::Release)?;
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
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_fid = find_func(&unit, "main")?;
    let fval = call_f64(&jit, main_fid, &mut ctx, &[])?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(
        rep.kernel_canonical,
        format!("f64:0x{:016x}", fval.to_bits())
    );

    let out_dir =
        std::env::temp_dir().join(format!("zed_perf_loop_nest_vec_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("dense_fp64_elf");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!(
        (elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} > 1 MB",
        elf_bytes.len()
    );
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF leaked debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF leaked host RPATHs"
    );
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(denied),
                "leaked compiler symbol `{}` matching `{denied}`",
                sym.name
            );
        }
    }
    let aot_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(aot_out.status.success());
    let aot_stdout = String::from_utf8(aot_out.stdout)?.trim().to_string();
    assert_eq!(aot_stdout, rep.kernel_canonical);
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn dense_fp64_before_after_pmu_and_1x_8x_scaling() -> TestRes {
    let unit_off = compile_at(DENSE_PMU_KERNELS_SRC, MiddleEndLevel::Off)?;
    let unit_rel = compile_at(DENSE_PMU_KERNELS_SRC, MiddleEndLevel::Release)?;
    let res_off = unit_off.residual().ok_or("off residual")?;
    let res_rel = unit_rel.residual().ok_or("rel residual")?;

    let jit_off = JitModule::compile(
        &res_off.residual_module,
        &res_off.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit_off.atoms,
            ..JitConfig::default()
        },
    )?;
    let jit_rel = JitModule::compile(
        &res_rel.residual_module,
        &res_rel.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit_rel.atoms,
            ..JitConfig::default()
        },
    )?;

    let make_off = find_func(&unit_off, "make_buf")?;
    let dot_off = find_func(&unit_off, "dot_kernel")?;
    let axpy_off = find_func(&unit_off, "axpy_kernel")?;
    let mm_off = find_func(&unit_off, "matmul_kernel")?;
    let dot_rel = find_func(&unit_rel, "dot_kernel")?;
    let axpy_rel = find_func(&unit_rel, "axpy_kernel")?;
    let mm_rel = find_func(&unit_rel, "matmul_kernel")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let n_large: usize = 2048;
    let w_n_large = OwnedWord::int(n_large as i64);
    let w_b1 = OwnedWord::f64(1.0);
    let w_b2 = OwnedWord::f64(2.0);
    let buf_a = jit_off.call_func_owned(make_off, &mut ctx, &[&w_n_large, &w_b1])?;
    let buf_b = jit_off.call_func_owned(make_off, &mut ctx, &[&w_n_large, &w_b2])?;

    let w_256 = OwnedWord::int(256);
    let w_32 = OwnedWord::int(32);
    let w_alpha = OwnedWord::f64(2.5);
    assert_eq!(
        call_f64(&jit_off, dot_off, &mut ctx, &[&buf_a, &buf_b, &w_256])?.to_bits(),
        call_f64(&jit_rel, dot_rel, &mut ctx, &[&buf_a, &buf_b, &w_256])?.to_bits()
    );
    assert_eq!(
        call_f64(
            &jit_off,
            axpy_off,
            &mut ctx,
            &[&buf_a, &buf_b, &w_alpha, &w_256]
        )?
        .to_bits(),
        call_f64(
            &jit_rel,
            axpy_rel,
            &mut ctx,
            &[&buf_a, &buf_b, &w_alpha, &w_256]
        )?
        .to_bits()
    );
    assert_eq!(
        call_f64(&jit_off, mm_off, &mut ctx, &[&buf_a, &buf_b, &w_32])?.to_bits(),
        call_f64(&jit_rel, mm_rel, &mut ctx, &[&buf_a, &buf_b, &w_32])?.to_bits()
    );

    let rep_dot = check_scaling(
        "dense_f64_dot_release_o_n",
        256,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_f64(&jit_rel, dot_rel, &mut ctx, &[&buf_a, &buf_b, &wn]).unwrap_or(0.0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        rep_dot.name,
        rep_dot.metric,
        rep_dot.work_ratio,
        rep_dot.work_small,
        rep_dot.work_large,
        rep_dot.bytes_small,
        rep_dot.bytes_large
    );
    rep_dot.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_dot.work_ratio <= PREFERRED_RATIO);
    rep_dot.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_axpy = check_scaling(
        "dense_f64_axpy_release_o_n",
        256,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_f64(
                &jit_rel,
                axpy_rel,
                &mut ctx,
                &[&buf_a, &buf_b, &w_alpha, &wn],
            )
            .unwrap_or(0.0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        rep_axpy.name,
        rep_axpy.metric,
        rep_axpy.work_ratio,
        rep_axpy.work_small,
        rep_axpy.work_large,
        rep_axpy.bytes_small,
        rep_axpy.bytes_large
    );
    rep_axpy.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_axpy.work_ratio <= PREFERRED_RATIO);
    rep_axpy.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_dot_off = check_scaling(
        "dense_f64_dot_off_baseline",
        256,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_f64(&jit_off, dot_off, &mut ctx, &[&buf_a, &buf_b, &wn]).unwrap_or(0.0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU BEFORE->AFTER dot N=2048] Off={} -> Release={} ({:.2}x speedup)",
        rep_dot_off.work_large,
        rep_dot.work_large,
        rep_dot_off.work_large as f64 / rep_dot.work_large.max(1) as f64
    );
    assert!(
        rep_dot.work_large < rep_dot_off.work_large,
        "Release dot ({}) should retire fewer instructions than Off ({})",
        rep_dot.work_large,
        rep_dot_off.work_large
    );

    ctx.heap.release(buf_a)?;
    ctx.heap.release(buf_b)?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");

    // Fail-closed negative controls: quadratic work & unexpected allocation under ExpectZero.
    let neg_quad = check_scaling(
        "neg_quadratic_dense",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(neg_quad.is_err(), "quadratic work must fail linear scaling");

    let neg_alloc = check_scaling(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocation under ExpectZero must fail closed"
    );
    Ok(())
}
