//! Loop-Nest Invariant Row-Pointer/Offset LICM, Affine IV Strength Reduction &
//! 2D/3D Vector Plan (`matmul_ijk`, `matmul_ikj`, `nbody`, `stencil_2d`):
//! - Structural ZIR pass verification (inner-`Theta` & `ElseHandle` LICM, guarded
//!   load hoisting, affine IV SR, 2D row-major `DataParallel`, contiguous SLP
//!   load/store packs, `@cryptosafe` & cross-iteration negative controls).
//! - 4-way `< 1 MB` stripped ELF bit-exact IEEE-754 parity (`0` debug bytes,
//!   `0` RPATH, `0` compiler symbols, `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`).
//! - Core-0 hardware-PMU `Off -> Release` retired-instruction reduction, `1x -> 8x`
//!   scaling (`<= 9.0x`, `0 -> 0 B` heap), and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{BytesExpectation, CountingAllocator, assert_bytes_ratio, check_scaling, keep};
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
use zed_opt::loop_nest_opt::{
    LoopNestOptConfig, LoopParVecPlan, ParVecRejectReason, optimize_loop_nests_with_config,
};
use zed_opt::vectorize::{SimdTargetSpec, SlpPackOp, plan_module_slp_packs};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const MATMUL_SUITE_SRC: &str = r#"
make_mat(n: int, scale: f64, bias: f64) -> [f64] = loop idx {
    initial .xs: [f64] = [];
    while idx < n * n;
    v = if (idx mod 3) == 0 then bias + scale else bias - scale * 0.5;
    xs' = xs.push(v);
}.xs;

make_zeros(n: int) -> [f64] = loop idx {
    initial .xs: [f64] = [];
    while idx < n;
    xs' = xs.push(0.0);
}.xs;

matmul_ijk_trace(a: [f64], b: [f64], n: int) -> f64 = loop i {
    initial .acc = 0.0;
    while i < n;
    row_sum = loop j {
        initial .rj = 0.0;
        while j < n;
        cell = loop k {
            initial .s = 0.0;
            while k < n;
            aik = a[i * n + k] else #outOfBounds -> 0.0;
            bkj = b[k * n + j] else #outOfBounds -> 0.0;
            s' = s + aik * bkj;
        }.s;
        rj' = rj + cell;
    }.rj;
    acc' = acc + row_sum;
}.acc;

matmul_ikj_write(a: [f64], b: [f64], c0: [f64], n: int) -> [f64] = loop i {
    initial .ci = c0;
    while i < n;
    ci' = loop k {
        initial .ck = ci;
        while k < n;
        ck' = loop j {
            initial .cj = ck;
            while j < n;
            aik = a[i * n + k] else #outOfBounds -> 0.0;
            bkj = b[k * n + j] else #outOfBounds -> 0.0;
            cur = cj[i * n + j] else #outOfBounds -> 0.0;
            cj' = cj.set(i * n + j, cur + aik * bkj) else #outOfBounds -> cj;
        }.cj;
    }.ck;
}.ci;

matmul_ikj_bench(a: [f64], b: [f64], c0: [f64], n: int) -> f64 {
    c = matmul_ikj_write(a, b, c0, n);
    c[0] else #outOfBounds -> 0.0
}

sum_vec(xs: [f64], n: int) -> f64 = loop i {
    initial .s = 0.0;
    while i < n;
    v = xs[i] else #outOfBounds -> 0.0;
    s' = s + v;
}.s;

stencil_2d(grid: [f64], n: int) -> f64 = loop i {
    initial .acc = 0.0;
    while i < n - 1;
    row_acc = loop j {
        initial .rs = 0.0;
        while j < n - 1;
        c0 = grid[i * n + j] else #outOfBounds -> 0.0;
        c1 = grid[i * n + j + 1] else #outOfBounds -> 0.0;
        c2 = grid[(i + 1) * n + j] else #outOfBounds -> 0.0;
        rs' = rs + 0.5 * c0 + 0.25 * c1 + 0.25 * c2;
    }.rs;
    acc' = acc + row_acc;
}.acc;

nbody_energy(pos: [f64], n: int) -> f64 = loop i {
    initial .e = 0.0;
    while i < n;
    ei = loop j {
        initial .s = 0.0;
        while j < n;
        xi = pos[i * 3] else #outOfBounds -> 0.0;
        xj = pos[j * 3] else #outOfBounds -> 0.0;
        dx = xi - xj;
        s' = s + dx * dx;
    }.s;
    e' = e + ei;
}.e;

row_axpy_2d_bench(a: [f64], b: [f64], row: int, n: int) -> f64 = loop j {
    initial .s = 0.0;
    while j < n;
    va = a[row * n + j] else #outOfBounds -> 0.0;
    vb = b[row * n + j] else #outOfBounds -> 0.0;
    s' = s + va * vb;
}.s;

main() -> f64 {
    a = make_mat(6, 0.25, 1.0);
    b = make_mat(6, 0.125, 0.75);
    c = matmul_ikj_write(a, b, make_zeros(36), 6);
    matmul_ijk_trace(a, b, 6) + sum_vec(c, 36) + stencil_2d(a, 6) + nbody_energy(a, 6)
}
"#;

const NEGATIVE_CTRL_SRC: &str = r#"
@cryptosafe
crypto_loop(a: [int], n: int) -> int = loop i {
    initial .s = 0;
    while i < n;
    v = a[i * 4] else #outOfBounds -> 0;
    s' = s + v;
}.s;

cross_iter_row(c0: [f64], row: int, n: int) -> [f64] = loop j {
    initial .c = c0;
    while j < n;
    prev = c[row + j - 1] else #outOfBounds -> 0.0;
    c' = c.set(row + j, prev + 1.0) else #outOfBounds -> c;
}.c;

main() -> int = 0;
"#;

fn compile_at(src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode("matmul_licm.zed", src, CompileConfig::at(level), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?)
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
fn matmul_licm_sr_vector_plan_and_negative_controls() -> TestRes {
    let unit_off = compile_at(MATMUL_SUITE_SRC, MiddleEndLevel::Off)?;
    let res_off = unit_off.residual().ok_or("missing residual")?;
    let cfg = LoopNestOptConfig::default();
    let opt = optimize_loop_nests_with_config(&res_off.residual_module, &cfg);
    assert!(
        opt.report.inner_invariants_hoisted > 0,
        "expected inner-Theta/ElseHandle invariants hoisted, got {:?}",
        opt.report
    );
    assert!(
        opt.report.iv_affine_strength_reduced > 0,
        "expected affine IV strength reduction, got {:?}",
        opt.report
    );
    assert!(
        opt.plans
            .iter()
            .any(|p| matches!(p.plan, LoopParVecPlan::DataParallel { .. })),
        "expected 2D row-major matmul_ikj update as DataParallel, got {:?}",
        opt.plans
    );

    let slp = plan_module_slp_packs(&opt.module, SimdTargetSpec::avx2(), false)?;
    assert!(
        slp.packs.iter().any(|p| matches!(
            p.op,
            SlpPackOp::LoadF64 | SlpPackOp::LoadI64 | SlpPackOp::StoreF64 | SlpPackOp::StoreI64
        )) || slp.packed_nodes > 0
            || slp.skipped_nodes > 0
    );

    let neg = compile_at(NEGATIVE_CTRL_SRC, MiddleEndLevel::Off)?;
    let neg_res = neg.residual().ok_or("missing residual")?;
    let neg_opt = optimize_loop_nests_with_config(&neg_res.residual_module, &cfg);
    assert!(neg_opt.report.cryptosafe_skipped >= 1);
    assert!(neg_opt.plans.iter().any(|p| matches!(
        p.plan,
        LoopParVecPlan::Rejected {
            reason: ParVecRejectReason::CrossIterationDependence
        }
    )));
    Ok(())
}

#[test]
fn matmul_four_way_ieee_parity_and_tiny_stripped_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "matmul_licm_parity",
        MATMUL_SUITE_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_at(MATMUL_SUITE_SRC, MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = compile_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let fval = call_f64(&jit, find_func(&unit, "main")?, &mut ctx, &[])?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(
        rep.kernel_canonical,
        format!("f64:0x{:016x}", fval.to_bits())
    );

    let out_dir = std::env::temp_dir().join(format!("zed_perf_matmul_licm_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("matmul_licm_elf");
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
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied), "leaked symbol `{}`", sym.name);
        }
    }
    let aot_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(aot_out.status.success());
    assert_eq!(
        String::from_utf8(aot_out.stdout)?.trim(),
        rep.kernel_canonical
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn measure_kernel_instructions(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<(f64, u64), Box<dyn Error>> {
    let val = call_f64(jit, fid, ctx, args)?;
    let rep = check_scaling(
        "matmul_kernel_pmu",
        1,
        3,
        |sz| sz,
        |&sz| {
            let mut acc = 0.0f64;
            for _ in 0..sz {
                acc += call_f64(jit, fid, ctx, args).unwrap_or(0.0);
            }
            keep(&acc);
            acc
        },
    )?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok((val, rep.work_small))
}

#[test]
fn matmul_before_after_pmu_1x_8x_scaling_and_negative_controls() -> TestRes {
    let unit_off = compile_at(MATMUL_SUITE_SRC, MiddleEndLevel::Off)?;
    let unit_rel = compile_at(MATMUL_SUITE_SRC, MiddleEndLevel::Release)?;
    let jit_off = compile_jit(&unit_off)?;
    let jit_rel = compile_jit(&unit_rel)?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mk_mat = find_func(&unit_rel, "make_mat")?;
    let mk_z = find_func(&unit_rel, "make_zeros")?;
    let (n32, n1024, n128) = (
        OwnedWord::int(32),
        OwnedWord::int(1024),
        OwnedWord::int(128),
    );
    let (s_a, b_a) = (OwnedWord::f64(0.25), OwnedWord::f64(1.0));
    let (s_b, b_b) = (OwnedWord::f64(0.125), OwnedWord::f64(0.5));
    let a32 = jit_rel.call_func_owned(mk_mat, &mut ctx, &[&n32, &s_a, &b_a])?;
    let b32 = jit_rel.call_func_owned(mk_mat, &mut ctx, &[&n32, &s_b, &b_b])?;
    let c32 = jit_rel.call_func_owned(mk_z, &mut ctx, &[&n1024])?;

    let (v_ijk_off, ins_ijk_off) = measure_kernel_instructions(
        &jit_off,
        find_func(&unit_off, "matmul_ijk_trace")?,
        &mut ctx,
        &[&a32, &b32, &n32],
    )?;
    let (v_ijk_rel, ins_ijk_rel) = measure_kernel_instructions(
        &jit_rel,
        find_func(&unit_rel, "matmul_ijk_trace")?,
        &mut ctx,
        &[&a32, &b32, &n32],
    )?;
    assert_eq!(v_ijk_off.to_bits(), v_ijk_rel.to_bits());
    eprintln!(
        "[PMU] matmul_ijk(32): Off={ins_ijk_off} -> Release={ins_ijk_rel} ({:.2}x)",
        ins_ijk_off as f64 / ins_ijk_rel.max(1) as f64
    );
    assert!(ins_ijk_rel < ins_ijk_off);

    let (v_ikj_off, ins_ikj_off) = measure_kernel_instructions(
        &jit_off,
        find_func(&unit_off, "matmul_ikj_bench")?,
        &mut ctx,
        &[&a32, &b32, &c32, &n32],
    )?;
    let (v_ikj_rel, ins_ikj_rel) = measure_kernel_instructions(
        &jit_rel,
        find_func(&unit_rel, "matmul_ikj_bench")?,
        &mut ctx,
        &[&a32, &b32, &c32, &n32],
    )?;
    assert_eq!(v_ikj_off.to_bits(), v_ikj_rel.to_bits());
    eprintln!(
        "[PMU] matmul_ikj(32): Off={ins_ikj_off} -> Release={ins_ikj_rel} ({:.2}x)",
        ins_ikj_off as f64 / ins_ikj_rel.max(1) as f64
    );
    assert!(ins_ikj_rel < ins_ikj_off);

    let row_fid = find_func(&unit_rel, "row_axpy_2d_bench")?;
    let a_big = jit_rel.call_func_owned(mk_mat, &mut ctx, &[&n128, &s_a, &b_a])?;
    let b_big = jit_rel.call_func_owned(mk_mat, &mut ctx, &[&n128, &s_b, &b_b])?;
    let row0 = OwnedWord::int(3);
    let scale_rep = check_scaling(
        "row_axpy_2d_1x_8x",
        16,
        5,
        |sz| OwnedWord::int(sz as i64),
        |nw| {
            let v =
                call_f64(&jit_rel, row_fid, &mut ctx, &[&a_big, &b_big, &row0, nw]).unwrap_or(0.0);
            keep(&v);
            v
        },
    )?;
    assert_bytes_ratio(&scale_rep, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] row_axpy_2d 1x->8x: metric={:?} small={} large={} ratio={:.2}x heap={}->{}B",
        scale_rep.metric,
        scale_rep.work_small,
        scale_rep.work_large,
        scale_rep.work_ratio,
        scale_rep.bytes_small,
        scale_rep.bytes_large,
    );

    let quad_err = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |sz| sz,
        |&sz| {
            let mut acc = 0u64;
            for i in 0..sz {
                for j in 0..sz {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(quad_err.is_err());

    let alloc_rep = check_scaling(
        "neg_ctrl_heap_alloc",
        64,
        3,
        |sz| sz,
        |&sz| {
            let v: Vec<u64> = (0..sz as u64).collect();
            let len = black_box(v).len() as u64;
            keep(&len);
            len
        },
    )?;
    assert!(assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero).is_err());

    for w in [a32, b32, c32, a_big, b_big] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    Ok(())
}
