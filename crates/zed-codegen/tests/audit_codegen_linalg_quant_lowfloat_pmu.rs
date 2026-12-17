//! 4-way stripped-ELF parity, edge-case soundness, Core-0 PMU `1x -> 8x` scaling,
//! and negative controls for `linalg`, `quant_simd`, `low_float_emit`, and `approx_math`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, check_scaling,
    check_scaling_allocating,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
use zed_codegen::approx_math::*;
use zed_codegen::low_float_emit::*;
use zed_codegen::quant_simd::*;
use zed_codegen::strategy::TargetKind;
use zed_codegen::*;
use zed_intern::{Interner, SymId};
use zed_kernel::Value as KVal;
use zed_num::{CanonF64, FloatFormat};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    plan_module_rc,
};

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;

static SERIAL: Mutex<()> = Mutex::new(());
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const SAMPLES: usize = 5;
const AVX2: TargetKind = TargetKind::X86_64Avx2;

struct TempDir(PathBuf);
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
fn tmp_dir(tag: &str) -> Res<TempDir> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zed_{tag}_{}_{id}", std::process::id()));
    std::fs::create_dir_all(&d)?;
    Ok(TempDir(d))
}

fn compile_jit(zir: &ZirModule, atoms: AtomTable, proof_opts: bool) -> Res<JitModule> {
    let rc = plan_module_rc(zir)?;
    let cfg = JitConfig {
        atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts: proof_opts,
    };
    Ok(JitModule::compile(zir, &rc, cfg)?)
}

fn gen_i4(n: usize) -> Vec<i8> {
    (0..n).map(|i| ((i as i32 * 5) % 15 - 8) as i8).collect()
}
fn exp_f32_spec() -> Res<RemezSpec> {
    Ok(RemezSpec {
        func: RemezFuncKind::Exp,
        float_kind: ApproxFloatKind::F32,
        domain: ApproxDomain::new(-4.0, 4.0)?,
        budget: ApproxBudget::Abs(1e-4),
        scheme: PolyEvalScheme::Horner,
    })
}
fn qjit(sym: &str, op: QuantKernelOp, cs: bool) -> Res<CompiledQuantKernel> {
    let p = QuantKernelPlan::new(sym, AVX2, op, cs, true)?;
    Ok(compile_quant_kernel_jit(&p, OptLevel::Speed)?)
}

fn verify_stripped_aot(
    elab: &zed_check::ElaboratedUnit,
    sources: &SourceMap,
    interner: &Interner,
    atoms: AtomTable,
    expected: &str,
) -> TestRes {
    let tmp = tmp_dir("lql_4way")?;
    let exe = tmp.0.join("lql_4way");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(sources),
        Some(interner),
        &cfg,
    )?;
    assert_eq!(
        (obj.debug_summary.functions, obj.debug_summary.line_rows),
        (0, 0)
    );
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(
        linked.size_bytes < 1_048_576,
        "ELF >= 1MB: {}",
        linked.size_bytes
    );
    let elf_raw = std::fs::read(&linked.path)?;
    let bad = find_disallowed_symbols(&elf_raw, COMPILER_SYMBOL_DENYLIST)?;
    assert!(bad.is_empty(), "disallowed compiler symbols: {bad:?}");
    let out = Command::new(&linked.path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success(), "AOT exit: {:?}", out.status);
    assert_eq!(
        String::from_utf8(out.stdout)?.trim(),
        format!("int:{expected}")
    );
    eprintln!("[lql_4way] stripped_aot_elf_bytes={}", linked.size_bytes);
    Ok(())
}

/// Builds a multi-function ZIR module with `n_funcs` functions containing nested
/// `Gamma` regions and `RegionParam` references to exercise `ZirView::resolve_region_param`
/// across every function during `JitModule::compile(..., OptLevel::Speed)`.
fn build_ml_scan_mod(n_funcs: usize) -> Res<(ZirModule, AtomTable)> {
    let (sp, mut mb) = (Span::synthetic(), ModuleBuilder::new());
    let (ff, int_f, bf) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let ps_fn = [ParamSpec::new(int_f.clone()), ParamSpec::new(ff.clone())];
    let gs = [ParamSpec::new(ff.clone()), ParamSpec::new(ff.clone())];
    for idx in 0..n_funcs {
        let (fid, r, ps) = mb.begin_function(SymId(1000 + idx as u32), &ps_fn, true, sp)?;
        if idx == 0 {
            mb.set_entry(fid);
        }
        let c1 = mb
            .emit_const(r, ConstVal::Int(1.into()), int_f.clone(), sp)?
            .1;
        let k2 = mb
            .emit_const(r, ConstVal::F64(CanonF64::new(2.0)), ff.clone(), sp)?
            .1;
        let cond = mb.emit_prim(r, PrimOp::Gt, &[ps[0], c1], bf.clone(), sp)?.1;
        let (g0, p0) = mb.create_region(RegionKind::GammaBranch, &gs)?;
        let a0 = mb
            .emit_prim(g0, PrimOp::Add, &[p0[0], p0[1]], ff.clone(), sp)?
            .1;
        mb.set_region_results(g0, &[a0])?;
        let (g1, p1) = mb.create_region(RegionKind::GammaBranch, &gs)?;
        let m1 = mb
            .emit_prim(g1, PrimOp::Mul, &[p1[0], p1[1]], ff.clone(), sp)?
            .1;
        mb.set_region_results(g1, &[m1])?;
        let o = mb
            .emit_gamma(
                r,
                cond,
                &[ps[1], k2],
                &[g0, g1],
                std::slice::from_ref(&ff),
                sp,
            )?
            .1;
        mb.set_region_results(r, &[o[0]])?;
    }
    let mut intr = Interner::new();
    Ok((mb.finish(), AtomTable::from_interner(&mut intr)))
}

fn log_pmu(rep: &zed_benchkit::ScalingReport, exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[lql_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work={:.2}x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn test_01_4way_parity_linalg_quant_lowfloat_approx_and_stripped_aot() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src =
        "dot4(a0: f64, a1: f64, a2: f64, a3: f64, b0: f64, b1: f64, b2: f64, b3: f64) -> f64 = \
a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3;
main() -> int = { s = dot4(1.5, -2.25, 3.75, 0.5, 2.0, 4.0, -1.0, 8.0); \
if s == -5.75 { 7 } else { 0 } };";
    let mut sources = SourceMap::new();
    let fid = sources.add_file("lql_4way.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");
    let KVal::Int(ref k_int) = elab.kernel.eval_call(main_sym, &[], &mut interner)? else {
        return Err("expected int from kernel".into());
    };
    let expected = k_int.to_string();
    assert_eq!(expected, "7");
    for proof_opts in [false, true] {
        let jit = compile_jit(&elab.module, atoms, proof_opts)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let w = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert_eq!(w.as_int().map(|n| n.to_string()), Some(expected.clone()));
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    verify_stripped_aot(&elab, &sources, &interner, atoms, &expected)?;

    let q4_op = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    let b3_op = QuantKernelOp::TernaryT158LutDot {
        pack: TernaryPack::Base3FivePerByte,
    };
    let q4_jit = qjit("q4_audit", q4_op, false)?;
    let b3_jit = qjit("b3_audit", b3_op, true)?;
    for &n in &[0usize, 1, 3, 5, 17, 31, 63, 79, 81, 257] {
        let w4 = gen_i4(n);
        let acts: Vec<i8> = (0..n)
            .map(|i| ((i as i32 * 13) % 251 - 125) as i8)
            .collect();
        let packed4 = pack_lut_quant_1d(LutQuantFormat::I4, &w4)?;
        assert_eq!(
            q4_jit.exec_lut_quant_dot(&packed4, &acts)?,
            eval_lut_quant_dot_ref(LutQuantFormat::I4, &packed4, &acts)?
        );
        let trits: Vec<i8> = (0..n).map(|i| ((i % 3) as i8) - 1).collect();
        let packed3 = pack_t1_58_base3(&trits)?;
        assert_eq!(
            b3_jit.exec_t1_58_dot(&packed3, &acts)?,
            eval_t1_58_dot_ref(TernaryPack::Base3FivePerByte, &packed3, &acts)?
        );
    }
    let (rows, n_groups) = (19usize, 7usize);
    let mv_op = QuantKernelOp::QuantLutMatvec {
        format: LutQuantFormat::I2Pair,
    };
    let mv_jit = qjit("mv_audit", mv_op, true)?;
    let cols = n_groups * 2;
    let w_mat: Vec<i8> = (0..rows * cols).map(|i| ((i % 4) as i8) - 2).collect();
    let x_vec: Vec<i8> = (0..cols)
        .map(|i| ((i as i32 * 7) % 127 - 63) as i8)
        .collect();
    let pw = pack_lut_matvec_weights(LutQuantFormat::I2Pair, rows, cols, &w_mat)?;
    let lut = build_lut_matvec_tables(LutQuantFormat::I2Pair, &x_vec);
    let (mut y_jit, mut y_ref) = (vec![0i32; rows], vec![0i32; rows]);
    mv_jit.exec_lut_matvec(rows, n_groups, &pw, &lut, &mut y_jit)?;
    eval_lut_matvec_ref(LutQuantFormat::I2Pair, rows, cols, &pw, &x_vec, &mut y_ref)?;
    assert_eq!(y_jit, y_ref);
    Ok(())
}

#[test]
fn test_02_edge_cases_nan_inf_subnormal_zero_tail_and_cryptosafe() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    use FloatFormat as F;
    let fmts = [F::F16, F::Bf16, F::F8E4M3Fn, F::F8E5M2, F::F4E2M1, F::E8M0];
    let specials: [f32; 8] = [
        0.0,
        -0.0,
        1.0,
        -1.5,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::NAN,
        f32::from_bits(1),
    ];
    let sm80 = GpuArchProfile::default_for_target(TargetKind::GpuCuda)
        .ok_or("missing default CUDA profile")?;
    for fmt in fmts {
        let _ = plan_float_lowering(TargetKind::X86_64Avx512, fmt);
        let _ = plan_float_lowering_for_gpu(TargetKind::GpuCuda, sm80, fmt);
        for &v in &specials {
            let bits =
                eval_gpu_sw_encode_f32_bits(fmt, v.to_bits(), false).ok_or("encode failed")?;
            let dec =
                f32::from_bits(eval_gpu_sw_decode_f32_bits(fmt, bits).ok_or("decode failed")?);
            if v.is_nan() && !matches!(fmt, FloatFormat::F4E2M1) {
                assert!(dec.is_nan(), "NaN must remain NaN for {fmt:?}");
            }
        }
    }

    let spec = exp_f32_spec()?;
    assert_eq!(
        select_remez_plan("exp_cs", spec, AVX2, true),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    );
    let r_plan = select_remez_plan("exp_f32", spec, AVX2, false)?;
    let r_jit = compile_approx_kernel_jit(&r_plan, OptLevel::Speed)?;
    let xs32 = [-4.0f32, -0.0, 0.0, 1.0, 4.0, f32::NAN];
    let mut ys32 = [0.0f32; 6];
    exec_approx_f32_jit(&r_jit, &xs32, &mut ys32)?;
    assert!(ys32[5].is_nan());
    for i in 0..5 {
        let exact = eval_approx_func_exact(RemezFuncKind::Exp, f64::from(xs32[i])) as f32;
        assert!((ys32[i] - exact).abs() <= 2e-3, "remez err at {i}");
    }

    let pwl_plan = synthesize_pwl_lut(
        "tanh_pwl",
        RemezFuncKind::Tanh,
        ApproxFloatKind::F64,
        ApproxDomain::new(-3.0, 3.0)?,
        ApproxBudget::Abs(1e-3),
        AVX2,
        false,
    )?;
    let pwl_jit = compile_approx_kernel_jit(&pwl_plan, OptLevel::Speed)?;
    let xs64 = [-3.0f64, -0.0, 0.0, 1.5, f64::NAN];
    let mut ys64 = [0.0f64; 5];
    exec_approx_f64_jit(&pwl_jit, &xs64, &mut ys64)?;
    assert!(ys64[4].is_nan());

    let n_plan = select_newton_plan(
        "rcp_f64",
        NewtonFuncKind::Rcp,
        ApproxFloatKind::F64,
        ApproxBudget::Rel(1e-12),
        AVX2,
        false,
    )?;
    let n_jit = compile_approx_kernel_jit(&n_plan, OptLevel::Speed)?;
    let n_in = [
        -0.0f64,
        0.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        2.5,
        f64::from_bits(1),
    ];
    let mut n_out = [0.0f64; 7];
    exec_approx_f64_jit(&n_jit, &n_in, &mut n_out)?;
    assert!(n_out[0].is_infinite() && n_out[0].is_sign_negative());
    assert!(n_out[1].is_infinite() && n_out[1].is_sign_positive());
    assert_eq!(n_out[2].to_bits(), 0.0f64.to_bits());
    assert_eq!(n_out[3].to_bits(), (-0.0f64).to_bits());
    assert!(n_out[4].is_nan());
    assert!((n_out[5] - eval_newton_func_exact(NewtonFuncKind::Rcp, 2.5)).abs() <= 1e-12);
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_linalg_quant_lowfloat_approx() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let ml_rep = check_scaling_allocating(
        "linalg_ml_match_module_scan",
        16,
        SAMPLES,
        build_ml_scan_mod,
        |built| {
            let Ok((zir, atoms)) = built else { return 0 };
            let Ok(jit) = compile_jit(zir, *atoms, false) else {
                return 0;
            };
            black_box(jit.func_by_name(SymId(1000)).is_some() as usize)
        },
    )?;
    log_pmu(&ml_rep, BytesExpectation::MustAllocate)?;
    let q4_op = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    let q4_jit = qjit("q4_pmu", q4_op, false)?;
    let q4_rep = check_scaling(
        "quant_simd_i4_lut_dot",
        4_096,
        SAMPLES,
        |n| {
            let w = gen_i4(n);
            let a: Vec<i8> = (0..n)
                .map(|i| ((i as i32 * 11) % 251 - 125) as i8)
                .collect();
            (
                pack_lut_quant_1d(LutQuantFormat::I4, &w).unwrap_or_default(),
                a,
            )
        },
        |(pw, a)| black_box(q4_jit.exec_lut_quant_dot(pw, a).unwrap_or(0)),
    )?;
    log_pmu(&q4_rep, BytesExpectation::ExpectZero)?;

    let b3_op = QuantKernelOp::TernaryT158LutDot {
        pack: TernaryPack::Base3FivePerByte,
    };
    let b3_jit = qjit("b3_pmu", b3_op, true)?;
    let b3_rep = check_scaling(
        "quant_simd_base3_t158_dot",
        4_096,
        SAMPLES,
        |n| {
            let t: Vec<i8> = (0..n).map(|i| ((i % 3) as i8) - 1).collect();
            let a: Vec<i8> = (0..n)
                .map(|i| ((i as i32 * 11) % 251 - 125) as i8)
                .collect();
            (pack_t1_58_base3(&t).unwrap_or_default(), a)
        },
        |(pw, a)| black_box(b3_jit.exec_t1_58_dot(pw, a).unwrap_or(0)),
    )?;
    log_pmu(&b3_rep, BytesExpectation::ExpectZero)?;

    let r_plan = select_remez_plan("exp_pmu", exp_f32_spec()?, AVX2, false)?;
    let r_jit = compile_approx_kernel_jit(&r_plan, OptLevel::Speed)?;
    let ap_rep = check_scaling(
        "approx_math_remez_exp_f32",
        2_048,
        SAMPLES,
        |n| {
            let xs: Vec<f32> = (0..n)
                .map(|i| -4.0 + 8.0 * (i as f32) / (n as f32))
                .collect();
            (xs, RefCell::new(vec![0.0f32; n]))
        },
        |(xs, out)| {
            let mut dst = out.borrow_mut();
            let _ = exec_approx_f32_jit(&r_jit, xs, &mut dst);
            black_box(dst.first().copied().unwrap_or(0.0).to_bits())
        },
    )?;
    log_pmu(&ap_rep, BytesExpectation::ExpectZero)
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(quad.map_or(true, |r| r.work_ratio > HARD_LIMIT_RATIO));
    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_expect_zero",
        1_024,
        SAMPLES,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc",
        2_048,
        SAMPLES,
        |n| n,
        |&n| black_box((0..n as u64).fold(0u64, |a, i| a.wrapping_add(black_box(i)))),
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
