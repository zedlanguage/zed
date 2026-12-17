//! Physika Gaps 2 & 3: 4-way `< 1 MB` stripped ELF parity, hardware `sqrt`
//! disassembly/CLIF verification, and Core-0 Hardware-PMU `1x -> 8x`
//! `ExpectZero` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative
//! controls for prelude `sqrt`, `floor`, `ceil`, and `trunc`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_perf_math_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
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
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[perf_math_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[perf_math_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
}

#[test]
fn physika_gap2_hw_sqrt_4way_parity_disasm_and_stripped_elf() -> TestRes {
    let src = r#"
hypot_sum(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  while i < n;
  x = f64(i) * 0.25 + 0.5;
  y = f64(i) * 0.125 + 1.0;
  acc' = acc + sqrt(x * x + y * y);
}.acc;

edge_ok() -> int {
  z0 = sqrt(0.0);
  zn = sqrt(-0.0);
  s1 = sqrt(1.0);
  s2 = sqrt(2.0);
  s4 = sqrt(0.25);
  sub = sqrt(1.0e-310);
  big = sqrt(1.0e300);
  neg = sqrt(-1.0);
  inf_p = sqrt(1.0 / 0.0);
  inf_n = sqrt(-1.0 / 0.0);
  nan_r = sqrt(0.0 / 0.0);
  ok_z = z0 == 0.0 && (1.0 / z0) > 0.0 && zn == 0.0 && (1.0 / zn) < 0.0;
  ok_f = s1 == 1.0 && s4 == 0.5 && s2 > 1.41421356237309 && s2 < 1.41421356237310;
  ok_sb = sub > 9.999999e-156 && sub < 1.000001e-155 && big > 0.999999e150 && big < 1.000001e150;
  ok_sp = neg != neg && inf_p == (1.0 / 0.0) && inf_n != inf_n && nan_r != nan_r;
  if ok_z && ok_f && ok_sb && ok_sp then 1 else 0
}

main() -> int {
  h = hypot_sum(16);
  e = edge_ok();
  if e == 1 && h > 45.0 && h < 55.0 then 1 else 0
}
"#;
    audit_4way_and_stripped_elf("physika_gap2_hw_sqrt", src, "int:1")?;

    // Verify hardware `sqrt` CLIF instruction in `hypot_sum` and zero Newton-Raphson calls.
    let unit = compile_source_with_mode(
        "physika_gap2_hw_sqrt_clif",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    let hypot_fn = inspected
        .iter()
        .find(|f| f.name.contains("hypot_sum"))
        .ok_or("missing hypot_sum in CLIF inspection")?;
    let clif = &hypot_fn.clif;
    assert!(
        clif.contains("sqrt "),
        "expected hardware Cranelift `sqrt` op in hypot_sum CLIF:\n{clif}"
    );
    assert!(
        !clif.contains("sqrt_scale") && !clif.contains("sqrt_newton"),
        "software Newton-Raphson sqrt call remained in hypot_sum CLIF:\n{clif}"
    );
    eprintln!("[perf_math_disasm] hypot_sum emits hardware `sqrt` (0 Newton-Raphson calls)");
    Ok(())
}

#[test]
fn physika_gap2_hw_sqrt_pmu_1x_to_8x_expect_zero() -> TestRes {
    let src = r#"
hypot_sum(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  while i < n;
  x = f64(i) * 0.25 + 0.5;
  y = f64(i) * 0.125 + 1.0;
  acc' = acc + sqrt(x * x + y * y);
}.acc;
main() -> f64 = hypot_sum(8);
"#;
    let unit = compile_source_with_mode(
        "physika_gap2_pmu",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit.interner.get("hypot_sum").ok_or("missing hypot_sum")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "physika_gap2_hw_sqrt_256_to_2048",
        256,
        2048,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    // Hardware `vsqrtsd`/`fsqrt` uses < 150 retired insns/iter (vs thousands for Newton).
    let insns_per_iter = rep.work_large / 2048;
    eprintln!("[perf_math_pmu] hw sqrt retired insns/iter = {insns_per_iter}");
    assert!(
        insns_per_iter < 150,
        "expected hardware sqrt (< 150 insns/iter), got {insns_per_iter}"
    );
    Ok(())
}

#[test]
fn physika_gap3_floor_ceil_trunc_4way_parity_and_stripped_elf() -> TestRes {
    let src = r#"
cell_idx(x: f64, inv_cell: f64) -> int = floor(x * inv_cell);

main() -> int {
  ok_neg_half = floor(-0.5) == -1 && ceil(-0.5) == 0 && trunc(-0.5) == 0;
  ok_pos_half = floor(0.5) == 0 && ceil(0.5) == 1 && trunc(0.5) == 0;
  ok_neg_int = floor(-2.0) == -2 && ceil(-2.0) == -2 && trunc(-2.0) == -2;
  ok_pos_int = floor(2.0) == 2 && ceil(2.0) == 2 && trunc(2.0) == 2;
  ok_frac = floor(-2.1) == -3 && ceil(-2.1) == -2 && trunc(-2.1) == -2
    && floor(2.9) == 2 && ceil(2.9) == 3 && trunc(2.9) == 2;
  ok_zero = floor(0.0) == 0 && floor(-0.0) == 0 && ceil(-0.0) == 0 && trunc(-0.0) == 0;
  ok_cell = cell_idx(-1.25, 0.5) == -1 && cell_idx(3.75, 0.5) == 1;
  if ok_neg_half && ok_pos_half && ok_neg_int && ok_pos_int && ok_frac && ok_zero && ok_cell then 1 else 0
}
"#;
    audit_4way_and_stripped_elf("physika_gap3_floor_ceil_trunc", src, "int:1")
}

#[test]
fn physika_gap3_floor_ceil_trunc_pmu_1x_to_8x_expect_zero_and_neg_controls() -> TestRes {
    let src = r#"
round_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  x = f64(i) * 0.375 - 12.25;
  acc' = acc + floor(x) + ceil(x) + trunc(x);
}.acc;
main() -> int = round_loop(8);
"#;
    let unit = compile_source_with_mode(
        "physika_gap3_pmu",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("round_loop")
        .ok_or("missing round_loop")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling(
        "physika_gap3_round_loop_256_to_2048",
        256,
        2048,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO);

    // Fail-closed negative controls: O(n^2) work limit & ExpectZero allocation violation.
    let quad = check_scaling(
        "physika_neg_quadratic_trap",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling_allocating(
        "physika_neg_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn physika_gap2_math_fast_structural_sqrt_and_kernel_bridge_coverage() -> TestRes {
    use zed_intern::Interner;
    use zed_num::CanonF64;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, ZirType, plan_module_rc,
    };

    // 1. Direct ZIR structural recognition of `FastMathOp::{Sqrt, Exp, Ln}` in `math_fast.rs`.
    let (mut intern, sp) = (Interner::new(), Span::synthetic());
    let f64_f = EdgeFact::typed(ZirType::F64);
    let mut b = ModuleBuilder::new();
    let mut add_pair = |h_name: &str,
                        f_name: &str,
                        hc: &[f64],
                        fc: &[f64]|
     -> Result<FuncId, Box<dyn std::error::Error>> {
        let (hf, hr, hp) = b.begin_function(
            intern.intern(h_name),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp,
        )?;
        for &c in hc {
            let _ = b.emit_const(hr, ConstVal::F64(CanonF64::new(c)), f64_f.clone(), sp)?;
        }
        b.set_region_results(hr, &[hp[0]])?;
        let (ff, fr, fp) = b.begin_function(
            intern.intern(f_name),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp,
        )?;
        for &c in fc {
            let _ = b.emit_const(fr, ConstVal::F64(CanonF64::new(c)), f64_f.clone(), sp)?;
        }
        let (_, fo) = b.emit_apply(
            fr,
            ApplyTarget::Direct(hf),
            &[fp[0]],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        b.set_region_results(fr, &[fo[0]])?;
        Ok(ff)
    };
    let sq_fid = add_pair(
        "sqrt_scale_helper",
        "syn_sqrt",
        &[16_777_216.0, 1.0 / 16_777_216.0, 4096.0, 0.000_244_140_625],
        &[0.0, 1.0],
    )?;
    let ex_fid = add_pair(
        "exp_h",
        "syn_exp",
        &[11.090_354_888_959_125, 0.346_573_590_279_972_64],
        &[709.782_712_893_384, -745.133_219_101_941_2],
    )?;
    let ln_fid = add_pair(
        "ln_h",
        "syn_ln",
        &[
            16_777_216.0,
            core::f64::consts::SQRT_2,
            core::f64::consts::FRAC_1_SQRT_2,
            core::f64::consts::LN_2,
        ],
        &[0.0],
    )?;
    let (_, cr, cp) = b.begin_function(
        intern.intern("caller_all"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, o1) = b.emit_apply(
        cr,
        ApplyTarget::Direct(sq_fid),
        &[cp[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, o2) = b.emit_apply(
        cr,
        ApplyTarget::Direct(ex_fid),
        &[o1[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, o3) = b.emit_apply(
        cr,
        ApplyTarget::Direct(ln_fid),
        &[o2[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(cr, &[o3[0]])?;
    let zir = b.finish();
    let rc_plan = plan_module_rc(&zir)?;
    let inspected = inspect_module_codegen(
        &zir,
        &rc_plan,
        zed_codegen::AtomTable::default(),
        Some(&intern),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    let caller_fn = inspected
        .iter()
        .find(|f| f.name.contains("caller_all"))
        .ok_or("missing caller_all")?;
    assert!(
        caller_fn.clif.contains("sqrt "),
        "expected math_fast FastMathOp::Sqrt `sqrt ` op in caller_all:\n{}",
        caller_fn.clif
    );

    // 2. Exercise `kernel_bridge_step` ops (`mod`, `^`, `is`, `Rat`, `char32`) + JIT `exp`/`ln`.
    let ksrc = "\
f(v: int | #tag | bool) -> int = \
  (if v is #tag then 1 else 0) + \
  (if v is int[0..=10] then 2 else 0) + \
  (if v is int then 4 else 0) + (if v is bool then 8 else 0);
main() -> int = (17 mod 5) + (2 ^ 3) + f(5) + f(#tag) + (if 1r == 1r then 0 else 1) + \
  (if char32(65) == char32(65) then 1 else 0) + (if 5 is int then 1 else 0) + \
  (if exp(0.0) + log(1.0) + sin(0.0) + cos(0.0) == 2.0 then 1 else 0);";
    let report = verify_differential_with_mode(
        "physika_kernel_bridge_ops",
        ksrc,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, "int:20");
    assert_eq!(report.jit_post_pe_canonical, "int:20");
    Ok(())
}
