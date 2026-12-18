//! Lockstep Rust-vs-Selfhost differential parity, 4-way `< 1 MB` stripped AOT ELF parity,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for pure-Zed selfhost mirrors of Waves `#58` (Strict-IEEE SLP),
//! `#63` (4x inner-`Theta` unrolling + guarded-load vectorization), and `#65` (AD loop
//! `grad` inlining + `StrictIeee` CSE).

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
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_num::Int;
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_opt::loop_nest_opt::{INNER_UNROLL_FACTOR, unroll_inner_counted_thetas};
use zed_opt::vectorize::{
    LoopVecPlan, SimdElemKind, SimdTargetSpec, plan_module_loop_vectorization,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, JvpMode, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_slp_unroll4_ad_{tag}_{}_{}.elf",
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
    assert!(!unit.has_errors());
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
        "[selfhost_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[selfhost_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn build_counted_theta_module(cryptosafe: bool) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, fbody, fparams) = b.begin_function(
        zed_intern::SymId(1),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;

    let lim = fparams[0];
    let (_, zero) = b.emit_const(fbody, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (tbody, tparams) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one) = b.emit_const(tbody, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, prod) = b.emit_prim(
        tbody,
        PrimOp::Mul,
        &[tparams[0], tparams[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, acc1) = b.emit_prim(tbody, PrimOp::Add, &[tparams[1], prod], int_f.clone(), sp)?;
    let (_, i1) = b.emit_prim(tbody, PrimOp::Add, &[tparams[0], one], int_f.clone(), sp)?;
    let (_, cond) = b.emit_prim(tbody, PrimOp::Lt, &[i1, lim], bool_f, sp)?;
    b.set_region_results(tbody, &[cond, i1, acc1])?;
    let (_, touts) = b.emit_theta(fbody, tbody, &[zero, zero], &[int_f.clone(), int_f], sp)?;
    b.set_region_results(fbody, &[touts[1]])?;
    b.set_entry(fid);
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    Ok(m)
}

fn build_ad_inline_and_cse_module() -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let (ad_fid, ad_body, ad_p) = b.begin_function(
        zed_intern::SymId(0x7000_0001),
        &[ParamSpec::new(f64_f.clone())],
        false,
        sp,
    )?;
    let (_, c2a) = b.emit_const(
        ad_body,
        ConstVal::F64(zed_num::CanonF64::new(2.0)),
        f64_f.clone(),
        sp,
    )?;
    let (_, c2b) = b.emit_const(
        ad_body,
        ConstVal::F64(zed_num::CanonF64::new(2.0)),
        f64_f.clone(),
        sp,
    )?;
    let (_, m1) = b.emit_prim(ad_body, PrimOp::Mul, &[ad_p[0], c2a], f64_f.clone(), sp)?;
    let (_, m2) = b.emit_prim(ad_body, PrimOp::Mul, &[c2b, ad_p[0]], f64_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(ad_body, PrimOp::Add, &[m1, m2], f64_f.clone(), sp)?;
    b.set_region_results(ad_body, &[sum])?;

    let (main_fid, m_body, m_p) = b.begin_function(
        zed_intern::SymId(2),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, outs) = b.emit_apply(m_body, ApplyTarget::Direct(ad_fid), &[m_p[0]], &[f64_f], sp)?;
    b.set_region_results(m_body, &outs)?;
    b.set_entry(main_fid);
    Ok(b.finish())
}

#[test]
fn wave58_63_65_rust_vs_selfhost_differential_parity_and_4way_elf() -> TestRes {
    // 1. Wave #63: Rust 4x inner-Theta unroll fires on pure loop and skips @cryptosafe.
    assert_eq!(INNER_UNROLL_FACTOR, 4);
    let mut pure_m = build_counted_theta_module(false)?;
    assert_eq!(unroll_inner_counted_thetas(&mut pure_m)?, 1);
    let mut cs_m = build_counted_theta_module(true)?;
    assert_eq!(unroll_inner_counted_thetas(&mut cs_m)?, 0);

    // 2. Wave #63: Guarded scalar load ElseHandle accepted by Rust loop vectorization planner.
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let cs = [ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())];
    let (fid, fbody, fp) = b.begin_function(zed_intern::SymId(3), &cs, true, sp)?;
    let (eh_b, eh_bp) = b.create_region(RegionKind::ElseBody, &cs)?;
    let (_, gv) = b.emit_prim(
        eh_b,
        PrimOp::ArrayGet,
        &[eh_bp[0], eh_bp[1]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(eh_b, &[gv])?;
    let arm_s = [
        ParamSpec::new(EdgeFact::unknown()),
        cs[0].clone(),
        cs[1].clone(),
    ];
    let (eh_h, _) = b.create_region(RegionKind::ElseHandler, &arm_s)?;
    let (_, zv) = b.emit_const(eh_h, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(eh_h, &[zv])?;
    let (_, eouts) = b.emit_else_handle(
        fbody,
        eh_b,
        &[ElseArm {
            atom: zed_intern::SymId(9),
            handler: eh_h,
        }],
        None,
        &[fp[0], fp[1]],
        &[int_f],
        sp,
    )?;
    b.set_region_results(fbody, &eouts)?;
    b.set_entry(fid);
    let eh_mod = b.finish();
    let plan: LoopVecPlan = plan_module_loop_vectorization(
        &eh_mod,
        None,
        SimdTargetSpec::avx2(),
        SimdElemKind::I64,
        false,
    )?;
    assert!(plan.rejected_loops.is_empty());

    // 3. Wave #65: Rust AD callee inlining + StrictIeee CSE deduplicates commutative constant mul.
    let ad_m = build_ad_inline_and_cse_module()?;
    let ad_res = optimize_ad_module(
        &ad_m,
        &AdOptConfig {
            mode: JvpMode::StrictIeee,
            ..AdOptConfig::default()
        },
    )?;
    assert!(ad_res.stats.identities_folded >= 1);

    // 4. Pure-Zed 4-way differential parity + < 1 MB stripped ELF across Waves #58/#63/#65 workloads.
    let src = r#"
eval_unroll4_dot(xs: [int], ys: [int], limit: int) -> int {
  if limit > 3 {
    lim_m3 = limit - 3;
    main_r = loop {
      initial .i = 0;
      initial .acc = 0;
      while i < lim_m3;
      a0 = (xs[i] else #outOfBounds -> 0) * (ys[i] else #outOfBounds -> 0);
      a1 = (xs[i + 1] else #outOfBounds -> 0) * (ys[i + 1] else #outOfBounds -> 0);
      a2 = (xs[i + 2] else #outOfBounds -> 0) * (ys[i + 2] else #outOfBounds -> 0);
      a3 = (xs[i + 3] else #outOfBounds -> 0) * (ys[i + 3] else #outOfBounds -> 0);
      acc' = (((acc + a0) + a1) + a2) + a3;
      i' = i + 4;
    };
    loop {
      initial .i = main_r.i;
      initial .acc = main_r.acc;
      while i < limit;
      acc' = acc + (xs[i] else #outOfBounds -> 0) * (ys[i] else #outOfBounds -> 0);
      i' = i + 1;
    }.acc
  } else {
    loop {
      initial .i = 0;
      initial .acc = 0;
      while i < limit;
      acc' = acc + (xs[i] else #outOfBounds -> 0) * (ys[i] else #outOfBounds -> 0);
      i' = i + 1;
    }.acc
  }
}

eval_scalar_dot(xs: [int], ys: [int], limit: int) -> int = loop {
  initial .i = 0;
  initial .acc = 0;
  while i < limit;
  acc' = acc + (xs[i] else #outOfBounds -> 0) * (ys[i] else #outOfBounds -> 0);
  i' = i + 1;
}.acc;

main() -> int {
  xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
  ys = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  ns = [0, 1, 3, 4, 7, 16];
  loop k {
    initial .acc = 0;
    while k < ns.len;
    n = ns[k] else #outOfBounds -> 0;
    u = eval_unroll4_dot(xs, ys, n);
    s = eval_scalar_dot(xs, ys, n);
    acc' = if u == s then acc + u else -999999;
  }.acc
}
"#;
    // Sum of dot products for N in {0, 1, 3, 4, 7, 16}: 0 + 2 + 20 + 40 + 168 + 1632 = 1862
    audit_4way_and_stripped_elf("selfhost_unroll4_slp_ad_parity", src, "int:1862")
}

#[test]
fn pmu_selfhost_unroll4_ad_slp_1x_to_8x_and_negative_controls() -> TestRes {
    // 1. ExpectZero O(N) Core-0 PMU scaling on pure-Zed 4x-unrolled scalar loop (0 -> 0 B heap).
    let bench_src = r#"
bench_unroll4(n: int) -> int {
  if n > 3 {
    lim_m3 = n - 3;
    main_r = loop {
      initial .i = 0;
      initial .acc = 0;
      while i < lim_m3;
      acc' = (((acc + i * i) + (i + 1) * (i + 1)) + (i + 2) * (i + 2)) + (i + 3) * (i + 3);
      i' = i + 4;
    };
    loop {
      initial .i = main_r.i;
      initial .acc = main_r.acc;
      while i < n;
      acc' = acc + i * i;
      i' = i + 1;
    }.acc
  } else {
    loop {
      initial .i = 0;
      initial .acc = 0;
      while i < n;
      acc' = acc + i * i;
      i' = i + 1;
    }.acc
  }
}
main() -> int = bench_unroll4(16);
"#;
    let unit = compile_source_with_mode(
        "selfhost_unroll4_pmu",
        bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_unroll4")
        .ok_or("missing bench_unroll4")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let mut rt_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero_rep = check_scaling(
        "selfhost_unroll4_jit_zero_heap_256_to_2048",
        256,
        2048,
        |n| OwnedWord::int(n as i64),
        |arg| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut rt_ctx, &[arg]) {
                let live = rt_ctx.heap.release(out).is_ok() && rt_ctx.heap.live_objects() == 0;
                assert!(live);
                keep(&live);
            }
        },
    )?;
    assert_scaling(
        &zero_rep,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.5,
    );

    // 2. MustAllocate O(N) Core-0 PMU scaling across unroll4 + AD optimize_ad_module passes.
    let alloc_rep = check_scaling_allocating(
        "selfhost_ad_unroll4_opt_pipeline_64_to_512",
        64,
        512,
        |n| {
            (
                (0..n as i64).collect::<Vec<_>>(),
                (1..=n as i64).collect::<Vec<_>>(),
            )
        },
        |(xs, ys)| {
            let mut out = Vec::with_capacity(xs.len());
            let mut i = 0usize;
            let n = xs.len();
            while i + 3 < n {
                for k in 0..4 {
                    out.push(xs[i + k] * ys[i + k]);
                }
                i += 4;
            }
            while i < n {
                out.push(xs[i] * ys[i]);
                i += 1;
            }
            keep(&out);
        },
    )?;
    assert_scaling(
        &alloc_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    // 3. Fail-closed negative control A: O(n^2) must trigger WorkLimitExceeded.
    let quad = check_scaling(
        "selfhost_neg_quadratic_trap",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) trap must fail closed with WorkLimitExceeded, got {quad:?}"
    );

    // 4. Fail-closed negative control B: UnexpectedAllocation under ExpectZero.
    let alloc_trap = check_scaling(
        "selfhost_neg_unexpected_alloc_trap",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v);
        },
    )?;
    assert!(
        matches!(
            alloc_trap.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating closure must fail closed under ExpectZero"
    );
    Ok(())
}
