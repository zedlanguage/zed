//! 4-way `< 1 MB` ELF parity, Core-0 PMU scaling, and fail-closed tests for `closure_defunc`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::middle_end::middle_end_defunc::{
    has_indirect_apply, run_closure_defunc_and_inline_phase_with, run_closure_defunc_pass_with,
};
use zed_driver::middle_end::{optimize_residual, run_middle_end};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, MiddleEndReport,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_opt::closure_defunc::{
    ClosureDefuncAuditReport, ClosureDefuncCertError, ClosureDefuncError, ClosureDefuncResult,
    ClosureDefuncStats, defunctionalize_known_closures,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const CAPTURING_PIPELINE_SRC: &str = r#"VAL_MOD = 1000000007;
local make_affine(a: int, b: int) -> int -> int = x -> (a * x + b) mod VAL_MOD;
run_pipeline(n: int) -> int {
  f1 = make_affine(3, 7); f2 = make_affine(5, 11);
  (0..<n).where(x -> x mod 2 == 0)
    .whereMap(x -> { y = f2(f1(x)); if y mod 3 == 0 { y } else { #none } })
    .fold(0, (acc, v) -> (acc + v) mod VAL_MOD)
}
run_affine_loop(n: int) -> int {
  f1 = make_affine(3, 7); f2 = make_affine(5, 11);
  loop i { initial .acc = 0; while i < n;
    acc' = if i mod 2 == 0 {
      y = f2(f1(i)); if y mod 3 == 0 { (acc + y) mod VAL_MOD } else { acc }
    } else { acc };
  }.acc
}
main() -> int { run_pipeline(64) + run_affine_loop(64) }"#;

const POLY_HOF_AND_MULTI_SITE_SRC: &str = r#"pub_apply(f: int -> int, x: int) -> int = f(x);
local apply_twice(f: int -> int, x: int) -> int = f(f(x));
local safe_div_fn(d: int) -> int -> (int | #divByZero) = x -> x div d;
local rec_sum_with(n: int, step: int) -> int {
  f: int -> int = x -> x + step; if n <= 0 { 0 } else { f(n) + rec_sum_with(n - 1, step) }
}
run_hof_loop(n: int, k: int) -> int {
  loop i { initial .acc = 0; while i < n; acc' = acc + apply_twice(x -> x + k, i); }.acc
}
run_switch_and_fail(flag: bool, k: int, n: int) -> int {
  op: int -> int = if flag { (x -> x + k) } else { (x -> x * k) };
  s = loop i { initial .acc = 0; while i < n; acc' = acc + op(i); }.acc;
  d_fn = safe_div_fn(k); q1 = d_fn(20) else #divByZero -> -1;
  d_zero = safe_div_fn(0); q2 = d_zero(20) else #divByZero -> -1; s + q1 + q2
}
main() -> int { run_hof_loop(32, 3) + run_switch_and_fail(true, 4, 10)
  + run_switch_and_fail(false, 2, 10) + rec_sum_with(8, 5) + pub_apply(x -> x + 1, 9) }"#;

const CRYPTOSAFE_MIXED_SRC: &str = r#"@cryptosafe cs_mix(a: int, b: int) -> int = (a * 17 + b * 31) mod 997;
local make_offset(k: int) -> int -> int = x -> x + k;
public_entry(n: int) -> int { f = make_offset(9);
  loop i { initial .acc = 0; while i < n; acc' = acc + f(i) + cs_mix(i, 3); }.acc }
main() -> int { public_entry(32) }"#;

const FUEL_BOUNDED_CLOSURE_SRC: &str = r#"local make_inc(k: int) -> int -> int = x -> x + k;
@fuel(64) fuel_run(n: int) -> int | #fuelExhausted { f = make_inc(7);
  if n <= 0 { 0 } else { f(n) + (fuel_run(n - 1) else #fuelExhausted -> 0) } }
main() -> int { fuel_run(10) else #fuelExhausted -> -1 }"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("zed_defunc_{label}_{pid}_{id}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct RtFixture(i64, RefCell<RtContext>);
impl RtFixture {
    fn new(n: usize) -> Self {
        Self(n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)))
    }
}

fn compile_jit(
    name: &str,
    src: &str,
    level: MiddleEndLevel,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::at(level), DotAssign)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get(entry).ok_or("missing entry fn")?;
    Ok((jit, sym))
}

fn verify_four_way_and_elf(name: &str, src: &str) -> TestRes {
    let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{name}");
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical, "{name}");
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{name}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    let guard = TempDirGuard::new(name)?;
    let elf_path = guard.0.join(format!("{name}_bin"));
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());

    let (jit, main_sym) = compile_jit(name, src, MiddleEndLevel::Release, "main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .ok_or("expected int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(format!("int:{val}"), rep.kernel_canonical);
    eprintln!(
        "[perf_defunc_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        rep.kernel_canonical, audit.total_bytes
    );
    Ok(())
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[perf_defunc_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {} B",
        r.name, r.metric, r.work_ratio, r.work_small, r.work_large, r.bytes_small, r.bytes_large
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

fn measure_jit_1arg(
    label: &str,
    jit: &JitModule,
    sym: zed_intern::SymId,
    extra: Option<i64>,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling(label, 64, 5, RtFixture::new, |fx| {
        let mut c = fx.1.borrow_mut();
        let a0 = OwnedWord::int(fx.0);
        let o = if let Some(k) = extra {
            let a1 = OwnedWord::int(k);
            jit.call_by_name_owned(sym, &mut c, &[&a0, &a1])
        } else {
            jit.call_by_name_owned(sym, &mut c, &[&a0])
        }
        .unwrap_or_else(|_| OwnedWord::int(0));
        let v = o
            .as_ref(&c.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(c.heap.release(o).is_ok());
        assert_eq!(c.heap.live_objects(), 0);
        black_box(v as u64)
    })?;
    Ok(rep)
}

fn cmp_lvl(
    n: &str,
    s: &str,
    l: MiddleEndLevel,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    Ok(compile_source_with_mode(
        n,
        s,
        CompileConfig::at(l),
        DotAssign,
    )?)
}

#[test]
fn four_way_parity_and_middle_end_level_gating() -> TestRes {
    for (name, src) in [
        ("capturing_pipeline", CAPTURING_PIPELINE_SRC),
        ("poly_hof_multi_site", POLY_HOF_AND_MULTI_SITE_SRC),
        ("cryptosafe_mixed", CRYPTOSAFE_MIXED_SRC),
        ("fuel_bounded_closure", FUEL_BOUNDED_CLOSURE_SRC),
    ] {
        verify_four_way_and_elf(name, src)?;
    }
    let me = |n, s, l| -> Result<MiddleEndReport, Box<dyn Error>> {
        Ok(cmp_lvl(n, s, l)?.middle_end.ok_or("no me")?)
    };
    let off = me("defunc_off", CAPTURING_PIPELINE_SRC, MiddleEndLevel::Off)?;
    assert_eq!(
        (off.closures_devirtualized, off.closure_allocs_eliminated),
        (0, 0)
    );
    assert_eq!(
        me("defunc_dbg", CAPTURING_PIPELINE_SRC, MiddleEndLevel::Debug)?.closures_devirtualized,
        0
    );
    let rel = me(
        "defunc_rel",
        CAPTURING_PIPELINE_SRC,
        MiddleEndLevel::Release,
    )?;
    assert!(rel.closures_devirtualized >= 2 && rel.closure_allocs_eliminated >= 2);
    assert!(
        me(
            "hof_rel",
            POLY_HOF_AND_MULTI_SITE_SRC,
            MiddleEndLevel::Release
        )?
        .closures_devirtualized
            >= 3
    );
    let cs = cmp_lvl("cs_rel", CRYPTOSAFE_MIXED_SRC, MiddleEndLevel::Release)?;
    assert!(cs.middle_end.ok_or("no CS")?.closures_devirtualized >= 1);
    assert!(
        !cs.residual()
            .ok_or("no CS")?
            .residual_module
            .cryptosafe_funcs
            .is_empty()
    );
    assert!(
        me(
            "fuel_rel",
            FUEL_BOUNDED_CLOSURE_SRC,
            MiddleEndLevel::Release
        )?
        .closures_devirtualized
            >= 1
    );
    Ok(())
}

fn stub_err(
    _: &mut zed_zir::ZirModule,
    _: &zed_intern::Interner,
    _: &zed_opt::closure_defunc::ClosureDefuncConfig,
) -> Result<ClosureDefuncResult, ClosureDefuncError> {
    Err(ClosureDefuncError::CertFailed(
        ClosureDefuncCertError::DigestMismatch,
    ))
}

fn stub_ok(devirt: usize, ok: bool) -> ClosureDefuncResult {
    ClosureDefuncResult {
        stats: ClosureDefuncStats {
            direct_calls_devirtualized: devirt,
            ..ClosureDefuncStats::default()
        },
        cert: None,
        audit: ok.then_some(ClosureDefuncAuditReport {
            entries_verified: devirt,
            indirect_before: 0,
            indirect_after: 0,
            cryptosafe_checked: 0,
        }),
    }
}

#[test]
fn fail_closed_defunc_wrapper_and_ddg_preservation() -> TestRes {
    let unit = cmp_lvl("defunc_fc", CAPTURING_PIPELINE_SRC, MiddleEndLevel::Off)?;
    let base = unit.residual().ok_or("no res")?.residual_module.clone();
    assert!(has_indirect_apply(&base));
    let mut rep = MiddleEndReport::default();
    assert!(
        run_closure_defunc_pass_with(&mut base.clone(), &unit.interner, &mut rep, stub_err)
            .is_err()
    );
    assert!(
        run_closure_defunc_pass_with(&mut base.clone(), &unit.interner, &mut rep, |_, _, _| Ok(
            stub_ok(0, false)
        ))
        .is_err()
    );
    assert!(!run_closure_defunc_pass_with(
        &mut base.clone(),
        &unit.interner,
        &mut rep,
        |_, _, _| Ok(stub_ok(0, true))
    )?);
    assert_eq!(rep.closures_devirtualized, 0);

    let (opt_m, opt_r) = optimize_residual(&base, &unit.interner, MiddleEndLevel::Release)?;
    assert!(opt_m.is_some() && opt_r.closures_devirtualized >= 2);
    let _ = opt_r.rewrites();
    let mut staged = unit.staged;
    if let Some(r) = staged.residual.as_mut() {
        r.residual_module.entry = Some(zed_zir::FuncId(99));
    }
    assert!(run_middle_end(&mut staged, &unit.interner, MiddleEndLevel::Release).is_err());
    staged.residual = None;
    let skip = run_middle_end(&mut staged, &unit.interner, MiddleEndLevel::Release)?;
    assert_eq!(skip.skipped, Some("no residual module"));

    let mut m_ddg = base.clone();
    let _ = zed_driver::ddg_emit::emit_module_ddg_ranks(&mut m_ddg, &unit.interner)?;
    assert!(
        optimize_residual(&m_ddg, &unit.interner, MiddleEndLevel::Release)?
            .0
            .is_some()
    );
    assert!(run_closure_defunc_pass_with(
        &mut m_ddg,
        &unit.interner,
        &mut rep,
        defunctionalize_known_closures
    )?);
    assert!(rep.closures_devirtualized >= 2);

    let u_p2 = cmp_lvl(
        "p2_inl",
        "local h(x: int) -> int = x + 1; main(f: int -> int, n: int) -> int = f(h(n));",
        MiddleEndLevel::Off,
    )?;
    let mut m_p2 = u_p2.residual().ok_or("no p2")?.residual_module.clone();
    let mut r_p2 = MiddleEndReport::default();
    assert!(run_closure_defunc_and_inline_phase_with(
        &mut m_p2,
        &u_p2.interner,
        true,
        &mut r_p2,
        |_, _, _| Ok(stub_ok(1, true))
    )?);
    assert!(
        run_closure_defunc_and_inline_phase_with(
            &mut m_p2,
            &unit.interner,
            true,
            &mut r_p2,
            stub_err
        )
        .is_err()
    );
    let _ = cmp_lvl("err_diag", "main( -> int = 1;", MiddleEndLevel::Release);
    let _ = cmp_lvl(
        "trivial_rel",
        "main() -> int = 42;",
        MiddleEndLevel::Release,
    )?;
    let _ = cmp_lvl(
        "egraph_rel",
        "f(x: int) -> int = x + 0; main() -> int = f(7);",
        MiddleEndLevel::Release,
    )?;
    let _ = cmp_lvl(
        "cmap_dbg",
        "M: int -> int = { 1 -> 10, 2 -> 20, _ -> 0 }; main(x: int) -> int = M(x);",
        MiddleEndLevel::Debug,
    )?;
    Ok(())
}

#[test]
fn pmu_post_pe_vs_pre_pe_speedup_and_zero_heap_scaling() -> TestRes {
    let (jit_pre, sym_pre) = compile_jit(
        "pmu_pre_pe",
        CAPTURING_PIPELINE_SRC,
        MiddleEndLevel::Off,
        "run_affine_loop",
    )?;
    let (jit_post, sym_post) = compile_jit(
        "pmu_post_pe",
        CAPTURING_PIPELINE_SRC,
        MiddleEndLevel::Release,
        "run_affine_loop",
    )?;
    let pre_rep = measure_jit_1arg("pre_pe_affine_loop_64_to_512", &jit_pre, sym_pre, None)?;
    eprintln!(
        "[perf_defunc_pmu] PRE-PE ({:?}): work={} -> {} ({:.2}x), bytes={} -> {} B",
        pre_rep.metric,
        pre_rep.work_small,
        pre_rep.work_large,
        pre_rep.work_ratio,
        pre_rep.bytes_small,
        pre_rep.bytes_large
    );
    let post_rep = measure_jit_1arg("post_pe_affine_loop_64_to_512", &jit_post, sym_post, None)?;
    post_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_pmu_report(&post_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    let speedup = pre_rep.work_large as f64 / post_rep.work_large.max(1) as f64;
    eprintln!("[perf_defunc_pmu] Post-PE vs Pre-PE speedup: {speedup:.2}x");
    assert!(
        post_rep.work_large * 2 < pre_rep.work_large,
        "expected >= 2x Post-PE vs Pre-PE speedup: pre={} post={} ({speedup:.2}x)",
        pre_rep.work_large,
        post_rep.work_large
    );

    let (jit_hof, sym_hof) = compile_jit(
        "pmu_hof_post_pe",
        POLY_HOF_AND_MULTI_SITE_SRC,
        MiddleEndLevel::Release,
        "run_hof_loop",
    )?;
    let hof_rep = measure_jit_1arg("post_pe_hof_loop_64_to_512", &jit_hof, sym_hof, Some(3))?;
    hof_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_pmu_report(&hof_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn pmu_fail_closed_negative_controls() -> TestRes {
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

    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    Ok(())
}
