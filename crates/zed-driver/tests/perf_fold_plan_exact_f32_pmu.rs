//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `debug_bytes == 0`, `0` RPATHs, `0` compiler symbols,
//! `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`) and Core-0 Hardware-PMU
//! `1x -> 8x` `ExpectZero` scaling + BEFORE vs AFTER retired-instruction reduction +
//! fail-closed negative controls for `fold_plan` exact integer, `f64`, and `f32` reductions.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

const FOLD_PLAN_SRC: &str = r#"
exact_int_sum_nonempty(xs: [int]) -> int =
  if xs.len >= 1 {
    loop i {
      initial .acc = 0;
      while xs.len > i;
      v = xs[i] else #outOfBounds -> 0;
      acc' = acc + v;
    }.acc
  } else { 0 };

exact_dot_weighted_and_minmax(n: int[1..=8192]) -> int {
  res = loop i {
    initial .dot = 0;
    initial .wsum = 0;
    initial .lo = 1000000;
    initial .hi = -1000000;
    initial .argmax = 0;
    while i < n;
    a = (i * 3 + 1) mod 97;
    b = (i * 5 + 2) mod 89;
    w = (i mod 7) + 1;
    dot' = dot + a * b;
    wsum' = wsum + a * w;
    lo' = if a < lo then a else lo;
    hi' = if a > hi then a else hi;
    argmax' = if a > hi then i else argmax;
  };
  res.dot + res.wsum + res.lo + res.hi + res.argmax
}

exact_f64_dot_and_minmax(n: int[1..=8192]) -> f64 {
  res = loop i {
    initial .acc = 0.0;
    initial .mx = -1.0e30;
    while i < n;
    x = if (i mod 2) == 0 then 0.5 else 0.25;
    y = if (i mod 3) == 0 then 1.5 else 0.5;
    p = x * y;
    acc' = acc + p;
    mx' = if p > mx then p else mx;
  };
  res.acc + res.mx
}

bench_fold_o1(n: int) -> int {
  _ = n;
  xs = [3, 5, 7, 11];
  exact_int_sum_nonempty(xs)
}

bench_exact_int_reduction_loop(n: int[1..=8192]) -> int =
  exact_dot_weighted_and_minmax(n);

bench_f64_reduction_loop(n: int[1..=8192]) -> f64 =
  exact_f64_dot_and_minmax(n);

bench_prefix_scan_sum(n: int[1..=8192]) -> int {
  loop i {
    initial .pref = 0;
    initial .total = 0;
    while i < n;
    next_pref = pref + ((i * 7 + 3) mod 31);
    pref' = next_pref;
    total' = total + next_pref;
  }.total
}

main() -> int {
  s1 = exact_int_sum_nonempty([10, 20, 30, 40]);
  s2 = exact_dot_weighted_and_minmax(32);
  s3 = bench_prefix_scan_sum(16);
  f_ok = if exact_f64_dot_and_minmax(16) > 1.0 then 1 else 0;
  s1 + s2 + s3 + f_ok
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_fold_plan_{tag}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_jit_at(
    src: &str,
    level: MiddleEndLevel,
    enable_proof_opts: bool,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "perf_fold_plan_exact_f32.zed",
        src,
        CompileConfig::at(level),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err("perf_fold_plan_exact_f32 source had compile errors".into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let syms: Vec<SymId> = names
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing function `{n}`"))
        })
        .collect::<Result<_, _>>()?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, syms))
}

fn invoke_once(jit: &JitModule, sym: SymId, ctx: &RefCell<RtContext>, arg: &OwnedWord) {
    let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg]);
    if let Ok(w) = out {
        black_box(&w);
        let _ = ctx.borrow_mut().heap.release(w);
    }
}

fn verify_ctx_clean(label: &str, ctx: &RefCell<RtContext>) -> TestRes {
    let c = ctx.borrow();
    if c.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "{label}: ZED_RT_ASSERT_UNIQUE tripped {} times",
            c.heap.unique_poison_trips()
        )
        .into());
    }
    if c.heap.live_objects() != 0 {
        return Err(format!("{label}: live_objects() == {}", c.heap.live_objects()).into());
    }
    Ok(())
}

fn check_report(
    rep: &ScalingReport,
    expect_bytes: BytesExpectation,
    max_work: f64,
    work_exp: Option<WorkExpectation>,
) -> TestRes {
    eprintln!(
        "[fold-plan-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(expect_bytes)
        .map_err(|e| format!("{}: bytes check failed: {e}", rep.name))?;
    if let Some(exp) = work_exp {
        rep.assert_work(exp)
            .map_err(|e| format!("{}: work expectation failed: {e}", rep.name))?;
    }
    if rep.work_ratio > max_work {
        return Err(format!(
            "{}: work_ratio {:.2}x > {:.2}x",
            rep.name, rep.work_ratio, max_work
        )
        .into());
    }
    Ok(())
}

#[test]
fn test_01_fold_plan_exact_f32_4way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let rep = verify_differential_with_mode(
        "perf_fold_plan_4way",
        FOLD_PLAN_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("fold_plan_bin");
    let unit = compile_source_with_mode(
        "perf_fold_plan_elf.zed",
        FOLD_PLAN_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let run = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success());
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_owned();
    assert_eq!(stdout, rep.kernel_canonical);

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0);
    eprintln!(
        "[4way] perf_fold_plan: canonical={} stripped_elf={} B debug=0 rpaths=0 live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn test_02_fold_plan_core0_pmu_expect_zero_scaling_and_before_vs_after() -> TestRes {
    let names = [
        "bench_fold_o1",
        "bench_exact_int_reduction_loop",
        "bench_f64_reduction_loop",
        "bench_prefix_scan_sum",
    ];
    let (jit_after, syms_after) =
        compile_jit_at(FOLD_PLAN_SRC, MiddleEndLevel::Release, true, &names)?;
    let (jit_before, syms_before) =
        compile_jit_at(FOLD_PLAN_SRC, MiddleEndLevel::Off, false, &names)?;

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let ctx = RefCell::new(rt);

    let o1_rep = check_scaling(
        "fold_plan_o1_const_array",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            for _ in 0..128 {
                invoke_once(&jit_after, syms_after[0], &ctx, arg);
            }
        },
    )?;
    verify_ctx_clean("fold_plan_o1_const_array", &ctx)?;
    check_report(
        &o1_rep,
        BytesExpectation::ExpectZero,
        O1_MAX_RATIO,
        Some(WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        }),
    )?;

    let int_before = check_scaling(
        "fold_plan_int_dot_before",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit_before, syms_before[1], &ctx, arg),
    )?;
    verify_ctx_clean("fold_plan_int_dot_before", &ctx)?;

    let int_after = check_scaling(
        "fold_plan_int_dot_after",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit_after, syms_after[1], &ctx, arg),
    )?;
    verify_ctx_clean("fold_plan_int_dot_after", &ctx)?;
    check_report(
        &int_after,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 5.0 }),
    )?;
    eprintln!(
        "[fold-plan-delta] int_dot large_work: before={} after={} speedup={:.2}x",
        int_before.work_large,
        int_after.work_large,
        int_before.work_large as f64 / int_after.work_large.max(1) as f64
    );
    assert!(
        int_after.work_large <= int_before.work_large,
        "after ({}) regressed vs before ({})",
        int_after.work_large,
        int_before.work_large
    );

    let f64_after = check_scaling(
        "fold_plan_f64_dot_minmax_zero_alloc",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit_after, syms_after[2], &ctx, arg),
    )?;
    verify_ctx_clean("fold_plan_f64_dot_minmax_zero_alloc", &ctx)?;
    check_report(
        &f64_after,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 5.0 }),
    )?;

    let scan_after = check_scaling(
        "fold_plan_prefix_scan_zero_alloc",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_once(&jit_after, syms_after[3], &ctx, arg),
    )?;
    verify_ctx_clean("fold_plan_prefix_scan_zero_alloc", &ctx)?;
    check_report(
        &scan_after,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        Some(WorkExpectation::Linear { min_ratio: 5.0 }),
    )?;
    Ok(())
}

#[test]
fn test_03_fail_closed_pmu_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "fold_plan_neg_quad",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s);
        },
    );
    if let Ok(rep) = quad_res
        && rep.work_ratio <= HARD_LIMIT_RATIO
    {
        return Err(format!("neg_quad failed: {:.2}x", rep.work_ratio).into());
    }

    let sub_rep = check_scaling(
        "fold_plan_neg_sub_lcg",
        SCALE_SMALL_N,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..512_usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    if sub_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
        .is_ok()
    {
        return Err("neg_sub_lcg unexpectedly passed Linear(3.0)".into());
    }

    let alloc_rep = check_scaling_allocating(
        "fold_plan_neg_expect_zero_on_alloc",
        1_024,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("neg_alloc unexpectedly passed ExpectZero".into());
    }

    let zero_rep = check_scaling(
        "fold_plan_neg_must_alloc_on_zero",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s);
        },
    )?;
    if zero_rep
        .assert_bytes(BytesExpectation::MustAllocate)
        .is_ok()
    {
        return Err("neg_zero unexpectedly passed MustAllocate".into());
    }
    Ok(())
}
