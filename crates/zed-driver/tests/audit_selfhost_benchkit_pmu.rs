//! Hygiene, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//! ELF < 1 MB`), bit-for-bit Rust `zed-benchkit` cross-check, `port(Pmu)` verification, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `zed/tooling/zed_benchkit/**`.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell,
    error::Error,
    fs,
    hint::black_box,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling, enforce_pmu_policy, evaluate_measurements,
    evaluate_three_point, nlogn_ratio_limit,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode, build_aot,
    compile_workspace_file, format_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const BENCHKIT_FILES: [&str; 7] = [
    "error.zed",
    "alloc.zed",
    "pmu.zed",
    "measure.zed",
    "throughput.zed",
    "lib.zed",
    "tests.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_benchkit_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn check_prod_fn_len(rel: &str, lines: &[&str]) -> TestRes {
    let mut in_fn: Option<(&str, usize)> = None;
    let mut depth: i32 = 0;
    for (idx, line) in lines.iter().enumerate() {
        let lineno = idx + 1;
        let trimmed = line.trim();
        if in_fn.is_none() {
            let cand = trimmed
                .strip_prefix("local ")
                .or_else(|| trimmed.strip_prefix("pub "))
                .unwrap_or(trimmed);
            if let Some(open) = cand.find('(') {
                let name = &cand[..open];
                let valid = !name.is_empty()
                    && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && !matches!(name, "if" | "while" | "match" | "loop" | "import" | "type");
                if valid && trimmed.contains("->") && trimmed.contains('{') {
                    let delta = line.matches('{').count() as i32 - line.matches('}').count() as i32;
                    if delta > 0 {
                        in_fn = Some((name, lineno));
                        depth = delta;
                    }
                }
            }
        } else if let Some((name, start)) = in_fn {
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            if depth <= 0 {
                let flen = lineno - start + 1;
                if flen > 80 && !name.starts_with("test_") {
                    return Err(format!("{rel}:{start}: fn `{name}` is {flen} LOC (> 80)").into());
                }
                in_fn = None;
            }
        }
    }
    Ok(())
}

struct JitFn {
    jit: JitModule,
    sym: zed_intern::SymId,
}

fn compile_jit_fn(rel_entry: &str, fn_name: &str) -> Result<JitFn, Box<dyn Error>> {
    let entry = repo_root().join(rel_entry);
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "diagnostics in {rel_entry}: {:?}",
        unit.diagnostics
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get(fn_name).ok_or("missing fn")?;
    Ok(JitFn { jit, sym })
}

fn call_jit_ints(f: &JitFn, ctx: &mut RtContext, args: &[i64]) -> i64 {
    let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    call_jit_int(f, ctx, &refs)
}

fn call_jit_int(f: &JitFn, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let Ok(out) = f.jit.call_by_name_owned(f.sym, ctx, args) else {
        return i64::MIN;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(i64::MIN);
    let _ = ctx.heap.release(out);
    val
}

fn rust_err_code(err: &BenchError) -> i64 {
    match err {
        BenchError::ZeroInputSize { .. } => 1,
        BenchError::InputOverflow { .. } => 2,
        BenchError::ZeroMeasurement { .. } => 3,
        BenchError::WorkLimitExceeded { .. } => 4,
        BenchError::BytesLimitExceeded { .. } => 5,
        BenchError::UnexpectedZeroBytes { .. } => 6,
        BenchError::UnexpectedAllocation { .. } => 7,
        BenchError::WorkBelowMinimum { .. } => 8,
        BenchError::SublinearLimitExceeded { .. } => 9,
        BenchError::SuperlinearAcceleration { .. } => 10,
        BenchError::SuperlinearBytesAcceleration { .. } => 11,
        BenchError::PmuUnavailable { .. } => 12,
        BenchError::ConcurrentMeasurement => 13,
        BenchError::InvalidSize { .. } => 14,
    }
}

fn rust_median(xs: &[i64]) -> f64 {
    let (n, mid) = (xs.len(), xs.len() / 2);
    if n == 0 {
        0.0
    } else if n % 2 == 1 {
        xs[mid] as f64
    } else {
        (xs[mid - 1] + xs[mid]) as f64 / 2.0
    }
}

fn rust_stats_checksum(n: usize) -> i64 {
    let mut xs: Vec<i64> = (0..n as i64).map(|i| ((i * 37 + 13) % 97) + 1).collect();
    xs.sort_unstable();
    let med = rust_median(&xs);
    let half = xs.len() / 2;
    let q1 = rust_median(&xs[..half]);
    let upper_lo = if xs.len() % 2 == 1 { half + 1 } else { half };
    let q3 = rust_median(&xs[upper_lo..]);
    let iqr = q3 - q1;
    let k = (xs.len() / 10).min((xs.len() - 1) / 2);
    let kept = &xs[k..xs.len() - k];
    let tm = kept.iter().sum::<i64>() as f64 / kept.len() as f64;
    (med * 10.0).round() as i64 * 10_000
        + (iqr * 10.0).round() as i64 * 100
        + (tm * 10.0).round() as i64
}

struct RtIntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

fn mk_fx(n: usize) -> RtIntFixture {
    RtIntFixture {
        ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        arg: OwnedWord::int(n as i64),
    }
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < 10.5,
        "work ratio {:.2}x >= 10.5x",
        rep.work_ratio
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(br < 10.5, "bytes ratio {br:.2}x >= 10.5x");
    }
    Ok(())
}

#[test]
fn hygiene_zed_benchkit_files() -> TestRes {
    let root = repo_root();
    let dir = root.join("zed/tooling/zed_benchkit");
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for name in BENCHKIT_FILES {
        let path = dir.join(name);
        let rel = format!("zed/tooling/zed_benchkit/{name}");
        let src = fs::read_to_string(&path)?;
        assert!(!src.is_empty(), "ZERO_BYTE: {rel}");
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "OVER_500: {rel} has {} lines",
            lines.len()
        );
        for (i, line) in lines.iter().enumerate() {
            assert!(line.chars().count() <= 110, "OVER_110: {rel}:{}", i + 1);
            assert!(!line.contains(".filter("), "STALE_FILTER: {rel}:{}", i + 1);
        }
        check_prod_fn_len(&rel, &lines)?;
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "CanonFmt(DotAssign) drift in {rel}");
    }
    Ok(())
}

#[test]
fn four_way_parity_zed_benchkit_under_1mb_elf() -> TestRes {
    let entry = repo_root().join("zed/tooling/zed_benchkit/tests.zed");
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "diagnostics: {:?}",
        unit.diagnostics
    );
    let rep = verify_unit_differential("zed_benchkit", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, "int:5");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(5));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison trips");
    let elf_path = temp_elf_path("parity");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success());
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:5");
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn cross_check_rust_zed_benchkit_bit_for_bit() -> TestRes {
    let entry = "zed/tooling/zed_benchkit/tests.zed";
    let eval_fn = compile_jit_fn(entry, "oracle_eval_code")?;
    let tp_fn = compile_jit_fn(entry, "oracle_three_point_code")?;
    let nlogn_fn = compile_jit_fn(entry, "oracle_nlogn_limit_x10000")?;
    let stats_fn = compile_jit_fn(entry, "oracle_stats_checksum")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    for (ws, bs, wl, bl) in [
        (1000_u64, 100_u64, 8000_u64, 800_u64),
        (1000, 100, 9500, 800),
        (1000, 0, 10500, 0),
        (0, 0, 800, 0),
        (1000, 0, 8000, 64),
        (1000, 100, 8000, 1050),
    ] {
        let rust_code = match evaluate_measurements(
            "oracle",
            100,
            800,
            WorkMetric::RetiredInstructions,
            (ws, bs),
            (wl, bl),
        ) {
            Ok(r) if r.above_preferred => -1,
            Ok(_) => 0,
            Err(e) => rust_err_code(&e),
        };
        let zed_code = call_jit_ints(
            &eval_fn,
            &mut ctx,
            &[ws as i64, bs as i64, wl as i64, bl as i64],
        );
        assert_eq!(
            zed_code, rust_code,
            "eval mismatch for ({ws},{bs},{wl},{bl})"
        );
    }

    for (n, w1, b1, w2, b2, w3, b3, tol_milli) in [
        (
            100_usize, 1000_u64, 100_u64, 8000_u64, 800_u64, 64000_u64, 6400_u64, 50_i64,
        ),
        (100, 1000, 0, 8500, 0, 85000, 0, 50),
        (100, 1000, 100, 8000, 850, 64000, 8500, 50),
        (0, 100, 0, 800, 0, 6400, 0, 50),
    ] {
        let rust_code = match evaluate_three_point(
            "tp",
            n,
            WorkMetric::RetiredInstructions,
            (w1, b1),
            (w2, b2),
            (w3, b3),
            tol_milli as f64 / 1000.0,
        ) {
            Ok(_) => 0,
            Err(e) => rust_err_code(&e),
        };
        let zed_code = call_jit_ints(
            &tp_fn,
            &mut ctx,
            &[
                n as i64, w1 as i64, b1 as i64, w2 as i64, b2 as i64, w3 as i64, b3 as i64,
                tol_milli,
            ],
        );
        assert_eq!(zed_code, rust_code, "3-point mismatch");
    }
    for (n, tol_milli) in [
        (2_usize, 0_i64),
        (16, 50),
        (1024, 0),
        (1024, 100),
        (65536, -500),
    ] {
        let rust_val = (nlogn_ratio_limit(n, tol_milli as f64 / 1000.0) * 10_000.0).round() as i64;
        let zed_val = call_jit_ints(&nlogn_fn, &mut ctx, &[n as i64, tol_milli]);
        assert_eq!(
            zed_val, rust_val,
            "nlogn_ratio_limit mismatch at n={n}, tol={tol_milli}"
        );
    }
    for n in [10_usize, 25, 64] {
        assert_eq!(
            call_jit_ints(&stats_fn, &mut ctx, &[n as i64]),
            rust_stats_checksum(n)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn port_pmu_module_compiles_and_runs_cleanly() -> TestRes {
    let f = compile_jit_fn("zed/tooling/zed_benchkit/pmu.zed", "pmu_live_scale_check")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let code = call_jit_ints(&f, &mut ctx, &[128]);
    assert!(matches!(code, 1 | -1 | -2), "pmu code={code}");
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    Ok(())
}

fn run_bench_scaling(
    entry: &str,
    name: &'static str,
    n: usize,
    samples: usize,
) -> Result<Result<ScalingReport, BenchError>, Box<dyn std::error::Error>> {
    let bench = compile_jit_fn("zed/tooling/zed_benchkit/tests.zed", entry)?;
    Ok(check_scaling(name, n, samples, mk_fx, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let v = call_jit_int(&bench, &mut ctx, &[&fx.arg]);
        debug_assert_eq!(ctx.heap.live_objects(), 0);
        black_box(v)
    }))
}

#[test]
fn pmu_benchkit_stats_sort_must_allocate() -> TestRes {
    let rep = run_bench_scaling(
        "bench_stats_sort_alloc",
        "selfhost_benchkit_stats_sort_2048_to_16384",
        2048,
        5,
    )??;
    assert_pmu_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn pmu_benchkit_eval_zero_alloc() -> TestRes {
    let rep = run_bench_scaling(
        "bench_eval_zero_alloc",
        "selfhost_benchkit_eval_zero_512_to_4096",
        512,
        5,
    )??;
    assert_pmu_linear(&rep, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_benchkit_negative_controls_fail_closed() -> TestRes {
    let quad = run_bench_scaling(
        "bench_neg_ctrl_quadratic",
        "selfhost_benchkit_neg_ctrl_quadratic",
        32,
        3,
    )?;
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc_rep = run_bench_scaling(
        "bench_stats_sort_alloc",
        "selfhost_benchkit_neg_ctrl_unexpected_alloc",
        2048,
        3,
    )??;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let zero_rep = run_bench_scaling(
        "bench_eval_zero_alloc",
        "selfhost_benchkit_neg_ctrl_unexpected_zero",
        256,
        3,
    )??;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        enforce_pmu_policy("neg_pmu_req", WorkMetric::WallNanos, true),
        Err(BenchError::PmuUnavailable { .. })
    ));
    Ok(())
}
