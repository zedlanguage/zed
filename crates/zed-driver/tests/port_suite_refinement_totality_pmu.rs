//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/refinement_totality/**`):
//! - Hygiene (`ZERO_BYTE=0`, `OVER_500=0`, `OVER_110=0`, `STALE_FILTER=0`, `CanonFmt` 0-drift).
//! - Zero-warning compile + `run_tests_file_with_mode` (`0` failures) + `expect-reject:` fixtures.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `0` debug bytes, `0` RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! - Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) for compile + execution
//!   (`ExpectZero` & `MustAllocate`) and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, discover_zed_files, inspect_elf64, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/refinement_totality")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_refinement_totality_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .filter_map(|l| l.split("expect-reject:").nth(1))
        .map(str::trim)
        .find(|c| !c.is_empty())
        .map(str::to_owned)
}

fn compile_jit_source(label: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn audit_source_4way_and_stripped_elf(label: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: Pre-PE mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: Post-PE mismatch");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF mismatch");

    let (unit, jit) = compile_jit_source(label, src)?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{label}: heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "{label}: poison trips");

    let elf_path = temp_elf_path(label);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{label}: stripped ELF {} B >= 1 MB",
        bytes.len()
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{label}: nonzero DWARF debug bytes");
    assert_eq!(
        extract_elf_rpaths(&bytes),
        Ok(Vec::new()),
        "{label}: unexpected ELF RPATH/RUNPATH"
    );
    assert!(inspect_elf64(&bytes)?.text_bytes > 0, "{label}: empty text");
    eprintln!(
        "[port_refinement_totality_4way] {label}: 4-way={want}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_refinement_totality_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

struct KernelSpec {
    fn_name: &'static str,
    bench_name: &'static str,
    small: usize,
    large: usize,
    bytes: BytesExpectation,
    max_bytes: f64,
}

fn run_jit_pmu_kernel(unit: &CompiledUnit, jit: &JitModule, spec: KernelSpec) -> TestRes {
    let sym = unit
        .interner
        .get(spec.fn_name)
        .ok_or_else(|| format!("missing {}", spec.fn_name))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let run_once = |n: usize, ctx: &mut RtContext| {
        let res = jit.call_by_name_owned(sym, ctx, &[&OwnedWord::int(n as i64)]);
        assert!(res.is_ok(), "{} failed: {res:?}", spec.fn_name);
        if let Ok(out) = res {
            let bits = out.payload_bits();
            assert!(ctx.heap.release(out).is_ok());
            keep(&bits);
        }
    };
    let rep = match spec.bytes {
        BytesExpectation::ExpectZero => check_scaling(
            spec.bench_name,
            spec.small,
            spec.large,
            |n| n,
            |&n| run_once(n, &mut ctx),
        )?,
        BytesExpectation::MustAllocate => check_scaling_fresh(
            spec.bench_name,
            spec.small,
            spec.large,
            |n| (RtContext::new(DEFAULT_STACK_LIMIT), n),
            |(mut fresh, n)| {
                run_once(n, &mut fresh);
                assert_eq!(
                    (fresh.heap.live_objects(), fresh.heap.unique_poison_trips()),
                    (0, 0)
                );
            },
        )?,
    };
    assert_eq!(ctx.heap.live_objects(), 0, "{}: heap leak", spec.fn_name);
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{}: poison trips",
        spec.fn_name
    );
    assert_scaling(&rep, spec.bytes, PREFERRED_RATIO, spec.max_bytes);
    Ok(())
}

fn check_file_hygiene(rel: &Path, text: &str) {
    assert!(!text.is_empty(), "ZERO_BYTE: {}", rel.display());
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let ln = idx + 1;
        assert!(
            line.chars().count() <= 110,
            "OVER_110: {}:{ln}",
            rel.display()
        );
        assert!(
            !line.contains(".filter("),
            "STALE_FILTER: {}:{ln}",
            rel.display()
        );
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "legacy brand in {}:{ln}",
            rel.display()
        );
        assert!(
            !line.contains(concat!("/", "home", "/")),
            "home path in {}:{ln}",
            rel.display()
        );
    }
}

#[test]
fn port_suite_hygiene_tests_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let dir = suite_dir();
    assert!(!fs::read_to_string(dir.join("zed.manifest"))?.is_empty());

    let files = discover_zed_files(&dir)?;
    assert!(files.len() >= 17, "expected >= 17 .zed files");

    let (mut positive_count, mut reject_count, mut total_cases) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        check_file_hygiene(rel, &text);

        if path.components().any(|c| c.as_os_str() == "reject") {
            let want = extract_expect_reject(&text)
                .ok_or_else(|| format!("{}: missing expect-reject", rel.display()))?;
            if !want.starts_with("E_SYN") {
                let canon =
                    format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
                assert_eq!(canon.formatted, text, "FMT_DRIFT: {}", rel.display());
            }
            let unit = compile_source_with_mode(
                &rel.display().to_string(),
                &text,
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            )?;
            assert!(unit.has_errors(), "{}: expected `{want}`", rel.display());
            let diag = unit.render_diagnostics(DiagFormat::Plain);
            assert!(
                diag.contains(&want),
                "{}: want `{want}`, got:\n{diag}",
                rel.display()
            );
            reject_count += 1;
        } else {
            let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
            assert_eq!(canon.formatted, text, "FMT_DRIFT: {}", rel.display());
            let cw = compile_workspace_file(
                path,
                PackageConfig {
                    syntax_mode: SyntaxMode::DotAssign,
                    ..PackageConfig::default()
                },
            )?;
            assert!(
                !cw.has_errors(),
                "{}:\n{}",
                rel.display(),
                cw.render_diagnostics(DiagFormat::Plain)
            );
            let warns = cw
                .diagnostics
                .as_slice()
                .iter()
                .filter(|d| d.severity == Severity::Warning)
                .count();
            assert_eq!(warns, 0, "{}: warnings found", rel.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let rep = run_tests_file_with_mode(path, &RunConfig::default(), SyntaxMode::DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", rel.display(), rep.cases);
            assert!(rep.passed >= 1, "{}: 0 passed", rel.display());
            total_cases += rep.passed;
            positive_count += 1;
        }
    }
    assert_eq!((positive_count, reject_count), (6, 11));
    assert!(
        total_cases >= 120,
        "expected >= 120 cases, got {total_cases}"
    );
    eprintln!(
        "[port_refinement_totality_hygiene] {positive_count} positive ({total_cases} cases) + {reject_count} reject verified"
    );
    Ok(())
}

#[test]
fn port_suite_four_way_parity_and_stripped_elf() -> TestRes {
    let dir = suite_dir();
    let cases = [
        ("refinement_intervals", "refinement_intervals.zed", "int:4"),
        (
            "interval_set_narrowing",
            "interval_set_narrowing.zed",
            "int:4",
        ),
        (
            "congruence_div_bounds",
            "congruence_div_bounds.zed",
            "int:4",
        ),
        (
            "totality_and_else_bubbling",
            "totality_and_else_bubbling.zed",
            "int:4",
        ),
        ("termination_descent", "termination_descent.zed", "int:4"),
        ("pmu_scaling_kernels", "pmu_scaling_kernels.zed", "int:1"),
    ];
    for (label, file, want) in cases {
        let src = fs::read_to_string(dir.join(file))?;
        audit_source_4way_and_stripped_elf(label, &src, want)?;
    }
    Ok(())
}

#[test]
fn pmu_scaling_compile_and_exec_refinement_totality() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_refinement_totality_compile",
        8,
        64,
        |n| {
            let mut src = String::from("type Safe = int[1..=16];\n");
            for i in 1..=n {
                src.push_str(&format!(
                    "f{i}(x: int[0..=100], d: Safe) -> int {{ q = x div d; if q is int[0..=10] then q else 0 }}\n"
                ));
            }
            src
        },
        |src| {
            let unit = compile_source_with_mode(
                "pmu_compile_gen.zed",
                src,
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            );
            assert!(unit.is_ok(), "compile failed: {unit:?}");
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                keep(&u.metrics().max_check_executions);
            }
        },
    )?;
    assert_scaling(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );

    let src = fs::read_to_string(suite_dir().join("pmu_scaling_kernels.zed"))?;
    let (unit, jit) = compile_jit_source("pmu_scaling_kernels", &src)?;
    run_jit_pmu_kernel(
        &unit,
        &jit,
        KernelSpec {
            fn_name: "bench_zero_interval_div_bounds",
            bench_name: "port_exec_zero_interval_div_bounds",
            small: 512,
            large: 4096,
            bytes: BytesExpectation::ExpectZero,
            max_bytes: 1.0,
        },
    )?;
    run_jit_pmu_kernel(
        &unit,
        &jit,
        KernelSpec {
            fn_name: "bench_zero_else_totality_loop",
            bench_name: "port_exec_zero_else_totality_loop",
            small: 512,
            large: 4096,
            bytes: BytesExpectation::ExpectZero,
            max_bytes: 1.0,
        },
    )?;
    run_jit_pmu_kernel(
        &unit,
        &jit,
        KernelSpec {
            fn_name: "bench_alloc_refined_bounds_array",
            bench_name: "port_exec_alloc_refined_bounds_array",
            small: 256,
            large: 2048,
            bytes: BytesExpectation::MustAllocate,
            max_bytes: 9.5,
        },
    )
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "port_refinement_totality_neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling_allocating(
        "port_refinement_totality_neg_ctrl_unexpected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "port_refinement_totality_neg_ctrl_expected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            keep(&acc);
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "expected MustAllocate failure on zero-alloc negative control"
    );
    Ok(())
}
