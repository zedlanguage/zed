//! Pure-Zed test port harness for `zed/tests/port_rust_suites/dbsp_wavefront/**`:
//! 1. Native Cranelift JIT execution of all inline `test { ... }` blocks (`run_tests_file`).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative
//!    controls for DBSP `AltNeu` joins, 2D/3D wavefront DP kernels, and `O(1)` hyperplane checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, run_tests_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_FILES: &[(&str, &str)] = &[
    ("t01_zset_and_altneu_joins.zed", "int:5"),
    ("t02_dbsp_plan_handle_issue7.zed", "int:2"),
    ("t03_dbsp_nested_fix_issue8.zed", "int:4"),
    ("t04_wavefront_2d_dp_family.zed", "int:4"),
    ("t05_wavefront_3d_affine_dp.zed", "int:4"),
    ("t06_dbsp_wavefront_scaling_kernels.zed", "int:128"),
];

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/port_rust_suites/dbsp_wavefront")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_dbsp_wf_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    if !want.is_empty() {
        assert_eq!(report.kernel_canonical, want, "{name} kernel mismatch");
    }
    assert_eq!(
        report.jit_pre_pe_canonical, report.kernel_canonical,
        "{name} pre-PE JIT != kernel"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.kernel_canonical,
        "{name} post-PE JIT != kernel"
    );
    assert_eq!(
        report.aot_canonical, report.kernel_canonical,
        "{name} AOT != kernel"
    );

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{name} compile errors");
    let res = unit.residual().ok_or("missing residual")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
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
    assert_eq!(ctx.heap.live_objects(), 0, "{name} leaked heap objects");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{name} tripped unique poison"
    );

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
        "[port_dbsp_wf_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_dbsp_wf_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

fn run_jit_linear_kernel(
    jit: &JitModule,
    fn_sym: zed_intern::SymId,
    label: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        label,
        n_small,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    Ok(rep)
}

#[test]
fn port_suite_dbsp_wavefront_pure_zed_test_blocks() -> TestRes {
    let dir = suite_dir();
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, _) in SUITE_FILES {
        let path = dir.join(file);
        let rep = run_tests_file(&path, &cfg)?;
        assert_eq!(rep.failed, 0, "{file} had failing test cases: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_dbsp_wf_tests] {file}: passed={}", rep.passed);
    }
    assert!(total_passed >= 20, "expected >= 20 pure-Zed test cases");
    Ok(())
}

#[test]
fn port_suite_dbsp_wavefront_4way_and_stripped_elf_parity() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let tag = file.trim_end_matches(".zed");
        audit_4way_and_stripped_elf(tag, &src, want)?;
    }
    Ok(())
}

#[test]
fn port_suite_dbsp_wavefront_hygiene_and_line_limits() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for &(file, _) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{file} exceeds 500 LOC ({loc})");
        assert!(!src.contains(".filter("), "{file} uses .filter(");
        let forbidden_prefix = concat!("/", "home", "/");
        assert!(
            !src.contains(forbidden_prefix),
            "{file} contains forbidden host path"
        );
        assert!(src.contains("test {"), "{file} missing inline test block");
    }
    Ok(())
}

#[test]
fn pmu_dbsp_wavefront_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let src = fs::read_to_string(suite_dir().join("t06_dbsp_wavefront_scaling_kernels.zed"))?;
    let unit = compile_source_with_mode(
        "t06_dbsp_wavefront_scaling_kernels",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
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

    let linear_cases = [
        (
            "bench_dbsp_altneu_join_linear",
            "dbsp_altneu_join_256_to_2048",
            256,
        ),
        (
            "bench_wavefront_2d_strip_linear",
            "wavefront_2d_strip_256_to_2048",
            256,
        ),
        (
            "bench_wavefront_3d_slice_linear",
            "wavefront_3d_slice_64_to_512",
            64,
        ),
    ];
    for (fn_name, label, n_small) in linear_cases {
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_linear_kernel(&jit, sym, label, n_small)?;
        assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 10.5);
    }

    let sym_o1 = unit
        .interner
        .get("bench_wavefront_kernel_check_o1")
        .ok_or("missing bench_wavefront_kernel_check_o1")?;
    let rep_o1 = run_jit_linear_kernel(&jit, sym_o1, "wavefront_hyperplane_check_o1", 64)?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "dbsp_wf_neg_quadratic_trap",
        32,
        3,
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "quadratic trap must fail closed with WorkLimitExceeded > 10.5x (got {quad:?})"
    );

    let alloc_violation = check_scaling_allocating(
        "dbsp_wf_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero trap must fail closed on allocating closure"
    );

    let neg_sub = check_scaling(
        "dbsp_wf_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear LCG trap must fail closed with SublinearLimitExceeded (got {neg_sub:?})"
    );
    Ok(())
}
