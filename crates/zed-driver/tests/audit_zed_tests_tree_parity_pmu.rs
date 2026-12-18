//! Pre-retirement closure audit for the pure-Zed test suite (`zed/tests/**`):
//! - Full-tree hygiene (`OVER_500 = 0`, `OVER_110 = 0`, `STALE_FILTER = 0`, `ZERO_BYTE = 0`,
//!   `CanonFmt(DotAssign)` 0-drift) across all valid `.zed` files in `zed/tests/**` (strictly
//!   excluding intentional syntax-error fixtures in `zed/tests/diagnostics/reject/**`).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) across `zed/tests/ump/`, `zed/tests/ad_calculus/`, and
//!   `zed/tests/stage_pe/`.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) for:
//!   1. `ExpectZero` (`0 -> 0 B` heap) `zed/tests/ump/ump_e2e_pmu_bench.zed::bench_zero_scalar_prefix_sum`.
//!   2. `MustAllocate` linear `zed/tests/ump/ump_e2e_pmu_bench.zed::bench_alloc_unique_array_loop`.
//!   3. Fail-closed negative controls (`WorkLimitExceeded` on `O(n^2)` and `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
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

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_tests_tree_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_source_4way_and_stripped_elf(label: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, want,
        "{label}: pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, want,
        "{label}: post-PE JIT mismatch"
    );
    assert_eq!(report.aot_canonical, want, "{label}: AOT mismatch");

    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{label}: compile errors");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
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
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "{label}: heap leak after main()"
    );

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
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[zed_tests_4way] {label}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn compile_jit_source(label: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{label}: compile errors");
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

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[zed_tests_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

#[test]
fn zed_tests_tree_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let tests_root = root.join("zed/tests");
    let reject_dir = tests_root.join("diagnostics/reject");
    let all_files = discover_zed_files(&tests_root)?;
    let valid: Vec<PathBuf> = all_files
        .into_iter()
        .filter(|p| !p.starts_with(&reject_dir))
        .collect();
    assert!(
        valid.len() >= 200,
        "expected >= 200 valid .zed files under zed/tests/**, found {}",
        valid.len()
    );

    let mut zero_byte = 0usize;
    let mut over_500 = 0usize;
    let mut over_110 = 0usize;
    let mut stale_filter = 0usize;
    let mut fmt_drift = 0usize;

    for path in &valid {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        if text.is_empty() {
            zero_byte += 1;
            eprintln!("ZERO_BYTE: {}", rel.display());
            continue;
        }
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
            eprintln!("OVER_500: {} ({} lines)", rel.display(), lines.len());
        }
        for (idx, line) in lines.iter().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
                eprintln!("OVER_110: {}:{}", rel.display(), idx + 1);
            }
            if line.contains(".filter(") {
                stale_filter += 1;
                eprintln!("STALE_FILTER: {}:{}", rel.display(), idx + 1);
            }
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "legacy brand token in {}:{}",
                rel.display(),
                idx + 1
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "hardcoded user dir path in {}:{}",
                rel.display(),
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        if canon.formatted != text {
            fmt_drift += 1;
            eprintln!("FMT_DRIFT: {}", rel.display());
        }
    }

    assert_eq!(zero_byte, 0, "0-byte files under zed/tests/**");
    assert_eq!(over_500, 0, "files exceeding 500 LOC");
    assert_eq!(over_110, 0, "lines exceeding 110 columns");
    assert_eq!(stale_filter, 0, "stale .filter( calls");
    assert_eq!(fmt_drift, 0, "CanonFmt(DotAssign) format drift");
    eprintln!(
        concat!(
            "[zed_tests_hygiene] {} valid files verified: ",
            "ZERO_BYTE=0, OVER_500=0, OVER_110=0, STALE_FILTER=0, FMT_DRIFT=0"
        ),
        valid.len()
    );
    Ok(())
}

#[test]
fn zed_tests_four_way_parity_and_stripped_elf_audit() -> TestRes {
    let root = repo_root();

    let ump_src = format!(
        "{}\nmain() -> int = ump_algebraic_all_pass();\n",
        fs::read_to_string(root.join("zed/tests/ump/ump_algebraic_fusion_test.zed"))?
    );
    audit_source_4way_and_stripped_elf("ump_algebraic_fusion", &ump_src, "int:255")?;

    let ad_src = fs::read_to_string(root.join("zed/tests/ad_calculus/forward_mode_jvp.zed"))?;
    audit_source_4way_and_stripped_elf("ad_forward_mode_jvp", &ad_src, "int:10")?;

    let pe_src = fs::read_to_string(root.join("zed/tests/stage_pe/partial_eval_mix.zed"))?;
    audit_source_4way_and_stripped_elf("stage_pe_partial_eval_mix", &pe_src, "int:5")?;
    Ok(())
}

#[test]
fn pmu_scaling_ump_zero_alloc_and_linear_alloc() -> TestRes {
    let src = fs::read_to_string(repo_root().join("zed/tests/ump/ump_e2e_pmu_bench.zed"))?;
    let (unit, jit) = compile_jit_source("ump_e2e_pmu_bench", &src)?;

    let zero_sym = unit
        .interner
        .get("bench_zero_scalar_prefix_sum")
        .ok_or("missing bench_zero_scalar_prefix_sum")?;
    let mut ctx_zero = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero_rep = check_scaling(
        "zed_tests_ump_zero_scalar_prefix_sum",
        1024,
        8192,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(zero_sym, &mut ctx_zero, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_zero_scalar_prefix_sum failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx_zero.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;
    assert_eq!(ctx_zero.heap.live_objects(), 0);
    assert_scaling(
        &zero_rep,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );

    let lin_sym = unit
        .interner
        .get("bench_alloc_unique_array_loop")
        .ok_or("missing bench_alloc_unique_array_loop")?;
    let mut ctx_lin = RtContext::new(DEFAULT_STACK_LIMIT);
    let lin_rep = check_scaling_allocating(
        "zed_tests_ump_unique_array_loop",
        512,
        4096,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(lin_sym, &mut ctx_lin, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_alloc_unique_array_loop failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx_lin.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;
    assert_eq!(ctx_lin.heap.live_objects(), 0);
    assert_scaling(
        &lin_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "zed_tests_neg_ctrl_quadratic_work",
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
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) negative control, got {quad_res:?}"
    );

    let alloc_rep = check_scaling_allocating(
        "zed_tests_neg_ctrl_unexpected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    let bytes_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {bytes_err:?}"
    );
    Ok(())
}
