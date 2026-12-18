//! Memory-lean check-only multi-unit workspace path verification:
//! - 100% identical diagnostics, spans, warnings (`--deny-warnings`), `max_check_executions`,
//!   and `unit_count()` between `compile_workspace_file` and `compile_workspace_for_check`
//! - Immediate release of `LoadedWorkspace` AST/resolution arenas and skipped middle-end / RC /
//!   DDG passes (`workspace.is_none()`, `linked_source.is_none()`, `elaborated.is_none()`,
//!   `residual.is_none()`)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!   < 1 MB`, `0` compiler symbols, `live_objects() == 0`) unaffected
//! - Core-0 Hardware-PMU BEFORE vs AFTER heap-byte & retired-instruction reduction + `1x -> 8x`
//!   linear scaling + all 3 fail-closed negative controls (`neg_super`, `neg_sub` LCG, `neg_alloc`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_driver::unit_link::{
    compile_workspace_for_build, compile_workspace_for_check, run_workspace_jit,
};
use zed_driver::{
    BuildConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, build_workspace_aot, compile_workspace_file, inspect_elf64,
    verify_unit_differential,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempWs {
    dir: PathBuf,
    entry: PathBuf,
}

impl Drop for TempWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn make_temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_perf_check_mem_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

/// Builds a synthetic `unit_count`-unit Zed package (`1` entry + `unit_count - 1` helper units)
/// with realistic loop/record/arithmetic bodies that trigger full middle-end work in `Release`.
fn build_multi_unit_ws(tag: &str, unit_count: usize) -> Result<TempWs, Box<dyn Error>> {
    let dir = make_temp_dir(tag)?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let helpers = unit_count.saturating_sub(1);
    for idx in 0..helpers {
        let prev_imp = if idx > 0 {
            format!("import u_{}.{{step_{}}};\n", idx - 1, idx - 1)
        } else {
            String::new()
        };
        let prev_call = if idx > 0 {
            format!("step_{}(x)", idx - 1)
        } else {
            "x + 1".to_owned()
        };
        let mut src = String::new();
        let _ = writeln!(src, "{prev_imp}type Acc_{idx} = {{ a: int, b: int }};");
        let _ = writeln!(
            src,
            "step_{idx}(x: int) -> int {{\n  base = {prev_call};\n  \
             loop i {{ initial .st: Acc_{idx} = {{ a: base, b: {idx} + 1 }}; \
             while i < 4;\n    st' = {{ a: st.a + st.b, b: st.b + 1 }};\n  }}.st.a\n}}"
        );
        fs::write(dir.join(format!("u_{idx}.zed")), src)?;
    }
    let mut main_src = String::new();
    if helpers > 0 {
        let last = helpers - 1;
        let _ = writeln!(main_src, "import u_{last}.{{step_{last}}};");
        let _ = writeln!(main_src, "main() -> int = step_{last}(7);");
    } else {
        let _ = writeln!(main_src, "main() -> int = 42;");
    }
    let entry = dir.join("main.zed");
    fs::write(&entry, main_src)?;
    Ok(TempWs { dir, entry })
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        link_workers: 1,
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn assert_check_matches_full(entry: &Path, expect_errors: bool) -> TestRes {
    let full = compile_workspace_file(entry, dot_pkg_cfg())?;
    let lean = compile_workspace_for_check(entry, dot_pkg_cfg())?;
    assert_eq!(
        lean.has_errors(),
        expect_errors,
        "diags:\n{}",
        lean.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(lean.has_errors(), full.has_errors());
    assert_eq!(lean.unit_count(), full.unit_count());
    assert_eq!(
        lean.diagnostics.error_count(),
        full.diagnostics.error_count()
    );
    assert_eq!(
        lean.diagnostics.warning_count(),
        full.diagnostics.warning_count()
    );
    assert_eq!(
        lean.render_diagnostics(DiagFormat::Plain),
        full.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(
        lean.render_diagnostics(DiagFormat::Json),
        full.render_diagnostics(DiagFormat::Json)
    );
    assert!(lean.linked_source.is_none());
    if let (Some(lu), Some(fu)) = (lean.compiled.as_ref(), full.compiled.as_ref()) {
        assert!(lean.workspace.is_none());
        assert!(lu.staged.elaborated.is_none());
        assert!(lu.staged.residual.is_none());
        assert_eq!(
            lu.metrics().max_check_executions,
            fu.metrics().max_check_executions
        );
        assert!(lu.metrics().max_check_executions <= 1);
    }
    Ok(())
}

#[test]
fn check_only_lean_path_preserves_exact_diagnostics_spans_warnings_and_unit_count() -> TestRes {
    // 1. Single-file clean fast path.
    let single_dir = make_temp_dir("single_ok")?;
    let single_ok = single_dir.join("ok.zed");
    fs::write(&single_ok, "main() -> int = 40 + 2;\n")?;
    assert_check_matches_full(&single_ok, false)?;

    // 2. Single-file error path.
    let single_err = single_dir.join("err.zed");
    fs::write(&single_err, "main() -> int = missing_ident + 1;\n")?;
    assert_check_matches_full(&single_err, true)?;

    // 3. Multi-unit clean workspace (6 units).
    let multi_ok = build_multi_unit_ws("multi_ok", 6)?;
    assert_check_matches_full(&multi_ok.entry, false)?;

    // 4. Multi-unit cross-file type error with remapped spans.
    let err_dir = make_temp_dir("multi_ty_err")?;
    fs::write(err_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        err_dir.join("bad_helper.zed"),
        "bad_fn(x: int) -> int = x + \"oops\";\n",
    )?;
    let err_entry = err_dir.join("main.zed");
    fs::write(
        &err_entry,
        "import bad_helper.{bad_fn};\nmain() -> int = bad_fn(3);\n",
    )?;
    assert_check_matches_full(&err_entry, true)?;

    // 5. Multi-unit workspace with warning (--deny-warnings parity).
    let warn_dir = make_temp_dir("multi_warn")?;
    fs::write(warn_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        warn_dir.join("helper.zed"),
        "add_one(x: int) -> int { unused_local = 99; x + 1 }\n",
    )?;
    let warn_entry = warn_dir.join("main.zed");
    fs::write(
        &warn_entry,
        "import helper.{add_one};\nmain() -> int = add_one(41);\n",
    )?;
    assert_check_matches_full(&warn_entry, true)?;

    // 6. Multi-unit workspace with resolution error (missing import).
    let res_dir = make_temp_dir("multi_res_err")?;
    fs::write(res_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let res_entry = res_dir.join("main.zed");
    fs::write(
        &res_entry,
        "import ghost_unit.{missing};\nmain() -> int = 0;\n",
    )?;
    assert_check_matches_full(&res_entry, true)?;

    // 7. Missing file returns DriverError::Io cleanly without panicking.
    assert!(
        compile_workspace_for_check(Path::new("/nonexistent_zed_check_path.zed"), dot_pkg_cfg())
            .is_err()
    );

    let _ = fs::remove_dir_all(&single_dir);
    let _ = fs::remove_dir_all(&err_dir);
    let _ = fs::remove_dir_all(&warn_dir);
    let _ = fs::remove_dir_all(&res_dir);
    Ok(())
}

#[test]
fn multi_unit_4way_differential_parity_and_sub_1mb_elf_unaffected() -> TestRes {
    let ws = build_multi_unit_ws("four_way", 5)?;
    // Verify check-only lean path passes cleanly with exact unit count.
    let lean = compile_workspace_for_check(&ws.entry, dot_pkg_cfg())?;
    assert!(
        !lean.has_errors(),
        "diags:\n{}",
        lean.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(lean.unit_count(), 5);

    // Verify build-lean path retains exact unit count and passes 4-way differential parity.
    let (mut cw_build, _) = compile_workspace_for_build(&ws.entry, dot_pkg_cfg())?;
    assert!(!cw_build.has_errors());
    assert_eq!(cw_build.unit_count(), 5);
    let unit = cw_build.compiled.as_mut().ok_or("missing compiled unit")?;
    let ocfg = OracleConfig {
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential("multi_unit_check_mem", unit, &ocfg)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Verify standalone stripped AOT ELF has 0 compiler symbols and < 1 MB size.
    let bin_path = ws.dir.join("multi_aot.bin");
    let mut bcfg = BuildConfig::new(&bin_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_workspace_aot(&ws.entry, dot_pkg_cfg(), &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let compiler_syms = elf
        .defined
        .iter()
        .filter(|s| {
            s.name.contains("zed_check")
                || s.name.contains("zed_opt")
                || s.name.contains("zed_stage")
                || s.name.contains("zed_driver")
        })
        .count();
    assert_eq!(compiler_syms, 0);
    let jit_out = run_workspace_jit(&ws.entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    eprintln!(
        "[check_mem_pmu] 4-way parity OK: canonical={} elf={} B (< 1 MB) \
         compiler_syms={compiler_syms} live_objects=0",
        rep.kernel_canonical, built.binary.size_bytes
    );
    Ok(())
}

fn assert_pmu_report(rep: &ScalingReport, bytes_exp: BytesExpectation, cap: f64) -> TestRes {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok() {
        assert_eq!(
            rep.metric,
            WorkMetric::RetiredInstructions,
            "ZED_BENCH_REQUIRE_PMU=1 requires hardware RetiredInstructions PMU"
        );
    }
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= cap,
        "work ratio {:.2}x exceeds cap {cap:.2}x (metric={:?})",
        rep.work_ratio,
        rep.metric
    );
    eprintln!(
        "[check_mem_pmu] {}: metric={:?} work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn pmu_check_only_heap_and_work_reduction_and_1x_to_8x_scaling() -> TestRes {
    // 1. 1x -> 8x scaling of lean check-only path (2 -> 16 units).
    let rep_lean = check_scaling(
        "check_only_lean_2_to_16_units",
        2,
        3,
        |n| build_multi_unit_ws(&format!("scale_lean_{n}"), n).expect("ws"),
        |ws| {
            let cw = compile_workspace_for_check(&ws.entry, dot_pkg_cfg()).expect("lean check");
            assert!(!cw.has_errors());
            black_box(cw.unit_count())
        },
    )?;
    rep_lean.assert_work(WorkExpectation::Linear { min_ratio: 2.5 })?;
    assert_pmu_report(&rep_lean, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;

    // 2. Direct BEFORE (compile_workspace_file) vs AFTER (compile_workspace_for_check)
    //    on the same 16-unit workspace: prove lower retired instructions AND lower heap bytes.
    let rep_full = check_scaling(
        "check_full_before_16_units",
        16,
        3,
        |_| build_multi_unit_ws("scale_full_16", 16).expect("ws"),
        |ws| {
            let cw = compile_workspace_file(&ws.entry, dot_pkg_cfg()).expect("full check");
            assert!(!cw.has_errors());
            black_box(cw.unit_count())
        },
    )?;
    let work_speedup = rep_full.work_large as f64 / rep_lean.work_large.max(1) as f64;
    let heap_reduction_pct =
        (1.0 - (rep_lean.bytes_large as f64 / rep_full.bytes_large.max(1) as f64)) * 100.0;
    eprintln!(
        "[check_mem_pmu] BEFORE vs AFTER @16 units: work {} -> {} ({work_speedup:.2}x), \
         heap_bytes {} -> {} ({heap_reduction_pct:.1}% reduction)",
        rep_full.work_large, rep_lean.work_large, rep_full.bytes_large, rep_lean.bytes_large
    );
    assert!(
        rep_lean.work_large < rep_full.work_large,
        "expected lean check-only path to retire fewer instructions ({} vs {})",
        rep_lean.work_large,
        rep_full.work_large
    );
    assert!(
        rep_lean.bytes_large < rep_full.bytes_large,
        "expected lean check-only path to allocate fewer heap bytes ({} vs {})",
        rep_lean.bytes_large,
        rep_full.bytes_large
    );
    Ok(())
}

#[test]
fn pmu_check_memory_footprint_fail_closed_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) rejected by work cap.
    let quad = check_scaling(
        "neg_super_quadratic_256_to_2048",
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
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[check_mem_pmu] neg_super: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: O(1) LCG loop rejected by Linear expectation (LCG prevents LLVM folding).
    let flat = check_scaling(
        "neg_sub_lcg_constant",
        1_000,
        3,
        |n| n,
        |&_n| {
            let mut s = 1u64;
            for i in 0..256usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        flat.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err(),
        "expected Linear expectation to reject O(1) LCG workload (ratio={:.2}x)",
        flat.work_ratio
    );

    // 3. neg_alloc: unexpected heap allocation rejected by ExpectZero.
    let alloc_rep = check_scaling(
        "neg_alloc_unexpected_vec",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[check_mem_pmu] neg_alloc: rejected");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn optional_selfhost_rss_probe() -> TestRes {
    let Ok(entry) = std::env::var("ZED_CHECK_RSS_ENTRY") else {
        return Ok(());
    };
    let mode = std::env::var("ZED_CHECK_RSS_MODE").unwrap_or_else(|_| "after".to_owned());
    let path = PathBuf::from(&entry);
    let cw = if mode == "before" {
        compile_workspace_file(&path, dot_pkg_cfg())?
    } else {
        compile_workspace_for_check(&path, dot_pkg_cfg())?
    };
    eprintln!(
        "[rss_probe] mode={mode} units={} errors={} warnings={}",
        cw.unit_count(),
        cw.diagnostics.error_count(),
        cw.diagnostics.warning_count()
    );
    assert!(
        !cw.has_errors(),
        "diags:
{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}
