//! Thin Rust driver parity harness for Pure-Zed Selfhost Verification Suite Part 9
//! (`zed/tests/selfhost_suite_part9/`):
//!
//! 1. **Hygiene & Canonical Formatting:** `<= 500` LOC/file, `<= 80` LOC/fn, `<= 110` cols,
//!    zero host paths, 0-drift `CanonFmt(DotAssign)`, and 0-error / 0-warning check
//!    (`max_check_executions == 1`) on all 7 modules.
//! 2. **Pure-Zed Test Execution & Zero RC Leaks:** `run_tests_file_with_mode` passes 100%
//!    of inline `test { ... }` rows and `test_*() -> bool` predicates with `live_objects() == 0`.
//! 3. **4-Way Differential Parity & Stripped AOT ELF Audit:**
//!    `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler
//!    symbols, `0` RPATHs, native AOT execution, and `live_objects() == 0` across all 7 modules.
//! 4. **Live Mutation Negative Control:** mutating a passing assertion fails cleanly with
//!    `report.failed >= 1`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, compile_source_with_mode, compile_workspace_file, emit_aot_object,
    format_source_verified, inspect_elf64, link_aot_object, run_jit, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::Decl;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PART9_MODULES: &[(&str, &str)] = &[
    ("p9_t01_arch", "t01_arch_platform_intrinsics.zed"),
    ("p9_t02_linkers", "t02_cross_target_linkers.zed"),
    ("p9_t03_abi_ra", "t03_abi_regalloc_sched.zed"),
    ("p9_t04_http_net", "t04_http_arena_net.zed"),
    ("p9_t05_gpu_fp", "t05_gpu_fp_int_types.zed"),
    ("p9_t06_gardel", "t06_gardel_dbsp_wavefront.zed"),
    ("p9_t07_w8_w9", "t07_w8_w9_c_parity_and_superopt.zed"),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_part9_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

fn part9_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/selfhost_suite_part9")
}

fn check_fn_loc_limit(path: &Path, src: &str) -> TestRes {
    let mut interner = Interner::new();
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "{}: parse errors during fn LOC check: {:?}",
        path.display(),
        parsed.errors
    );
    let line_starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let line_of = |byte_pos: usize| -> usize { line_starts.partition_point(|&s| s <= byte_pos) };
    for &raw_id in &parsed.top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(id) {
            id = *decl;
        }
        let fn_name = match parsed.arena.decl(id) {
            Some(Decl::Function { name, .. }) | Some(Decl::Method { name, .. }) => {
                interner.resolve_or_empty(*name).to_owned()
            }
            _ => continue,
        };
        if let Some(sp) = parsed.arena.decl_span(id) {
            let start_line = line_of(sp.start.as_usize());
            let end_line = line_of(sp.end.as_usize().saturating_sub(1));
            let fn_loc = end_line.saturating_sub(start_line) + 1;
            assert!(
                fn_loc <= 80,
                "{}: fn `{fn_name}` has {fn_loc} LOC (> 80)",
                path.display()
            );
        }
    }
    Ok(())
}

fn verify_module_4way_and_stripped_elf(tag: &str, file_name: &str, expected: &str) -> TestRes {
    let path = part9_dir().join(file_name);
    let src = fs::read_to_string(&path)?;
    let rep =
        verify_differential_with_mode(tag, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        file_name,
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, expected, "[{tag}] JIT run mismatch");
    assert_eq!(jit_run.live_objects, 0, "[{tag}] JIT RC leak detected");

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] linked ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        linked.binary.size_bytes
    );

    let elf_bytes = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] unexpected RPATH in stripped AOT ELF"
    );

    let out = Command::new(&linked.binary.path).output()?;
    assert!(
        out.status.success(),
        "[{tag}] AOT ELF exit {:?}, stderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        expected,
        "[{tag}] AOT ELF stdout mismatch"
    );
    Ok(())
}

#[test]
fn selfhost_suite_part9_hygiene_canon_fmt_and_check() -> TestRes {
    let dir = part9_dir();
    assert!(
        dir.join("zed.manifest").is_file(),
        "missing selfhost_suite_part9/zed.manifest"
    );

    for &(_, file_name) in PART9_MODULES {
        let path = dir.join(file_name);
        let src = fs::read_to_string(&path)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{file_name}: {loc} LOC (> 500)");
        for (idx, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{file_name}:{}: {cols} cols (> 110)", idx + 1);
        }
        assert!(
            !src.contains("/home/") && !src.contains("/working_dir/"),
            "{file_name}: host path leaked into source"
        );

        let fmt_res = format_source_verified(file_name, &src)
            .map_err(|e| format!("{file_name}: format_source_verified failed: {e}"))?;
        assert_eq!(
            fmt_res.formatted, src,
            "{file_name}: formatting drift detected (run `zedc fmt`)"
        );
        check_fn_loc_limit(&path, &src)?;

        let cw = compile_workspace_file(
            &path,
            PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            !cw.has_errors(),
            "{file_name}: check errors:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warn_cnt = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(
            warn_cnt,
            0,
            "{file_name}: unexpected warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let compiled = cw.require_compiled()?;
        assert_eq!(
            compiled.metrics().max_check_executions,
            1,
            "{file_name}: duplicate checker pass"
        );
    }
    Ok(())
}

#[test]
fn selfhost_suite_part9_pure_zed_tests_and_zero_leaks() -> TestRes {
    let dir = part9_dir();
    let mut total_passed = 0usize;
    for &(_, file_name) in PART9_MODULES {
        let path = dir.join(file_name);
        let report = run_tests_file_with_mode(&path, &RunConfig::default(), SyntaxMode::DotAssign)?;
        assert_eq!(
            report.failed, 0,
            "{file_name}: test failures: {:?}",
            report.cases
        );
        assert!(
            report.passed >= 7,
            "{file_name}: expected >= 7 executed test cases, got {}",
            report.passed
        );
        total_passed += report.passed;
    }
    assert!(
        total_passed >= 70,
        "expected >= 70 total part9 pure-Zed test cases, got {total_passed}"
    );
    Ok(())
}

#[test]
fn selfhost_suite_part9_four_way_differential_parity_and_stripped_elf() -> TestRes {
    for &(tag, file_name) in PART9_MODULES {
        verify_module_4way_and_stripped_elf(tag, file_name, "int:7")?;
    }
    Ok(())
}

#[test]
fn selfhost_suite_part9_live_mutation_negative_control() -> TestRes {
    let src_path = part9_dir().join("t01_arch_platform_intrinsics.zed");
    let src = fs::read_to_string(&src_path)?;
    let needle = "([1, 2, -1, 3], 4) -> 2,";
    assert!(src.contains(needle), "expected mutation target not found");
    let mutated = src.replacen(needle, "([1, 2, -1, 3], 4) -> 99,", 1);

    let tmp = TempDirGuard::new("mut_neg")?;
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let mut_file = tmp.0.join("t01_mutated.zed");
    fs::write(&mut_file, mutated)?;

    let report = run_tests_file_with_mode(&mut_file, &RunConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        report.failed >= 1,
        "mutation negative control must fail cleanly, got passed={} failed={}",
        report.passed,
        report.failed
    );
    Ok(())
}
