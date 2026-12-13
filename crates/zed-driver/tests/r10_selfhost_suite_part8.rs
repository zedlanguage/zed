//! End-to-end verification harness for Pure-Zed Selfhost Verification Suite Part 8
//! (`zed/tests/selfhost_suite_part8/`):
//!
//! 1. **Hygiene, PortCaps = [], & Canonical Formatting:** verifies `<= 500` LOC/file,
//!    `<= 80` LOC/fn, `<= 110` cols, zero host home-dir paths, `PortCaps = []`, and 0-drift
//!    `CanonFmt(DotAssign)` on all 6 Part 8 modules.
//! 2. **`zedc check --deny-warnings` & `zedc test` (100% Pass Rate):** compiles every Part 8
//!    module with `0` errors, `0` warnings, `max_check_executions == 1`, and runs all tests
//!    with `0` failures and `live_objects == 0`.
//! 3. **4-Way Differential Parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//!    ELF < 1 MB`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`):** verifies all
//!    6 Part 8 modules end-to-end.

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
    RunConfig, SyntaxMode, compile_source_with_mode, compile_workspace_file,
    derive_workspace_runtime_policy, emit_aot_object, format_source_verified, inspect_elf64,
    link_aot_object, run_jit, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::Decl;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PART8_MODULES: &[(&str, &str, &str)] = &[
    (
        "t01_w9_c_parity",
        "t01_w9_c_parity_and_fast_ops.zed",
        "int:6",
    ),
    (
        "t02_smt_float_bv",
        "t02_smt_float_and_bv_peepholes.zed",
        "int:4",
    ),
    (
        "t03_backend_icf",
        "t03_backend_superopt_and_icf.zed",
        "int:4",
    ),
    (
        "t04_net_tooling",
        "t04_net_protocols_and_tooling.zed",
        "int:5",
    ),
    (
        "t05_loops_primed",
        "t05_loop_generations_and_primed_reads.zed",
        "int:4",
    ),
    (
        "t06_sym_units_bin",
        "t06_symbolic_units_and_binary_grammars.zed",
        "int:3",
    ),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_part8_{tag}_{}_{}",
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

fn part8_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/selfhost_suite_part8")
}

fn check_fn_loc_cap(path: &Path, src: &str) -> TestRes {
    let mut interner = Interner::new();
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "{}: parse errors: {:?}",
        path.display(),
        parsed.errors
    );
    let line_starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let line_of = |pos: usize| line_starts.partition_point(|&s| s <= pos);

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
            let fn_lines = end_line.saturating_sub(start_line) + 1;
            assert!(
                fn_lines <= 80,
                "{}: function `{fn_name}` is {fn_lines} LOC (> 80)",
                path.display()
            );
        }
    }
    Ok(())
}

fn verify_module_4way_and_elf(tag: &str, path: &Path, expected: &str) -> TestRes {
    let src = fs::read_to_string(path)?;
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
        rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    let unit =
        compile_source_with_mode(tag, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT RC leak detected");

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
        "[{tag}] AOT ELF exit {:?}",
        out.status
    );
    assert_eq!(
        String::from_utf8(out.stdout)?.trim(),
        expected,
        "[{tag}] stripped AOT ELF stdout mismatch"
    );
    Ok(())
}

#[test]
fn part8_hygiene_portcaps_and_canon_fmt_zero_drift() -> TestRes {
    let dir = part8_dir();
    assert!(
        dir.join("zed.manifest").is_file(),
        "missing zed.manifest in {}",
        dir.display()
    );
    for &(_tag, file, _expected) in PART8_MODULES {
        let path = dir.join(file);
        assert!(path.is_file(), "missing Part 8 module {}", path.display());
        let src = fs::read_to_string(&path)?;
        let line_count = src.lines().count();
        assert!(line_count <= 500, "{file}: {line_count} LOC (> 500)");
        for (idx, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{file}:{}: {cols} cols (> 110)", idx + 1);
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "{file}:{}: host path leaked",
                idx + 1
            );
        }
        check_fn_loc_cap(&path, &src)?;
        let fmt_res = format_source_verified(file, &src)?;
        assert_eq!(src, fmt_res.formatted, "{file}: CanonFmt drift detected");

        let cw = compile_workspace_file(&path, PackageConfig::default())?;
        let policy = derive_workspace_runtime_policy(&cw);
        assert!(
            policy.port_caps == Default::default(),
            "{file}: expected PortCaps = [], found {:?}",
            policy.port_caps
        );
    }
    Ok(())
}

#[test]
fn part8_check_deny_warnings_and_zedc_test_all_pass() -> TestRes {
    let dir = part8_dir();
    let mut total_passed = 0usize;
    for &(tag, file, _expected) in PART8_MODULES {
        let path = dir.join(file);
        let src = fs::read_to_string(&path)?;
        let unit =
            compile_source_with_mode(tag, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{file}: compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let warns: Vec<_> = unit
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .collect();
        assert!(
            warns.is_empty(),
            "{file}: unexpected warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        assert_eq!(
            unit.staged.metrics.max_check_executions, 1,
            "{file}: duplicate check"
        );

        let report = run_tests_file_with_mode(&path, &RunConfig::default(), SyntaxMode::DotAssign)?;
        assert_eq!(
            report.failed, 0,
            "{file}: failed tests in report: {report:?}"
        );
        assert!(report.passed > 0, "{file}: expected >= 1 test");
        total_passed += report.passed;
    }
    assert!(
        total_passed >= 50,
        "expected >= 50 passing tests across Part 8, got {total_passed}"
    );
    Ok(())
}

#[test]
fn part8_four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let dir = part8_dir();
    for &(tag, file, expected) in PART8_MODULES {
        verify_module_4way_and_elf(tag, &dir.join(file), expected)?;
    }
    Ok(())
}
