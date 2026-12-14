//! End-to-end verification harness for the pure-Zed test suite (`zed/tests/`):
//!
//! 1. **Hygiene & Canonical Formatting:** walks every `.zed` file under `zed/tests/`,
//!    enforcing `<= 500` LOC/file, `<= 80` LOC/fn, `<= 110` cols, zero host paths,
//!    and 0-drift `CanonFmt(DotAssign)` on all positive and parseable reject files.
//! 2. **100% Pass Rate (`zedc test --no-cache` & `zed_driver::run_tests_file`):**
//!    compiles every positive file with `0` errors, `0` warnings, `max_check_executions == 1`,
//!    and runs every inline `test { ... }` row and `test_*() -> bool` predicate with
//!    `0` failures and `live_objects() == 0`.
//! 3. **Negative-Control Diagnostic Rejections:** compiles every fixture under
//!    `zed/tests/diagnostics/reject/` carrying `expect-reject: <CODE>` and verifies
//!    compilation fails with the exact expected `E_*` diagnostic rule ID.
//! 4. **4-Way Differential Parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`):**
//!    runs representative multi-subsystem suites from every directory under `zed/tests/`.
//! 5. **Manifest-Granted Port Replay Parity:** verifies `effects_caps/granted_ports/`
//!    capability derivation and deterministic `MockPortHost` -> `ZEDRLOG3` replay.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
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
    link_aot_object, replay_jit, run_jit_recorded, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{MockPortHost, ReplayLog};
use zed_span::FileId;
use zed_syntax::ast::Decl;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const EXPECTED_SUBSYSTEMS: &[&str] = &[
    "ad_calculus",
    "bench_pmu",
    "diagnostics",
    "effects_caps",
    "loops_gen",
    "parallel_rc",
    "stage_pe",
    "syntax",
    "types_domains",
];

const SYNTAX_ERROR_CODES: &[&str] = &[
    "E_DOT_ON_STATE_UPDATE",
    "E_MIXED_IF_BRANCH_FORM",
    "E_MIXED_PAR_SEQ_BOOL",
    "E_RETIRED_LOCAL_BINDING",
    "E_SYNTAX_CHAINED_ELSE",
    "E_SYN_BARE_ELSE",
    "E_SYN_NESTING_TOO_DEEP",
    "E_TOP_LEVEL_DOT_BINDING",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_suite_parity_{tag}_{}_{}",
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn zed_tests_root() -> PathBuf {
    repo_root().join("zed/tests")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), std::io::Error> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    entries.sort();
    for path in entries {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.starts_with('.') {
            continue;
        }
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn extract_expect_reject(src: &str) -> Option<String> {
    for line in src.lines().take(12) {
        if let Some(rest) = line.split("expect-reject:").nth(1) {
            let code = rest.trim();
            if !code.is_empty() {
                return Some(code.to_owned());
            }
        }
    }
    None
}

fn is_reject_path(path: &Path) -> bool {
    path.components().any(|c| c.as_os_str() == "reject")
}

fn check_function_loc_limit(path: &Path, src: &str) -> TestRes {
    let mut interner = Interner::new();
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "{}: unexpected parse errors: {:?}",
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
            let fn_lines = end_line.saturating_sub(start_line) + 1;
            assert!(
                fn_lines <= 80,
                "{}: function `{fn_name}` is {fn_lines} LOC (> 80 LOC cap)",
                path.display()
            );
        }
    }
    Ok(())
}

fn locate_or_build_zedc() -> Result<PathBuf, Box<dyn Error>> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let exe = std::env::current_exe()?;
    for anc in exe.ancestors().skip(1) {
        let cand = anc.join("zedc");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    let mut profile_dir = None;
    let mut profile_name = "debug";
    for anc in exe.ancestors().skip(1) {
        if let Some(name) = anc.file_name().and_then(|n| n.to_str())
            && matches!(name, "debug" | "release" | "bench-test")
        {
            profile_dir = Some(anc.to_path_buf());
            profile_name = name;
            break;
        }
    }
    let root = repo_root();
    let profile_dir = profile_dir.unwrap_or_else(|| root.join("build/cargo/debug"));
    let mut cmd = Command::new("cargo");
    cmd.current_dir(&root)
        .args(["build", "--offline", "-p", "zedc", "--bin", "zedc"]);
    if profile_name == "release" {
        cmd.arg("--release");
    } else if profile_name != "debug" {
        cmd.args(["--profile", profile_name]);
    }
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "cargo build zedc failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cand = profile_dir.join("zedc");
    assert!(cand.is_file(), "built zedc missing at {}", cand.display());
    Ok(cand)
}

fn verify_module_4way_and_stripped_elf(tag: &str, rel_path: &str, expected: &str) -> TestRes {
    let path = zed_tests_root().join(rel_path);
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
        rel_path,
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
        String::from_utf8(out.stdout)?.trim(),
        expected,
        "[{tag}] stripped AOT ELF stdout mismatch"
    );
    Ok(())
}

#[test]
fn pure_zed_suite_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = zed_tests_root();
    for &sub in EXPECTED_SUBSYSTEMS {
        let sub_dir = root.join(sub);
        assert!(
            sub_dir.is_dir(),
            "missing subsystem directory {}",
            sub_dir.display()
        );
    }

    let mut files = Vec::new();
    collect_zed_files(&root, &mut files)?;
    assert!(
        files.len() >= 90,
        "expected >= 90 pure-Zed test files under zed/tests/, found {}",
        files.len()
    );

    let mut formatted_checked = 0usize;
    let mut syntax_rejects = 0usize;
    for path in &files {
        let src = fs::read_to_string(path)?;
        let line_count = src.lines().count();
        assert!(
            line_count <= 500,
            "{}: {line_count} LOC exceeds 500 LOC cap",
            path.display()
        );
        for (idx, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(
                cols <= 110,
                "{}:{}: {cols} cols exceeds 110-col limit",
                path.display(),
                idx + 1
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "{}:{}: forbidden host path in test file",
                path.display(),
                idx + 1
            );
        }

        let expect_code = extract_expect_reject(&src);
        let is_syntax_reject = expect_code
            .as_deref()
            .is_some_and(|c| SYNTAX_ERROR_CODES.contains(&c));
        if is_syntax_reject {
            syntax_rejects += 1;
            continue;
        }

        let label = path.display().to_string();
        let fmt_res = format_source_verified(&label, &src)
            .map_err(|e| format!("{label}: format_source_verified failed: {e}"))?;
        assert_eq!(
            fmt_res.formatted, src,
            "{label}: formatting drift detected (run `zedc fmt`)"
        );
        check_function_loc_limit(path, &src)?;
        formatted_checked += 1;
    }

    assert_eq!(syntax_rejects, SYNTAX_ERROR_CODES.len());
    assert!(formatted_checked >= 80);
    Ok(())
}

#[test]
fn pure_zed_suite_all_positive_files_pass_check_and_jit_tests() -> TestRes {
    let root = zed_tests_root();
    let mut files = Vec::new();
    collect_zed_files(&root, &mut files)?;

    let positive: Vec<PathBuf> = files.into_iter().filter(|p| !is_reject_path(p)).collect();
    assert!(
        positive.len() >= 45,
        "expected >= 45 positive test files, found {}",
        positive.len()
    );

    let mut total_cases = 0usize;
    for path in &positive {
        let cw = compile_workspace_file(
            path,
            PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            !cw.has_errors(),
            "{}: check errors:\n{}",
            path.display(),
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
            "{}: unexpected warnings:\n{}",
            path.display(),
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let compiled = cw.require_compiled()?;
        assert_eq!(
            compiled.metrics().max_check_executions,
            1,
            "{}: duplicate checker pass",
            path.display()
        );

        let report = run_tests_file_with_mode(path, &RunConfig::default(), SyntaxMode::DotAssign)?;
        assert_eq!(
            report.failed,
            0,
            "{}: JIT test failures: {:?}",
            path.display(),
            report.cases
        );
        assert!(
            report.passed >= 1,
            "{}: expected >= 1 executed test case",
            path.display()
        );
        total_cases += report.passed;
    }
    assert!(
        total_cases >= 700,
        "expected >= 700 pure-Zed test cases across zed/tests/, got {total_cases}"
    );

    // Also run the real `zedc` CLI (`zedc test --no-cache` and `zedc fmt --check`)
    // across one representative module from every subsystem directory.
    let zedc = locate_or_build_zedc()?;
    let cli_samples = [
        "syntax/lexer_literals.zed",
        "types_domains/refined_types.zed",
        "loops_gen/loop_forms.zed",
        "ad_calculus/forward_mode_jvp.zed",
        "effects_caps/purity_and_taint.zed",
        "parallel_rc/fam_and_scans.zed",
        "stage_pe/interval_set_switch.zed",
        "diagnostics/repaired_units_taint.zed",
        "bench_pmu/scaling_core.zed",
    ];
    for rel in cli_samples {
        let p = root.join(rel);
        let fmt_out = Command::new(&zedc)
            .args(["fmt", "--check"])
            .arg(&p)
            .output()?;
        assert!(
            fmt_out.status.success(),
            "zedc fmt --check failed on {rel}: {}",
            String::from_utf8_lossy(&fmt_out.stderr)
        );
        let test_out = Command::new(&zedc)
            .args(["test", "--no-cache"])
            .arg(&p)
            .output()?;
        let stdout = String::from_utf8_lossy(&test_out.stdout);
        let stderr = String::from_utf8_lossy(&test_out.stderr);
        assert!(
            test_out.status.success(),
            "zedc test --no-cache failed on {rel}:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains(", 0 failed"),
            "unexpected zedc test output on {rel}:\n{stdout}"
        );
    }
    Ok(())
}

#[test]
fn pure_zed_suite_negative_control_diagnostics_reject_with_expected_codes() -> TestRes {
    let reject_root = zed_tests_root().join("diagnostics/reject");
    let mut files = Vec::new();
    collect_zed_files(&reject_root, &mut files)?;

    let mut checked = 0usize;
    let mut seen_codes = BTreeSet::new();
    for path in &files {
        let src = fs::read_to_string(path)?;
        let Some(expected_code) = extract_expect_reject(&src) else {
            continue;
        };
        let cw = compile_workspace_file(
            path,
            PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            cw.has_errors(),
            "{}: expected rejection with `{expected_code}`, but compiled cleanly",
            path.display()
        );
        let codes: Vec<&str> = cw
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&expected_code.as_str()),
            "{}: expected `{expected_code}`, got {codes:?}\n{}",
            path.display(),
            cw.render_diagnostics(DiagFormat::Plain)
        );
        seen_codes.insert(expected_code);
        checked += 1;
    }

    assert!(
        checked >= 48,
        "expected >= 48 negative-control reject fixtures, checked {checked}"
    );
    for required in [
        "E_UNIT_MISMATCH",
        "E_TAINT_SINK_VIOLATION",
        "E_CAP_UNGRANTED",
        "E_CAPABILITY_DENIED",
        "E_NON_EXHAUSTIVE_MATCH",
        "E_GEN_SELF_CYCLE",
        "E_STAGE_CYCLE",
        "E_OBLIGATION_REFUTED",
        "E_SYN_NESTING_TOO_DEEP",
        "E_RT_COMPILE_REFUSED",
        "E_USER_GRAMMAR_INVALID",
        "E_ORDER_JOIN_CONFLICT",
        "E_FACET_INVALID_WITHOUT",
    ] {
        assert!(
            seen_codes.contains(required),
            "missing required diagnostic rule coverage for `{required}`"
        );
    }
    Ok(())
}

#[test]
fn pure_zed_suite_four_way_differential_parity_across_all_subsystems() -> TestRes {
    let cases = [
        ("r10_4way_syntax", "syntax/dot_assign_blocks.zed", "int:9"),
        (
            "r10_4way_types_refined",
            "types_domains/refined_types.zed",
            "int:5",
        ),
        (
            "r10_4way_types_coll",
            "types_domains/collections_records.zed",
            "int:6",
        ),
        ("r10_4way_loops", "loops_gen/primed_dag.zed", "int:4"),
        (
            "r10_4way_ad_jvp",
            "ad_calculus/forward_mode_jvp.zed",
            "int:10",
        ),
        (
            "r10_4way_effects_crypto",
            "effects_caps/cryptosafe_secret.zed",
            "int:4",
        ),
        (
            "r10_4way_effects_ports",
            "effects_caps/ports_fail_closed.zed",
            "int:5",
        ),
        (
            "r10_4way_par_rc",
            "parallel_rc/perceus_rc_reuse.zed",
            "int:5",
        ),
        (
            "r10_4way_par_scan",
            "parallel_rc/fam_and_scans.zed",
            "int:7",
        ),
        (
            "r10_4way_stage_mix",
            "stage_pe/partial_eval_mix.zed",
            "int:5",
        ),
        (
            "r10_4way_stage_gram",
            "stage_pe/struct_grammar_text.zed",
            "int:3",
        ),
        (
            "r10_4way_stage_lut",
            "stage_pe/interval_set_switch.zed",
            "int:4",
        ),
        (
            "r10_4way_diag_repaired",
            "diagnostics/repaired_match_failure.zed",
            "int:9",
        ),
        ("r10_4way_bench_core", "bench_pmu/scaling_core.zed", "int:9"),
    ];
    for (tag, rel, expected) in cases {
        verify_module_4way_and_stripped_elf(tag, rel, expected)?;
    }
    Ok(())
}

#[test]
fn pure_zed_suite_manifest_granted_ports_and_replay_parity() -> TestRes {
    let entry = zed_tests_root().join("effects_caps/granted_ports/clock_log_pmu.zed");
    let cw = compile_workspace_file(
        &entry,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let policy = derive_workspace_runtime_policy(&cw);
    assert!(policy.from_manifest);
    assert!(policy.port_caps.clock && policy.port_caps.log && policy.port_caps.pmu);

    let unit = cw.require_compiled()?;
    let run_cfg = RunConfig {
        port_caps: policy.port_caps.clone(),
        ..RunConfig::default()
    };
    let mock = MockPortHost::new(policy.port_caps).with_clock(1_700_000_000, 1_000, 50);
    let (rec, log) = run_jit_recorded(unit, &run_cfg, mock)?;
    assert_eq!(rec.canonical, "int:2");
    assert_eq!(rec.live_objects, 0);

    let v3 = log.encode_v3();
    let decoded = ReplayLog::decode(&v3)?;
    let rep = replay_jit(unit, decoded, &run_cfg)?;
    assert_eq!(rep.run.canonical, "int:2");
    assert_eq!(rep.run.live_objects, 0);
    assert!(rep.events_verified >= 4);
    Ok(())
}
