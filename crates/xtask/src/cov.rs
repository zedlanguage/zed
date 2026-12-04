//! Consolidated `--all-features` coverage runner and strict `>= 95.0%`
//! unrounded per-file Regions / Functions / Lines enforcement.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result, bail};

use crate::RootManifest;
use crate::cov_json::{FileCoverage, MetricCounts, extract_json_executable, parse_llvm_cov_export};

/// Exact unrounded `95.0%` threshold ratio (`19 / 20`).
pub(crate) const MIN_COV_NUM: u64 = 19;
pub(crate) const MIN_COV_DEN: u64 = 20;

const COV_RUSTFLAGS: &str = "-C instrument-coverage -C link-arg=-fuse-ld=lld";
const IGNORE_REGEX: &str = "(/\\.cargo/registry|/rustc/|/build/)";

static COV_RUN_NONCE: AtomicU64 = AtomicU64::new(0);

/// RAII guard removing a per-invocation coverage staging directory on both
/// normal completion and early error/panic unwinding.
struct CovRunDirGuard<'a>(&'a Path);

impl Drop for CovRunDirGuard<'_> {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(self.0);
    }
}

/// Discovered rustup `llvm-profdata` and `llvm-cov` binaries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CovTools {
    pub(crate) profdata: PathBuf,
    pub(crate) cov: PathBuf,
}

/// Summary produced after enforcing `>= 95.0%` R/F/L across all workspace prod files.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CovSummary {
    pub(crate) checked_files: usize,
    pub(crate) binaries_used: usize,
}

/// Abstracts external tool invocation so `run_cov_with` can be tested deterministically.
pub(crate) trait CovExecutor {
    fn run_output(
        &self,
        root: &Path,
        program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<Vec<u8>>;

    fn run_status(
        &self,
        root: &Path,
        program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<()>;
}

pub(crate) struct SystemExecutor;

impl CovExecutor for SystemExecutor {
    fn run_output(
        &self,
        root: &Path,
        program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<Vec<u8>> {
        let mut cmd = Command::new(program);
        cmd.current_dir(root).args(args);
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        let out = cmd
            .output()
            .with_context(|| format!("failed to spawn `{}`", program.display()))?;
        if !out.status.success() {
            bail!(
                "command `{} {}` exited with {}",
                program.display(),
                args.join(" "),
                out.status
            );
        }
        Ok(out.stdout)
    }

    fn run_status(
        &self,
        root: &Path,
        program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<()> {
        let mut cmd = Command::new(program);
        cmd.current_dir(root).args(args);
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        let status = cmd
            .status()
            .with_context(|| format!("failed to spawn `{}`", program.display()))?;
        if !status.success() {
            bail!(
                "command `{} {}` exited with {status}",
                program.display(),
                args.join(" ")
            );
        }
        Ok(())
    }
}

/// Returns `true` iff `covered / count >= 95.0%` using exact unrounded integer
/// arithmetic (`covered * 20 >= count * 19`, zero floating-point rounding).
#[inline]
#[must_use]
pub(crate) fn meets_min_coverage(covered: u64, count: u64) -> bool {
    u128::from(covered) * u128::from(MIN_COV_DEN) >= u128::from(count) * u128::from(MIN_COV_NUM)
}

/// Returns `true` for pure test-only source modules inside `crates/*/src/`.
#[must_use]
pub(crate) fn is_test_only_source(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    name == "tests.rs" || name.ends_with("_tests.rs")
}

/// Returns `true` if `source` defines at least one production `fn` outside `mod tests`.
#[must_use]
pub(crate) fn source_has_prod_fn(source: &str) -> bool {
    for raw_line in source.lines() {
        let line = raw_line.trim();
        if line.starts_with("mod tests") && line.contains('{') {
            break;
        }
        if line.starts_with("//") || line.starts_with('*') || line.starts_with("/*") {
            continue;
        }
        if line.starts_with("fn ") || line.contains(" fn ") {
            return true;
        }
    }
    false
}

/// Discovers all expected in-scope production `.rs` files across workspace members.
pub(crate) fn discover_expected_prod_files(root: &Path) -> Result<Vec<PathBuf>> {
    let root_toml = std::fs::read_to_string(root.join("Cargo.toml"))
        .context("failed to read root Cargo.toml")?;
    let manifest: RootManifest =
        toml::from_str(&root_toml).context("failed to parse root Cargo.toml")?;

    let mut files = Vec::new();
    for member in &manifest.workspace.members {
        let src_dir = root.join(member).join("src");
        if !src_dir.is_dir() {
            continue;
        }
        let mut stack = vec![src_dir];
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).context("failed to read crate src directory")? {
                let path = entry?.path();
                if path.is_dir() {
                    stack.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") && !is_test_only_source(&path)
                {
                    let text = std::fs::read_to_string(&path)
                        .context("failed to read crate source file")?;
                    if source_has_prod_fn(&text) {
                        files.push(normalize_rel_path(root, &path));
                    }
                }
            }
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

pub(crate) fn normalize_rel_path(root: &Path, path: &Path) -> PathBuf {
    if let Ok(rel) = path.strip_prefix(root) {
        return rel.to_path_buf();
    }
    if let (Ok(canon_root), Ok(canon_path)) = (root.canonicalize(), path.canonicalize())
        && let Ok(rel) = canon_path.strip_prefix(&canon_root)
    {
        return rel.to_path_buf();
    }
    path.to_path_buf()
}

pub(crate) fn format_metric(label: &str, m: MetricCounts) -> String {
    let pct = if m.count == 0 {
        100.0
    } else {
        (m.covered as f64) * 100.0 / (m.count as f64)
    };
    format!("{label}={}/{} ({pct:.2}%)", m.covered, m.count)
}

fn check_file_metrics(rel: &Path, cov: &FileCoverage, failures: &mut Vec<String>) {
    let mut bad = Vec::new();
    if !meets_min_coverage(cov.regions.covered, cov.regions.count) {
        bad.push(format_metric("R", cov.regions));
    }
    if !meets_min_coverage(cov.functions.covered, cov.functions.count) {
        bad.push(format_metric("F", cov.functions));
    }
    if !meets_min_coverage(cov.lines.covered, cov.lines.count) {
        bad.push(format_metric("L", cov.lines));
    }
    if !bad.is_empty() {
        failures.push(format!("{} below 95.0%: {}", rel.display(), bad.join(", ")));
    }
}

/// Enforces exact unrounded `>= 95.0%` Regions, Functions, and Lines coverage
/// on every expected and observed in-scope production file.
pub(crate) fn enforce_coverage_report(
    root: &Path,
    expected: &[PathBuf],
    observed: &[FileCoverage],
    binaries_used: usize,
) -> Result<CovSummary> {
    let mut by_rel: BTreeMap<PathBuf, &FileCoverage> = BTreeMap::new();
    for entry in observed {
        let rel = normalize_rel_path(root, Path::new(&entry.filename));
        by_rel.insert(rel, entry);
    }

    let mut failures = Vec::new();
    let mut checked = BTreeSet::new();
    for exp in expected {
        let rel = normalize_rel_path(root, exp);
        checked.insert(rel.clone());
        match by_rel.get(&rel) {
            Some(cov) => check_file_metrics(&rel, cov, &mut failures),
            None => failures.push(format!("{} missing from llvm-cov export", rel.display())),
        }
    }
    for (rel, cov) in &by_rel {
        if checked.contains(rel) || is_test_only_source(rel) {
            continue;
        }
        let s = rel.to_string_lossy();
        if s.starts_with("crates/") && s.contains("/src/") {
            checked.insert(rel.clone());
            check_file_metrics(rel, cov, &mut failures);
        }
    }
    if !failures.is_empty() {
        bail!(
            "coverage threshold failed ({} file(s) below 95.0% R/F/L or absent):\n  {}",
            failures.len(),
            failures.join("\n  ")
        );
    }
    Ok(CovSummary {
        checked_files: checked.len(),
        binaries_used,
    })
}

pub(crate) fn find_llvm_tools_in(lib_dir: &Path) -> Result<CovTools> {
    let entries = std::fs::read_dir(lib_dir)
        .with_context(|| format!("failed to scan {}", lib_dir.display()))?;
    for entry in entries.flatten() {
        let bin_dir = entry.path().join("bin");
        let profdata = bin_dir.join("llvm-profdata");
        let cov = bin_dir.join("llvm-cov");
        if profdata.is_file() && cov.is_file() {
            return Ok(CovTools { profdata, cov });
        }
    }
    bail!(
        "rustup `llvm-tools` component not found under {}; run `rustup component add llvm-tools`",
        lib_dir.display()
    );
}

pub(crate) fn find_llvm_tools() -> Result<CovTools> {
    let sysroot_out = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .context("failed to query rustc sysroot")?;
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());
    find_llvm_tools_in(&sysroot.join("lib/rustlib"))
}

fn collect_executables_from_json(
    stdout: &[u8],
    seen: &mut BTreeSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    for line in String::from_utf8_lossy(stdout).lines() {
        if let Some(exe) = extract_json_executable(line) {
            let p = PathBuf::from(exe);
            if seen.insert(p.clone()) {
                out.push(p);
            }
        }
    }
}

fn clear_profraw_dir(prof_dir: &Path) -> Result<()> {
    if prof_dir.exists() {
        let _ = std::fs::remove_dir_all(prof_dir);
    }
    std::fs::create_dir_all(prof_dir)?;
    Ok(())
}

fn build_cov_binaries(
    root: &Path,
    target_s: &str,
    prof_pattern_s: &str,
    exec: &dyn CovExecutor,
) -> Result<Vec<PathBuf>> {
    let envs = [
        ("CARGO_TARGET_DIR", target_s),
        ("RUSTFLAGS", COV_RUSTFLAGS),
        ("LLVM_PROFILE_FILE", prof_pattern_s),
    ];
    let cargo = Path::new("cargo");
    let test_args: Vec<String> = [
        "test",
        "--workspace",
        "--all-targets",
        "--all-features",
        "--no-run",
        "--message-format=json",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    let bin_args: Vec<String> = [
        "build",
        "--workspace",
        "--bins",
        "--all-features",
        "--message-format=json",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();

    let test_out = exec
        .run_output(root, cargo, &test_args, &envs)
        .context("failed to build instrumented coverage test binaries")?;
    let bin_out = exec
        .run_output(root, cargo, &bin_args, &envs)
        .context("failed to build instrumented workspace CLI binaries")?;

    let mut seen = BTreeSet::new();
    let mut binaries = Vec::new();
    collect_executables_from_json(&test_out, &mut seen, &mut binaries);
    collect_executables_from_json(&bin_out, &mut seen, &mut binaries);
    if binaries.is_empty() {
        bail!("no test or CLI binaries discovered for coverage run");
    }
    Ok(binaries)
}

fn llvm_cov_args(subcmd: &str, extra: &[&str], merged: &Path, binaries: &[PathBuf]) -> Vec<String> {
    let mut args = vec![
        subcmd.to_owned(),
        format!("--ignore-filename-regex={IGNORE_REGEX}"),
    ];
    args.extend(extra.iter().map(|s| (*s).to_owned()));
    args.push("--instr-profile".to_owned());
    args.push(merged.to_string_lossy().into_owned());
    for (idx, bin) in binaries.iter().enumerate() {
        if idx > 0 {
            args.push("--object".to_owned());
        }
        args.push(bin.to_string_lossy().into_owned());
    }
    args
}

pub(crate) fn run_cov_with(
    root: &Path,
    tools: &CovTools,
    exec: &dyn CovExecutor,
) -> Result<CovSummary> {
    let target_dir = root.join("build/cov/target");
    let nonce = COV_RUN_NONCE.fetch_add(1, Ordering::Relaxed);
    let run_dir = target_dir.join(format!("profraw-xtask-{}-{nonce}", std::process::id()));
    let prof_dir = run_dir.join("raw");
    let _run_guard = CovRunDirGuard(&run_dir);
    clear_profraw_dir(&prof_dir)?;

    let target_s = target_dir.to_string_lossy().into_owned();
    let prof_pattern_s = prof_dir
        .join("zed-%p-%m.profraw")
        .to_string_lossy()
        .into_owned();
    let binaries = build_cov_binaries(root, &target_s, &prof_pattern_s, exec)?;
    // Discard any build-script or proc-macro `.profraw` files before running tests.
    clear_profraw_dir(&prof_dir)?;

    let run_args: Vec<String> = ["test", "--workspace", "--all-targets", "--all-features"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    exec.run_status(
        root,
        Path::new("cargo"),
        &run_args,
        &[
            ("CARGO_TARGET_DIR", &target_s),
            ("RUSTFLAGS", COV_RUSTFLAGS),
            ("LLVM_PROFILE_FILE", &prof_pattern_s),
        ],
    )?;

    let mut merge_args = vec!["merge".to_owned(), "-sparse".to_owned()];
    let mut raw_count = 0usize;
    for entry in std::fs::read_dir(&prof_dir)?.flatten() {
        let p = entry.path();
        if p.extension().is_some_and(|e| e == "profraw") {
            merge_args.push(p.to_string_lossy().into_owned());
            raw_count += 1;
        }
    }
    if raw_count == 0 {
        bail!("no `.profraw` files generated under {}", prof_dir.display());
    }
    let merged = run_dir.join("workspace.profdata");
    merge_args.push("-o".to_owned());
    merge_args.push(merged.to_string_lossy().into_owned());
    exec.run_status(root, &tools.profdata, &merge_args, &[])?;
    let _ = std::fs::remove_dir_all(&prof_dir);

    let report_args = llvm_cov_args("report", &[], &merged, &binaries);
    exec.run_status(root, &tools.cov, &report_args, &[])?;

    let export_args = llvm_cov_args("export", &["--summary-only"], &merged, &binaries);
    let export_bytes = exec.run_output(root, &tools.cov, &export_args, &[])?;
    let export_text =
        String::from_utf8(export_bytes).context("llvm-cov export emitted non-UTF-8 JSON")?;
    let observed = parse_llvm_cov_export(&export_text)?;
    let expected = discover_expected_prod_files(root)?;
    let summary = enforce_coverage_report(root, &expected, &observed, binaries.len())?;
    println!(
        "xtask cov OK: {} production files verified >= 95.0% unrounded R/F/L across {} binaries",
        summary.checked_files, summary.binaries_used
    );
    Ok(summary)
}

pub(crate) fn run_cov(root: &Path) -> Result<()> {
    let tools = find_llvm_tools()?;
    let _ = run_cov_with(root, &tools, &SystemExecutor)?;
    Ok(())
}
