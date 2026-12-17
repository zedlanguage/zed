//! Compiler metadata (`zedc info`) and extended test runner (`zedc test` with
//! `--only`, `--skip`, `--replay-only`, and `--mutate`) (`R9-04c` `C1`, `A9`).

#![forbid(unsafe_code)]

pub(crate) mod hardening;
mod hardening_faults;
mod hardening_render;
pub(crate) mod harness;
mod mutate_sites;
pub(crate) mod property;
mod runner;
pub(crate) mod verdict;
pub(crate) use hardening::HardeningOptions;
pub(crate) use property::PropertyOptions;
pub(crate) use verdict::CacheOptions;

/// Extra Gardel Tier-A testing options (`--max-mutants`, `--black-box`) augmented onto `zedc test`.
#[derive(Default, Debug, Clone, Copy, Args)]
pub(crate) struct GardelTestOptions {
    /// Deterministic upper cap on evaluated mutants during `--mutate` (`O(M * T)`).
    #[arg(long)]
    pub(crate) max_mutants: Option<usize>,
    /// Restrict all test blocks to public/exported declarations (reject `local` private access).
    #[arg(long)]
    pub(crate) black_box: bool,
}

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{
    DEFAULT_STACK_LIMIT, JsonWriter, TestSuiteReport, discover_libzed_root, discover_package_root,
    embedded_prelude_hash,
};

use crate::abi_and_proof::verify_proof_artifact;
use crate::bench_cmd::{BenchArgs, TestBenchOptions, cmd_bench};
use crate::info_and_test::verdict::MutantSummary;

/// CLI arguments for `zedc info`.
#[derive(Debug, Args)]
pub(crate) struct InfoArgs {
    /// Optional workspace directory or `.zed` file to inspect (defaults to CWD).
    #[arg(long)]
    pub(crate) path: Option<PathBuf>,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
}

/// CLI arguments for `zedc test`.
#[derive(Debug, Args)]
pub(crate) struct TestArgs {
    /// Path to the `.zed` source file.
    pub(crate) file: PathBuf,
    /// Maximum recursion call depth per test case.
    #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
    pub(crate) stack_limit: u32,
    /// Run only test cases whose label contains this substring.
    #[arg(long)]
    pub(crate) only: Option<String>,
    /// Skip test cases whose label contains this substring.
    #[arg(long)]
    pub(crate) skip: Option<String>,
    /// Verify `zed.proof` witnesses via cold-cache replay with search disabled.
    #[arg(long)]
    pub(crate) replay_only: bool,
    /// Run deterministic boundary mutation testing over checked expressions.
    #[arg(long)]
    pub(crate) mutate: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign` (applied during `--replay-only` proof verification).
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

/// Returns the canonical target triple string for `(arch, os)`.
#[must_use]
pub(crate) fn target_triple_for(arch: &str, os: &str) -> String {
    match os {
        "linux" => format!("{arch}-unknown-linux-gnu"),
        "macos" => format!("{arch}-apple-darwin"),
        "windows" => format!("{arch}-pc-windows-msvc"),
        other => format!("{arch}-unknown-{other}"),
    }
}

/// Returns the canonical host target triple string.
#[must_use]
pub(crate) fn host_target_triple() -> String {
    target_triple_for(std::env::consts::ARCH, std::env::consts::OS)
}

/// Executes `zedc info [--path <p>] [--json]`.
pub(crate) fn cmd_info(args: InfoArgs) -> Result<String> {
    let probe = match args.path {
        Some(p) => p,
        None => match std::env::current_dir() {
            Ok(p) => p,
            Err(_) => PathBuf::from("."),
        },
    };
    let version = env!("CARGO_PKG_VERSION");
    let target = host_target_triple();
    let prelude_digest = embedded_prelude_hash().to_hex();
    let pkg_root = discover_package_root(&probe);
    let libzed_root = discover_libzed_root(pkg_root.as_deref().unwrap_or(&probe));
    let manifest_present = pkg_root
        .as_deref()
        .is_some_and(|r| r.join("zed.manifest").is_file());
    if args.json {
        let mut w = JsonWriter::with_capacity(320);
        w.begin_obj();
        w.field_str("schema", "zedc.info.v1");
        w.field_str("version", version);
        w.field_str("target_triple", &target);
        w.field_str("prelude_blake3", &prelude_digest);
        w.field_bool("manifest_present", manifest_present);
        match &pkg_root {
            Some(p) => w.field_str("workspace_root", &p.display().to_string()),
            None => w.field_str("workspace_root", ""),
        }
        match &libzed_root {
            Some(p) => w.field_str("libzed_root", &p.display().to_string()),
            None => w.field_str("libzed_root", ""),
        }
        w.end_obj();
        return Ok(w.finish());
    }
    let ws_str = match &pkg_root {
        Some(p) => p.display().to_string(),
        None => "none (single-file mode)".to_owned(),
    };
    let lib_str = match &libzed_root {
        Some(p) => p.display().to_string(),
        None => "not detected".to_owned(),
    };
    Ok(format!(
        "zedc {version}\ntarget: {target}\nprelude_blake3: {prelude_digest}\nworkspace: {ws_str}\nlibzed: {lib_str}"
    ))
}

/// Executes `zedc test` with optional `--only`, `--skip`, `--replay-only`, and `--mutate`.
pub(crate) fn cmd_test_ext(args: TestArgs) -> Result<String> {
    test_with_bench_options(
        args,
        Default::default(),
        Default::default(),
        TestBenchOptions::default(),
    )
}

pub(crate) fn test_with_all_options(
    args: TestArgs,
    cache: CacheOptions,
    properties: PropertyOptions,
    bench: TestBenchOptions,
    hardening: HardeningOptions,
    gardel: GardelTestOptions,
) -> Result<String> {
    if hardening.any_enabled() {
        return hardening::run_hardening_probes(&args, hardening);
    }
    test_with_gardel_options(args, cache, properties, bench, gardel)
}

pub(crate) fn test_with_bench_options(
    args: TestArgs,
    cache: CacheOptions,
    properties: PropertyOptions,
    bench: TestBenchOptions,
) -> Result<String> {
    test_with_gardel_options(args, cache, properties, bench, GardelTestOptions::default())
}

pub(crate) fn test_with_gardel_options(
    args: TestArgs,
    cache: CacheOptions,
    properties: PropertyOptions,
    bench: TestBenchOptions,
    gardel: GardelTestOptions,
) -> Result<String> {
    if args.replay_only {
        let proof_path = default_proof_path(&args.file);
        return verify_proof_artifact(&args.file, &proof_path, args.dot_assign, args.json);
    }
    let (filtered, hits, mutations) = runner::run(&args, &cache, &properties, gardel)?;
    if args.mutate {
        return render_mutation_report(&filtered, mutations.as_ref(), hits, args.json);
    }
    let test_out = render_test_report(&filtered, args.json, hits)?;
    if !bench.bench {
        return Ok(test_out);
    }
    let bench_out = cmd_bench(BenchArgs {
        file: args.file,
        require_pmu: bench.require_pmu,
        size: bench.bench_size,
        runs: bench.bench_runs,
        stack_limit: args.stack_limit,
        only: args.only,
        skip: args.skip,
        json: args.json,
        dot_assign: args.dot_assign,
    })?;
    if args.json {
        Ok(format!(
            r#"{{"schema":"zedc.test_bench.v1","test":{test_out},"bench":{bench_out}}}"#
        ))
    } else {
        Ok(format!("{test_out}\n{bench_out}"))
    }
}

pub(crate) fn default_proof_path(file: &Path) -> PathBuf {
    let dir = match file.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    dir.join("zed.proof")
}

fn render_test_report(report: &TestSuiteReport, json: bool, hits: usize) -> Result<String> {
    if json {
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", "zedc.test.v1");
        w.field_u64("cached", hits as u64);
        w.field_u64("passed", report.passed as u64);
        w.field_u64("failed", report.failed as u64);
        w.begin_field_arr("cases");
        for c in &report.cases {
            w.begin_obj();
            w.field_str("name", &c.name);
            w.field_bool("passed", c.passed);
            w.field_str("actual", &c.actual);
            w.field_str("expected", &c.expected);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        let text = w.finish();
        if report.failed > 0 {
            bail!("{text}");
        }
        return Ok(text);
    }
    let mut out = String::new();
    for case in &report.cases {
        if case.passed {
            let _ = writeln!(out, "PASS {}", case.name);
        } else {
            let _ = writeln!(
                out,
                "FAIL {}: expected {}, got {}",
                case.name, case.expected, case.actual
            );
        }
    }
    let _ = write!(
        out,
        "test result: {} passed, {} failed ({hits} cached)",
        report.passed, report.failed
    );
    if report.failed > 0 {
        bail!("{out}");
    }
    Ok(out)
}

fn render_mutation_report(
    baseline: &TestSuiteReport,
    summary: Option<&MutantSummary>,
    hits: usize,
    json: bool,
) -> Result<String> {
    if baseline.failed > 0 {
        return render_test_report(baseline, json, hits);
    }
    let empty = MutantSummary::default();
    let s = summary.unwrap_or(&empty);
    if json {
        let mut w = JsonWriter::with_capacity(384);
        w.begin_obj();
        w.field_str("schema", "zedc.mutate.v1");
        w.field_u64("total", s.total as u64);
        w.field_u64("discovered_total", s.discovered_total as u64);
        w.field_bool("truncated", s.truncated);
        w.field_u64("killed", s.killed as u64);
        w.field_u64("survived", s.survived as u64);
        w.field_u64("compile_rejected", s.compile_rejected as u64);
        w.field_u64("skipped", s.skipped as u64);
        w.field_raw("mutation_score", &format!("{:.4}", s.mutation_score()));
        w.field_raw(
            "effective_catch_rate",
            &format!("{:.4}", s.effective_catch_rate()),
        );
        w.begin_field_arr("surviving_sites");
        for (rule, off, repl) in &s.surviving_sites {
            w.begin_obj();
            w.field_str("rule", rule);
            w.field_usize("byte_offset", *off);
            w.field_str("replacement", repl);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        return Ok(w.finish());
    }
    let mut out = format!(
        "mutation summary: {} total ({} discovered{}), {} killed, {} survived, {} compile_rejected, {} skipped, score={:.1}%",
        s.total,
        s.discovered_total,
        if s.truncated { ", capped" } else { "" },
        s.killed,
        s.survived,
        s.compile_rejected,
        s.skipped,
        s.mutation_score() * 100.0
    );
    for (rule, off, repl) in &s.surviving_sites {
        let _ = write!(out, "\n  SURVIVED [{rule}] byte {off} -> `{repl}`");
    }
    for (rule, off, repl) in &s.compile_rejected_sites {
        let _ = write!(out, "\n  COMPILE_REJECTED [{rule}] byte {off} -> `{repl}`");
    }
    Ok(out)
}
