//! Workspace build, verification, coverage, and DAG integrity CLI (`cargo run -p xtask -- ...`).
//!
//! Replaces brittle bash scripts with a small, typed Rust utility enforcing:
//! - Strict acyclicity and layer discipline across Cargo workspace crates.
//! - Zero `dylib` crate-type hacks and zero `ignore-interior-mutability` exemptions.
//! - Strict acyclicity, valid `needs`, and transitive reduction of `docs/plan_dag.md` when present.
//! - Consolidated `--all-features` per-file `>= 95.0%` unrounded R/F/L coverage enforcement.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};
use serde::Deserialize;

mod cov;
mod cov_json;
mod cov_standalone;
mod hygiene;
mod hygiene_docs;
mod hygiene_prose;
mod lean_gate;
mod lean_gate_lex;
mod lean_gate_sha256;
mod mathjax;
mod mathjax_gfm;
mod plan_dag;
mod plan_dag_validate;

#[cfg(test)]
mod audit_tests;
#[cfg(test)]
mod cov_tests;
#[cfg(test)]
mod hygiene_prose_tests;
#[cfg(test)]
mod lean_gate_tests;
#[cfg(test)]
mod main_tests;
#[cfg(test)]
mod mathjax_tests;
#[cfg(test)]
mod plan_dag_tests;
#[cfg(test)]
mod pmu_scaling_tests;

use cov::{CovExecutor, SystemExecutor, run_cov};
use plan_dag::check_plan_dag;

#[derive(Debug, Parser)]
#[command(name = "xtask", about = "Zed workspace verification and task runner")]
pub(crate) struct Cli {
    #[command(subcommand)]
    pub(crate) command: Task,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Task {
    /// Verify workspace crate DAG, lint hygiene, and optional `docs/plan_dag.md` integrity.
    CheckDag,
    /// Run check-dag, fmt, clippy, unit+doc tests, and rustdoc.
    Check,
    /// Run scaling benchmarks under `--profile bench-test`.
    Bench,
    /// Run consolidated `--all-features` coverage and enforce `>= 95.0%` R/F/L.
    Cov,
    /// Verify `verify/lean/ZedVerify.lean` against `verify/lean/baseline.lock` with zero bypasses.
    CheckLeanGate,
    /// Regenerate `verify/lean/baseline.lock` from `verify/lean/ZedVerify.lean` after audited proof updates.
    UpdateLeanBaseline,
    /// Validate all Markdown inline/display MathJax expressions and GFM tables.
    CheckMathjax {
        /// Optional root directory to scan (defaults to the workspace root).
        dir: Option<PathBuf>,
    },
}

#[derive(Deserialize)]
pub(crate) struct RootManifest {
    pub(crate) workspace: WorkspaceSection,
}

#[derive(Deserialize)]
pub(crate) struct WorkspaceSection {
    pub(crate) members: Vec<String>,
    #[serde(default)]
    pub(crate) exclude: Vec<String>,
}

#[derive(Deserialize)]
struct CrateManifest {
    package: PackageSection,
    #[serde(default)]
    lib: Option<LibSection>,
    #[serde(default)]
    dependencies: BTreeMap<String, toml::Value>,
    #[serde(rename = "build-dependencies", default)]
    build_dependencies: BTreeMap<String, toml::Value>,
    #[serde(default)]
    target: BTreeMap<String, TargetDepsSection>,
}

#[derive(Deserialize, Default)]
struct TargetDepsSection {
    #[serde(default)]
    dependencies: BTreeMap<String, toml::Value>,
    #[serde(rename = "build-dependencies", default)]
    build_dependencies: BTreeMap<String, toml::Value>,
}

#[derive(Deserialize)]
struct PackageSection {
    name: String,
}

#[derive(Deserialize)]
struct LibSection {
    #[serde(rename = "crate-type", default)]
    crate_type: Vec<String>,
}

pub(crate) fn workspace_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest_dir)
}

pub(crate) fn crate_layer(name: &str) -> Option<u8> {
    match name {
        "zed-span" | "zed-intern" | "zed-hash" | "zed-num" | "zed-diag" | "zed-ds" => Some(0),
        "zed-syntax" | "zed-kernel" | "zed-domains" | "zed-zir" => Some(1),
        "zed-types" | "zed-resolve" | "zed-check" => Some(2),
        "zed-stage" | "zed-opt" | "zed-verify" => Some(3),
        "zed-rt" | "zed-codegen" | "zed-driver" | "zedc" => Some(4),
        "zed-benchkit" | "xtask" => Some(5),
        _ => None,
    }
}

type WorkspaceManifests = (
    BTreeSet<String>,
    BTreeMap<String, CrateManifest>,
    Vec<(String, PathBuf)>,
);

fn load_workspace_manifests(root: &Path) -> Result<WorkspaceManifests> {
    let root_toml_text = std::fs::read_to_string(root.join("Cargo.toml"))
        .context("failed to read root Cargo.toml")?;
    let root_manifest: RootManifest =
        toml::from_str(&root_toml_text).context("failed to parse root Cargo.toml")?;

    let mut internal_crates: BTreeSet<String> = BTreeSet::new();
    let mut manifests: BTreeMap<String, CrateManifest> = BTreeMap::new();
    let mut member_dirs: Vec<(String, PathBuf)> = Vec::new();
    for member in &root_manifest.workspace.members {
        let member_dir = root.join(member);
        let path = member_dir.join("Cargo.toml");
        let text = std::fs::read_to_string(&path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let parsed: CrateManifest =
            toml::from_str(&text).with_context(|| format!("failed to parse {}", path.display()))?;
        if let Some(lib) = &parsed.lib
            && lib.crate_type.iter().any(|ct| ct == "dylib")
        {
            bail!(
                "crate `{}` declares forbidden `dylib` crate-type",
                parsed.package.name
            );
        }
        internal_crates.insert(parsed.package.name.clone());
        member_dirs.push((parsed.package.name.clone(), member_dir));
        manifests.insert(parsed.package.name.clone(), parsed);
    }
    Ok((internal_crates, manifests, member_dirs))
}

fn collect_dep_table(table: &BTreeMap<String, toml::Value>, out: &mut BTreeSet<String>) {
    for (key, val) in table {
        let pkg_name = val
            .as_table()
            .and_then(|t| t.get("package"))
            .and_then(toml::Value::as_str)
            .unwrap_or(key.as_str());
        out.insert(pkg_name.to_owned());
    }
}

fn collect_manifest_dep_packages(manifest: &CrateManifest) -> BTreeSet<String> {
    let mut deps = BTreeSet::new();
    collect_dep_table(&manifest.dependencies, &mut deps);
    collect_dep_table(&manifest.build_dependencies, &mut deps);
    for target in manifest.target.values() {
        collect_dep_table(&target.dependencies, &mut deps);
        collect_dep_table(&target.build_dependencies, &mut deps);
    }
    deps
}

fn build_validated_crate_edges(
    internal_crates: &BTreeSet<String>,
    manifests: &BTreeMap<String, CrateManifest>,
) -> Result<BTreeMap<String, Vec<String>>> {
    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (pkg, manifest) in manifests {
        let pkg_layer = crate_layer(pkg)
            .with_context(|| format!("workspace crate `{pkg}` has no assigned DAG layer"))?;
        let mut deps = Vec::new();
        for dep in collect_manifest_dep_packages(manifest) {
            if !internal_crates.contains(&dep) {
                continue;
            }
            let dep_layer = crate_layer(&dep)
                .with_context(|| format!("dependency `{dep}` has no assigned DAG layer"))?;
            if dep_layer > pkg_layer {
                bail!(
                    "layer violation: `{pkg}` (layer {pkg_layer}) depends on `{dep}` (layer {dep_layer})"
                );
            }
            if pkg == "zed-rt" {
                bail!("runtime isolation violation: `zed-rt` must not depend on `{dep}`");
            }
            if pkg == "zed-verify" && (dep == "zed-opt" || dep == "zed-check") {
                bail!("verifier isolation violation: `zed-verify` must not depend on `{dep}`");
            }
            deps.push(dep);
        }
        edges.insert(pkg.clone(), deps);
    }
    Ok(edges)
}

pub(crate) fn check_workspace_dag(root: &Path) -> Result<usize> {
    let (internal_crates, manifests, member_dirs) = load_workspace_manifests(root)?;
    let edges = build_validated_crate_edges(&internal_crates, &manifests)?;
    verify_acyclic(&edges).context("workspace crate DAG contains a cycle")?;

    let clippy_text =
        std::fs::read_to_string(root.join("clippy.toml")).context("failed to read clippy.toml")?;
    let has_exemption = clippy_text
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .any(|l| l.contains("ignore-interior-mutability"));
    if has_exemption {
        bail!("clippy.toml must not configure `ignore-interior-mutability` exemptions");
    }
    hygiene::check_interior_mutability(&member_dirs)?;
    hygiene_prose::check_banned_prose(&member_dirs)?;
    hygiene_docs::check_docs_model_names(root)?;
    Ok(manifests.len())
}

pub(crate) fn verify_acyclic(edges: &BTreeMap<String, Vec<String>>) -> Result<()> {
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();
    let mut stack: Vec<(&str, usize)> = Vec::new();

    for start in edges.keys() {
        if state.get(start.as_str()).copied().unwrap_or(0) != 0 {
            continue;
        }
        state.insert(start.as_str(), 1);
        stack.push((start.as_str(), 0));
        while let Some((node, idx)) = stack.last_mut() {
            let cur = *node;
            let nexts = edges.get(cur).map_or(&[][..], Vec::as_slice);
            if *idx < nexts.len() {
                let target = nexts[*idx].as_str();
                *idx += 1;
                match state.get(target).copied().unwrap_or(0) {
                    1 => bail!("cycle detected reaching `{target}` from `{cur}`"),
                    0 => {
                        state.insert(target, 1);
                        stack.push((target, 0));
                    }
                    _ => {}
                }
            } else {
                state.insert(cur, 2);
                stack.pop();
            }
        }
    }
    Ok(())
}

pub(crate) fn run_cmd_with(
    exec: &dyn CovExecutor,
    root: &Path,
    program: &str,
    args: &[&str],
    envs: &[(&str, &str)],
) -> Result<()> {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    exec.run_status(root, Path::new(program), &owned, envs)
}

type CmdSpec = (
    &'static [&'static str],
    &'static [(&'static str, &'static str)],
);

const CHECK_COMMANDS: &[CmdSpec] = &[
    (&["fmt", "--all", "--", "--check"], &[]),
    (
        &[
            "clippy",
            "--workspace",
            "--all-targets",
            "--all-features",
            "--",
            "-D",
            "warnings",
        ],
        &[],
    ),
    (
        &[
            "test",
            "--workspace",
            "--all-targets",
            "--all-features",
            "--",
            "--test-threads=1",
        ],
        &[],
    ),
    (&["test", "--workspace", "--doc", "--all-features"], &[]),
    (
        &["doc", "--workspace", "--no-deps", "--all-features"],
        &[("RUSTDOCFLAGS", "-D warnings")],
    ),
];

const BENCH_ARGS: &[&str] = &[
    "test",
    "--workspace",
    "--all-features",
    "--profile",
    "bench-test",
    "--",
    "--test-threads=1",
];

const BENCH_ENVS: &[(&str, &str)] = &[("ZED_BENCH_REQUIRE_PMU", "1")];

pub(crate) fn run_task_with(
    root: &Path,
    task: Task,
    exec: &dyn CovExecutor,
    cov_fn: &mut dyn FnMut(&Path) -> Result<()>,
) -> Result<()> {
    match task {
        Task::CheckDag => {
            let crates = check_workspace_dag(root)?;
            if root.join("docs/plan_dag.md").exists() {
                let plan = check_plan_dag(root)?;
                println!(
                    "check-dag OK: {crates} workspace crates (6-layer acyclic DAG, 0 dylibs, 0 interior-mutability exemptions); plan_dag.md has {} rows ({} done, {} verified, {} verifying, {} active, {} ready, 0 cycles, 0 redundant edges) and {} module sub-DAGs ({} sub-nodes, {} done, 0 cycles, 0 redundant edges)",
                    plan.total,
                    plan.done,
                    plan.verified,
                    plan.verifying,
                    plan.active,
                    plan.ready,
                    plan.sub_parents,
                    plan.sub_total,
                    plan.sub_done
                );
            } else {
                println!(
                    "check-dag OK: {crates} workspace crates (6-layer acyclic DAG, 0 dylibs, 0 interior-mutability exemptions; plan_dag.md retired)"
                );
            }
        }
        Task::Check => {
            check_workspace_dag(root)?;
            if root.join("docs/plan_dag.md").exists() {
                check_plan_dag(root)?;
            }
            for &(args, envs) in CHECK_COMMANDS {
                run_cmd_with(exec, root, "cargo", args, envs)?;
            }
            println!("xtask check OK");
        }
        Task::Bench => {
            run_cmd_with(exec, root, "cargo", BENCH_ARGS, BENCH_ENVS)?;
        }
        Task::Cov => cov_fn(root)?,
        Task::CheckLeanGate => {
            let b =
                lean_gate::check_lean_baseline_files(root).map_err(|e| anyhow::anyhow!("{e}"))?;
            println!(
                "xtask check-lean-gate OK (theorems={}, axiom_guards={}, defs={}, sha256={})",
                b.theorem_count, b.axiom_guard_count, b.definition_count, b.combined_sha256
            );
        }
        Task::UpdateLeanBaseline => {
            let b =
                lean_gate::update_lean_baseline_files(root).map_err(|e| anyhow::anyhow!("{e}"))?;
            println!(
                "updated {} (theorems={}, axiom_guards={}, defs={}, sha256={})",
                lean_gate::LEAN_LOCK_REL,
                b.theorem_count,
                b.axiom_guard_count,
                b.definition_count,
                b.combined_sha256
            );
        }
        Task::CheckMathjax { dir } => {
            let target = dir.as_deref().unwrap_or(root);
            let summary =
                mathjax::check_repo_mathjax(target).map_err(|e| anyhow::anyhow!("{e}"))?;
            println!(
                "xtask check-mathjax OK (files={}, expressions={}, tables={})",
                summary.files_checked, summary.expressions_checked, summary.tables_checked
            );
        }
    }
    Ok(())
}

pub(crate) fn run_task(root: &Path, task: Task) -> Result<()> {
    run_task_with(root, task, &SystemExecutor, &mut run_cov)
}

pub(crate) fn run_cli(root: &Path, cli: Cli) -> Result<()> {
    run_task(root, cli.command)
}

#[cfg(not(test))]
fn main() -> Result<()> {
    run_cli(&workspace_root(), Cli::parse())
}

#[cfg(test)]
#[test]
fn run_cli_dispatches_parsed_subcommand() {
    let parsed = Cli::try_parse_from(["xtask", "check-dag"]).unwrap();
    assert!(run_cli(&workspace_root(), parsed).is_ok());
    let mj = Cli::try_parse_from(["xtask", "check-mathjax"]).unwrap();
    assert!(run_cli(&workspace_root(), mj).is_ok());
}

#[cfg(test)]
#[test]
fn check_dag_catches_renamed_build_and_target_workspace_deps() {
    let mut internal = BTreeSet::new();
    internal.insert("zed-span".to_owned());
    internal.insert("zed-opt".to_owned());

    let renamed: CrateManifest = toml::from_str(
        r#"
[package]
name = "zed-span"
[dependencies]
opt_alias = { package = "zed-opt", path = "../zed-opt" }
"#,
    )
    .unwrap();
    let mut manifests = BTreeMap::new();
    manifests.insert("zed-span".to_owned(), renamed);
    assert!(
        build_validated_crate_edges(&internal, &manifests).is_err(),
        "renamed workspace dependency must trigger layer violation"
    );

    let build_dep: CrateManifest = toml::from_str(
        r#"
[package]
name = "zed-span"
[build-dependencies]
zed-opt = { path = "../zed-opt" }
"#,
    )
    .unwrap();
    manifests.insert("zed-span".to_owned(), build_dep);
    assert!(
        build_validated_crate_edges(&internal, &manifests).is_err(),
        "build-dependency on higher layer must trigger layer violation"
    );

    let target_dep: CrateManifest = toml::from_str(
        r#"
[package]
name = "zed-span"
[target.'cfg(unix)'.dependencies]
zed-opt = { path = "../zed-opt" }
"#,
    )
    .unwrap();
    manifests.insert("zed-span".to_owned(), target_dep);
    assert!(
        build_validated_crate_edges(&internal, &manifests).is_err(),
        "target-specific dependency on higher layer must trigger layer violation"
    );
}
