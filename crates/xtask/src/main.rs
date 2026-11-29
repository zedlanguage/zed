//! Workspace build, verification, coverage, and DAG integrity CLI (`cargo run -p xtask -- ...`).
//!
//! Replaces thousands of lines of brittle bash scripts with a small, typed Rust
//! utility enforcing:
//! - Strict acyclicity and layer discipline across Cargo workspace crates.
//! - Zero `dylib` crate-type hacks and zero `ignore-interior-mutability` exemptions.
//! - Strict acyclicity, valid `needs`, and transitive reduction of `docs/plan_dag.md`.
//! - Local line/region coverage reporting using rustup's `llvm-profdata` and `llvm-cov`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};
use serde::Deserialize;

mod plan_dag;

use plan_dag::check_plan_dag;

#[derive(Debug, Parser)]
#[command(name = "xtask", about = "Zed workspace verification and task runner")]
struct Cli {
    #[command(subcommand)]
    command: Task,
}

#[derive(Debug, Subcommand)]
enum Task {
    /// Verify workspace crate DAG, lint hygiene, and `docs/plan_dag.md` integrity.
    CheckDag,
    /// Run check-dag, fmt, clippy, unit+doc tests, and rustdoc.
    Check,
    /// Run scaling benchmarks under `--profile bench-test`.
    Bench,
    /// Compute workspace line and region coverage using rustup's `llvm-cov`.
    Cov,
}

#[derive(Debug, Deserialize)]
struct RootManifest {
    workspace: WorkspaceSection,
}

#[derive(Debug, Deserialize)]
struct WorkspaceSection {
    members: Vec<String>,
}

#[derive(Debug, Deserialize)]
struct CrateManifest {
    package: PackageSection,
    #[serde(default)]
    lib: Option<LibSection>,
    #[serde(default)]
    dependencies: BTreeMap<String, toml::Value>,
}

#[derive(Debug, Deserialize)]
struct PackageSection {
    name: String,
}

#[derive(Debug, Deserialize)]
struct LibSection {
    #[serde(rename = "crate-type", default)]
    crate_type: Vec<String>,
}

fn workspace_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest_dir)
}

fn crate_layer(name: &str) -> Option<u8> {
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

fn check_workspace_dag(root: &Path) -> Result<usize> {
    let root_toml_text = std::fs::read_to_string(root.join("Cargo.toml"))
        .context("failed to read root Cargo.toml")?;
    let root_manifest: RootManifest =
        toml::from_str(&root_toml_text).context("failed to parse root Cargo.toml")?;

    let mut internal_crates: BTreeSet<String> = BTreeSet::new();
    let mut manifests: BTreeMap<String, CrateManifest> = BTreeMap::new();

    for member in &root_manifest.workspace.members {
        let path = root.join(member).join("Cargo.toml");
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
        manifests.insert(parsed.package.name.clone(), parsed);
    }

    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (pkg, manifest) in &manifests {
        let pkg_layer = crate_layer(pkg)
            .with_context(|| format!("workspace crate `{pkg}` has no assigned DAG layer"))?;
        let mut deps = Vec::new();
        for dep in manifest.dependencies.keys() {
            if !internal_crates.contains(dep) {
                continue;
            }
            let dep_layer = crate_layer(dep)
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
            deps.push(dep.clone());
        }
        edges.insert(pkg.clone(), deps);
    }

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

fn find_llvm_tools() -> Result<(PathBuf, PathBuf)> {
    let sysroot_out = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .context("failed to query rustc sysroot")?;
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());
    let lib_dir = sysroot.join("lib/rustlib");
    let entries = std::fs::read_dir(&lib_dir)
        .with_context(|| format!("failed to scan {}", lib_dir.display()))?;
    for entry in entries.flatten() {
        let bin_dir = entry.path().join("bin");
        let profdata = bin_dir.join("llvm-profdata");
        let cov = bin_dir.join("llvm-cov");
        if profdata.is_file() && cov.is_file() {
            return Ok((profdata, cov));
        }
    }
    bail!(
        "rustup `llvm-tools` component not found under {}; run `rustup component add llvm-tools`",
        lib_dir.display()
    );
}

fn run_cmd(root: &Path, program: &str, args: &[&str], envs: &[(&str, &str)]) -> Result<()> {
    let mut cmd = Command::new(program);
    cmd.current_dir(root).args(args);
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let status = cmd
        .status()
        .with_context(|| format!("failed to spawn `{program}`"))?;
    if !status.success() {
        bail!(
            "command `{program} {}` exited with {status}",
            args.join(" ")
        );
    }
    Ok(())
}

fn run_cov(root: &Path) -> Result<()> {
    let (llvm_profdata, llvm_cov) = find_llvm_tools()?;
    let cov_dir = root.join("build/cov");
    let prof_dir = cov_dir.join("raw");
    let target_dir = cov_dir.join("target");
    if prof_dir.exists() {
        let _ = std::fs::remove_dir_all(&prof_dir);
    }
    std::fs::create_dir_all(&prof_dir)?;

    let prof_pattern = prof_dir.join("zed-%p-%m.profraw");
    let prof_pattern_s = prof_pattern.to_string_lossy().into_owned();
    let target_s = target_dir.to_string_lossy().into_owned();
    let rustflags = "-C instrument-coverage -C link-arg=-fuse-ld=lld";

    let list_out = Command::new("cargo")
        .current_dir(root)
        .args([
            "test",
            "--workspace",
            "--all-targets",
            "--no-run",
            "--message-format=json",
        ])
        .env("CARGO_TARGET_DIR", &target_s)
        .env("RUSTFLAGS", rustflags)
        .output()
        .context("failed to build instrumented coverage test binaries")?;
    if !list_out.status.success() {
        bail!("coverage test build failed");
    }

    let mut binaries: Vec<PathBuf> = Vec::new();
    for line in String::from_utf8_lossy(&list_out.stdout).lines() {
        if let Some(exe) = extract_json_executable(line) {
            binaries.push(PathBuf::from(exe));
        }
    }
    if binaries.is_empty() {
        bail!("no test binaries discovered for coverage run");
    }

    run_cmd(
        root,
        "cargo",
        &["test", "--workspace", "--all-targets"],
        &[
            ("CARGO_TARGET_DIR", &target_s),
            ("RUSTFLAGS", rustflags),
            ("LLVM_PROFILE_FILE", &prof_pattern_s),
        ],
    )?;

    let mut raw_files: Vec<PathBuf> = Vec::new();
    for entry in std::fs::read_dir(&prof_dir)?.flatten() {
        let p = entry.path();
        if p.extension().is_some_and(|e| e == "profraw") {
            raw_files.push(p);
        }
    }
    let merged = cov_dir.join("workspace.profdata");
    let mut merge_cmd = Command::new(&llvm_profdata);
    merge_cmd.args(["merge", "-sparse"]);
    for raw in &raw_files {
        merge_cmd.arg(raw);
    }
    merge_cmd.arg("-o").arg(&merged);
    if !merge_cmd.status()?.success() {
        bail!("llvm-profdata merge failed");
    }

    let mut report_cmd = Command::new(&llvm_cov);
    report_cmd
        .args([
            "report",
            "--ignore-filename-regex=(/.cargo/registry|/rustc/|/build/)",
            "--instr-profile",
        ])
        .arg(&merged);
    for (idx, bin) in binaries.iter().enumerate() {
        if idx > 0 {
            report_cmd.arg("--object");
        }
        report_cmd.arg(bin);
    }
    if !report_cmd.status()?.success() {
        bail!("llvm-cov report failed");
    }
    Ok(())
}

fn extract_json_executable(line: &str) -> Option<&str> {
    let key = "\"executable\":\"";
    let start = line.find(key)? + key.len();
    let rest = line.get(start..)?;
    let end = rest.find('"')?;
    let val = rest.get(..end)?;
    if val.is_empty() { None } else { Some(val) }
}

fn run_task(root: &Path, task: Task) -> Result<()> {
    match task {
        Task::CheckDag => {
            let crates = check_workspace_dag(root)?;
            let plan = check_plan_dag(root)?;
            println!(
                "check-dag OK: {crates} workspace crates (5-layer acyclic DAG, 0 dylibs, 0 interior-mutability exemptions); plan_dag.md has {} rows ({} done, {} verified, {} verifying, {} active, {} ready, 0 cycles, 0 redundant edges) and {} module sub-DAGs ({} sub-nodes, {} done, 0 cycles, 0 redundant edges)",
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
        }
        Task::Check => {
            check_workspace_dag(root)?;
            check_plan_dag(root)?;
            run_cmd(root, "cargo", &["fmt", "--all", "--", "--check"], &[])?;
            run_cmd(
                root,
                "cargo",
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
            )?;
            run_cmd(
                root,
                "cargo",
                &["test", "--workspace", "--all-targets"],
                &[],
            )?;
            run_cmd(root, "cargo", &["test", "--workspace", "--doc"], &[])?;
            run_cmd(
                root,
                "cargo",
                &["doc", "--workspace", "--no-deps"],
                &[("RUSTDOCFLAGS", "-D warnings")],
            )?;
            println!("xtask check OK");
        }
        Task::Bench => {
            run_cmd(
                root,
                "cargo",
                &["test", "--workspace", "--profile", "bench-test"],
                &[],
            )?;
        }
        Task::Cov => {
            run_cov(root)?;
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    run_task(&workspace_root(), cli.command)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::plan_dag::{
        PlanRow, PlanStatus, parse_plan_dag, parse_plan_status, summarize_plan_rows,
        validate_plan_rows,
    };

    #[test]
    fn validates_workspace_plan_layers_and_tools() {
        let root = workspace_root();
        assert_eq!(crate_layer("zed-span"), Some(0));
        assert_eq!(crate_layer("zed-ds"), Some(0));
        assert_eq!(crate_layer("zed-kernel"), Some(1));
        assert_eq!(crate_layer("zed-zir"), Some(1));
        assert_eq!(crate_layer("zed-types"), Some(2));
        assert_eq!(crate_layer("zed-opt"), Some(3));
        assert_eq!(crate_layer("zed-rt"), Some(4));
        assert_eq!(crate_layer("xtask"), Some(5));
        assert_eq!(crate_layer("unknown"), None);

        assert_eq!(check_workspace_dag(&root).unwrap(), 22);
        let plan = check_plan_dag(&root).unwrap();
        assert!(plan.total >= 50);
        assert!(plan.done >= 2);
        assert!(plan.sub_parents >= 25);
        assert!(plan.sub_total >= 120);
        assert!(run_task(&root, Task::CheckDag).is_ok());
        assert!(find_llvm_tools().is_ok());
        assert!(run_cmd(&root, "true", &[], &[]).is_ok());
        assert!(run_cmd(&root, "false", &[], &[]).is_err());
    }

    #[test]
    fn parses_plan_dag_and_catches_all_malformed_cases() {
        let md = "# Plan\n## Items by level\n| Level | Id | Title | Size | Hard | Needs | Files |\n|---|---|---|---|---|---|---|\n| 0 | A | Done: root | S | no | none | `a` |\n| 1 | B | child | S | no | A | `b` |\n## Trailing\n| 2 | Ignored | x | S | no | B | `c` |\n";
        let rows = parse_plan_dag(md).unwrap();
        assert_eq!(rows.len(), 2);
        assert!(validate_plan_rows(&rows).is_ok());
        assert!(parse_plan_dag("# No section").is_err());

        let dup = vec![rows[0].clone(), rows[0].clone()];
        assert!(validate_plan_rows(&dup).is_err());

        let unknown_need = vec![PlanRow {
            level: 1,
            id: "X".to_owned(),
            title: "x".to_owned(),
            needs: vec!["NOPE".to_owned()],
        }];
        assert!(validate_plan_rows(&unknown_need).is_err());

        let bad_level = vec![
            rows[0].clone(),
            PlanRow {
                level: 5,
                id: "B".to_owned(),
                title: "b".to_owned(),
                needs: vec!["A".to_owned()],
            },
        ];
        assert!(validate_plan_rows(&bad_level).is_err());

        let redundant = vec![
            rows[0].clone(),
            rows[1].clone(),
            PlanRow {
                level: 2,
                id: "C".to_owned(),
                title: "c".to_owned(),
                needs: vec!["A".to_owned(), "B".to_owned()],
            },
        ];
        assert!(validate_plan_rows(&redundant).is_err());

        let cyclic = BTreeMap::from([
            ("A".to_owned(), vec!["B".to_owned()]),
            ("B".to_owned(), vec!["A".to_owned()]),
        ]);
        assert!(verify_acyclic(&cyclic).is_err());

        assert_eq!(
            extract_json_executable(r#"{"reason":"compiler-artifact","executable":"/tmp/t"}"#),
            Some("/tmp/t")
        );
        assert_eq!(extract_json_executable(r#"{"executable":""}"#), None);
        assert_eq!(extract_json_executable(r#"{"other":"x"}"#), None);

        assert_eq!(parse_plan_status("Done: ok"), PlanStatus::Done);
        assert_eq!(
            parse_plan_status("Verifying [verifier]: ok"),
            PlanStatus::Verifying
        );
        assert_eq!(
            parse_plan_status("Active [w-kernel]: ok"),
            PlanStatus::Active
        );
        assert_eq!(
            parse_plan_status("Blocked [design]: ok"),
            PlanStatus::Blocked
        );
        assert_eq!(parse_plan_status("Deferred: ok"), PlanStatus::Waiting);
        assert_eq!(parse_plan_status("Scheduled item"), PlanStatus::Scheduled);

        let status_rows = vec![
            PlanRow {
                level: 0,
                id: "R0-01".to_owned(),
                title: "Done: root".to_owned(),
                needs: vec![],
            },
            PlanRow {
                level: 1,
                id: "R0-02".to_owned(),
                title: "Verifying [verifier]: span".to_owned(),
                needs: vec!["R0-01".to_owned()],
            },
            PlanRow {
                level: 1,
                id: "R0-03".to_owned(),
                title: "Active [w-kernel]: kernel".to_owned(),
                needs: vec!["R0-01".to_owned()],
            },
            PlanRow {
                level: 1,
                id: "R0-04".to_owned(),
                title: "Ready item".to_owned(),
                needs: vec!["R0-01".to_owned()],
            },
            PlanRow {
                level: 1,
                id: "R0-05".to_owned(),
                title: "Blocked [q]: held".to_owned(),
                needs: vec!["R0-01".to_owned()],
            },
            PlanRow {
                level: 2,
                id: "R1-01".to_owned(),
                title: "Waiting on R0-02".to_owned(),
                needs: vec!["R0-02".to_owned()],
            },
        ];
        assert!(validate_plan_rows(&status_rows).is_ok());
        let summary = summarize_plan_rows(&status_rows, &[]);
        assert_eq!(summary.total, 6);
        assert_eq!(summary.done, 1);
        assert_eq!(summary.verifying, 1);
        assert_eq!(summary.active, 1);
        assert_eq!(summary.ready, 1);
        assert_eq!(summary.blocked, 1);

        let bad_done = vec![
            PlanRow {
                level: 0,
                id: "R0-01".to_owned(),
                title: "Active [w]: unfinished".to_owned(),
                needs: vec![],
            },
            PlanRow {
                level: 1,
                id: "R0-02".to_owned(),
                title: "Done: impossible".to_owned(),
                needs: vec!["R0-01".to_owned()],
            },
        ];
        assert!(validate_plan_rows(&bad_done).is_err());
    }

    #[test]
    fn check_workspace_dag_catches_dylib_layer_isolation_and_clippy_violations() {
        let base = std::env::temp_dir().join("xtask_dag_neg_tests");
        let _ = std::fs::remove_dir_all(&base);
        let write = |rel: &str, body: &str| {
            let path = base.join(rel);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, body).unwrap();
        };

        // 1. Forbidden dylib
        write("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n");
        write("clippy.toml", "allow-unwrap-in-tests = true\n");
        write(
            "a/Cargo.toml",
            "[package]\nname = \"zed-span\"\n[lib]\ncrate-type = [\"rlib\", \"dylib\"]\n",
        );
        assert!(check_workspace_dag(&base).is_err());

        // 2. Layer violation (layer 0 -> layer 1)
        write("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\n");
        write(
            "a/Cargo.toml",
            "[package]\nname = \"zed-span\"\n[dependencies]\nzed-kernel = { path = \"../b\" }\n",
        );
        write("b/Cargo.toml", "[package]\nname = \"zed-kernel\"\n");
        assert!(check_workspace_dag(&base).is_err());

        // 3. zed-rt isolation violation
        write(
            "a/Cargo.toml",
            "[package]\nname = \"zed-rt\"\n[dependencies]\nzed-kernel = { path = \"../b\" }\n",
        );
        assert!(check_workspace_dag(&base).is_err());

        // 4. zed-verify isolation violation
        write(
            "a/Cargo.toml",
            "[package]\nname = \"zed-verify\"\n[dependencies]\nzed-opt = { path = \"../b\" }\n",
        );
        write("b/Cargo.toml", "[package]\nname = \"zed-opt\"\n");
        assert!(check_workspace_dag(&base).is_err());

        // 5. Forbidden clippy ignore-interior-mutability exemption
        write("Cargo.toml", "[workspace]\nmembers = [\"b\"]\n");
        write("clippy.toml", "ignore-interior-mutability = [\"Foo\"]\n");
        assert!(check_workspace_dag(&base).is_err());

        let _ = std::fs::remove_dir_all(&base);
    }
}
