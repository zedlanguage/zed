//! Coverage scope beyond the root workspace members: self-rooted standalone
//! in-repo Cargo packages (for example the browser playground crate under
//! `docs/site/wasm/`) that the root manifest lists in `workspace.exclude` but
//! whose production sources still fall under the `>= 95.0%` R/F/L gate.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::Deserialize;

use crate::RootManifest;

/// Minimal view of a candidate package manifest: only the presence of the
/// `[package]` and `[workspace]` tables matters.
#[derive(Deserialize)]
struct CandidateManifest {
    package: Option<toml::Table>,
    workspace: Option<toml::Table>,
}

/// Reads and parses the root `Cargo.toml` of the repository at `root`.
pub(crate) fn read_root_manifest(root: &Path) -> Result<RootManifest> {
    let text = std::fs::read_to_string(root.join("Cargo.toml"))
        .context("failed to read root Cargo.toml")?;
    toml::from_str(&text).context("failed to parse root Cargo.toml")
}

/// Returns `true` iff `manifest_text` declares a `[package]` that is also its
/// own `[workspace]` root, i.e. it builds and tests on its own via
/// `--manifest-path` without belonging to the root workspace.
pub(crate) fn is_standalone_package_manifest(manifest_text: &str) -> Result<bool> {
    let parsed: CandidateManifest =
        toml::from_str(manifest_text).context("failed to parse excluded crate Cargo.toml")?;
    Ok(parsed.package.is_some() && parsed.workspace.is_some())
}

/// Returns the sorted root-relative directories of every `workspace.exclude`
/// entry whose `Cargo.toml` is a standalone package (see
/// [`is_standalone_package_manifest`]). Excluded paths without a manifest and
/// excluded packages that inherit from the root workspace are skipped; a
/// present but unreadable or malformed manifest fails closed.
pub(crate) fn discover_standalone_crates(root: &Path, excludes: &[String]) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    for entry in excludes {
        let manifest = root.join(entry).join("Cargo.toml");
        if !manifest.is_file() {
            continue;
        }
        let text = std::fs::read_to_string(&manifest)
            .with_context(|| format!("failed to read {}", manifest.display()))?;
        if is_standalone_package_manifest(&text)
            .with_context(|| format!("invalid manifest {}", manifest.display()))?
        {
            out.push(PathBuf::from(entry));
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Returns every crate directory (root-relative) whose `src/` production files
/// are in coverage scope: root workspace members followed by standalone crates.
pub(crate) fn coverage_crate_dirs(root: &Path) -> Result<Vec<PathBuf>> {
    let manifest = read_root_manifest(root)?;
    let mut dirs: Vec<PathBuf> = manifest
        .workspace
        .members
        .iter()
        .map(PathBuf::from)
        .collect();
    dirs.extend(discover_standalone_crates(
        root,
        &manifest.workspace.exclude,
    )?);
    Ok(dirs)
}

/// Returns the standalone crate directories of the repository at `root`.
pub(crate) fn standalone_crate_dirs(root: &Path) -> Result<Vec<PathBuf>> {
    let manifest = read_root_manifest(root)?;
    discover_standalone_crates(root, &manifest.workspace.exclude)
}

fn owned_args(args: &[&str]) -> Vec<String> {
    args.iter().map(|s| (*s).to_owned()).collect()
}

/// Cargo argument lists that build (`no_run = true`, JSON artifact messages)
/// or run (`no_run = false`) every instrumented test binary in scope: the root
/// workspace first, then one `--manifest-path` invocation per standalone crate.
/// The build phase also builds the workspace CLI binaries.
pub(crate) fn cov_cargo_invocations(
    root: &Path,
    standalone: &[PathBuf],
    no_run: bool,
) -> Vec<Vec<String>> {
    let tail: &[&str] = if no_run {
        &[
            "--all-targets",
            "--all-features",
            "--no-run",
            "--message-format=json",
        ]
    } else {
        &["--all-targets", "--all-features"]
    };
    let mut ws = owned_args(&["test", "--workspace"]);
    ws.extend(owned_args(tail));
    let mut out = vec![ws];
    if no_run {
        out.push(owned_args(&[
            "build",
            "--workspace",
            "--bins",
            "--all-features",
            "--message-format=json",
        ]));
    }
    for dir in standalone {
        let manifest = root.join(dir).join("Cargo.toml");
        let mut args = owned_args(&["test", "--manifest-path"]);
        args.push(manifest.to_string_lossy().into_owned());
        args.extend(owned_args(tail));
        out.push(args);
    }
    out
}
