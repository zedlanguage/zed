//! CLI integration tests for `zedc test --mutate` mutant-verdict caching in
//! `verdict::Cache` (`R9-01b/doc-cover`): α-invariant cache hits across local
//! renames/comments, `--no-cache` bypass, tamper fail-closed refresh, seed/mode
//! invalidation, and impure-test exclusion.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Result, ensure};
use serde_json::Value;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zedc-mutate-cache-cli-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_zedc(dir: &Path, args: &[&str]) -> Result<Value> {
    let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(dir)
        .args(args)
        .output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    ensure!(
        out.status.success(),
        "zedc {args:?} failed ({}):\nstdout: {stdout}\nstderr: {stderr}",
        out.status
    );
    Ok(serde_json::from_str(&stdout)?)
}

fn cache_entries(dir: &Path) -> Result<Vec<PathBuf>> {
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|entry| entry.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    Ok(entries)
}

#[test]
fn cli_mutate_populates_reuses_and_invalidates_verdict_cache() -> Result<()> {
    let dir = TempDir::new("main")?;
    let file = dir.0.join("unit.zed");
    let cache = dir.0.join("verdicts");
    let src = "inc(x: int) -> int = { local y = x + 1; y } test { 5 -> 6 }\n";
    fs::write(&file, src)?;

    let args = [
        "test",
        "unit.zed",
        "--mutate",
        "--json",
        "--cache-dir",
        "verdicts",
    ];
    let r1 = run_zedc(&dir.0, &args)?;
    assert_eq!(r1["schema"], "zedc.mutate.v1");
    assert_eq!(r1["total"], 1);
    assert_eq!(r1["killed"], 1);
    let after_r1 = cache_entries(&cache)?;
    // 1 baseline test row verdict + 1 mutant verdict persisted in `verdict::Cache`.
    assert_eq!(
        after_r1.len(),
        2,
        "expected baseline + mutant verdict files, got {after_r1:?}"
    );

    // Re-running on an alpha-equivalent renamed + commented file hits the exact same keys!
    let renamed = "// alpha-equivalent comment\ninc(x: int) -> int = { local z = x + 1; z } test { 5 -> 6 }\n";
    fs::write(&file, renamed)?;
    let r2 = run_zedc(&dir.0, &args)?;
    assert_eq!(r2["killed"], 1);
    assert_eq!(
        cache_entries(&cache)?,
        after_r1,
        "alpha-equivalent rename must hit existing baseline + mutant verdict cache keys"
    );

    // Corrupting every cache entry fails closed and repairs atomically.
    for entry in &after_r1 {
        fs::write(entry, b"tampered-payload")?;
    }
    let r3 = run_zedc(&dir.0, &args)?;
    assert_eq!(r3["killed"], 1);
    for entry in &after_r1 {
        assert_ne!(
            fs::read(entry)?,
            b"tampered-payload",
            "tampered verdict file must be rewritten cleanly"
        );
    }

    // `--no-cache` bypasses cache without error.
    let r4 = run_zedc(
        &dir.0,
        &[
            "test",
            "unit.zed",
            "--mutate",
            "--json",
            "--no-cache",
            "--cache-dir",
            "verdicts",
        ],
    )?;
    assert_eq!(r4["killed"], 1);

    // Changing `--seed` changes the mutant verdict key fail-closed (adds a new mutant key).
    let r5 = run_zedc(
        &dir.0,
        &[
            "test",
            "unit.zed",
            "--mutate",
            "--json",
            "--seed",
            "42",
            "--cache-dir",
            "verdicts",
        ],
    )?;
    assert_eq!(r5["killed"], 1);
    let after_seed = cache_entries(&cache)?;
    assert_eq!(
        after_seed.len(),
        3,
        "different --seed must produce a distinct mutant verdict key"
    );

    // Changing source logic invalidates fail-closed (creates new baseline + mutant keys).
    fs::write(
        &file,
        "inc(x: int) -> int = { local z = x + 2; z } test { 5 -> 7 }\n",
    )?;
    let r6 = run_zedc(&dir.0, &args)?;
    assert_eq!(r6["killed"], 1);
    assert!(
        cache_entries(&cache)?.len() > after_seed.len(),
        "edited source must invalidate cache fail-closed"
    );
    Ok(())
}

#[test]
fn cli_mutate_excludes_impure_suites_from_verdict_cache() -> Result<()> {
    let dir = TempDir::new("impure")?;
    let file = dir.0.join("io.zed");
    let cache = dir.0.join("verdicts");
    fs::write(
        &file,
        "test_io() -> bool = { m.stdout <- \"ok\"; 1 + 1 == 2 };\n",
    )?;
    let r = run_zedc(
        &dir.0,
        &[
            "test",
            "io.zed",
            "--mutate",
            "--json",
            "--cache-dir",
            "verdicts",
        ],
    )?;
    assert_eq!(r["schema"], "zedc.mutate.v1");
    assert_eq!(
        cache_entries(&cache)?.len(),
        0,
        "impure test suites must never persist mutant verdicts to disk"
    );
    Ok(())
}

#[test]
fn cli_mutate_covers_properties_filters_and_all_operators() -> Result<()> {
    let dir = TempDir::new("ops_prop")?;
    let file = dir.0.join("ops.zed");
    let cache = dir.0.join("verdicts");
    let src = "\
check_all(a: int[1..=8], b: int[1..=8]) -> int = {\n\
    local c1 = a < b && a <= b;\n\
    local c2 = a > b || a >= b;\n\
    local c3 = a == b && a != 0;\n\
    local s = a + b - 1;\n\
    if c1 || c2 || c3 { s * 1 } else { 0 }\n\
} test { (2, 3) -> 4, (3, 2) -> 4, (2, 2) -> 3 }\n\
prop_ok(x: int[1..=6]) -> bool = check_all(x, x) > 0;\n";
    fs::write(&file, src)?;

    let r1 = run_zedc(
        &dir.0,
        &[
            "test",
            "ops.zed",
            "--mutate",
            "--json",
            "--trials",
            "8",
            "--seed",
            "3",
            "--skip",
            "nonexistent",
            "--cache-dir",
            "verdicts",
        ],
    )?;
    assert_eq!(r1["schema"], "zedc.mutate.v1");
    assert!(r1["total"].as_u64().unwrap_or(0) >= 10);
    let before = cache_entries(&cache)?;
    assert!(before.len() >= 10);

    // Second run hits cache identically (zero new entries).
    let r2 = run_zedc(
        &dir.0,
        &[
            "test",
            "ops.zed",
            "--mutate",
            "--json",
            "--trials",
            "8",
            "--seed",
            "3",
            "--skip",
            "nonexistent",
            "--cache-dir",
            "verdicts",
        ],
    )?;
    assert_eq!(r1, r2);
    assert_eq!(cache_entries(&cache)?, before);
    Ok(())
}
