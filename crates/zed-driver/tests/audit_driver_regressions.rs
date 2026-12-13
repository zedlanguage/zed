//! Regression tests for live-patch digest invalidation and manifest capability enforcement.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::live_patch::compute_sig_hash;
use zed_driver::{PackageConfig, compile_workspace_file, derive_workspace_runtime_policy};
use zed_rt::PortCaps;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> Result<PathBuf, Box<dyn Error>> {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed_driver_audit_{label}_{}_{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn live_patch_sig_hash_distinguishes_pmu_capability() {
    let base = PortCaps::deny_all();
    let mut with_pmu = PortCaps::deny_all();
    with_pmu.pmu = true;

    let h_without = compute_sig_hash("fn(int) -> int", false, false, &base);
    let h_with = compute_sig_hash("fn(int) -> int", false, false, &with_pmu);

    assert_ne!(
        h_without, h_with,
        "compute_sig_hash must invalidate when PortCaps.pmu changes"
    );
}

#[test]
fn shebang_entry_inside_manifest_package_preserves_manifest_policy() -> TestRes {
    let dir = fresh_temp_dir("shebang_manifest")?;
    let manifest = dir.join("zed.manifest");
    let entry = dir.join("main.zed");

    fs::write(&manifest, "version = \"0.1.0\";\ngrants = \"\";\n")?;
    fs::write(&entry, "#!/usr/bin/env zedc\nmain() -> int = 42;\n")?;

    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "shebang entry inside manifest package should compile cleanly: {:?}",
        ws.diagnostics
    );

    let policy = derive_workspace_runtime_policy(&ws);
    assert!(
        policy.from_manifest,
        "shebang entry inside manifest package must remain governed by zed.manifest"
    );
    assert!(
        !policy.port_caps.stdout && !policy.port_caps.clock && !policy.port_caps.stdin,
        "empty manifest grants must deny ambient CLI ports even with a shebang"
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
