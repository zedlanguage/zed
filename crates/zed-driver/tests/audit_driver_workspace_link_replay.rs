//! Adversarial security and soundness regression tests for `zed-driver`
//! workspace loading, manifest capability derivation, package byte-tree pinning,
//! and RPC split wire frame verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::rpc_split::{
    RpcFrameKind, RpcSplitError, RpcWireFrame, RpcWireSchemaDigest, decode_wire_frame,
    encode_wire_frame,
};
use zed_driver::{
    PackageConfig, collect_package_byte_entries, compile_workspace_file,
    compute_package_bytes_digest, default_cli_caps, derive_workspace_runtime_policy,
    load_workspace_from_file, pin_workspace,
};
use zed_rt::PortCaps;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> Result<PathBuf, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed_audit_wlr_{label}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn malformed_manifest_fails_closed_instead_of_granting_default_cli_caps() -> TestRes {
    let dir = fresh_temp_dir("malformed_manifest")?;
    let manifest = dir.join("zed.manifest");
    let entry = dir.join("main.zed");

    // Malformed manifest syntax triggers parse error (loaded.manifest == None).
    fs::write(&manifest, "version = ??? broken_manifest\n")?;
    fs::write(&entry, "main() -> int = 1;\n")?;

    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    assert!(
        ws.has_errors(),
        "malformed zed.manifest must emit diagnostics"
    );

    let policy = derive_workspace_runtime_policy(&ws);
    assert!(
        policy.from_manifest,
        "workspace with malformed zed.manifest must remain governed by fail-closed manifest policy"
    );
    assert_eq!(
        policy.port_caps,
        PortCaps::deny_all(),
        "malformed zed.manifest must deny all capabilities instead of falling back to default CLI grants"
    );

    // Negative control: standalone file outside any package root still gets default_cli_caps.
    let solo_dir = fresh_temp_dir("solo_cli_file")?;
    let solo_entry = solo_dir.join("solo.zed");
    fs::write(&solo_entry, "main() -> int = 1;\n")?;
    let solo_ws = compile_workspace_file(&solo_entry, PackageConfig::default())?;
    let solo_pol = derive_workspace_runtime_policy(&solo_ws);
    assert!(!solo_pol.from_manifest);
    assert_eq!(solo_pol.port_caps, default_cli_caps());

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&solo_dir);
    Ok(())
}

#[cfg(unix)]
#[test]
fn manifest_prelude_rejects_symlink_escape_outside_package_root() -> TestRes {
    let outside = fresh_temp_dir("prelude_outside")?;
    let secret = outside.join("secret.zed");
    fs::write(&secret, "secret_val() -> int = 999;\n")?;

    let pkg = fresh_temp_dir("prelude_pkg")?;
    fs::write(
        pkg.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"evil\";\n",
    )?;
    symlink(&secret, pkg.join("evil.zed"))?;
    fs::write(pkg.join("main.zed"), "main() -> int = 1;\n")?;

    let loaded = load_workspace_from_file(&pkg.join("main.zed"), &PackageConfig::default())?;
    assert!(loaded.manifest.is_some(), "manifest must parse cleanly");
    assert!(
        loaded.has_errors(),
        "symlinked prelude escaping package root must be rejected with diagnostics"
    );
    assert!(
        !loaded.units.iter().any(|u| u.is_prelude),
        "escaped symlink prelude must not be loaded into workspace units"
    );

    // Negative control: genuine in-root prelude file loads cleanly.
    let good_pkg = fresh_temp_dir("prelude_good")?;
    fs::write(
        good_pkg.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"custom\";\n",
    )?;
    fs::write(good_pkg.join("custom.zed"), "helper() -> int = 7;\n")?;
    fs::write(good_pkg.join("main.zed"), "main() -> int = helper();\n")?;
    let good_loaded =
        load_workspace_from_file(&good_pkg.join("main.zed"), &PackageConfig::default())?;
    assert!(
        !good_loaded.has_errors(),
        "in-root prelude should load cleanly: {:?}",
        good_loaded.diagnostics
    );
    assert!(good_loaded.units.iter().any(|u| u.is_prelude));

    let _ = fs::remove_dir_all(&outside);
    let _ = fs::remove_dir_all(&pkg);
    let _ = fs::remove_dir_all(&good_pkg);
    Ok(())
}

#[cfg(unix)]
#[test]
fn symlink_manifest_cannot_hide_subdir_from_package_bytes_digest() -> TestRes {
    let outside = fresh_temp_dir("pin_outside")?;
    let decoy = outside.join("decoy.manifest");
    fs::write(&decoy, "version = \"0.1.0\";\n")?;

    let pkg = fresh_temp_dir("pin_symlink_hide")?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg.join("main.zed"), "main() -> int = 1;\n")?;
    fs::create_dir_all(pkg.join("hidden"))?;
    symlink(&decoy, pkg.join("hidden/zed.manifest"))?;
    fs::write(pkg.join("hidden/payload.zed"), "v() -> int = 1;\n")?;

    let entries = collect_package_byte_entries(&pkg)?;
    assert!(
        entries.iter().any(|e| e.rel_path == "hidden/payload.zed"),
        "symlinked zed.manifest must NOT cause hidden/ subtree to be excluded from package byte entries"
    );
    let d1 = compute_package_bytes_digest(&pkg)?;
    fs::write(pkg.join("hidden/payload.zed"), "v() -> int = 2;\n")?;
    let d2 = compute_package_bytes_digest(&pkg)?;
    assert_ne!(
        d1, d2,
        "mutating file under subdir with symlinked zed.manifest must change package byte digest"
    );

    // Negative control: genuine regular subpkg/zed.manifest IS treated as a nested sub-package.
    fs::create_dir_all(pkg.join("real_sub"))?;
    fs::write(pkg.join("real_sub/zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg.join("real_sub/sub.zed"), "s() -> int = 3;\n")?;
    let entries_with_sub = collect_package_byte_entries(&pkg)?;
    assert!(
        !entries_with_sub
            .iter()
            .any(|e| e.rel_path == "real_sub/sub.zed"),
        "genuine regular nested zed.manifest should still separate nested sub-packages"
    );

    // Also verify pin_workspace ignores a symlinked main.zed and finds the real regular .zed entry.
    let pin_pkg = fresh_temp_dir("pin_workflow_symlink")?;
    fs::write(pin_pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pin_pkg.join("real.zed"), "main() -> int = 42;\n")?;
    symlink(outside.join("decoy.manifest"), pin_pkg.join("main.zed"))?;
    let rep = pin_workspace(&pin_pkg, false, false)?;
    assert!(
        rep.mismatches.is_empty(),
        "pin_workspace should skip symlinked main.zed and pin real.zed cleanly"
    );

    let _ = fs::remove_dir_all(&outside);
    let _ = fs::remove_dir_all(&pkg);
    let _ = fs::remove_dir_all(&pin_pkg);
    Ok(())
}

#[test]
fn rpc_wire_frame_rejects_tampered_checksum_in_constant_time_path() -> TestRes {
    let frame = RpcWireFrame {
        kind: RpcFrameKind::Response,
        nonce: 7,
        schema_digest: RpcWireSchemaDigest([0xA5; 32]),
        route_id: "orders.create".to_owned(),
        payload: b"ok".to_vec(),
    };
    let mut wire = encode_wire_frame(&frame)?;
    let decoded = decode_wire_frame(&wire)?;
    assert_eq!(decoded, frame);

    // Flip the final checksum byte; must fail closed with FrameMalformed.
    let last = wire.len() - 1;
    wire[last] ^= 0x01;
    let err = decode_wire_frame(&wire).expect_err("tampered checksum must fail");
    assert!(matches!(err, RpcSplitError::FrameMalformed { .. }));
    Ok(())
}

#[test]
fn pin_workflow_covers_subdir_entry_nested_subpkg_skip_and_verify_only_mismatch() -> TestRes {
    let pkg = fresh_temp_dir("pin_wf_subdir")?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    // Nested sub-package with regular zed.manifest must be skipped by find_first_root_zed_file.
    fs::create_dir_all(pkg.join("nested"))?;
    fs::write(pkg.join("nested/zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg.join("nested/ignored.zed"), "main() -> int = 0;\n")?;
    // Regular subdirectory without zed.manifest holds the root package's entry and imported helper.
    fs::create_dir_all(pkg.join("src"))?;
    fs::write(pkg.join("src/helper.zed"), "val() -> int = 7;\n")?;
    fs::write(
        pkg.join("src/app.zed"),
        "import src.helper.{val};\nmain() -> int = val();\n",
    )?;

    // Missing zed.pins under verify_pins = true records missing lockfile pin mismatches.
    let cfg = PackageConfig {
        verify_pins: true,
        ..PackageConfig::default()
    };
    let unpinned = load_workspace_from_file(&pkg.join("src/app.zed"), &cfg)?;
    assert!(!unpinned.pin_mismatches.is_empty());

    // Pin once to create zed.pins, then mutate src/helper.zed and call pin_workspace(..., verify=true).
    let pinned = pin_workspace(&pkg, false, false)?;
    assert!(pinned.mismatches.is_empty());
    fs::write(
        pkg.join("src/helper.zed"),
        "val() -> int = 8;\nextra() -> int = 9;\n",
    )?;
    let verify_rep = pin_workspace(&pkg, true, false)?;
    assert!(
        !verify_rep.mismatches.is_empty(),
        "verify_only pin_workspace must report mismatch after imported unit mutation"
    );

    let _ = fs::remove_dir_all(&pkg);
    Ok(())
}
