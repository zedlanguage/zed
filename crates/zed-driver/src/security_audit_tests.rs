//! Adversarial security, caching, and lockfile regression tests for `zed-driver`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::oracle::TempDirGuard;
use crate::pin_workflow::{PreloadedPins, precheck_dep_bytes_before_lex, preload_root_pins};
use crate::pure_zed_be::cache::{
    compute_pure_zed_compiler_fingerprint, copy_tree_io, discover_or_build_compiler_at_root,
};
use crate::pure_zed_be::fixpoint::{
    attest_stage2_stage3_bytes, fixpoint_sidecar_path, verify_fixpoint_sidecar,
    write_fixpoint_attestation_sidecar,
};
use crate::pure_zed_be::private_dir::{ensure_private_dir, seed_verified_cached_binary_io};
use crate::pure_zed_be::{PureZedBeError, PureZedCompilerOrigin, PureZedConfig};
use crate::workspace_fs::read_confined_pkg_file;
use crate::{PackageConfig, compile_workspace_file};
use zed_diag::DiagBag;
use zed_span::SourceMap;

fn make_minimal_pure_zed_root(root: &Path) {
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(root.join("zed/selfhost").join(pkg)).unwrap();
    }
    fs::create_dir_all(root.join("zed/backend/x64_full")).unwrap();
    fs::create_dir_all(root.join("zed/backend/arm64_full")).unwrap();
    fs::write(
        root.join("zed/selfhost/stage1_driver/main.zed"),
        "main() = 0;\n",
    )
    .unwrap();
    fs::write(
        root.join("zed/selfhost/stage1_driver/zed.manifest"),
        "package stage1_driver;\n",
    )
    .unwrap();
    fs::write(
        root.join("zed/selfhost/stage1_driver/rt_shim.c"),
        "int z = 0;\n",
    )
    .unwrap();
    fs::write(root.join("zed/backend/x64_full/elf64.zed"), "x() = 0;\n").unwrap();
    fs::write(root.join("zed/backend/arm64_full/suite.zed"), "a() = 0;\n").unwrap();
}

#[test]
fn fixpoint_sidecar_enforces_private_perms_nonempty_and_byte_lengths() {
    let tmp = TempDirGuard::new("sec_fixpoint").unwrap();
    let bin = tmp.dir.join("stage2-bin");
    let payload = b"\x7fELFstage2-body";
    fs::write(&bin, payload).unwrap();

    let att = attest_stage2_stage3_bytes(payload, payload).unwrap();
    let sidecar = write_fixpoint_attestation_sidecar(&bin, &att).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = fs::symlink_metadata(&sidecar).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }
    let verified = verify_fixpoint_sidecar(&bin).unwrap();
    assert_eq!(verified, att);

    // Tampered byte length in sidecar must fail closed.
    let bad_len = format!(
        "stage2_blake3={}\nstage3_blake3={}\nstage2_bytes=999\nstage3_bytes=999\nfixpoint=verified\n",
        att.stage2_blake3, att.stage3_blake3
    );
    fs::write(&sidecar, bad_len).unwrap();
    assert!(matches!(
        verify_fixpoint_sidecar(&bin),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));

    // Missing stage2_bytes / stage3_bytes fields must fail closed.
    let missing_len = format!(
        "stage2_blake3={}\nstage3_blake3={}\nfixpoint=verified\n",
        att.stage2_blake3, att.stage3_blake3
    );
    fs::write(&sidecar, missing_len).unwrap();
    assert!(matches!(
        verify_fixpoint_sidecar(&bin),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));

    // Empty stage2 binary must fail closed.
    let empty_bin = tmp.dir.join("stage2-empty");
    fs::write(&empty_bin, b"").unwrap();
    let empty_sidecar = fixpoint_sidecar_path(&empty_bin);
    fs::write(&empty_sidecar, "fixpoint=verified\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&empty_sidecar, fs::Permissions::from_mode(0o600)).unwrap();
    }
    assert!(matches!(
        verify_fixpoint_sidecar(&empty_bin),
        Err(PureZedBeError::ElfAuditFailed(_))
    ));

    // Group/world-writable sidecar must be rejected on Unix.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        write_fixpoint_attestation_sidecar(&bin, &att).unwrap();
        fs::set_permissions(&sidecar, fs::Permissions::from_mode(0o666)).unwrap();
        assert!(verify_fixpoint_sidecar(&bin).is_err());
    }

    // Writing sidecar into a nonexistent directory fails cleanly.
    let missing_dir_bin = tmp.dir.join("no_such_dir/stage2");
    assert!(write_fixpoint_attestation_sidecar(&missing_dir_bin, &att).is_err());
}

#[test]
fn cached_stage2_requires_fixpoint_attestation_when_requested() {
    let tmp = TempDirGuard::new("sec_s2_fixpoint_gate").unwrap();
    let root = tmp.dir.join("repo");
    make_minimal_pure_zed_root(&root);
    let cache_dir = tmp.dir.join("cache");
    ensure_private_dir(&cache_dir).unwrap();

    let fp = compute_pure_zed_compiler_fingerprint(&root).unwrap();
    let stage2_bin = cache_dir.join(format!("stage2-{}", &fp[..16]));
    let fake_exe = tmp.dir.join("fake_stage2");
    fs::write(&fake_exe, b"#!/bin/sh\nexit 0\n").unwrap();
    seed_verified_cached_binary_io(&fake_exe, &stage2_bin).unwrap();

    // Without .fixpoint.blake3 sidecar, verify_stage3_fixpoint=true MUST fail closed.
    let strict_cfg = PureZedConfig {
        cache_dir: Some(cache_dir.clone()),
        bootstrap_stage2: true,
        verify_stage3_fixpoint: true,
        ..PureZedConfig::default()
    };
    assert!(discover_or_build_compiler_at_root(&root, &strict_cfg).is_err());

    // Once a valid fixpoint sidecar is present, CachedStage2 is served.
    let bytes = fs::read(&stage2_bin).unwrap();
    let att = attest_stage2_stage3_bytes(&bytes, &bytes).unwrap();
    write_fixpoint_attestation_sidecar(&stage2_bin, &att).unwrap();
    let info = discover_or_build_compiler_at_root(&root, &strict_cfg).unwrap();
    assert_eq!(info.origin, PureZedCompilerOrigin::CachedStage2);
}

#[cfg(unix)]
#[test]
fn cache_fingerprint_and_copy_tree_reject_symlink_escapes() {
    use std::os::unix::fs::symlink;

    let tmp = TempDirGuard::new("sec_cache_symlink").unwrap();
    let outside = tmp.dir.join("outside");
    fs::create_dir_all(&outside).unwrap();
    let secret = outside.join("secret.zed");
    fs::write(&secret, "secret() = 42;\n").unwrap();

    let root = tmp.dir.join("repo");
    make_minimal_pure_zed_root(&root);
    symlink(&secret, root.join("zed/selfhost/span/escape.zed")).unwrap();
    assert!(compute_pure_zed_compiler_fingerprint(&root).is_err());

    let dst = tmp.dir.join("staged");
    assert!(copy_tree_io(&root.join("zed/selfhost/span"), &dst).is_err());

    // Also reject escaping directory symlinks.
    fs::remove_file(root.join("zed/selfhost/span/escape.zed")).unwrap();
    symlink(&outside, root.join("zed/selfhost/span/escape_dir")).unwrap();
    assert!(compute_pure_zed_compiler_fingerprint(&root).is_err());
    assert!(copy_tree_io(&root.join("zed/selfhost/span"), &dst).is_err());
}

#[test]
fn precheck_dep_bytes_fails_closed_on_malformed_lockfile() {
    let tmp = TempDirGuard::new("sec_prelex_malformed").unwrap();
    let dep_dir = tmp.dir.join("dep");
    fs::create_dir_all(&dep_dir).unwrap();
    fs::write(dep_dir.join("lib.zed"), "f() = 1;\n").unwrap();

    let preloaded = PreloadedPins {
        has_package_root: true,
        file_present: true,
        parsed: None,
    };
    let mut hashes = BTreeMap::new();
    let halted =
        precheck_dep_bytes_before_lex(&preloaded, "dep", &dep_dir, false, true, &mut hashes)
            .unwrap();
    assert!(
        halted,
        "malformed zed.pins must halt dep lexing fail-closed"
    );
    assert!(hashes.is_empty());
}

#[cfg(unix)]
#[test]
fn manifest_pins_and_prelude_reject_symlink_escapes() {
    use std::os::unix::fs::symlink;

    let tmp = TempDirGuard::new("sec_ws_symlinks").unwrap();
    let outside = tmp.dir.join("outside");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("evil.zed"), "evil() = 1;\n").unwrap();
    fs::write(outside.join("evil.manifest"), "package evil;\n").unwrap();
    fs::write(outside.join("evil.pins"), "version = 1\n").unwrap();

    // 1. Confined file reader rejects escaping symlinked zed.manifest and zed.pins.
    let pkg_a = tmp.dir.join("pkg_a");
    fs::create_dir_all(&pkg_a).unwrap();
    symlink(outside.join("evil.manifest"), pkg_a.join("zed.manifest")).unwrap();
    assert!(read_confined_pkg_file(&pkg_a, "zed.manifest").is_err());

    let pkg_b = tmp.dir.join("pkg_b");
    fs::create_dir_all(&pkg_b).unwrap();
    symlink(outside.join("evil.pins"), pkg_b.join("zed.pins")).unwrap();
    let mut sources = SourceMap::new();
    let mut diags = DiagBag::new();
    assert!(preload_root_pins(Some(&pkg_b), &mut sources, &mut diags).is_err());

    // 2. Symlinked prelude escaping package root is rejected by workspace loader.
    let pkg_c = tmp.dir.join("pkg_c");
    fs::create_dir_all(&pkg_c).unwrap();
    fs::write(
        pkg_c.join("zed.manifest"),
        "package pkg_c;\nprelude = \"pre\";\n",
    )
    .unwrap();
    symlink(outside.join("evil.zed"), pkg_c.join("pre.zed")).unwrap();
    fs::write(pkg_c.join("main.zed"), "main() = 0;\n").unwrap();
    let cw = compile_workspace_file(&pkg_c.join("main.zed"), PackageConfig::default()).unwrap();
    assert!(
        cw.has_errors(),
        "escaped symlink prelude must fail compilation"
    );
}

#[test]
fn fixpoint_attestation_and_cross_replay_eligibility_edges() {
    use crate::ReleaseTargetTriple;
    use crate::pure_zed_be::fixpoint::{
        attest_stage2_stage3_bytes, attest_stage2_stage3_files, ensure_cross_replay_eligible,
    };
    use crate::{CompileConfig, compile_source};

    assert!(attest_stage2_stage3_bytes(b"", b"nonempty").is_err());
    assert!(attest_stage2_stage3_bytes(b"stage2-a", b"stage3-b").is_err());

    let tmp = TempDirGuard::new("sec_fixpoint_files").unwrap();
    let s2 = tmp.dir.join("s2.bin");
    let s3 = tmp.dir.join("s3.bin");
    fs::write(&s2, b"identical-compiler-bytes").unwrap();
    fs::write(&s3, b"identical-compiler-bytes").unwrap();
    let att = attest_stage2_stage3_files(&s2, &s3).unwrap();
    assert_eq!(att.stage2_bytes, att.stage3_bytes);

    let triple = ReleaseTargetTriple::Aarch64Linux;
    let clean = compile_source(
        "clean.zed",
        "type P = { x: int };\nmain() = P { x: 1 }.x;\n",
        CompileConfig::default(),
    )
    .unwrap();
    assert!(ensure_cross_replay_eligible(&clean, triple).is_ok());

    let with_foreign = compile_source(
        "for.zed",
        "@foreign\nfn ext_fn() -> int;\nmain() = 0;\n",
        CompileConfig::default(),
    )
    .unwrap();
    assert!(ensure_cross_replay_eligible(&with_foreign, triple).is_err());

    let with_dyn_input =
        compile_source("dyn.zed", "main(w) = w.args;\n", CompileConfig::default()).unwrap();
    assert!(ensure_cross_replay_eligible(&with_dyn_input, triple).is_err());
}

#[test]
fn pin_repin_and_manifest_prelude_valid_and_missing_paths() {
    use crate::pin_workspace;

    let tmp = TempDirGuard::new("sec_repin_prelude").unwrap();
    let pkg = tmp.dir.join("app");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"pre\";\n",
    )
    .unwrap();
    fs::write(pkg.join("pre.zed"), "helper(x: int) -> int = x + 1;\n").unwrap();
    fs::write(pkg.join("main.zed"), "main() -> int = helper(41);\n").unwrap();

    let cw = compile_workspace_file(&pkg.join("main.zed"), PackageConfig::default()).unwrap();
    assert!(!cw.has_errors(), "valid in-root prelude must compile");

    let repin = pin_workspace(&pkg.join("main.zed"), false, true).unwrap();
    assert!(repin.mismatches.is_empty());

    let pkg_missing = tmp.dir.join("app_missing_pre");
    fs::create_dir_all(&pkg_missing).unwrap();
    fs::write(
        pkg_missing.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"nope\";\n",
    )
    .unwrap();
    fs::write(pkg_missing.join("main.zed"), "main() = 0;\n").unwrap();
    let cw_miss =
        compile_workspace_file(&pkg_missing.join("main.zed"), PackageConfig::default()).unwrap();
    assert!(cw_miss.has_errors(), "missing prelude must emit diagnostic");
}

#[test]
fn fixpoint_rename_error_and_workspace_loader_error_edges() {
    use crate::pure_zed_be::fixpoint::{
        attest_stage2_stage3_bytes, ensure_cross_replay_eligible, fixpoint_sidecar_path,
        write_fixpoint_attestation_sidecar,
    };
    use crate::{CompileConfig, ReleaseTargetTriple, compile_source};

    // 1. Directory at sidecar path forces fs::rename failure and temp cleanup in fixpoint.rs.
    let tmp = TempDirGuard::new("sec_fp_ws_edges").unwrap();
    let bin_path = tmp.dir.join("stage2_dir_conflict");
    fs::write(&bin_path, b"stage2-bytes").unwrap();
    let att = attest_stage2_stage3_bytes(b"stage2-bytes", b"stage2-bytes").unwrap();
    let sidecar_dir = fixpoint_sidecar_path(&bin_path);
    fs::create_dir_all(&sidecar_dir).unwrap();
    assert!(write_fixpoint_attestation_sidecar(&bin_path, &att).is_err());

    // 2. Non-foreign annotation passes cross-replay eligibility (exercises false branch of @foreign check).
    let annotated = compile_source(
        "annot.zed",
        "@inline\nf(x: int) -> int = x + 1;\nmain() -> int = f(1);\n",
        CompileConfig::default(),
    )
    .unwrap();
    assert!(ensure_cross_replay_eligible(&annotated, ReleaseTargetTriple::Aarch64Linux).is_ok());

    // 3. Invalid prelude segment name ("../bad") exercises valid_segs == false in workspace_loader.rs.
    let pkg_bad_pre = tmp.dir.join("pkg_bad_pre");
    fs::create_dir_all(&pkg_bad_pre).unwrap();
    fs::write(
        pkg_bad_pre.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"../bad\";\n",
    )
    .unwrap();
    fs::write(pkg_bad_pre.join("main.zed"), "main() -> int = 0;\n").unwrap();
    let cw_bad =
        compile_workspace_file(&pkg_bad_pre.join("main.zed"), PackageConfig::default()).unwrap();
    assert!(cw_bad.has_errors());

    // 4. Standalone file without zed.manifest importing a module hits missing_manifest_doc.
    let no_manifest = tmp.dir.join("no_manifest");
    fs::create_dir_all(&no_manifest).unwrap();
    let solo = no_manifest.join("solo.zed");
    fs::write(&solo, "import missing_mod;\nmain() -> int = 0;\n").unwrap();
    let cw_solo = compile_workspace_file(&solo, PackageConfig::default()).unwrap();
    assert!(cw_solo.has_errors());

    // 5. Workspace with zed.manifest importing a nonexistent unit hits missing_unit_file_doc.
    let pkg_miss = tmp.dir.join("pkg_miss_dep");
    fs::create_dir_all(&pkg_miss).unwrap();
    fs::write(pkg_miss.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let miss_main = pkg_miss.join("main.zed");
    fs::write(&miss_main, "import no_such_unit;\nmain() -> int = 0;\n").unwrap();
    let cw_miss = compile_workspace_file(&miss_main, PackageConfig::default()).unwrap();
    assert!(cw_miss.has_errors());
}

#[test]
fn workspace_loader_dep_package_and_invalid_prelude_segment_edges() {
    let tmp = TempDirGuard::new("sec_ws_dep_edges").unwrap();

    // 1. Invalid identifier segment in manifest prelude ("1bad") hits valid_segs == false.
    let pkg_inv = tmp.dir.join("pkg_inv_pre");
    fs::create_dir_all(&pkg_inv).unwrap();
    fs::write(
        pkg_inv.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"1bad\";\n",
    )
    .unwrap();
    fs::write(pkg_inv.join("main.zed"), "main() -> int = 0;\n").unwrap();
    let cw_inv =
        compile_workspace_file(&pkg_inv.join("main.zed"), PackageConfig::default()).unwrap();
    assert!(cw_inv.has_errors());

    // 2. Multi-package workspace with a dependency package & malformed zed.pins exercises
    //    is_dependency + precheck_dep_bytes_before_lex halt and record_dependency_package_with_ext.
    let root = tmp.dir.join("root_pkg");
    let dep = root.join("dep");
    fs::create_dir_all(&dep).unwrap();
    fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(dep.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(dep.join("util.zed"), "val(x: int) -> int = x + 1;\n").unwrap();
    fs::write(
        root.join("main.zed"),
        "import dep.util;\nmain() -> int = util.val(41);\n",
    )
    .unwrap();

    let cw_ok = compile_workspace_file(&root.join("main.zed"), PackageConfig::default()).unwrap();
    assert!(!cw_ok.has_errors());

    fs::write(root.join("zed.pins"), "not_valid_pins_syntax\n").unwrap();
    let cfg = PackageConfig {
        verify_pins: true,
        ..PackageConfig::default()
    };
    let cw_tampered = compile_workspace_file(&root.join("main.zed"), cfg).unwrap();
    assert!(cw_tampered.has_errors());
}

#[test]
fn fixpoint_io_and_non_utf8_sidecar_error_edges() {
    use std::os::unix::fs::PermissionsExt as _;

    use crate::pure_zed_be::fixpoint::{
        attest_stage2_stage3_files, fixpoint_sidecar_path, verify_fixpoint_sidecar,
    };

    let tmp = TempDirGuard::new("sec_fp_io_edges").unwrap();
    let existing = tmp.dir.join("s2.bin");
    let missing = tmp.dir.join("missing.bin");
    fs::write(&existing, b"stage2-bytes").unwrap();

    // Missing stage2 or stage3 path hits fs::read error paths in attest_stage2_stage3_files.
    assert!(attest_stage2_stage3_files(&missing, &existing).is_err());
    assert!(attest_stage2_stage3_files(&existing, &missing).is_err());

    // Non-UTF-8 private sidecar hits fs::read_to_string error in verify_fixpoint_sidecar.
    let sidecar = fixpoint_sidecar_path(&existing);
    fs::write(&sidecar, [0xffu8, 0xfe, 0xfd]).unwrap();
    fs::set_permissions(&sidecar, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(verify_fixpoint_sidecar(&existing).is_err());

    // Valid private sidecar next to a missing stage2 binary hits fs::read(stage2_path) error.
    let ghost_bin = tmp.dir.join("ghost_stage2");
    let ghost_sidecar = fixpoint_sidecar_path(&ghost_bin);
    fs::write(&ghost_sidecar, "fixpoint=verified\n").unwrap();
    fs::set_permissions(&ghost_sidecar, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(verify_fixpoint_sidecar(&ghost_bin).is_err());
}
