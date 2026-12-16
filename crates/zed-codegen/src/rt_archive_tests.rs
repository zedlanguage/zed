//! Unit tests for `rt_archive` relocatable prebuilt archive discovery,
//! workspace root resolution, caching, and staging helpers.

use std::error::Error;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use super::{
    RuntimeArchiveCache, RuntimeArchiveConfig, archive_cache_key, archive_encoded_rustflags,
    build_archive_into, compute_archive_key, default_workspace_root, ensure_runtime_archive,
    ensure_runtime_archive_with_rustc, find_prebuilt_archive, install_built_archive,
    prebuilt_archive_handle, query_rustc_version, query_rustc_version_from, resolve_archive_dirs,
    resolve_default_workspace_root, resolve_toolchain_bin, stage_archive_crate,
};
use crate::CodegenError;

type Res = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> std::io::Result<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_rt_archive_test_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_fake_workspace(root: &Path, with_lock: bool) -> std::io::Result<()> {
    fs::create_dir_all(root.join("crates/zed-rt/src"))?;
    if with_lock {
        fs::write(root.join("Cargo.lock"), "# lock\n")?;
    }
    Ok(())
}

#[test]
fn archive_encoded_rustflags_gates_nightly_z_flags() {
    let stable = archive_encoded_rustflags(b"rustc 1.90.0 (abc 2026-01-01)");
    assert_eq!(stable, OsString::from("-C\x1fforce-unwind-tables=no"));
    let nightly = archive_encoded_rustflags(b"rustc 1.102.0-nightly (59cbdee2e 2026-11-17)");
    let s = nightly.to_string_lossy();
    assert!(s.contains("force-unwind-tables=no"));
    assert!(s.contains("location-detail=none"));
    assert!(!s.contains("fmt-debug=none"));
}

#[test]
fn query_rustc_version_handles_ok_empty_and_non_exec_paths() {
    assert!(
        query_rustc_version().is_ok_and(|v| String::from_utf8_lossy(&v).contains("rustc")),
        "rustc --version must succeed"
    );
    assert!(query_rustc_version_from(&[]).is_err());
    assert!(query_rustc_version_from(&[OsString::from("/")]).is_err());
    assert!(query_rustc_version_from(&[OsString::from("__no_such_rustc__")]).is_err());
    assert_eq!(
        resolve_toolchain_bin("ZED_NO_SUCH_BIN_ENV", "__no_such_bin__"),
        OsString::from("__no_such_bin__")
    );
}

#[test]
fn find_prebuilt_archive_env_valid_and_fail_closed() -> Res {
    let tmp = TempDir::new("prebuilt_env")?;
    let valid = tmp.path().join("custom_rt.a");
    fs::write(&valid, b"!<arch>\nfake-rt-archive")?;

    let found = find_prebuilt_archive(Some(valid.as_os_str().to_os_string()), None)?;
    let arch = found.ok_or("expected prebuilt archive from env")?;
    assert!(arch.cached_hit);
    assert_eq!(arch.archive_path, fs::canonicalize(&valid)?);
    assert_eq!(arch.cache_key.len(), 64);

    // Deterministic cache_key across repeated probes.
    let again = find_prebuilt_archive(Some(valid.as_os_str().to_os_string()), None)?
        .ok_or("expected second prebuilt archive")?;
    assert_eq!(arch.cache_key, again.cache_key);

    // Missing file fails closed.
    let missing = tmp.path().join("does_not_exist.a");
    let err_missing = find_prebuilt_archive(Some(missing.as_os_str().to_os_string()), None);
    assert!(matches!(err_missing, Err(CodegenError::Io(_))));

    // Empty (0-byte) file fails closed.
    let empty = tmp.path().join("empty.a");
    fs::write(&empty, b"")?;
    let err_empty = find_prebuilt_archive(Some(empty.as_os_str().to_os_string()), None);
    assert!(matches!(err_empty, Err(CodegenError::Io(_))));

    // Empty env var string falls through to adjacent exe lookup (None when absent).
    let none = find_prebuilt_archive(Some(OsString::new()), None)?;
    assert!(none.is_none());
    Ok(())
}

#[test]
fn find_prebuilt_archive_adjacent_to_exe() -> Res {
    let tmp = TempDir::new("prebuilt_exe")?;
    let bin_dir = tmp.path().join("bin");
    let lib_dir = tmp.path().join("lib/zed");
    fs::create_dir_all(&bin_dir)?;
    fs::create_dir_all(&lib_dir)?;
    let exe = bin_dir.join("zedc");
    fs::write(&exe, b"elf")?;

    // Neither location exists yet -> None.
    assert!(find_prebuilt_archive(None, Some(exe.clone()))?.is_none());

    // Prefix `../lib/zed/libzed_aot_rt.a` discovered when same-dir absent.
    let lib_arch = lib_dir.join("libzed_aot_rt.a");
    fs::write(&lib_arch, b"!<arch>\nlib-dir")?;
    let got_lib = find_prebuilt_archive(None, Some(exe.clone()))?
        .ok_or("expected ../lib/zed/libzed_aot_rt.a")?;
    assert!(got_lib.cached_hit);
    assert_eq!(got_lib.archive_path, fs::canonicalize(&lib_arch)?);

    // Same-dir `<exe_dir>/libzed_aot_rt.a` takes precedence over `../lib/zed/`.
    let bin_arch = bin_dir.join("libzed_aot_rt.a");
    fs::write(&bin_arch, b"!<arch>\nbin-dir")?;
    let got_bin = find_prebuilt_archive(None, Some(exe))?.ok_or("expected same-dir archive")?;
    assert!(got_bin.cached_hit);
    assert_eq!(got_bin.archive_path, fs::canonicalize(&bin_arch)?);
    assert_ne!(got_bin.cache_key, got_lib.cache_key);
    Ok(())
}

#[test]
fn resolve_default_workspace_root_precedence_and_fallbacks() -> Res {
    let tmp = TempDir::new("ws_root")?;
    let env_ws = tmp.path().join("env_ws");
    let manifest_ws = tmp.path().join("manifest_ws");
    let exe_ws = tmp.path().join("exe_ws");
    let cwd_ws = tmp.path().join("cwd_ws");
    let missing_manifest = tmp.path().join("deleted/crates/zed-codegen");

    make_fake_workspace(&env_ws, false)?;
    make_fake_workspace(&manifest_ws, true)?;
    make_fake_workspace(&exe_ws, true)?;
    make_fake_workspace(&cwd_ws, true)?;

    let valid_manifest = manifest_ws.join("crates/zed-codegen");
    fs::create_dir_all(&valid_manifest)?;
    let exe_in_ws = exe_ws.join("target/release/zedc");
    let cwd_in_ws = cwd_ws.join("crates/zed-driver");

    // 1. ZED_WORKSPACE_ROOT wins when valid.
    let got = resolve_default_workspace_root(
        Some(env_ws.as_os_str().to_os_string()),
        &valid_manifest,
        Some(exe_in_ws.clone()),
        Some(cwd_in_ws.clone()),
    );
    assert_eq!(got, env_ws);

    // 2. Invalid/empty ZED_WORKSPACE_ROOT falls through to CARGO_MANIFEST_DIR/../...
    let got_manifest = resolve_default_workspace_root(
        Some(tmp.path().join("bad_env").into_os_string()),
        &valid_manifest,
        Some(exe_in_ws.clone()),
        Some(cwd_in_ws.clone()),
    );
    assert_eq!(got_manifest, manifest_ws);

    // 3. Deleted CARGO_MANIFEST_DIR falls through to exe ancestor with crates/zed-rt/src + Cargo.lock.
    let got_exe = resolve_default_workspace_root(
        Some(OsString::new()),
        &missing_manifest,
        Some(exe_in_ws),
        Some(cwd_in_ws.clone()),
    );
    assert_eq!(got_exe, exe_ws);

    // 4. Relocated standalone exe falls through to cwd ancestor.
    let got_cwd = resolve_default_workspace_root(
        None,
        &missing_manifest,
        Some(tmp.path().join("standalone/bin/zedc")),
        Some(cwd_in_ws),
    );
    assert_eq!(got_cwd, cwd_ws);

    // 5. All invalid falls back to manifest_dir/../...
    let got_fallback = resolve_default_workspace_root(
        None,
        &missing_manifest,
        Some(tmp.path().join("standalone/bin/zedc")),
        Some(tmp.path().join("nowhere")),
    );
    assert_eq!(got_fallback, tmp.path().join("deleted"));
    Ok(())
}

#[test]
fn cache_key_resolve_dirs_stage_and_cache_hit_cycle() -> Res {
    let ws = default_workspace_root();
    assert!(ws.join("crates/zed-rt/src").is_dir());

    let cfg = RuntimeArchiveConfig::default();
    let (resolved_ws, resolved_cache) = resolve_archive_dirs(&cfg);
    assert_eq!(resolved_ws, ws);
    assert_eq!(resolved_cache, ws.join("build/cargo/zed-aot-rt"));

    let key = archive_cache_key(&cfg)?;
    assert_eq!(key.len(), 64);

    // Pre-populate a fake cached archive at the exact content-addressed path so
    // RuntimeArchiveCache::ensure hits both disk-cache and in-memory-cache paths
    // without invoking cargo.
    let tmp = TempDir::new("cache_hit")?;
    let final_dir = tmp.path().join(format!("zed-aot-rt-{}", &key[..16]));
    let final_path = final_dir.join("libzed_aot_rt.a");
    let src_blob = tmp.path().join("built.a");
    fs::write(&src_blob, b"!<arch>\ncached-hit")?;
    install_built_archive(
        &src_blob,
        &final_dir,
        &final_dir.join("libzed_aot_rt.a.tmp"),
        &final_path,
    )?;

    let custom_cfg = RuntimeArchiveConfig {
        cache_dir: Some(tmp.path().to_path_buf()),
        workspace_root: Some(ws.clone()),
    };
    let mut cache = RuntimeArchiveCache::default();
    let first = cache.ensure(&custom_cfg)?;
    assert!(first.cached_hit);
    assert_eq!(first.archive_path, final_path);

    // Second call hits in-memory memoized entry.
    let second = cache.ensure(&custom_cfg)?;
    assert!(second.cached_hit);
    assert_eq!(second, first);

    // Invalidate drops in-memory entry but preserves cached rustc_version.
    cache.invalidate();
    let third = cache.ensure(&custom_cfg)?;
    assert!(third.cached_hit);
    assert_eq!(third, first);

    // Standalone helper hits disk cache directly.
    let direct = ensure_runtime_archive(&custom_cfg)?;
    assert!(direct.cached_hit);
    assert_eq!(direct.cache_key, key);

    // Stage crate helper copies Cargo.lock (and rust-toolchain.toml if present).
    let stage = tmp.path().join("stage_check");
    stage_archive_crate(&ws, &stage, "[package]\nname=\"t\"\n", "")?;
    assert!(stage.join("Cargo.lock").is_file());
    assert!(stage.join("src/lib.rs").is_file());

    // Error propagation when ws_root is invalid.
    let bad = ensure_runtime_archive_with_rustc(
        &tmp.path().join("missing_ws"),
        tmp.path(),
        b"rustc 1.90.0",
    );
    assert!(bad.is_err());
    Ok(())
}

#[test]
fn ensure_with_prebuilt_and_error_branches_coverage() -> Res {
    let tmp = TempDir::new("cov_branches")?;
    let pre = tmp.path().join("libzed_aot_rt.a");
    fs::write(&pre, b"!<arch>\nprebuilt-ok")?;

    let mut cache = RuntimeArchiveCache::default();
    let hit = cache.ensure_with_prebuilt(
        &RuntimeArchiveConfig::default(),
        Some(pre.as_os_str().to_os_string()),
        None,
    )?;
    assert!(hit.cached_hit);
    assert_eq!(hit.archive_path, fs::canonicalize(&pre)?);

    // Fail-closed error propagates out of ensure_with_prebuilt.
    let err = cache.ensure_with_prebuilt(
        &RuntimeArchiveConfig::default(),
        Some(tmp.path().join("nope.a").into_os_string()),
        None,
    );
    assert!(err.is_err());

    // Invalid workspace_root propagates error from ensure_runtime_archive_with_rustc.
    let bad_cfg = RuntimeArchiveConfig {
        cache_dir: Some(tmp.path().to_path_buf()),
        workspace_root: Some(tmp.path().join("no_ws")),
    };
    assert!(cache.ensure_with_prebuilt(&bad_cfg, None, None).is_err());

    // prebuilt_archive_handle error on unreadable/missing file and exe_path at root `/`.
    assert!(prebuilt_archive_handle(tmp.path().join("gone.a")).is_err());
    assert!(find_prebuilt_archive(None, Some(PathBuf::from("/zedc")))?.is_none());

    // compute_archive_key error branches (missing Cargo.lock, non-.rs file, missing rt module).
    let fake_ws = tmp.path().join("fake_ws");
    fs::create_dir_all(fake_ws.join("crates/zed-rt/src"))?;
    fs::create_dir_all(fake_ws.join("crates/zed-num/src"))?;
    fs::write(fake_ws.join("crates/zed-rt/src/lib.rs"), "")?;
    fs::write(fake_ws.join("crates/zed-rt/src/README.txt"), "skip")?;
    fs::write(fake_ws.join("crates/zed-num/src/lib.rs"), "")?;
    assert!(compute_archive_key(&fake_ws, b"rustc", "", "").is_err());

    fs::write(fake_ws.join("Cargo.lock"), "")?;
    fs::write(fake_ws.join("crates/zed-rt/Cargo.toml"), "")?;
    fs::write(fake_ws.join("crates/zed-num/Cargo.toml"), "")?;
    assert!(compute_archive_key(&fake_ws, b"rustc", "", "").is_err());

    // stage_archive_crate without rust-toolchain.toml.
    let stage = tmp.path().join("stage_no_tc");
    stage_archive_crate(&fake_ws, &stage, "", "")?;
    assert!(!stage.join("rust-toolchain.toml").exists());

    // build_archive_into failure path when cargo build fails on malformed Cargo.toml.
    let out_dir = tmp.path().join("out_fail");
    let build_err = build_archive_into(
        &fake_ws,
        tmp.path(),
        &out_dir,
        &out_dir.join("libzed_aot_rt.a"),
        b"rustc 1.90.0",
        "[broken_toml
",
        "",
    );
    assert!(build_err.is_err());
    Ok(())
}

#[test]
fn staging_install_and_io_error_paths_coverage() -> Res {
    let tmp = TempDir::new("io_err_paths")?;
    let ws = default_workspace_root();
    let blocker = tmp.path().join("blocker_file");
    fs::write(&blocker, b"x")?;

    // stage_archive_crate error branches: create_dir_all, write Cargo.toml, write lib.rs, copy Cargo.lock.
    assert!(stage_archive_crate(&ws, &blocker, "", "").is_err());

    let s_toml_dir = tmp.path().join("s_toml_dir");
    fs::create_dir_all(s_toml_dir.join("Cargo.toml"))?;
    assert!(stage_archive_crate(&ws, &s_toml_dir, "", "").is_err());

    let s_lib_dir = tmp.path().join("s_lib_dir");
    fs::create_dir_all(s_lib_dir.join("src/lib.rs"))?;
    assert!(stage_archive_crate(&ws, &s_lib_dir, "", "").is_err());

    let s_no_lock = tmp.path().join("s_no_lock");
    let no_lock_ws = tmp.path().join("no_lock_ws");
    fs::create_dir_all(&no_lock_ws)?;
    assert!(stage_archive_crate(&no_lock_ws, &s_no_lock, "", "").is_err());

    // install_built_archive error branches: create_dir_all, copy, rename.
    let src_blob = tmp.path().join("src.a");
    fs::write(&src_blob, b"!<arch>\n")?;
    assert!(install_built_archive(&src_blob, &blocker, &blocker, &blocker).is_err());
    let fdir = tmp.path().join("fdir");
    assert!(
        install_built_archive(
            &tmp.path().join("no_such_built.a"),
            &fdir,
            &fdir.join("tmp"),
            &fdir.join("dst"),
        )
        .is_err()
    );
    let non_empty_dst = fdir.join("dir_dst");
    fs::create_dir_all(non_empty_dst.join("child"))?;
    assert!(install_built_archive(&src_blob, &fdir, &fdir.join("tmp2"), &non_empty_dst).is_err());

    // ensure_runtime_archive_with_rustc error propagation when build_archive_into fails on cache_root file.
    assert!(ensure_runtime_archive_with_rustc(&ws, &blocker, b"rustc 1.90.0").is_err());
    Ok(())
}
