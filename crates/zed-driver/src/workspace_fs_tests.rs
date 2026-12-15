//! Unit tests for `workspace_fs` path-lock confinement, symlink rejection, and edit helpers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_diag::DiagBag;
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_span::{FileId, SourceMap};
use zed_syntax::SyntaxMode;

use super::*;
use crate::oracle::TempDirGuard;
use crate::pure_zed_be::private_dir::ensure_private_dir;
use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

#[test]
fn covers_fs_ident_and_edit_helpers() {
    assert_eq!(find_ident_offset("foo_bar foo", "foo"), Some(8));
    assert_eq!(find_ident_offset("foobar", "foo"), None);
    assert_eq!(apply_non_overlapping_edits("abc", Vec::new()), "abc");
    let patched = apply_non_overlapping_edits(
        "abcdef",
        vec![
            (1, 2, "X".to_owned()),
            (1, 4, "LONG".to_owned()),
            (2, 3, "SKIP".to_owned()),
        ],
    );
    assert_eq!(patched, "aLONGef");
    assert_eq!(
        compute_entry_unit_path(None, Path::new("/")),
        vec!["main".to_owned()]
    );
    assert!(discover_package_root(Path::new("/")).is_none());
    assert!(discover_all_zed_units(Path::new("/nonexistent_zed_dir_xyz")).is_empty());
}

#[test]
fn acquire_path_lock_uses_private_0700_dir_and_rejects_symlink_squatting() {
    let tmp = TempDirGuard::new("ws_lock_sec").unwrap();
    let target = tmp.dir.join("pkg/main.zed");
    let lock_dir = tmp.dir.join("locks");
    ensure_private_dir(&lock_dir).unwrap();

    let guard = acquire_path_lock_in_dir(&target, &lock_dir).unwrap();
    drop(guard);

    // Default `acquire_path_lock` works even on nonexistent paths.
    let g2 = acquire_path_lock(Path::new("/nonexistent_zed_lock_probe/sub/a.zed")).unwrap();
    drop(g2);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let victim = tmp.dir.join("victim.txt");
        fs::write(&victim, b"untouched").unwrap();

        let sym_target = tmp.dir.join("sym_target.zed");
        let key = canonical_lock_key(&sym_target);
        let mut hasher = Hasher::new(Domain::Source);
        hasher.write_str("zedc_path_lock_v1");
        hasher.write_str(&key);
        let hex = hasher.finish().to_hex();
        let squatted_lock = lock_dir.join(format!("zedc-lock-{}.lock", &hex[..32]));
        symlink(&victim, &squatted_lock).unwrap();

        assert!(acquire_path_lock_in_dir(&sym_target, &lock_dir).is_err());
        assert_eq!(fs::read_to_string(&victim).unwrap(), "untouched");
    }
}

#[test]
fn workspace_fs_unit_paths_manifests_and_overlays() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = TempDirGuard::new("ws_fs_full")?;
    let pkg = tmp.dir.join("pkg");
    fs::create_dir_all(pkg.join("sub"))?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg.join("main.zed"), "main() -> int = 1;\n")?;
    fs::write(pkg.join("sub/helper.zed"), "h() -> int = 2;\n")?;
    fs::write(pkg.join("bad-seg.zed"), "b() -> int = 0;\n")?;
    fs::write(pkg.join("notes.txt"), "text\n")?;
    fs::write(pkg.join("Makefile"), "all:\n")?;
    #[cfg(unix)]
    std::os::unix::fs::symlink(pkg.join("main.zed"), pkg.join("sym.zed"))?;

    // Sorted path locks deduplicate identical canonical keys cleanly.
    let guards = acquire_sorted_path_locks(&[
        pkg.join("sub/helper.zed"),
        pkg.join("main.zed"),
        pkg.join("main.zed"),
    ])?;
    assert_eq!(guards.len(), 2);
    drop(guards);

    // Relative nonexistent paths exercise `canonical_lock_key` `current_dir()` fallback (L82-87).
    let rel_key1 = canonical_lock_key(Path::new("no_such_ws_rel_dir/a.zed"));
    assert!(rel_key1.ends_with("a.zed"));
    let rel_key2 = canonical_lock_key(Path::new("no_such_ws_bare.zed"));
    assert!(rel_key2.ends_with("no_such_ws_bare.zed"));

    // Package root discovery and unit path mapping error/edge cases (L111-120, L129-152).
    assert_eq!(discover_package_root(&pkg), Some(pkg.clone()));
    assert_eq!(
        discover_package_root(&pkg.join("sub/helper.zed")),
        Some(pkg.clone())
    );
    assert!(discover_package_root(Path::new("")).is_none());

    assert!(
        unit_path_from_file(&pkg, &tmp.dir.join("outside.zed"))
            .err()
            .is_some_and(|e| e.contains("outside package root"))
    );
    assert!(
        unit_path_from_file(&pkg, &pkg)
            .err()
            .is_some_and(|e| e.contains("empty unit path"))
    );
    assert!(unit_path_from_file(&pkg, &pkg.join("bad-dir/a.zed")).is_err());
    assert!(unit_path_from_file(&pkg, &pkg.join("sub/9bad.zed")).is_err());
    assert_eq!(
        unit_path_from_file(&pkg, &pkg.join("sub/helper.zed"))?,
        vec!["sub".to_owned(), "helper".to_owned()]
    );
    assert_eq!(
        unit_path_from_file(&pkg, &pkg.join("sub/noext"))?,
        vec!["sub".to_owned(), "noext".to_owned()]
    );
    assert_eq!(
        resolve_unit_file(&pkg, &["sub".to_owned(), "helper".to_owned()]),
        pkg.join("sub/helper.zed")
    );
    assert_eq!(resolve_unit_file(&pkg, &[]), pkg);

    assert_eq!(
        compute_entry_unit_path(Some(&pkg), &pkg.join("sub/helper.zed")),
        vec!["sub".to_owned(), "helper".to_owned()]
    );
    assert_eq!(
        compute_entry_unit_path(Some(&pkg), &tmp.dir.join("standalone.zed")),
        vec!["standalone".to_owned()]
    );
    assert_eq!(
        discover_all_zed_units(&pkg),
        vec!["main".to_owned(), "sub.helper".to_owned()]
    );

    // Root and dependency manifest loading (valid, invalid, external, and missing).
    let (mut sources, mut diags) = (SourceMap::new(), DiagBag::new());
    assert_eq!(
        load_root_manifest(None, &mut sources, &mut diags)?,
        (None, None, None)
    );
    assert!(
        load_root_manifest(Some(&tmp.dir.join("absent_pkg")), &mut sources, &mut diags).is_err()
    );
    let (m_ok, fid_ok, txt_ok) = load_root_manifest(Some(&pkg), &mut sources, &mut diags)?;
    assert!(m_ok.is_some() && fid_ok.is_some() && txt_ok.is_some());

    let bad_pkg = tmp.dir.join("bad_pkg");
    fs::create_dir_all(&bad_pkg)?;
    fs::write(bad_pkg.join("zed.manifest"), "not valid @@@\n")?;
    let (m_bad, fid_bad, _) = load_root_manifest(Some(&bad_pkg), &mut sources, &mut diags)?;
    assert!(m_bad.is_none() && fid_bad.is_some() && diags.error_count() > 0);

    assert_eq!(compute_dependency_package_key(Some(&pkg), &pkg, None), None);
    assert_eq!(compute_dependency_package_key(None, &pkg, Some("")), None);
    assert_eq!(
        compute_dependency_package_key(None, &pkg, Some("ext")),
        Some("ext".to_owned())
    );

    let nested_dep = pkg.join("vendor/dep");
    fs::create_dir_all(&nested_dep)?;
    fs::write(nested_dep.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let (mut dep_roots, mut dep_manifests) = (BTreeMap::new(), BTreeMap::new());
    record_dependency_package(
        Some(&pkg),
        &nested_dep,
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )?;
    record_dependency_package(
        Some(&pkg),
        &nested_dep,
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )?;
    assert_eq!(dep_roots.get("vendor.dep"), Some(&nested_dep));
    let before_errs = diags.error_count();
    record_dependency_package(
        Some(&pkg),
        &bad_pkg,
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )?;
    assert!(diags.error_count() > before_errs);
    assert!(
        record_dependency_package(
            Some(&pkg),
            &tmp.dir.join("no_dep"),
            &mut dep_roots,
            &mut dep_manifests,
            &mut sources,
            &mut diags,
        )
        .is_err()
    );
    let ext_dep = tmp.dir.join("ext_dep");
    fs::create_dir_all(&ext_dep)?;
    fs::write(ext_dep.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    record_dependency_package_with_ext(
        Some(&pkg),
        &ext_dep,
        Some("extpkg"),
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    )?;
    assert!(dep_manifests.contains_key(&ext_dep));

    // Identifier search loop exit (L319), edit bounds (L335), and dot-prefix scanner (L447).
    assert_eq!(find_ident_offset("ax", "x"), None);
    assert_eq!(find_ident_offset("", "x"), None);
    let mut edits = Vec::new();
    push_valid_edit("abc", 3, 2, "x".to_owned(), &mut edits);
    push_valid_edit("abc", 1, 9, "x".to_owned(), &mut edits);
    assert!(edits.is_empty());
    push_valid_edit("abc", 1, 2, "B".to_owned(), &mut edits);
    assert_eq!(edits.len(), 1);

    let mut dot_edits = Vec::new();
    push_dot_prefixes("_, _ok , x', 9", 0, 14, &mut dot_edits);
    assert_eq!(dot_edits.len(), 1);
    push_dot_prefixes("   ", 0, 3, &mut dot_edits);
    push_dot_prefixes("a", 0, 1, &mut dot_edits);
    assert_eq!(dot_edits.len(), 2);

    // `parse_unit_with_libzed_compat` (L381-390), `effective_workspace_mode` (L401-407),
    // `source_has_imports`, and `read_unit_source` shebang stripping (L428).
    let mut interner = Interner::new();
    let p_dot_cfg = parse_unit_with_libzed_compat(
        FileId(0),
        "f() -> int = 1;\n",
        SyntaxMode::DotAssign,
        false,
        &mut interner,
    );
    assert!(p_dot_cfg.errors.is_empty());
    let p_lz_dot = parse_unit_with_libzed_compat(
        FileId(0),
        "f() -> int = { .x = 1; x };\n",
        SyntaxMode::Legacy,
        true,
        &mut interner,
    );
    assert_eq!(p_lz_dot.arena.syntax_mode(), SyntaxMode::DotAssign);
    let p_lz_leg = parse_unit_with_libzed_compat(
        FileId(0),
        "f() -> int = { local x = 1; x };\n",
        SyntaxMode::Legacy,
        true,
        &mut interner,
    );
    assert_eq!(p_lz_leg.arena.syntax_mode(), SyntaxMode::Legacy);
    let p_lz_bad = parse_unit_with_libzed_compat(
        FileId(0),
        "f() = @@@;\n",
        SyntaxMode::Legacy,
        true,
        &mut interner,
    );
    assert!(!p_lz_bad.errors.is_empty());
    let p_plain_leg = parse_unit_with_libzed_compat(
        FileId(0),
        "f() -> int = 1;\n",
        SyntaxMode::Legacy,
        false,
        &mut interner,
    );
    assert_eq!(p_plain_leg.arena.syntax_mode(), SyntaxMode::Legacy);

    let ws_dot = load_workspace_from_file(&pkg.join("main.zed"), &PackageConfig::default())?;
    let leg_file = tmp.dir.join("leg_only.zed");
    fs::write(&leg_file, "main() -> int = 1;\n")?;
    let ws_leg = load_workspace_from_file(
        &leg_file,
        &PackageConfig {
            syntax_mode: SyntaxMode::Legacy,
            ..PackageConfig::default()
        },
    )?;
    assert_eq!(
        effective_workspace_mode(SyntaxMode::DotAssign, &[]),
        SyntaxMode::DotAssign
    );
    assert_eq!(
        effective_workspace_mode(SyntaxMode::Legacy, &ws_dot.units),
        SyntaxMode::DotAssign
    );
    assert_eq!(
        effective_workspace_mode(SyntaxMode::Legacy, &ws_leg.units),
        SyntaxMode::Legacy
    );

    assert!(source_has_imports("import a;\nmain() -> int = 0;\n"));
    assert!(!source_has_imports("main() -> int = 0;\n"));

    let canon_p = PathBuf::from("/virtual/canon.zed");
    let disk_p = pkg.join("main.zed");
    let ov_canon = BTreeMap::from([(
        canon_p.clone(),
        "#!/usr/bin/env zedc\nmain() -> int = 9;\n".to_owned(),
    )]);
    assert!(read_unit_source(&ov_canon, &canon_p, &disk_p)?.starts_with("//"));
    let ov_disk = BTreeMap::from([(disk_p.clone(), "main() -> int = 7;\n".to_owned())]);
    assert_eq!(
        read_unit_source(&ov_disk, &canon_p, &disk_p)?,
        "main() -> int = 7;\n"
    );
    let empty_ov = BTreeMap::new();
    assert!(read_unit_source(&empty_ov, &canon_p, &disk_p)?.contains("main()"));
    let absent_zed = tmp.dir.join("absent.zed");
    assert!(read_unit_source(&empty_ov, &canon_p, &absent_zed).is_err());
    Ok(())
}

#[test]
fn workspace_fs_child_deleted_cwd_and_blocked_lock() -> Result<(), Box<dyn std::error::Error>> {
    const CHILD_ENV: &str = "ZED_WS_FS_LOCK_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        #[cfg(target_os = "linux")]
        {
            let saved = std::env::current_dir()?;
            let gone = saved.join("gone_cwd");
            fs::create_dir(&gone)?;
            std::env::set_current_dir(&gone)?;
            fs::remove_dir(&gone)?;
            let orphan_key = canonical_lock_key(Path::new("rel_orphan.zed"));
            assert!(orphan_key.ends_with("rel_orphan.zed"));
            std::env::set_current_dir(&saved)?;
        }
        assert!(acquire_path_lock(Path::new("blocked.zed")).is_err());
        assert!(acquire_sorted_path_locks(&[PathBuf::from("blocked.zed")]).is_err());
        return Ok(());
    }

    let tmp = TempDirGuard::new("ws_fs_child")?;
    let work = tmp.dir.join("work");
    fs::create_dir_all(&work)?;
    let blocker = tmp.dir.join("blocker_file");
    fs::write(&blocker, b"not-a-dir")?;
    let b: &OsStr = blocker.as_os_str();
    let out = Command::new(std::env::current_exe()?)
        .arg("workspace_fs_child_deleted_cwd_and_blocked_lock")
        .current_dir(&work)
        .env(CHILD_ENV, "1")
        .env("XDG_RUNTIME_DIR", b)
        .env("XDG_CACHE_HOME", b)
        .env("HOME", b)
        .env("TMPDIR", b)
        .output()?;
    let (so, se) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        out.status.success() && so.contains("1 passed"),
        "ws_fs child failed:\n{so}\n{se}"
    );
    Ok(())
}
