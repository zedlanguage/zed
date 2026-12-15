//! Crate-internal coverage closure tests for `crate::workspace_ext` closures,
//! non-existent root/var-tmp traversal, `ZED_LIBZED_DIR`-unset fallback display,
//! external manifest grant edge cases, and dead-declaration erasure spans.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_intern::Interner;
use zed_resolve::{ImportSpec, ImportTarget, UnitId, parse_manifest};
use zed_span::{FileId, Span};

use crate::workspace_ext::{
    LIBZED_PKG_NAME, apply_erased_decl_spans, check_external_manifest_grants,
    compute_erased_decl_spans, compute_reachable_libzed_defs, discover_libzed_root_with_env,
    expected_dep_display, resolve_dep_unit_file_for_pkg, resolve_dep_unit_file_with_env,
    rewrite_import_spec,
};
use crate::workspace_loader::{LoadedUnit, PackageConfig, load_workspace_from_file};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_unit(
    id: u32,
    path: &[&str],
    pkg_root: &Path,
    src: &str,
    is_dep: bool,
    is_prelude: bool,
    interner: &mut Interner,
) -> LoadedUnit {
    let segs: Vec<String> = path.iter().map(|s| (*s).to_owned()).collect();
    LoadedUnit {
        id: UnitId(id),
        dotted: segs.join("."),
        path: segs,
        file_id: FileId(id),
        disk_path: pkg_root.join(format!("u{id}.zed")),
        source: src.to_owned(),
        parsed: zed_syntax::parse_module(FileId(id), src, interner),
        package_root: pkg_root.to_path_buf(),
        is_dependency: is_dep,
        is_prelude,
        export_address: zed_hash::Digest::ZERO,
    }
}

#[test]
fn workspace_ext_discovery_and_display_fallback_closures() -> TestRes {
    // When `ZED_LIBZED_DIR` is set in the parent environment (e.g. Colab `hm2`),
    // re-invoke this unit test once in a child process with `ZED_LIBZED_DIR` removed
    // so `expected_dep_display`'s fallback closure executes under `LLVM_PROFILE_FILE`.
    if std::env::var_os("ZED_LIBZED_DIR").is_some() && std::env::var_os("ZED_COV_CHILD").is_none() {
        let exe = std::env::current_exe()?;
        let status = Command::new(exe)
            .env_remove("ZED_LIBZED_DIR")
            .env("ZED_COV_CHILD", "1")
            .args([
                "workspace_ext_discovery_and_display_fallback_closures",
                "--test-threads=1",
            ])
            .status()?;
        assert!(status.success());
    }

    assert!(
        discover_libzed_root_with_env(Path::new("/zed_nonexistent_top_xyz/sub"), None).is_none()
    );
    assert!(
        discover_libzed_root_with_env(Path::new("/var/tmp/zed_nonexistent_vt_xyz"), None).is_none()
    );

    let disp = expected_dep_display(
        Path::new("/zed_nonexistent_top_xyz"),
        &[
            "libzed".to_owned(),
            "src".to_owned(),
            "core".to_owned(),
            "m".to_owned(),
        ],
    );
    if std::env::var_os("ZED_LIBZED_DIR").is_none() {
        assert_eq!(disp, "libzed/src/core/m.zed");
    }
    assert!(
        expected_dep_display(
            Path::new("/zed_nonexistent_top_xyz"),
            &["libzed".to_owned()],
        )
        .ends_with("libzed.zed")
    );
    Ok(())
}

#[test]
fn workspace_ext_resolve_dep_and_rewrite_import_edges() {
    let missing_pkg = Path::new("/zed_nonexistent_top_xyz");
    assert!(resolve_dep_unit_file_for_pkg(missing_pkg, &["local_mod".to_owned()], true).is_none());
    let ok_segs = ["libzed", "src", "core", "ok"].map(str::to_owned);
    assert!(resolve_dep_unit_file_with_env(missing_pkg, &ok_segs, None).is_none());
    let bad_segs = ["libzed", "not_src", "core", "ok"].map(str::to_owned);
    assert!(resolve_dep_unit_file_with_env(missing_pkg, &bad_segs, None).is_none());

    let mut interner = Interner::new();
    let loc_sym = interner.intern("local_mod");
    let unchanged = rewrite_import_spec(
        &["main".to_owned()],
        ImportSpec {
            path: vec![loc_sym],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::synthetic(),
        },
        &mut interner,
    );
    assert_eq!(unchanged.path, vec![loc_sym]);

    let lz_syms = ["libzed", "core", "ds"].map(|s| interner.intern(s));
    let rewritten = rewrite_import_spec(
        &["main".to_owned()],
        ImportSpec {
            path: lz_syms.to_vec(),
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::synthetic(),
        },
        &mut interner,
    );
    assert_eq!(rewritten.path.len(), 4);
}

#[test]
fn workspace_ext_external_grants_skip_and_multi_cap_edges() -> TestRes {
    let mut interner = Interner::new();
    let app_pkg = Path::new("/tmp/zed_cov_app");
    let lz_unlisted = Path::new("/tmp/zed_cov_lz_unlisted");
    let lz_pkg = PathBuf::from("/tmp/zed_cov_lz_listed");
    let units = vec![
        mk_unit(
            0,
            &["main"],
            app_pkg,
            "import libzed.sys.multi;\nmain() -> int = 0;\n",
            false,
            false,
            &mut interner,
        ),
        mk_unit(
            1,
            &[LIBZED_PKG_NAME, "src", "core", "prel"],
            &lz_pkg,
            "p() -> int = 1;\n",
            true,
            true,
            &mut interner,
        ),
        mk_unit(
            2,
            &[LIBZED_PKG_NAME, "src", "core", "unlisted"],
            lz_unlisted,
            "u() -> int = 1;\n",
            true,
            false,
            &mut interner,
        ),
        mk_unit(
            3,
            &[LIBZED_PKG_NAME, "src", "core", "pure_mod"],
            &lz_pkg,
            "q() -> int = 1;\n",
            true,
            false,
            &mut interner,
        ),
        mk_unit(
            4,
            &[LIBZED_PKG_NAME, "src", "sys", "multi"],
            &lz_pkg,
            "m() -> int = 1;\n",
            true,
            false,
            &mut interner,
        ),
    ];
    let dep_m = parse_manifest(
        FileId(10),
        "grants = \"libzed.src.sys.multi: fs, clock;\";\n",
    )
    .map_err(|es| format!("{es:?}"))?;
    let mut dep_manifests = BTreeMap::new();
    dep_manifests.insert(lz_pkg, dep_m);
    let viols = check_external_manifest_grants(UnitId(99), None, &units, &dep_manifests, &interner);
    assert_eq!(viols.len(), 2);
    assert_eq!(viols[0].call_chain[0], "");
    Ok(())
}

#[test]
fn workspace_ext_no_libzed_reachable_and_erasure_span_edges() -> TestRes {
    let dir = std::env::temp_dir().join(format!("zed_ws_no_lz_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let entry = dir.join("main.zed");
    fs::write(&entry, "main() -> int = 1;\n")?;
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    let res = ws.resolved.as_ref().ok_or("missing resolved ws")?;
    assert!(compute_reachable_libzed_defs(&ws, res).is_none());
    let ures = res.units.get(ws.entry_unit).ok_or("missing entry ures")?;
    assert!(compute_erased_decl_spans(&ws.units[0], ures, None).is_empty());
    let _ = fs::remove_dir_all(&dir);

    let mut edits = vec![
        (0usize, 4usize, "keep".to_owned()),
        (12usize, 16usize, "drop".to_owned()),
    ];
    apply_erased_decl_spans(&[], &mut edits);
    assert_eq!(edits.len(), 2);
    apply_erased_decl_spans(&[(10, 20)], &mut edits);
    assert_eq!(
        edits,
        vec![(0, 4, "keep".to_owned()), (10, 20, String::new())]
    );
    Ok(())
}
