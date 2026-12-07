//! Unit tests for [`crate::workspace_ext`] external `libzed` package discovery,
//! path canonicalization, symlink containment, and manifest prefixing.

use std::ffi::OsStr;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_resolve::parse_manifest;
use zed_span::FileId;

use super::*;

fn mk_tmp(tag: &str) -> PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_ws_ext_{tag}_{}_{id}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    dir
}

#[test]
fn canonicalizes_external_and_nested_libzed_paths() {
    let local = vec!["ds".to_owned()];
    assert_eq!(
        canonicalize_import_segs(&local, &["libzed".into(), "ds".into()]),
        vec!["libzed", "src", "ds"]
    );
    assert_eq!(
        canonicalize_import_segs(&local, &["libzed".into(), "src".into(), "ds".into()]),
        vec!["libzed", "src", "ds"]
    );
    let inside = vec!["libzed".into(), "src".into(), "graph".into()];
    assert_eq!(
        canonicalize_import_segs(&inside, &["src".into(), "ds".into()]),
        vec!["libzed", "src", "ds"]
    );
    assert_eq!(
        canonicalize_import_segs(&local, &["span".into()]),
        vec!["span"]
    );
}

#[test]
fn enforces_discovery_traversal_and_symlink_confinement() {
    let base = mk_tmp("confine");
    let pkg = base.join("app");
    let lz = base.join("libzed");
    let outside = base.join("outside.zed");
    let _ = fs::create_dir_all(pkg.join("sub"));
    let _ = fs::create_dir_all(lz.join("src"));
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(lz.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(lz.join("src/ok.zed"), "ok() -> int = 1;\n");
    let _ = fs::write(pkg.join("local_mod.zed"), "x() -> int = 2;\n");
    let _ = fs::write(&outside, "secret() -> int = 9;\n");
    let _ = symlink(&outside, lz.join("src/escape.zed"));
    let _ = symlink(&outside, pkg.join("escape_local.zed"));

    let found_sib = discover_libzed_root_with_env(&pkg, None);
    assert!(found_sib.is_some());
    let found_env = discover_libzed_root_with_env(&pkg, Some(lz.as_os_str()));
    assert_eq!(found_env, found_sib);
    let bad_env = discover_libzed_root_with_env(&pkg, Some(OsStr::new("/nonexistent_libzed_xyz")));
    assert!(bad_env.is_none());
    assert!(discover_libzed_root_with_env(Path::new("/"), None).is_none());

    let ok_ext = resolve_dep_unit_file_with_env(
        &pkg,
        &["libzed".into(), "src".into(), "ok".into()],
        Some(lz.as_os_str()),
    );
    assert!(ok_ext.is_some());
    let ok_loc = resolve_dep_unit_file_with_env(&pkg, &["local_mod".into()], None);
    assert!(ok_loc.is_some());
    assert!(resolve_dep_unit_file_with_env(&pkg, &[], None).is_none());
    assert!(resolve_dep_unit_file_with_env(&pkg, &["..".into(), "outside".into()], None).is_none());
    assert!(
        resolve_dep_unit_file_with_env(&pkg, &["libzed".into()], Some(lz.as_os_str())).is_none()
    );
    assert!(
        resolve_dep_unit_file_with_env(
            &pkg,
            &["libzed".into(), "src".into(), "escape".into()],
            Some(lz.as_os_str()),
        )
        .is_none()
    );
    assert!(resolve_dep_unit_file_with_env(&pkg, &["escape_local".into()], None).is_none());

    let disp_ext = expected_dep_display(&pkg, &["libzed".into(), "src".into(), "missing".into()]);
    assert!(disp_ext.ends_with("src/missing.zed"));
    let disp_loc = expected_dep_display(&pkg, &["missing".into()]);
    assert!(disp_loc.ends_with("missing.zed"));
    let parsed = parse_manifest(FileId(0), "grants = \"src.fs: fs;\";\n").ok();
    assert!(parsed.is_some());
    if let Some(m) = parsed {
        let prefixed = prefix_external_manifest(LIBZED_PKG_NAME, m);
        assert_eq!(prefixed.grants[0].target, vec!["libzed", "src", "fs"]);
        let twice = prefix_external_manifest(LIBZED_PKG_NAME, prefixed);
        assert_eq!(twice.grants[0].target, vec!["libzed", "src", "fs"]);
    }
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn prunes_unreachable_non_entry_libzed_decls_and_enforces_external_grants() {
    use crate::unit_link::link_workspace_to_source;
    use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

    let base = mk_tmp("prune_grant");
    let pkg = base.join("app");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let entry = pkg.join("main.zed");
    let _ = fs::write(
        &entry,
        "import libzed.graph as lg;\nmain() -> int = lg.digraph_node_count(lg.digraph_empty(3));\n",
    );
    let ws = load_workspace_from_file(&entry, &PackageConfig::default());
    assert!(ws.is_ok(), "load failed: {ws:?}");
    if let Ok(ws) = ws {
        assert!(!ws.has_errors(), "unexpected diags: {:?}", ws.diagnostics);
        let linked = link_workspace_to_source(&ws);
        assert!(
            !linked.contains("bourdoncle_wto("),
            "unreachable libzed.graph::bourdoncle_wto was not pruned"
        );
        assert!(
            !linked.contains("radix_sort_pairs("),
            "unreachable libzed.ds::radix_sort_pairs was not pruned"
        );
    }

    // External capability-bearing `libzed.fs` must fail closed under zero grants.
    let bad_entry = pkg.join("bad_fs.zed");
    let _ = fs::write(
        &bad_entry,
        "import libzed.fs as lfs;\nmain() -> int = lfs.stage_len(lfs.stage_new());\n",
    );
    let bad_ws = load_workspace_from_file(&bad_entry, &PackageConfig::default());
    assert!(bad_ws.is_ok());
    if let Ok(bad_ws) = bad_ws {
        assert!(
            bad_ws.has_errors(),
            "expected grant violation for ungranted libzed.src.fs"
        );
    }
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn covers_pruning_edges_punning_overloads_and_empty_erased_paths() {
    use crate::unit_link::link_workspace_to_source;
    use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

    let base = mk_tmp("edges");
    let pkg = base.join("app");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    // Exercise record field punning, call arg punning, overloads, UFCS, struct import, and empty erase.
    let _ = fs::write(
        pkg.join("helper.zed"),
        "import libzed.num as ln;\n\
         struct Pair { a: int, b: int }\n\
         bump(x: int) -> int = x + 1;\n\
         bump(x: bool) -> bool = !x;\n\
         struct Boxed { import Pair }\n\
         take_pair(a: int, b: int) -> int = a + b;\n\
         use_all(v: int) -> int = {\n\
             local a = ln.floor_div(v, 2) else #divByZero -> 0;\n\
             local b = a.bump();\n\
             local r = ({ a, b });\n\
             take_pair(a:, b:) + r.a + r.b\n\
         };\n",
    );
    let entry = pkg.join("main.zed");
    let _ = fs::write(
        &entry,
        "import helper.{Boxed, Pair, bump, use_all};\n\
         main() -> int = {\n\
             local x = use_all(10);\n\
             local _p = Pair(a: x, b: 1);\n\
             local _bx = Boxed(a: x, b: 2);\n\
             if bump(false) { bump(x) } else { 0 }\n\
         };\n",
    );
    let ws = load_workspace_from_file(&entry, &PackageConfig::default());
    assert!(ws.is_ok(), "load failed: {ws:?}");
    if let Ok(ws) = ws {
        assert!(!ws.has_errors(), "unexpected diags: {:?}", ws.diagnostics);
        let linked = link_workspace_to_source(&ws);
        assert!(linked.contains("use_all"));
        // Also cover find_import_span_for_target missing-target synthetic span path.
        let sp = find_import_span_for_target(&ws.units, &["nonexistent".to_owned()], &ws.interner);
        assert_eq!(sp, Span::synthetic());
    }
    let _ = fs::remove_dir_all(&base);
}

fn mk_loaded_unit(
    id: u32,
    path: &[&str],
    pkg: &Path,
    disk: PathBuf,
    src: &str,
    is_dep: bool,
    interner: &mut Interner,
) -> crate::workspace_loader::LoadedUnit {
    let p_vec: Vec<String> = path.iter().map(|s| (*s).to_owned()).collect();
    crate::workspace_loader::LoadedUnit {
        id: UnitId(id),
        dotted: p_vec.join("."),
        path: p_vec,
        file_id: FileId(id),
        disk_path: disk,
        source: src.to_owned(),
        parsed: zed_syntax::parse_module(FileId(id), src, interner),
        package_root: pkg.to_path_buf(),
        is_dependency: is_dep,
        is_prelude: false,
        export_address: zed_hash::Digest::ZERO,
    }
}

#[test]
fn enforces_in_tree_libzed_capability_grants_under_root_pkg() {
    use zed_diag::DiagBag;
    use zed_resolve::Capability;
    use zed_span::SourceMap;

    use crate::workspace_fs::record_dependency_package_with_ext;

    let base = mk_tmp("in_tree_libzed");
    let pkg = base.join("app");
    let lz = pkg.join("libzed");
    let _ = fs::create_dir_all(lz.join("src"));
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(
        lz.join("zed.manifest"),
        "version = \"0.1.0\";\ngrants = \"src.fs: fs;\";\n",
    );
    let _ = fs::write(lz.join("src/fs.zed"), "fs_val() -> int = 1;\n");

    assert_eq!(
        discover_libzed_root_with_env(&pkg, None),
        fs::canonicalize(&lz).ok()
    );
    let resolved_fs =
        resolve_dep_unit_file_with_env(&pkg, &["libzed".into(), "src".into(), "fs".into()], None);
    assert_eq!(resolved_fs, fs::canonicalize(lz.join("src/fs.zed")).ok());

    let (mut dep_roots, mut dep_manifests) = (BTreeMap::new(), BTreeMap::new());
    let (mut sources, mut diags) = (SourceMap::new(), DiagBag::new());
    let rec = record_dependency_package_with_ext(
        Some(&pkg),
        &lz,
        Some(LIBZED_PKG_NAME),
        &mut dep_roots,
        &mut dep_manifests,
        &mut sources,
        &mut diags,
    );
    assert!(rec.is_ok(), "record failed: {rec:?}");
    let target = vec!["libzed".to_owned(), "src".to_owned(), "fs".to_owned()];
    let fs_cap = Capability::Named("fs".to_owned());
    assert!(
        dep_manifests
            .get(&lz)
            .is_some_and(|dm| dm.granted_for_unit(&target).contains(&fs_cap))
    );

    let mut interner = Interner::new();
    let units = vec![
        mk_loaded_unit(
            0,
            &["main"],
            &pkg,
            pkg.join("main.zed"),
            "import libzed.fs as lfs;\nmain() -> int = lfs.fs_val();\n",
            false,
            &mut interner,
        ),
        mk_loaded_unit(
            1,
            &["libzed", "src", "fs"],
            &lz,
            lz.join("src/fs.zed"),
            "fs_val() -> int = 1;\n",
            true,
            &mut interner,
        ),
    ];
    let root_m = parse_manifest(FileId(0), "version = \"0.1.0\";\n").ok();
    let violations = check_external_manifest_grants(
        UnitId(0),
        root_m.as_ref(),
        &units,
        &dep_manifests,
        &interner,
    );
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].unit_path, "libzed.src.fs");
    assert_eq!(violations[0].capability, fs_cap);
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn pruning_skips_unreachable_overloads_interp_and_ufcs_without_dangling_shims() {
    use crate::pipeline::{CompileConfig, RunConfig, compile_source, run_jit};
    use crate::unit_link::link_workspace_to_source;
    use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

    let base = mk_tmp("prune_no_dangling_shims");
    let pkg = base.join("app");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(
        pkg.join("helper.zed"),
        "import libzed.num as ln;\n\
         live(v: int) -> int = ln.floor_div(v, 2) else #divByZero -> 0;\n\
         dead_ov(x: int) -> int = x + 1;\n\
         dead_ov(x: bool) -> bool = !x;\n\
         dead_ufcs(x: int) -> int = x + 9;\n\
         Utf8String(x: int) -> Utf8String = if x == 0 { \"0\" } else { \"n\" };\n\
         dead_caller(x: int) -> int = {\n\
             local _s = \"val=${x}\";\n\
             local a = if dead_ov(true) { dead_ov(x) } else { 0 };\n\
             a + x.dead_ufcs()\n\
         };\n",
    );
    let entry = pkg.join("main.zed");
    let _ = fs::write(&entry, "import helper.{live};\nmain() -> int = live(10);\n");

    let ws = load_workspace_from_file(&entry, &PackageConfig::default());
    assert!(ws.is_ok(), "load failed: {ws:?}");
    if let Ok(ws) = ws {
        assert!(!ws.has_errors(), "unexpected diags: {:?}", ws.diagnostics);
        let linked = link_workspace_to_source(&ws);
        assert!(
            !linked.contains("dead_ov"),
            "dangling overload shim in:\n{linked}"
        );
        assert!(!linked.contains("dead_ufcs"), "dangling UFCS in:\n{linked}");
        assert!(
            !linked.contains("dead_caller"),
            "unreachable decl retained:\n{linked}"
        );
        let cu = compile_source("prune_shims", &linked, CompileConfig::default());
        assert!(cu.is_ok(), "compile error: {cu:?}");
        if let Ok(cu) = cu {
            assert!(!cu.has_errors(), "compile diags: {:?}", cu.diagnostics);
            let out = run_jit(&cu, &RunConfig::default(), None);
            assert!(out.is_ok(), "jit failed: {out:?}");
            if let Ok(out) = out {
                assert_eq!(out.canonical, "int:5");
                assert_eq!(out.live_objects, 0);
            }
        }
    }
    // Also exercise zero-width boundary check on `span_in_erased`.
    let erased = vec![(10usize, 20usize), (30usize, 40usize)];
    assert!(span_in_erased(&erased, 15, 15));
    assert!(!span_in_erased(&erased, 10, 10));
    assert!(!span_in_erased(&erased, 20, 20));
    assert!(!span_in_erased(&erased, 20, 25));
    assert!(span_in_erased(&erased, 30, 35));
    let _ = fs::remove_dir_all(&base);
}
