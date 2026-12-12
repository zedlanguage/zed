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

fn attach_libzed_sibling(base: &Path) {
    let cand = std::env::var_os("ZED_LIBZED_DIR")
        .map(PathBuf::from)
        .filter(|p| p.join("zed.manifest").is_file())
        .or_else(|| {
            let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../libzed");
            root.join("zed.manifest").is_file().then_some(root)
        });
    if let Some(target) = cand {
        let _ = symlink(target, base.join(LIBZED_PKG_NAME));
    }
}

#[test]
fn canonicalizes_external_and_nested_libzed_paths() {
    let local = vec!["ds".to_owned()];
    assert_eq!(
        canonicalize_import_segs(&local, &["libzed".into(), "core".into(), "ds".into()]),
        vec!["libzed", "src", "core", "ds"]
    );
    assert_eq!(
        canonicalize_import_segs(
            &local,
            &["libzed".into(), "src".into(), "core".into(), "ds".into()]
        ),
        vec!["libzed", "src", "core", "ds"]
    );
    let inside = vec!["libzed".into(), "src".into(), "algo".into(), "graph".into()];
    assert_eq!(
        canonicalize_import_segs(&inside, &["src".into(), "core".into(), "ds".into()]),
        vec!["libzed", "src", "core", "ds"]
    );
    assert_eq!(
        canonicalize_import_segs(&local, &["span".into()]),
        vec!["span"]
    );
}

#[test]
fn enforces_discovery_traversal_and_symlink_confinement() {
    let base = mk_tmp("confine");
    let (pkg, lz, outside) = (
        base.join("app"),
        base.join("libzed"),
        base.join("outside.zed"),
    );
    let _ = fs::create_dir_all(pkg.join("sub"));
    let _ = fs::create_dir_all(lz.join("src/core"));
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(lz.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(lz.join("src/core/ok.zed"), "ok() -> int = 1;\n");
    let _ = fs::write(lz.join("src/flat.zed"), "flat() -> int = 1;\n");
    let _ = fs::write(pkg.join("local_mod.zed"), "x() -> int = 2;\n");
    let _ = fs::write(&outside, "secret() -> int = 9;\n");
    let _ = symlink(&outside, lz.join("src/core/escape.zed"));
    let _ = symlink(&outside, pkg.join("escape_local.zed"));

    let found_sib = discover_libzed_root_with_env(&pkg, None);
    assert!(found_sib.is_some());
    assert_eq!(
        discover_libzed_root_with_env(&pkg, Some(lz.as_os_str())),
        found_sib
    );
    assert!(
        discover_libzed_root_with_env(&pkg, Some(OsStr::new("/nonexistent_libzed_xyz"))).is_none()
    );
    assert!(discover_libzed_root_with_env(Path::new("/"), None).is_none());

    let s = |xs: &[&str]| xs.iter().map(|v| (*v).to_owned()).collect::<Vec<_>>();
    assert!(
        resolve_dep_unit_file_with_env(
            &pkg,
            &s(&["libzed", "src", "core", "ok"]),
            Some(lz.as_os_str())
        )
        .is_some()
    );
    assert!(
        resolve_dep_unit_file_with_env(&pkg, &s(&["libzed", "src", "flat"]), Some(lz.as_os_str()))
            .is_none()
    );
    assert!(resolve_dep_unit_file_with_env(&pkg, &s(&["local_mod"]), None).is_some());
    assert!(resolve_dep_unit_file_with_env(&pkg, &[], None).is_none());
    assert!(resolve_dep_unit_file_with_env(&pkg, &s(&["..", "outside"]), None).is_none());
    assert!(resolve_dep_unit_file_with_env(&pkg, &s(&["libzed"]), Some(lz.as_os_str())).is_none());
    assert!(
        resolve_dep_unit_file_with_env(
            &pkg,
            &s(&["libzed", "src", "core", "escape"]),
            Some(lz.as_os_str())
        )
        .is_none()
    );
    assert!(resolve_dep_unit_file_with_env(&pkg, &s(&["escape_local"]), None).is_none());

    assert!(
        expected_dep_display(&pkg, &s(&["libzed", "src", "core", "missing"]))
            .ends_with("src/core/missing.zed")
    );
    assert!(expected_dep_display(&pkg, &s(&["libzed", "src", "ds"])).contains("domain-qualified"));
    assert!(expected_dep_display(&pkg, &s(&["missing"])).ends_with("missing.zed"));
    let parsed = parse_manifest(FileId(0), "grants = \"src.sys.fs: fs;\";\n").ok();
    assert!(parsed.is_some());
    if let Some(m) = parsed {
        let prefixed = prefix_external_manifest(LIBZED_PKG_NAME, m);
        assert_eq!(
            prefixed.grants[0].target,
            vec!["libzed", "src", "sys", "fs"]
        );
        let twice = prefix_external_manifest(LIBZED_PKG_NAME, prefixed);
        assert_eq!(twice.grants[0].target, vec!["libzed", "src", "sys", "fs"]);
    }
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn prunes_unreachable_non_entry_libzed_decls_and_enforces_external_grants() {
    use crate::unit_link::link_workspace_to_source;
    use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

    let base = mk_tmp("prune_grant");
    attach_libzed_sibling(&base);
    let pkg = base.join("app");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let entry = pkg.join("main.zed");
    let _ = fs::write(
        &entry,
        "import libzed.algo.graph as lg;\nmain() -> int = lg.digraph_node_count(lg.digraph_empty(3));\n",
    );
    let ws = load_workspace_from_file(&entry, &PackageConfig::default());
    assert!(ws.is_ok(), "load failed: {ws:?}");
    if let Ok(ws) = ws {
        assert!(!ws.has_errors(), "unexpected diags: {:?}", ws.diagnostics);
        let linked = link_workspace_to_source(&ws);
        assert!(
            !linked.contains("bourdoncle_wto("),
            "unreachable libzed.algo.graph::bourdoncle_wto was not pruned"
        );
        assert!(
            !linked.contains("radix_sort_pairs("),
            "unreachable libzed.core.ds::radix_sort_pairs was not pruned"
        );
    }

    // External capability-bearing `libzed.sys.fs` must fail closed under zero grants.
    let bad_entry = pkg.join("bad_fs.zed");
    let _ = fs::write(
        &bad_entry,
        "import libzed.sys.fs as lfs;\nmain() -> int = lfs.stage_len(lfs.stage_new());\n",
    );
    let bad_ws = load_workspace_from_file(&bad_entry, &PackageConfig::default());
    assert!(bad_ws.is_ok());
    if let Ok(bad_ws) = bad_ws {
        assert!(
            bad_ws.has_errors(),
            "expected grant violation for ungranted libzed.src.sys.fs"
        );
    }
    // Stale flat `libzed.ds` must fail closed with a clear domain-qualified diagnostic.
    let stale_entry = pkg.join("stale_flat.zed");
    let _ = fs::write(
        &stale_entry,
        "import libzed.ds as lds;\nmain() -> int = lds.uf_new(2).parent.len;\n",
    );
    let stale_ws = load_workspace_from_file(&stale_entry, &PackageConfig::default());
    assert!(stale_ws.is_ok());
    if let Ok(stale_ws) = stale_ws {
        assert!(stale_ws.has_errors(), "flat libzed.ds must fail closed");
        let msg = format!("{:?}", stale_ws.diagnostics);
        assert!(msg.contains("domain-qualified"), "missing flat hint: {msg}");
    }
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn covers_pruning_edges_punning_overloads_and_empty_erased_paths() {
    use crate::unit_link::link_workspace_to_source;
    use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

    let base = mk_tmp("edges");
    attach_libzed_sibling(&base);
    let pkg = base.join("app");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    // Exercise record field punning, call arg punning, overloads, UFCS, struct import, and empty erase.
    let _ = fs::write(
        pkg.join("helper.zed"),
        "import libzed.math.num as ln;\n\
         struct Pair { a: int, b: int }\n\
         bump(x: int) -> int = x + 1;\n\
         bump(x: bool) -> bool = !x;\n\
         struct Boxed { import Pair }\n\
         take_pair(a: int, b: int) -> int = a + b;\n\
         use_all(v: int) -> int = {\n\
             a = ln.floor_div(v, 2) else #divByZero -> 0;\n\
             b = a.bump();\n\
             r = ({ a, b });\n\
             take_pair(a:, b:) + r.a + r.b\n\
         };\n",
    );
    let entry = pkg.join("main.zed");
    let _ = fs::write(
        &entry,
        "import helper.{Boxed, Pair, bump, use_all};\n\
         main() -> int = {\n\
             x = use_all(10);\n\
             _p = Pair(a: x, b: 1);\n\
             _bx = Boxed(a: x, b: 2);\n\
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

fn setup_in_tree_libzed_fs(base: &Path) -> (PathBuf, PathBuf) {
    let (pkg, lz) = (base.join("app"), base.join("app").join("libzed"));
    let _ = fs::create_dir_all(lz.join("src/sys"));
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(
        lz.join("zed.manifest"),
        "version = \"0.1.0\";\ngrants = \"src.sys.fs: fs;\";\n",
    );
    let _ = fs::write(lz.join("src/sys/fs.zed"), "fs_val() -> int = 1;\n");
    (pkg, lz)
}

#[test]
fn enforces_in_tree_libzed_capability_grants_under_root_pkg() {
    use zed_diag::DiagBag;
    use zed_resolve::Capability;
    use zed_span::SourceMap;

    use crate::workspace_fs::record_dependency_package_with_ext;

    let base = mk_tmp("in_tree_libzed");
    let (pkg, lz) = setup_in_tree_libzed_fs(&base);

    assert_eq!(
        discover_libzed_root_with_env(&pkg, None),
        fs::canonicalize(&lz).ok()
    );
    let target = ["libzed", "src", "sys", "fs"].map(str::to_owned).to_vec();
    let resolved_fs = resolve_dep_unit_file_with_env(&pkg, &target, None);
    assert_eq!(
        resolved_fs,
        fs::canonicalize(lz.join("src/sys/fs.zed")).ok()
    );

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
    let fs_cap = Capability::Named("fs".to_owned());
    assert!(
        dep_manifests
            .get(&lz)
            .is_some_and(|dm| dm.granted_for_unit(&target).contains(&fs_cap))
    );

    let mut interner = Interner::new();
    let main_src = "import libzed.sys.fs as lfs;\nmain() -> int = lfs.fs_val();\n";
    let fs_src = "fs_val() -> int = 1;\n";
    let units = vec![
        mk_loaded_unit(
            0,
            &["main"],
            &pkg,
            pkg.join("main.zed"),
            main_src,
            false,
            &mut interner,
        ),
        mk_loaded_unit(
            1,
            &["libzed", "src", "sys", "fs"],
            &lz,
            lz.join("src/sys/fs.zed"),
            fs_src,
            true,
            &mut interner,
        ),
    ];
    let root_m = parse_manifest(FileId(0), "version = \"0.1.0\";\n").ok();
    let v = check_external_manifest_grants(
        UnitId(0),
        root_m.as_ref(),
        &units,
        &dep_manifests,
        &interner,
    );
    assert_eq!(
        (v.len(), v[0].unit_path.as_str(), &v[0].capability),
        (1, "libzed.src.sys.fs", &fs_cap)
    );
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn pruning_skips_unreachable_overloads_interp_and_ufcs_without_dangling_shims() {
    use crate::pipeline::{CompileConfig, RunConfig, compile_source_with_mode, run_jit};
    use crate::unit_link::link_workspace_to_source;
    use crate::workspace_loader::{PackageConfig, load_workspace_from_file};

    let base = mk_tmp("prune_no_dangling_shims");
    attach_libzed_sibling(&base);
    let pkg = base.join("app");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(
        pkg.join("helper.zed"),
        "import libzed.math.num as ln;\n\
         live(v: int) -> int = ln.floor_div(v, 2) else #divByZero -> 0;\n\
         dead_ov(x: int) -> int = x + 1;\n\
         dead_ov(x: bool) -> bool = !x;\n\
         dead_ufcs(x: int) -> int = x + 9;\n\
         Utf8String(x: int) -> Utf8String = if x == 0 { \"0\" } else { \"n\" };\n\
         dead_caller(x: int) -> int = {\n\
             _s = \"val=${x}\";\n\
             a = if dead_ov(true) { dead_ov(x) } else { 0 };\n\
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
        let cu = compile_source_with_mode(
            "prune_shims",
            &linked,
            CompileConfig::default(),
            ws.syntax_mode,
        );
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

    // Cover `workspace_fs` `libzed` compat parsing fallback and block-local `Stmt::Decl` stripping.
    let mut interner = Interner::new();
    let leg = crate::workspace_fs::parse_unit_with_libzed_compat(
        FileId(0),
        "f() -> int = { local x = 1; x };\n",
        zed_syntax::SyntaxMode::Legacy,
        true,
        &mut interner,
    );
    assert!(leg.errors.is_empty());
    assert_eq!(leg.arena.syntax_mode(), zed_syntax::SyntaxMode::Legacy);
    let bad_both = crate::workspace_fs::parse_unit_with_libzed_compat(
        FileId(0),
        "f() = @@@;\n",
        zed_syntax::SyntaxMode::Legacy,
        true,
        &mut interner,
    );
    assert!(!bad_both.errors.is_empty());
    let src_decl = "f() -> int = { @pure local g(x: int) -> int = x; local y = g(1); y + 0 };\n";
    let p_decl = zed_syntax::parse_module_with_mode(
        FileId(0),
        src_decl,
        &mut interner,
        zed_syntax::SyntaxMode::Legacy,
    );
    let mut edits = Vec::new();
    crate::workspace_fs::collect_legacy_block_local_strip_edits(
        src_decl,
        &p_decl.arena,
        &mut edits,
    );
    assert!(edits.len() >= 2);
    let stripped = crate::workspace_fs::apply_non_overlapping_edits(src_decl, edits);
    assert!(!stripped.contains("local "));
    let src_loop = "f() -> int = { a, b = (1, 2); _ = a; c = loop i { while i < 3; initial s, t = (0, 0); local k = i; s' = s + k; t' = t + 1; }.s; }.c;\n";
    let p_loop = zed_syntax::parse_module_with_mode(
        FileId(0),
        src_loop,
        &mut interner,
        zed_syntax::SyntaxMode::Legacy,
    );
    let mut loop_edits = Vec::new();
    crate::workspace_fs::collect_legacy_block_local_strip_edits(
        src_loop,
        &p_loop.arena,
        &mut loop_edits,
    );
    let rewritten = crate::workspace_fs::apply_non_overlapping_edits(src_loop, loop_edits);
    assert!(rewritten.contains(".a, .b =") && rewritten.contains("initial .s, .t ="));
    assert!(rewritten.contains("s' = s + k;") && !rewritten.contains("local k"));
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn external_manifest_grants_canonicalize_capability_aliases() {
    let mut interner = Interner::new();
    let app_root = PathBuf::from("/tmp/zed_canon_app");
    let lz_root = PathBuf::from("/tmp/zed_canon_lz");
    let app_src = "import libzed.sys.helper.{tag};\nmain() -> int = tag();\n";
    let lz_src = "tag() -> int = 1;\n";
    let p_app = zed_syntax::parse_module(FileId(0), app_src, &mut interner);
    let p_lz = zed_syntax::parse_module(FileId(1), lz_src, &mut interner);
    let units = vec![
        LoadedUnit {
            id: UnitId(0),
            path: vec!["main".to_owned()],
            dotted: "main".to_owned(),
            file_id: FileId(0),
            disk_path: app_root.join("main.zed"),
            package_root: app_root,
            source: app_src.to_owned(),
            parsed: p_app,
            export_address: zed_hash::Digest::ZERO,
            is_dependency: false,
            is_prelude: false,
        },
        LoadedUnit {
            id: UnitId(1),
            path: vec![
                "libzed".to_owned(),
                "src".to_owned(),
                "sys".to_owned(),
                "helper".to_owned(),
            ],
            dotted: "libzed.src.sys.helper".to_owned(),
            file_id: FileId(1),
            disk_path: lz_root.join("src/sys/helper.zed"),
            package_root: lz_root.clone(),
            source: lz_src.to_owned(),
            parsed: p_lz,
            export_address: zed_hash::Digest::ZERO,
            is_dependency: true,
            is_prelude: false,
        },
    ];
    let dep_m = prefix_external_manifest(
        LIBZED_PKG_NAME,
        parse_manifest(FileId(2), "grants = \"src.sys.helper: fs, clock;\";\n").unwrap_or_default(),
    );
    let mut dep_manifests = BTreeMap::new();
    dep_manifests.insert(lz_root, dep_m);

    let root_ok = parse_manifest(
        FileId(3),
        "grants = \"libzed.src.sys.helper: port(Files), port(Clock);\";\n",
    )
    .unwrap_or_default();
    assert!(
        check_external_manifest_grants(
            UnitId(0),
            Some(&root_ok),
            &units,
            &dep_manifests,
            &interner
        )
        .is_empty(),
        "canonical port(Files)/port(Clock) grants must satisfy external fs/clock"
    );

    let root_missing = parse_manifest(
        FileId(4),
        "grants = \"libzed.src.sys.helper: port(Files);\";\n",
    )
    .unwrap_or_default();
    let viols = check_external_manifest_grants(
        UnitId(0),
        Some(&root_missing),
        &units,
        &dep_manifests,
        &interner,
    );
    assert_eq!(viols.len(), 1);
    assert_eq!(viols[0].capability.to_string(), "clock");
}
