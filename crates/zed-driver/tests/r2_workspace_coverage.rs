//! Targeted integration tests covering all `R2-03` multi-unit workspace,
//! linker, diagnostic, filesystem, and pinning code paths in `zed-driver`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    DiagFormat, GrantPolicy, PackageConfig, RunConfig, compile_workspace_file,
    compute_package_bytes_digest, link_workspace_to_source, load_workspace_from_file,
    pin_workspace, run_workspace_jit, splice_inline_hash_pins, unit_path_from_file,
};
use zed_hash::{Domain, Hasher};

static COV_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct CovPkg(PathBuf);

impl CovPkg {
    fn new(tag: &str) -> Self {
        let seq = COV_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r2-cov-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        assert!(fs::create_dir_all(&dir).is_ok());
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            assert!(fs::create_dir_all(parent).is_ok());
        }
        assert!(fs::write(&full, content).is_ok());
        full
    }
}

impl Drop for CovPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn unit_linker_rewrites_structs_types_patterns_overloads_and_fast_path() {
    // 1. Single-file fast path (no manifest, no imports, !verify_pins).
    let single = CovPkg::new("single-fast");
    let single_file = single.write("alone.zed", "main() -> int = 19;\n");
    let cw_single = compile_workspace_file(&single_file, PackageConfig::default()).unwrap();
    assert!(!cw_single.has_errors());
    assert!(cw_single.workspace.is_none());
    assert_eq!(cw_single.unit_count(), 1);
    assert!(cw_single.render_diagnostics(DiagFormat::Plain).is_empty());

    // Fast path compile error exercises `CompiledWorkspace::require_compiled` Err + compiled render.
    let single_bad = single.write("bad.zed", "main() -> int = \"not_int\";\n");
    let cw_bad = compile_workspace_file(&single_bad, PackageConfig::default()).unwrap();
    assert!(cw_bad.has_errors());
    assert!(cw_bad.require_compiled().is_err());
    assert!(!cw_bad.render_diagnostics(DiagFormat::Plain).is_empty());

    // 2. Multi-unit workspace linking with structs, type aliases, patterns,
    //    local helpers, signatures, overloaded functions, qualified fields & calls,
    //    and selective imports.
    let pkg = CovPkg::new("rich-link");
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.prel\";\n",
    );
    pkg.write("std/prel.zed", "prel_helper(x: int) -> int = x;\n");
    pkg.write(
        "geo/types.zed",
        r#"
local a = 2;
local bump(n: int) -> int = n + a;
OFFSET = 3;
type MyInt = int;
type Boxed(T) = T;
struct Pair { a: MyInt, b: Boxed(int) }
@inline
calc: int -> int;
calc(x: int) -> int = bump(x);
over(x: int) -> int = x + 1;
over(x: int, y: int) -> int = x + y;
_ = 0;
"#,
    );
    let main_file = pkg.write(
        "main.zed",
        r#"
import geo.types as gt;
import geo.types.{Pair, MyInt, Boxed, calc, over};
sum_pair(p: Pair) -> MyInt = match p {
    Pair(a: x, b: y) -> x + y
};
main() -> Boxed(int) = {
    p = Pair(a: calc(4), b: gt.OFFSET);
    sum_pair(p) + over(1) + over(2, 3) + gt.calc(1)
};
"#,
    );

    let ws = load_workspace_from_file(&main_file, &PackageConfig::default()).unwrap();
    assert!(
        !ws.has_errors(),
        "unexpected workspace errors: {}",
        zed_driver::render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    assert!(linked.contains("struct __zed_u"));
    assert!(linked.contains("type __zed_u"));
    assert!(linked.contains("__zed_u2_pub_Pair(a: x, b: y)"));
    assert!(linked.contains("__zed_u2_pub_Boxed(int)"));
    assert!(linked.contains("__zed_u2_pub_over(1)"));
    assert!(linked.contains("__zed_u2_pub_over(2, 3)"));
    assert!(linked.contains("__zed_u2_pub_calc(1)"));
    assert!(linked.contains("__zed_u2_pub_OFFSET"));

    // 2b. Executable multi-unit workspace with type alias, local helpers, signature,
    //     overloaded functions, qualified fields & calls, and selective imports.
    let exec_pkg = CovPkg::new("rich-exec");
    exec_pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    exec_pkg.write("empty_glue.zed", "import geo.ops;\n");
    exec_pkg.write(
        "geo/ops.zed",
        r#"
local bias = 2;
local bump(n: int) -> int = n + bias;
OFFSET = 3;
type MyInt = int;
calc: int -> int;
calc(x: int) -> int = bump(x);
over(x: int) -> int = x + 1;
over(x: int, y: int) -> int = x + y;
"#,
    );
    let exec_main = exec_pkg.write(
        "main.zed",
        r#"
import empty_glue;
import geo.ops as gt;
import geo.ops.{MyInt, calc, over};
main() -> MyInt = calc(4) + gt.OFFSET + over(1) + over(2, 3) + gt.calc(1);
"#,
    );
    let cw = compile_workspace_file(&exec_main, PackageConfig::default()).unwrap();
    assert!(
        !cw.has_errors(),
        "{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(cw.unit_count(), 3);
    let out = run_workspace_jit(
        &exec_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )
    .unwrap();
    // calc(4) = 6, gt.OFFSET = 3, over(1) = 2, over(2,3) = 5, gt.calc(1) = 3 -> 19
    assert_eq!(out.surface, "19");

    // 2c. Multi-unit workspace that passes resolution/grants/pins but fails type-checking
    //     exercises `CompiledWorkspace::render_diagnostics` via `self.compiled` + UFCS/tuple linking.
    let bad_ty_pkg = CovPkg::new("multi-type-err");
    bad_ty_pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    bad_ty_pkg.write("helper.zed", "inc(x: int) -> int = x + 1;\n");
    let bad_ty_main = bad_ty_pkg.write(
        "main.zed",
        "import helper.{inc};\nf(p: (int, int)) -> int = 1.inc();\nmain() -> int = \"wrong\";\n",
    );
    let cw_ty_err = compile_workspace_file(&bad_ty_main, PackageConfig::default()).unwrap();
    assert!(cw_ty_err.has_errors());
    assert!(cw_ty_err.compiled.is_some());
    assert!(!cw_ty_err.render_diagnostics(DiagFormat::Plain).is_empty());

    // 3. Workspace with errors (self-import cycle) returns early in `compile_workspace_file`
    //    and `link_workspace_to_source` falls back cleanly when `resolved` is `None`.
    let self_cyc = CovPkg::new("self-cyc");
    self_cyc.write("zed.manifest", "version = \"0.1.0\";\n");
    let loop_file = self_cyc.write("loop_u.zed", "import loop_u;\nmain() -> int = 0;\n");
    let cw_err = compile_workspace_file(&loop_file, PackageConfig::default()).unwrap();
    assert!(cw_err.has_errors());
    assert!(cw_err.compiled.is_none());
    assert!(cw_err.require_compiled().is_err());
    let rendered = cw_err.render_diagnostics(DiagFormat::Plain);
    assert!(rendered.contains("E_RES_CYCLE") && rendered.contains("imports itself"));
    let ws_cyc = cw_err.workspace.as_ref().unwrap();
    assert!(ws_cyc.resolved.is_none());
    let fallback_src = link_workspace_to_source(ws_cyc);
    assert!(fallback_src.contains("import loop_u"));
}

#[test]
fn covers_workspace_fs_edge_cases_manifest_repairs_and_dep_manifest_errors() {
    // 1. `unit_path_from_file` error cases: outside root, empty rel path, invalid segment.
    let pkg = CovPkg::new("fs-edges");
    let root = pkg.0.clone();
    assert!(unit_path_from_file(&root, PathBuf::from("/outside/a.zed").as_path()).is_err());
    assert!(unit_path_from_file(&root, &root).is_err());
    assert!(unit_path_from_file(&root, &root.join("1bad.zed")).is_err());

    // 2. Malformed manifest with invalid grant + nested unit discovery, plus separate syntax error manifest.
    let bad = CovPkg::new("bad-grant-m");
    bad.write("zed.manifest", "grants = \"no_colon_here\";\n");
    bad.write("sub/deep/Helper.zed", "x = 1;\n");
    let bad_main = bad.write("main.zed", "import sub.deep.Helpr;\nmain() -> int = 0;\n");
    let ws_bad = load_workspace_from_file(&bad_main, &PackageConfig::default()).unwrap();
    assert!(ws_bad.has_errors());
    let codes: Vec<&str> = ws_bad
        .diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&"E_MANIFEST_GRANTS"));
    assert!(codes.contains(&"E_RES_UNKNOWN_UNIT"));

    let syn_m = CovPkg::new("bad-syntax-m");
    syn_m.write("zed.manifest", "= ;\n");
    let syn_m_main = syn_m.write("main.zed", "main() -> int = 0;\n");
    let ws_syn_m = load_workspace_from_file(&syn_m_main, &PackageConfig::default()).unwrap();
    assert!(
        ws_syn_m
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_MANIFEST_SYNTAX")
    );

    // 3. Malformed dependency manifest triggers `record_dependency_package` error path.
    let dep_bad = CovPkg::new("dep-bad-m");
    dep_bad.write("zed.manifest", "version = \"0.1.0\";\n");
    dep_bad.write("vendor/broken/zed.manifest", "bogus_key = \"x\";\n");
    dep_bad.write("vendor/broken/api.zed", "v() -> int = 1;\n");
    let dep_main = dep_bad.write(
        "main.zed",
        "import vendor.broken.api;\nmain() -> int = api.v();\n",
    );
    let ws_dep_bad = load_workspace_from_file(&dep_main, &PackageConfig::default()).unwrap();
    assert!(
        ws_dep_bad
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_MANIFEST_KEY")
    );

    // 4. Grant repair replacing an EXISTING `grants = "...";` key, plus manifest without trailing '\n',
    //    plus `GrantPolicy::AllUnits` checking entry unit itself.
    let rep = CovPkg::new("grant-replace");
    let m_path = rep.write("zed.manifest", "grants = \"other: stdio\";\n");
    rep.write("vendor/io/zed.manifest", "version = \"0.1.0\";\n");
    rep.write(
        "vendor/io/u.zed",
        "@capability(\"clock\")\ntick() -> int = 1;\n",
    );
    let r_main = rep.write(
        "main.zed",
        "import vendor.io.u;\nmain() -> int = u.tick();\n",
    );
    let ws_rep = load_workspace_from_file(&r_main, &PackageConfig::default()).unwrap();
    let cap_doc = ws_rep
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_CAP_UNGRANTED")
        .unwrap();
    let m_src = fs::read_to_string(&m_path).unwrap();
    let patched = cap_doc.repairs[0]
        .apply(&m_src, ws_rep.manifest_file_id.unwrap())
        .unwrap();
    assert!(patched.contains("other: stdio") && patched.contains("vendor.io.u: clock"));

    // Manifest without trailing newline + `GrantPolicy::AllUnits` on entry unit.
    let no_nl = CovPkg::new("no-newline");
    let m2_path = no_nl.write("zed.manifest", "version = \"0.1.0\";");
    let nl_main = no_nl.write("main.zed", "@capability(\"clock\")\nmain() -> int = 1;\n");
    let ws_nl = load_workspace_from_file(
        &nl_main,
        &PackageConfig {
            grant_policy: GrantPolicy::AllNonPrelude,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    let nl_doc = ws_nl
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_CAP_UNGRANTED")
        .unwrap();
    let m2_src = fs::read_to_string(&m2_path).unwrap();
    let m2_patched = nl_doc.repairs[0]
        .apply(&m2_src, ws_nl.manifest_file_id.unwrap())
        .unwrap();
    assert!(
        m2_patched.contains("\ngrants = \"main: clock;\";\n"),
        "got: {m2_patched}"
    );

    // 5. Loaded unit with syntax error exercises `syntax_errors_to_docs` in `register_and_load_unit`.
    let syn_err = CovPkg::new("syn-err");
    syn_err.write("zed.manifest", "version = \"0.1.0\";\n");
    let se_main = syn_err.write("main.zed", "main( -> int = ;\n");
    let ws_se = load_workspace_from_file(&se_main, &PackageConfig::default()).unwrap();
    assert!(ws_se.has_errors());
}

#[test]
fn covers_pin_workflow_directory_modes_strict_missing_stale_prelude_and_malformed_pins() {
    // 1. Directory with NO `.zed` files -> Err; file without `zed.manifest` -> Err.
    let empty_dir = CovPkg::new("empty-pin-dir");
    empty_dir.write("zed.manifest", "version = \"0.1.0\";\n");
    assert!(pin_workspace(&empty_dir.0, false, false).is_err());

    let no_manifest = CovPkg::new("no-m-pin");
    let orphan = no_manifest.write("alone.zed", "main() -> int = 1;\n");
    assert!(pin_workspace(&orphan, false, false).is_err());

    // 2. Directory without `main.zed` + nested sub-package skipped by `find_first_root_zed_file`.
    let dir_nomain = CovPkg::new("dir-nomain");
    dir_nomain.write("zed.manifest", "version = \"0.1.0\";\n");
    dir_nomain.write("vendor/sub/zed.manifest", "version = \"0.1.0\";\n");
    dir_nomain.write("vendor/sub/lib.zed", "x() -> int = 1;\n");
    dir_nomain.write(
        "src/app.zed",
        "import vendor.sub.lib;\nmain() -> int = lib.x();\n",
    );
    let rep_dir = pin_workspace(&dir_nomain.0, false, false).unwrap();
    assert!(rep_dir.pins_file_changed);
    assert!(rep_dir.mismatches.is_empty());

    // Pinning via directory when `main.zed` IS present.
    let dir_main = CovPkg::new("dir-with-main");
    dir_main.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.p1\";\n",
    );
    dir_main.write("std/p1.zed", "p() -> int = 1;\n");
    dir_main.write("vendor/d/zed.manifest", "version = \"0.1.0\";\n");
    dir_main.write("vendor/d/api.zed", "v() -> int = 2;\n");
    let dm_main = dir_main.write(
        "main.zed",
        "import vendor.d.api;\nmain() -> int = api.v();\n",
    );

    // Strict check BEFORE `zed.pins` exists hits `record_missing_lockfile_pins` + inline missing.
    let pre_chk = pin_workspace(&dir_main.0, true, false).unwrap();
    assert!(!pre_chk.mismatches.is_empty());
    let ws_strict_missing = load_workspace_from_file(
        &dm_main,
        &PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    assert!(
        ws_strict_missing
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_PIN_MISSING")
    );

    // Write valid `zed.pins` + inline `@hash`.
    let pinned = pin_workspace(&dir_main.0, false, false).unwrap();
    assert!(pinned.pins_file_changed);
    assert!(pinned.mismatches.is_empty());

    // Partial `zed.pins` (missing `bytes`, `prelude`, `unit`) under `verify_pins: true` hits
    // every branch of `check_missing_strict_entries`.
    let dummy_hex = Hasher::hash_str(Domain::Module, "keep").to_hex();
    dir_main.write("zed.pins", &format!("proof {dummy_hex} custom.key\n"));
    let ws_partial = load_workspace_from_file(
        &dm_main,
        &PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    assert!(ws_partial.pin_mismatches.len() >= 3);

    // Re-pin cleanly, then mutate prelude unit to hit `PinKind::Prelude` mismatch,
    // and verify `pin_workspace(..., false, false)` refuses overwrite without `--repin`.
    let _ = pin_workspace(&dir_main.0, false, true).unwrap();
    dir_main.write("std/p1.zed", "p() -> int = 99;\n");
    let refused = pin_workspace(&dir_main.0, false, false).unwrap();
    assert!(!refused.mismatches.is_empty());
    assert!(!refused.pins_file_changed);

    // Switch manifest prelude from `std.p1` to `std.p2` and `--repin`: stale `prelude std.p1` dropped!
    dir_main.write("std/p2.zed", "p2() -> int = 2;\n");
    dir_main.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.p2\";\n",
    );
    let repinned = pin_workspace(&dir_main.0, false, true).unwrap();
    assert!(repinned.mismatches.is_empty());
    let pins_after = fs::read_to_string(dir_main.0.join("zed.pins")).unwrap();
    assert!(!pins_after.contains("prelude ") || pins_after.contains("std.p2"));
    assert!(!pins_after.contains("std.p1\n"));

    // 3. Malformed inline `@hash("NOT-HEX")` -> `E_PIN_DIGEST`, and stale inline `@hash` ->
    //    `E_PIN_MISMATCH` with verified inline repair, plus `--repin` rewrites stale inline `@hash`.
    let inline_pkg = CovPkg::new("inline-pin-errs");
    inline_pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    inline_pkg.write("m.zed", "x() -> int = 1;\n");
    let bad_inline_main = inline_pkg.write(
        "main.zed",
        "import m @hash(\"NOT_VALID_HEX\");\nmain() -> int = m.x();\n",
    );
    let ws_bad_inline =
        load_workspace_from_file(&bad_inline_main, &PackageConfig::default()).unwrap();
    assert!(
        ws_bad_inline
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_PIN_DIGEST")
    );

    let wrong_hex = Hasher::hash_str(Domain::Module, "wrong").to_hex();
    let stale_inline = inline_pkg.write(
        "main.zed",
        &format!("import m @hash(\"{wrong_hex}\");\nmain() -> int = m.x();\n"),
    );
    let ws_stale_inline =
        load_workspace_from_file(&stale_inline, &PackageConfig::default()).unwrap();
    let mm_doc = ws_stale_inline
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_PIN_MISMATCH")
        .unwrap();
    assert!(!mm_doc.repairs.is_empty());

    // `--repin` overwrites the stale inline `@hash` cleanly.
    let rep_fixed = pin_workspace(&stale_inline, false, true).unwrap();
    assert!(rep_fixed.mismatches.is_empty());
    assert!(!rep_fixed.updated_files.is_empty());

    // Malformed `zed.pins` with malformed line, invalid digest, AND duplicate entry ->
    // `pin_workspace` returns Err and `load_workspace_from_file` emits all 3 `E_PIN_*` codes.
    let good_hex = Hasher::hash_str(Domain::Module, "dup").to_hex();
    inline_pkg.write(
        "zed.pins",
        &format!("bad_line\nunit BADHEX m\nunit {good_hex} m\nunit {good_hex} m\n"),
    );
    assert!(pin_workspace(&stale_inline, false, false).is_err());
    let ws_bad_pins = load_workspace_from_file(&stale_inline, &PackageConfig::default()).unwrap();
    let pin_codes: Vec<&str> = ws_bad_pins
        .diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(pin_codes.contains(&"E_PIN_MALFORMED"));
    assert!(pin_codes.contains(&"E_PIN_DIGEST"));
    assert!(pin_codes.contains(&"E_PIN_DUPLICATE"));

    // Integration-level coverage of `pin_ops` I/O and splice error/fallback paths.
    assert!(compute_package_bytes_digest(Path::new("/nonexistent_zed_pkg_xyz")).is_err());
    assert!(fs::write(inline_pkg.0.join("zed.pins"), [0xFFu8, 0xFEu8]).is_ok());
    assert!(load_workspace_from_file(&stale_inline, &PackageConfig::default()).is_err());

    let mut interner = zed_intern::Interner::new();
    let hashes = BTreeMap::from([("a".to_owned(), Hasher::hash_str(Domain::Module, "a"))]);
    let p_a = zed_syntax::parse_module(zed_span::FileId(0), "import a;\n", &mut interner);
    for src in ["imp", "import a  "] {
        let (o, c) =
            splice_inline_hash_pins(src, &p_a.arena, &p_a.top_decls, &interner, &hashes, false);
        assert_eq!((o.as_str(), c), (src, 0));
    }
    let bad_s = "import a @hash(\"BAD\");\n";
    let p_b = zed_syntax::parse_module(zed_span::FileId(1), bad_s, &mut interner);
    let no_at = " ".repeat(24);
    for (src, want) in [(&no_at as &str, 0usize), (bad_s, 1)] {
        assert_eq!(
            splice_inline_hash_pins(src, &p_b.arena, &p_b.top_decls, &interner, &hashes, true).1,
            want
        );
    }
}
