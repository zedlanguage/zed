//! End-to-end integration tests for `R2-03` multi-unit loading, selective/aliased
//! imports, `local` visibility isolation, explicit re-exports, canonical Tarjan SCC
//! shortest cycles, manifest capability grants with verified `DiagDoc` repairs,
//! framed BLAKE3 `@hash` / `zed.pins` verification, dependency byte pinning, and
//! multi-unit JIT + stripped AOT ELF execution.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    BuildConfig, DiagFormat, GrantPolicy, PackageConfig, RunConfig, build_workspace_aot,
    compile_workspace_file, discover_package_root, load_workspace_from_file, pin_workspace,
    resolve_unit_file, run_workspace_jit, unit_path_from_file,
};
use zed_hash::{Domain, Hasher};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r2-driver-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        assert!(fs::create_dir_all(&dir).is_ok());
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.0.join(rel);
        if let Some(p) = full.parent() {
            assert!(fs::create_dir_all(p).is_ok());
        }
        assert!(fs::write(&full, content).is_ok());
        full
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn multi_unit_imports_reexports_local_isolation_jit_and_aot_build() {
    let pkg = TempPkg::new("multi-exec");
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.prel\";\n",
    );
    pkg.write("std/prel.zed", "prel_id(x: int) -> int = x;\n");
    pkg.write(
        "math/ops.zed",
        "local secret = 5;\nBASE = 10;\nadd(a: int, b: int) -> int = a + b + secret;\n",
    );
    pkg.write(
        "reexport.zed",
        "import math.ops as m;\nBASE_COPY = m.BASE;\nsum(x: int, y: int) -> int = m.add(x, y) + m.BASE;\n",
    );
    let main_file = pkg.write(
        "main.zed",
        "import reexport.{sum, BASE_COPY};\nmain() -> int = sum(10, 7) + BASE_COPY;\n",
    );

    // Path helpers.
    let root = discover_package_root(&main_file).unwrap();
    let segs = unit_path_from_file(&root, &pkg.0.join("math/ops.zed")).unwrap();
    assert_eq!(segs, vec!["math".to_owned(), "ops".to_owned()]);
    assert_eq!(resolve_unit_file(&root, &segs), pkg.0.join("math/ops.zed"));
    assert!(unit_path_from_file(&root, Path::new("/outside.zed")).is_err());

    // Compile, run natively via Cranelift JIT, and link standalone stripped AOT ELF!
    let compiled = compile_workspace_file(&main_file, PackageConfig::default()).unwrap();
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(compiled.unit_count(), 4);

    let jit = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )
    .unwrap();
    assert_eq!(jit.surface, "42");

    let bin = pkg.0.join("multi_bin");
    let built = build_workspace_aot(
        &main_file,
        PackageConfig::default(),
        &BuildConfig::new(&bin),
    )
    .unwrap();
    assert!(built.binary.size_bytes < 1_000_000);
    let out = Command::new(&bin).output().unwrap();
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "int:42");

    // Non-transitive isolation & private `local` rejection.
    let leak_pkg = TempPkg::new("privacy");
    leak_pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    leak_pkg.write("a.zed", "local hidden = 1;\npub_v = 2;\n");
    leak_pkg.write("b.zed", "import a.{pub_v};\nuse_v() -> int = pub_v;\n");
    let bad_main = leak_pkg.write(
        "main.zed",
        "import a.{hidden};\nimport b.{pub_v};\nmain() -> int = hidden + pub_v;\n",
    );
    let ws = load_workspace_from_file(&bad_main, &PackageConfig::default()).unwrap();
    assert!(ws.has_errors());
    let plain =
        zed_driver::render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    assert!(plain.contains("E_RES_PRIVATE"), "got:\n{plain}");
    assert!(plain.contains("E_RES_UNKNOWN_ITEM"), "got:\n{plain}");
}

#[test]
fn diagnostics_cover_missing_manifest_typos_shortest_cycles_and_manifest_errors() {
    // 1. Import without `zed.manifest` emits `E_UNIT_NO_MANIFEST`.
    let no_m = TempPkg::new("no-manifest");
    let orphan = no_m.write("main.zed", "import helper;\nmain() -> int = 0;\n");
    let ws_nom = load_workspace_from_file(&orphan, &PackageConfig::default()).unwrap();
    assert!(ws_nom.has_errors());
    assert!(
        ws_nom
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_UNIT_NO_MANIFEST")
    );

    // 2. Missing imported unit offers deterministic spelling repair from existing `.zed` files.
    let typo_pkg = TempPkg::new("unit-typo");
    typo_pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    typo_pkg.write("Collections.zed", "x = 1;\n");
    let typo_main = typo_pkg.write("main.zed", "import Collectons;\nmain() -> int = 0;\n");
    let ws_typo = load_workspace_from_file(&typo_main, &PackageConfig::default()).unwrap();
    assert!(ws_typo.has_errors());
    let unk = ws_typo
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_RES_UNKNOWN_UNIT")
        .unwrap();
    assert!(
        unk.repairs
            .iter()
            .any(|r| r.description.contains("Collections"))
    );

    // 3. Canonical shortest cycle across 3 units + self-import.
    let cyc_pkg = TempPkg::new("cycle");
    cyc_pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    cyc_pkg.write("a.zed", "import b;\nx = 1;\n");
    cyc_pkg.write("b.zed", "import c;\nimport a;\ny = 2;\n");
    cyc_pkg.write("c.zed", "import a;\nz = 3;\n");
    let cyc_main = cyc_pkg.write("main.zed", "import a;\nmain() -> int = 0;\n");
    let ws_cyc = load_workspace_from_file(&cyc_main, &PackageConfig::default()).unwrap();
    assert!(ws_cyc.has_errors());
    let cyc_doc = ws_cyc
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_RES_CYCLE")
        .unwrap();
    assert!(
        cyc_doc.headline.contains("a -> b -> a"),
        "got: {}",
        cyc_doc.headline
    );

    // 4. Malformed `zed.manifest` produces structured `E_MANIFEST_*` diagnostics.
    let bad_m = TempPkg::new("bad-manifest");
    let bad_manifest_src = concat!(
        "grnts = \"a: stdio;\";\nversion = 42;\nversion = \"1\";\ncprefix = \"Bad\";\n",
        "prelude = \"1bad\";\noptions = \"1bad\";\nlibraries = \"c: a = b;\";\nf(x: int) -> int = x;\n",
    );
    bad_m.write("zed.manifest", bad_manifest_src);
    let bm_main = bad_m.write("main.zed", "main() -> int = 0;\n");
    let ws_bm = load_workspace_from_file(&bm_main, &PackageConfig::default()).unwrap();
    assert!(ws_bm.has_errors());
    let bm_diags = ws_bm.diagnostics.as_slice();
    assert!(bm_diags.iter().any(|d| d.code.as_str() == "E_MANIFEST_KEY"));
    assert!(
        bm_diags
            .iter()
            .any(|d| d.code.as_str() == "E_MANIFEST_TYPE")
    );
}

#[test]
fn enforces_explicit_capability_grants_with_verified_manifest_repair_and_transitive_denial() {
    let pkg = TempPkg::new("cap-grants");
    let manifest_path = pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write("vendor/geo/zed.manifest", "version = \"0.1.0\";\n");
    pkg.write(
        "vendor/geo/clock_util.zed",
        "@capability(\"clock\")\nread_tick() -> int = 7;\n@capability(\"net\")\ndead_unused() -> int = 0;\n",
    );
    let main_file = pkg.write(
        "main.zed",
        "import vendor.geo.clock_util as cu;\nmain() -> int = cu.read_tick();\n",
    );

    // Without manifest grant: `E_CAP_UNGRANTED` emitted for `clock` (NOT for dead `net`!),
    // carrying a verified `RepairOption` targeting `zed.manifest`.
    let ws_denied = load_workspace_from_file(&main_file, &PackageConfig::default()).unwrap();
    assert!(ws_denied.has_errors());
    let cap_doc = ws_denied
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_CAP_UNGRANTED")
        .unwrap();
    assert!(cap_doc.headline.contains("clock"));
    assert!(
        cap_doc
            .notes
            .iter()
            .any(|n| n.contains("main -> vendor.geo.clock_util.read_tick"))
    );
    assert!(!cap_doc.repairs.is_empty());

    // Apply the verified repair directly to `zed.manifest` and verify compilation now succeeds!
    let m_src = fs::read_to_string(&manifest_path).unwrap();
    let m_fid = ws_denied.manifest_file_id.unwrap();
    let patched = cap_doc.repairs[0].apply(&m_src, m_fid).unwrap();
    fs::write(&manifest_path, &patched).unwrap();

    let ws_ok = load_workspace_from_file(&main_file, &PackageConfig::default()).unwrap();
    assert!(
        !ws_ok.has_errors(),
        "expected grant repair to pass, got:\n{}",
        zed_driver::render_diagnostics(
            ws_ok.diagnostics.as_slice(),
            &ws_ok.sources,
            DiagFormat::Plain
        )
    );
    let out = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )
    .unwrap();
    assert_eq!(out.surface, "7");

    // Transitive denial: root grants leaf, intermediate dependency manifest omits leaf grant!
    let chain = TempPkg::new("cap-chain");
    chain.write("zed.manifest", "grants = \"vendor.leaf.api: clock\";\n");
    chain.write("vendor/mid/zed.manifest", "version = \"0.1.0\";\n");
    chain.write("vendor/leaf/zed.manifest", "version = \"0.1.0\";\n");
    chain.write(
        "vendor/leaf/api.zed",
        "@capability(\"clock\")\ntick() -> int = 1;\n",
    );
    chain.write(
        "vendor/mid/wrap.zed",
        "import vendor.leaf.api;\ncall_it() -> int = api.tick();\n",
    );
    let c_main = chain.write(
        "main.zed",
        "import vendor.mid.wrap;\nmain() -> int = wrap.call_it();\n",
    );
    let ws_chain = load_workspace_from_file(
        &c_main,
        &PackageConfig {
            grant_policy: GrantPolicy::DependenciesOnly,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    assert!(ws_chain.has_errors());
    let deny_doc = ws_chain
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_CAP_UNGRANTED")
        .unwrap();
    assert!(deny_doc.headline.contains("intermediate manifest"));
}

#[test]
fn hash_pinning_preserves_crlf_verifies_dep_bytes_and_reports_tampering() {
    let pkg = TempPkg::new("pins-e2e");
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.prel\";\n",
    );
    pkg.write("std/prel.zed", "id(x: int) -> int = x;\n");
    pkg.write("vendor/dep/zed.manifest", "version = \"0.1.0\";\n");
    pkg.write("vendor/dep/lib.zed", "val() -> int = 42;\n");
    fs::create_dir_all(pkg.0.join("vendor/dep/empty_dir")).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink("lib.zed", pkg.0.join("vendor/dep/alias_link")).unwrap();
    // Pre-seed an unknown pin kind in `zed.pins` to verify verbatim preservation!
    let custom_digest = Hasher::hash_str(Domain::Cert, "keep-me").to_hex();
    pkg.write("zed.pins", &format!("proof {custom_digest} custom.key\n"));
    // Entry file uses CRLF line endings + comments!
    let main_file = pkg.write(
        "main.zed",
        "// keep CRLF\r\nimport vendor.dep.lib;\r\nmain() -> int = lib.val();\r\n",
    );

    // Strict verify before pinning reports missing pins.
    let ws_unpinned = load_workspace_from_file(
        &main_file,
        &PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    let unpinned_diags = ws_unpinned.diagnostics.as_slice();
    assert!(
        unpinned_diags
            .iter()
            .any(|d| d.code.as_str() == "E_PIN_MISSING")
    );

    // Pin package: writes `zed.pins` (`\n`, preserving `proof`) & splices `@hash` keeping `\r\n`!
    let rep = pin_workspace(&pkg.0, false, false).unwrap();
    assert!(rep.mismatches.is_empty());
    assert!(rep.pins_file_changed);
    assert_eq!(rep.updated_files.len(), 1);
    let main_after = fs::read_to_string(&main_file).unwrap();
    assert!(main_after.contains("@hash(\""));
    assert!(main_after.contains("\r\nimport vendor.dep.lib @hash(\""));
    assert!(main_after.ends_with("\r\n"));
    let pins_text = fs::read_to_string(pkg.0.join("zed.pins")).unwrap();
    assert!(pins_text.contains(&format!("proof {custom_digest} custom.key\n")));
    assert!(pins_text.contains("bytes "));
    assert!(pins_text.contains("prelude "));
    assert!(!pins_text.contains("\r\n"));

    // Strict verify passes cleanly now!
    let ws_ok = compile_workspace_file(
        &main_file,
        PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    assert!(
        !ws_ok.has_errors(),
        "{}",
        ws_ok.render_diagnostics(DiagFormat::Plain)
    );

    // Tamper `vendor/dep/lib.zed` comment: byte pin fails with `E_PIN_BYTES_MISMATCH`.
    pkg.write(
        "vendor/dep/lib.zed",
        "// tampered comment\nval() -> int = 42;\n",
    );
    let ws_tamper = load_workspace_from_file(&main_file, &PackageConfig::default()).unwrap();
    assert!(ws_tamper.has_errors());
    let tamper_diags = ws_tamper.diagnostics.as_slice();
    assert!(
        tamper_diags
            .iter()
            .any(|d| d.code.as_str() == "E_PIN_BYTES_MISMATCH")
    );

    // Re-pin accepts the change.
    let rep2 = pin_workspace(&main_file, false, true).unwrap();
    assert!(rep2.mismatches.is_empty());

    // Malformed `zed.pins` and malformed inline `@hash` emit structured diagnostics.
    pkg.write("zed.pins", "bad line\n");
    let ws_bad_pf = load_workspace_from_file(&main_file, &PackageConfig::default()).unwrap();
    let bad_pf_diags = ws_bad_pf.diagnostics.as_slice();
    assert!(
        bad_pf_diags
            .iter()
            .any(|d| d.code.as_str() == "E_PIN_MALFORMED")
    );
    let bad_inline = pkg.write(
        "bad_inline.zed",
        "import vendor.dep.lib @hash(\"short\");\nmain() -> int = 0;\n",
    );
    let ws_bi = load_workspace_from_file(&bad_inline, &PackageConfig::default()).unwrap();
    let bi_diags = ws_bi.diagnostics.as_slice();
    assert!(bi_diags.iter().any(|d| d.code.as_str() == "E_PIN_DIGEST"));
}

#[test]
fn covers_pin_idempotence_nested_dep_exclusion_and_missing_root_paths() {
    let base = TempPkg::new("pin-edges");
    let missing = base.0.join("does_not_exist.zed");
    assert!(pin_workspace(&missing, false, false).is_err());
    assert!(load_workspace_from_file(&missing, &PackageConfig::default()).is_err());

    assert!(discover_package_root(&base.0).is_none());
    assert!(pin_workspace(&base.0, false, false).is_err());
    let solo = base.write("solo.zed", "main() -> int = 1;\n");
    let ws_solo = load_workspace_from_file(
        &solo,
        &PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    assert!(!ws_solo.has_errors());
    assert_eq!(
        zed_driver::link_workspace_to_source(&ws_solo).trim(),
        "main() -> int = 1;"
    );

    let nested = TempPkg::new("nested-dep-bytes");
    nested.write("zed.manifest", "version = \"0.1.0\";\n");
    nested.write("a.zed", "x() -> int = 1;\n");
    nested.write("inner_sub/zed.manifest", "version = \"0.1.0\";\n");
    nested.write("inner_sub/ignored.zed", "y() -> int = 2;\n");
    let entries = zed_driver::collect_package_byte_entries(&nested.0).unwrap();
    assert!(!entries.iter().any(|e| e.rel_path.contains("ignored.zed")));

    let idem = TempPkg::new("pin-idempotent");
    idem.write("zed.manifest", "version = \"0.1.0\";\n");
    idem.write("a.zed", "x() -> int = 1;\n");
    let idem_main = idem.write("main.zed", "import a;\nmain() -> int = a.x();\n");
    assert!(
        pin_workspace(&idem_main, false, false)
            .unwrap()
            .pins_file_changed
    );
    let second = pin_workspace(&idem_main, false, false).unwrap();
    assert!(!second.pins_file_changed && second.updated_files.is_empty());
    let third = pin_workspace(&idem_main, false, true).unwrap();
    assert!(!third.pins_file_changed && third.updated_files.is_empty());

    let mut interner = zed_intern::Interner::new();
    let parsed =
        zed_syntax::parse_module(zed_span::FileId(0), "import missing_u;\n", &mut interner);
    let (unchanged, cnt) = zed_driver::splice_inline_hash_pins(
        "import missing_u;\n",
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &std::collections::BTreeMap::new(),
        false,
    );
    assert_eq!(cnt, 0);
    assert_eq!(unchanged, "import missing_u;\n");
}

#[test]
fn prelex_byte_pin_halts_tampered_dependency_before_lexing() {
    let pkg = TempPkg::new("prelex-pin-halt");
    pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write("vendor/dep/zed.manifest", "version = \"0.1.0\";\n");
    pkg.write("vendor/dep/lib.zed", "val() -> int = 11;\n");
    let main_file = pkg.write(
        "main.zed",
        "import vendor.dep.lib;\nmain() -> int = lib.val();\n",
    );
    let rep = pin_workspace(&main_file, false, false).unwrap();
    assert!(rep.mismatches.is_empty());

    // Tamper `vendor/dep/lib.zed` with unparseable lexical garbage; `zed.pins` byte
    // verification must halt before lexing/parsing `vendor.dep.lib`!
    pkg.write("vendor/dep/lib.zed", "$$$ INVALID LEXER GARBAGE \x07 @@@\n");
    let ws = load_workspace_from_file(&main_file, &PackageConfig::default()).unwrap();
    assert_eq!(ws.units.len(), 1, "tampered dep unit must not be loaded");
    assert_eq!(ws.units[0].dotted, "main");
    let codes: Vec<_> = ws
        .diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert_eq!(codes, vec!["E_PIN_BYTES_MISMATCH"]);
}
