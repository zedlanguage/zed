//! End-to-end soundness regression tests for `R2-03` in `zed-driver`:
//! - Same-package sibling grants & diamond import bypass blocking
//! - Multi-unit UFCS, infix call, prelude unit, and nested block-scoped import linking + JIT
//! - `pin_workspace` failure on corrupt `@hash` & broken workspaces
//! - Stale `unit`/`bytes` pin pruning on re-pin while preserving `file`/`unknown` pins
//! - Cyclic directory symlink safety in unit discovery & entry lookup

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    BuildConfig, DiagFormat, PackageConfig, RunConfig, build_workspace_aot, compile_workspace_file,
    link_workspace_to_source, load_workspace_from_file, pin_workspace, run_workspace_jit,
};
use zed_hash::{Domain, Hasher};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct RegPkg(PathBuf);

impl RegPkg {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r2-reg-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        assert!(fs::create_dir_all(&dir).is_ok());
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            assert!(fs::create_dir_all(parent).is_ok());
        }
        assert!(fs::write(&p, content).is_ok());
        p
    }
}

impl Drop for RegPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_pkg_ok(main_file: &Path) {
    let compiled = compile_workspace_file(main_file, PackageConfig::default());
    assert!(compiled.is_ok(), "compile failed: {compiled:?}");
    if let Ok(ws) = compiled {
        assert!(
            !ws.has_errors(),
            "unexpected errors:\n{}",
            ws.render_diagnostics(DiagFormat::Plain)
        );
    }
}

#[test]
fn grants_same_package_siblings_pass_and_diamond_bypass_is_blocked_e2e() {
    // 1. Same-package sibling (`vendor.geo.api` -> `vendor.geo.helper`) under `vendor/geo/zed.manifest`
    //    with empty grants in `vendor/geo` and `grants = "vendor.geo: clock;"` in root -> PASSES!
    let sib = RegPkg::new("sib-grant");
    sib.write(
        "zed.manifest",
        "version = \"0.1.0\";\ngrants = \"vendor.geo: clock;\";\n",
    );
    sib.write("vendor/geo/zed.manifest", "version = \"0.1.0\";\n");
    sib.write(
        "vendor/geo/helper.zed",
        "@capability(\"clock\")\ntick() -> int = 10;\n",
    );
    sib.write(
        "vendor/geo/api.zed",
        "import vendor.geo.helper;\nread_ts() -> int = helper.tick() + 5;\n",
    );
    let sib_main = sib.write(
        "main.zed",
        "import vendor.geo.api;\nmain() -> int = api.read_ts();\n",
    );
    check_pkg_ok(&sib_main);
    let out = run_workspace_jit(
        &sib_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )
    .unwrap();
    assert_eq!(out.surface.trim(), "15");

    // 2. Diamond import bypass: `dep_a` grants `dep_c: clock;`, `dep_b` denies it.
    //    `main` imports `dep_a` first then `dep_b`, and calls `dep_b.run() -> dep_c.tick()` -> DENIED!
    let dia = RegPkg::new("diamond-grant");
    dia.write(
        "zed.manifest",
        "version = \"0.1.0\";\ngrants = \"dep_c: clock;\";\n",
    );
    dia.write("dep_c/zed.manifest", "version = \"0.1.0\";\n");
    dia.write(
        "dep_c/lib.zed",
        "@capability(\"clock\")\ntick() -> int = 7;\n",
    );
    dia.write(
        "dep_a/zed.manifest",
        "version = \"0.1.0\";\ngrants = \"dep_c: clock;\";\n",
    );
    dia.write(
        "dep_a/lib.zed",
        "import dep_c.lib;\nrun() -> int = lib.tick();\n",
    );
    dia.write("dep_b/zed.manifest", "version = \"0.1.0\";\n");
    dia.write(
        "dep_b/lib.zed",
        "import dep_c.lib;\nrun() -> int = lib.tick();\n",
    );
    let dia_deny = dia.write(
        "main.zed",
        "import dep_a.lib as a;\nimport dep_b.lib as b;\nmain() -> int = b.run();\n",
    );
    let c_deny = compile_workspace_file(&dia_deny, PackageConfig::default()).unwrap();
    assert!(c_deny.has_errors(), "expected diamond bypass to fail");
    let rendered = c_deny.render_diagnostics(DiagFormat::Plain);
    assert!(
        rendered.contains("E_CAP_UNGRANTED") && rendered.contains("dep_b"),
        "expected dep_b denial, got:\n{rendered}"
    );

    // 3. Unreached denying importer (`dep_b` imported first, only `dep_a.run()` called) -> PASSES!
    let dia_ok = dia.write(
        "main.zed",
        "import dep_b.lib as b;\nimport dep_a.lib as a;\nmain() -> int = a.run();\n",
    );
    check_pkg_ok(&dia_ok);
}

#[test]
fn links_and_jits_ufcs_infix_prelude_and_nested_expression_imports() {
    let pkg = RegPkg::new("link-features");
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"std.prel\";\n",
    );
    pkg.write("std/prel.zed", "prel_add(x: int) -> int = x + 100;\n");
    pkg.write(
        "math.zed",
        "inc(x: int) -> int = x + 1;\nmix(a: int, b: int) -> int = a * 10 + b;\n",
    );
    pkg.write("extra.zed", "bonus() -> int = 5;\n");
    let main_file = pkg.write(
        "main.zed",
        "import std.prel.{prel_add};\nimport math.{inc, mix};\nmain() -> int {\n    local a = (5.inc() ~mix~ 3) + (1 + 2).inc();\n    local b = 1 + { import extra; extra.bonus() };\n    return prel_add(a + b);\n}\n",
    );

    // Pinning discovers and splices `@hash` onto both top-level AND nested expression imports!
    let rep = pin_workspace(&main_file, false, false).unwrap();
    assert!(rep.mismatches.is_empty());
    let pinned_src = fs::read_to_string(&main_file).unwrap();
    assert!(
        pinned_src.contains("import extra @hash("),
        "nested import was not pinned:\n{pinned_src}"
    );

    // Verify strict `--verify-pins` + JIT execution end-to-end:
    // a = (6 ~mix~ 3) + 4 = 63 + 4 = 67; b = 1 + 5 = 6; prel_add(73) = 173.
    let out = run_workspace_jit(
        &main_file,
        PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
        &RunConfig::default(),
        None,
    )
    .unwrap();
    assert_eq!(out.surface.trim(), "173");

    // Linker edge cases via public API: import-only unit (`trimmed.is_empty()`),
    // dependency struct method (`DefKind::Method` skip), unresolved workspace fallback,
    // and compile/JIT/AOT error propagation paths.
    let edge = RegPkg::new("link-edges");
    edge.write("zed.manifest", "version = \"0.1.0\";\n");
    edge.write("only_imp.zed", "import dep_m;\n");
    edge.write(
        "dep_m.zed",
        "struct Pt { x: int }\nPt.get() -> int = this.x;\nhelper(a: int) -> int = a + 1;\n",
    );
    let edge_main = edge.write(
        "main.zed",
        "import only_imp;\nimport dep_m.{helper};\nmain() -> int = helper(4);\n",
    );
    let edge_ws = load_workspace_from_file(&edge_main, &PackageConfig::default()).unwrap();
    assert!(!link_workspace_to_source(&edge_ws).is_empty());
    let cyc_edge = RegPkg::new("link-cyc");
    cyc_edge.write("zed.manifest", "version = \"0.1.0\";\n");
    let ca = cyc_edge.write("a.zed", "import b;\nf() -> int = b.g();\n");
    cyc_edge.write("b.zed", "import a;\ng() -> int = a.f();\n");
    let ws_cyc = load_workspace_from_file(&ca, &PackageConfig::default()).unwrap();
    assert!(link_workspace_to_source(&ws_cyc).contains("import b;"));
    let bad_path = edge.0.join("does_not_exist.zed");
    assert!(compile_workspace_file(&bad_path, PackageConfig::default()).is_err());
    assert!(
        run_workspace_jit(
            &bad_path,
            PackageConfig::default(),
            &RunConfig::default(),
            None
        )
        .is_err()
    );
    assert!(
        build_workspace_aot(
            &bad_path,
            PackageConfig::default(),
            &BuildConfig::new(edge.0.join("unused_bin")),
        )
        .is_err()
    );
    let err_main = edge.write("err_main.zed", "main() -> int = \"bad\";\n");
    assert!(
        run_workspace_jit(
            &err_main,
            PackageConfig::default(),
            &RunConfig::default(),
            None
        )
        .is_err()
    );
    assert!(
        build_workspace_aot(
            &err_main,
            PackageConfig::default(),
            &BuildConfig::new(edge.0.join("unused_bin2")),
        )
        .is_err()
    );
}

#[test]
fn pin_workspace_fails_on_corrupt_pins_prunes_stale_entries_and_handles_symlink_cycles() {
    // 1. Corrupt inline `@hash("not-hex")` MUST fail `pin_workspace` in BOTH check and write modes.
    let bad = RegPkg::new("corrupt-pin");
    bad.write("zed.manifest", "version = \"0.1.0\";\n");
    bad.write("m.zed", "x() -> int = 1;\n");
    let bad_main = bad.write(
        "main.zed",
        "import m @hash(\"not-valid-hex\");\nmain() -> int = m.x();\n",
    );
    let err_chk = pin_workspace(&bad_main, true, false).unwrap_err();
    assert!(
        err_chk.to_string().contains("E_PIN_DIGEST"),
        "expected E_PIN_DIGEST, got: {err_chk}"
    );
    assert!(pin_workspace(&bad_main, false, false).is_err());

    // 2. Cyclic workspace & missing unit workspace MUST fail `pin_workspace`.
    let cyc = RegPkg::new("cyc-pin");
    cyc.write("zed.manifest", "version = \"0.1.0\";\n");
    let cyc_a = cyc.write("a.zed", "import b;\nf() -> int = b.g();\n");
    cyc.write("b.zed", "import a;\ng() -> int = a.f();\n");
    let cyc_err = pin_workspace(&cyc_a, true, false).unwrap_err();
    assert!(
        cyc_err.to_string().contains("E_RES_CYCLE"),
        "expected E_RES_CYCLE, got: {cyc_err}"
    );

    let miss = RegPkg::new("miss-pin");
    miss.write("zed.manifest", "version = \"0.1.0\";\n");
    let miss_main = miss.write("main.zed", "import ghost;\nmain() -> int = 0;\n");
    let miss_err = pin_workspace(&miss_main, true, false).unwrap_err();
    assert!(
        miss_err.to_string().contains("E_RES_UNKNOWN_UNIT"),
        "expected E_RES_UNKNOWN_UNIT, got: {miss_err}"
    );

    // 3. Removing a dependency + unit prunes stale `bytes` and `unit` pins on re-pin
    //    while preserving `file` and unknown `proof` entries verbatim.
    let prune = RegPkg::new("prune-pins");
    prune.write("zed.manifest", "version = \"0.1.0\";\n");
    prune.write("vendor/old/zed.manifest", "version = \"0.1.0\";\n");
    prune.write("vendor/old/lib.zed", "v() -> int = 1;\n");
    prune.write("old_mod.zed", "w() -> int = 2;\n");
    prune.write("keep.zed", "k() -> int = 3;\n");
    let file_hex = Hasher::hash_str(Domain::Source, "asset").to_hex();
    let proof_hex = Hasher::hash_str(Domain::Cert, "cert").to_hex();
    prune.write(
        "zed.pins",
        &format!("file {file_hex} data/table.bin\nproof {proof_hex} custom.cert\n"),
    );
    let prune_main = prune.write(
        "main.zed",
        "import vendor.old.lib;\nimport old_mod;\nimport keep;\nmain() -> int = lib.v() + old_mod.w() + keep.k();\n",
    );
    let r1 = pin_workspace(&prune_main, false, false).unwrap();
    assert!(r1.mismatches.is_empty());
    let pins1 = fs::read_to_string(prune.0.join("zed.pins")).unwrap();
    assert!(pins1.contains("bytes ") && pins1.contains("vendor.old\n"));
    assert!(pins1.contains("old_mod\n") && pins1.contains("vendor.old.lib\n"));

    // Remove `vendor.old.lib` and `old_mod` from `main.zed` and re-pin:
    prune.write("main.zed", "import keep;\nmain() -> int = keep.k();\n");
    let r2 = pin_workspace(&prune_main, false, true).unwrap();
    assert!(r2.mismatches.is_empty());
    let pins2 = fs::read_to_string(prune.0.join("zed.pins")).unwrap();
    assert!(
        !pins2.contains("vendor.old"),
        "stale dep pin left:\n{pins2}"
    );
    assert!(!pins2.contains("old_mod"), "stale unit pin left:\n{pins2}");
    assert!(pins2.contains("keep\n"), "active unit missing:\n{pins2}");
    assert!(
        pins2.contains(&format!("file {file_hex} data/table.bin\n"))
            && pins2.contains(&format!("proof {proof_hex} custom.cert\n")),
        "file/unknown pins lost:\n{pins2}"
    );

    // 4. Cyclic directory symlink (`loop_dir -> ..`) terminates cleanly in BOTH
    //    `discover_all_zed_units` and `find_first_root_zed_file`.
    #[cfg(unix)]
    {
        let sym = RegPkg::new("symlink-cycle");
        sym.write("zed.manifest", "version = \"0.1.0\";\n");
        sym.write("sub/entry.zed", "f() -> int = 1;\n");
        assert!(std::os::unix::fs::symlink("..", sym.0.join("loop_dir")).is_ok());

        // Exercises `find_first_root_zed_file` (no `main.zed` at root):
        let rep = pin_workspace(&sym.0, false, false).unwrap();
        assert!(rep.mismatches.is_empty());

        // Exercises `discover_all_zed_units` (typo search for missing import):
        let typo_entry = sym.write("sub/entry.zed", "import sub.entri;\nf() -> int = 1;\n");
        let ws = load_workspace_from_file(&typo_entry, &PackageConfig::default()).unwrap();
        assert!(
            ws.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_RES_UNKNOWN_UNIT")
        );
    }
}
