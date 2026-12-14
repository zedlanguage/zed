//! Regression tests for `DRV-11` (workspace loader prelude/import/grant/I/O edges)
//! and `TOOL-10` (live-patch tombstoning).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};
use zed_driver::live_patch::{LivePatchCap, LivePatchEngine};
use zed_driver::workspace_loader::{PackageConfig, load_workspace_from_file};
use zed_driver::{GrantPolicy, RunConfig, run_tests_file};
use zed_rt::PortCaps;

type TestResult = Result<(), Box<dyn Error>>;

fn mk_tmp(tag: &str) -> std::path::PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_drv_low_{tag}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::create_dir_all(&dir);
    dir
}

#[test]
fn drv11_prelude_importing_non_prelude_unit_does_not_mark_dep_as_prelude() -> TestResult {
    let base = mk_tmp("drv11");
    fs::create_dir_all(base.join("prelude"))?;
    fs::write(
        base.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"prelude.std\";\ncprefix = \"libzed\";\n",
    )?;
    fs::write(base.join("prelude/sub.zed"), "ps() -> int = 3;\n")?;
    fs::write(base.join("helper.zed"), "h() -> int = 7;\n")?;
    let prel_path = base.join("prelude/std.zed");
    fs::write(
        &prel_path,
        "import prelude.sub.{ps};\nimport helper.{h};\np() -> int = ps() + h();\n",
    )?;
    fs::write(
        base.join("mid.zed"),
        "import helper.{h};\nm() -> int = h();\n",
    )?;
    let entry = base.join("main.zed");
    fs::write(
        &entry,
        "import mid.{m};\nimport helper.{h};\nmain() -> int = m() + h();\n",
    )?;

    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    assert!(!ws.has_errors(), "diags: {:?}", ws.diagnostics);
    let helper = ws
        .units
        .iter()
        .find(|u| u.dotted == "helper")
        .ok_or("helper unit loaded")?;
    assert!(
        !helper.is_prelude,
        "non-prelude unit imported by prelude must not inherit is_prelude=true"
    );
    let prel_sub = ws
        .units
        .iter()
        .find(|u| u.dotted == "prelude.sub")
        .ok_or("prelude.sub unit loaded")?;
    assert!(prel_sub.is_prelude);
    let prel = ws
        .units
        .iter()
        .find(|u| u.dotted == "prelude.std")
        .ok_or("prelude unit loaded")?;
    assert!(prel.is_prelude);

    // Loading the configured prelude unit directly as `entry_file` exercises the
    // already-loaded guard in `enqueue_manifest_prelude`.
    let ws_prel_entry = load_workspace_from_file(&prel_path, &PackageConfig::default())?;
    assert!(
        !ws_prel_entry.has_errors(),
        "diags: {:?}",
        ws_prel_entry.diagnostics
    );
    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn workspace_loader_missing_prelude_cycles_grants_and_test_harness() -> TestResult {
    // 1. Missing configured prelude file in `enqueue_manifest_prelude` (spans closure + diagnostic).
    let mp = mk_tmp("missing_prel");
    fs::write(
        mp.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"prelude.missing\";\n",
    )?;
    let mp_entry = mp.join("main.zed");
    fs::write(&mp_entry, "main() -> int = 1;\n")?;
    let ws_mp = load_workspace_from_file(&mp_entry, &PackageConfig::default())?;
    assert!(ws_mp.has_errors() && ws_mp.resolved.is_none());
    let _ = fs::remove_dir_all(&mp);

    // 2. Multiple missing transitive imports (cached `discover_all_zed_units`) and import cycles.
    let cyc = mk_tmp("miss_and_cyc");
    fs::write(cyc.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let miss_entry = cyc.join("miss.zed");
    fs::write(
        &miss_entry,
        "import ghost_a;\nimport ghost_b;\nmain() -> int = 0;\n",
    )?;
    let ws_miss = load_workspace_from_file(&miss_entry, &PackageConfig::default())?;
    assert!(ws_miss.has_errors() && ws_miss.resolved.is_none());

    let ca = cyc.join("ca.zed");
    let cb = cyc.join("cb.zed");
    fs::write(&ca, "import cb.{b};\na() -> int = b();\n")?;
    fs::write(&cb, "import ca.{a};\nb() -> int = a();\n")?;
    let ws_cyc = load_workspace_from_file(&ca, &PackageConfig::default())?;
    assert!(ws_cyc.has_errors() && ws_cyc.resolved.is_none());
    let _ = fs::remove_dir_all(&cyc);

    // 3. Nested sub-package dependency (`is_dependency == true`), capability grant violation,
    //    and multi-unit test harness loading (`allow_test_harness` on entry vs dependency unit).
    let gp = mk_tmp("grants_and_dep");
    fs::create_dir_all(gp.join("sub"))?;
    fs::write(gp.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(gp.join("sub/zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        gp.join("sub/dep.zed"),
        "@capability(\"clock\")\nclock_val() -> int = 1;\npure_inc(x: int) -> int = x + 1;\n",
    )?;
    let denied = gp.join("denied.zed");
    fs::write(
        &denied,
        "import sub.dep.{clock_val};\nmain() -> int = clock_val();\n",
    )?;
    let ws_denied = load_workspace_from_file(
        &denied,
        &PackageConfig {
            grant_policy: GrantPolicy::AllNonPrelude,
            ..PackageConfig::default()
        },
    )?;
    assert!(ws_denied.has_errors());

    let ok_test = gp.join("ok_test.zed");
    fs::write(
        &ok_test,
        "import sub.dep.{pure_inc};\nf(x: int) -> int = pure_inc(x);\ntest f { 4 -> 5 }\n",
    )?;
    let report = run_tests_file(&ok_test, &RunConfig::default())?;
    assert_eq!(report.failed, 0);
    assert_eq!(report.passed, 1);
    let _ = fs::remove_dir_all(&gp);
    Ok(())
}

#[test]
fn workspace_loader_standalone_and_io_error_propagation_edges() -> TestResult {
    // Standalone file with no `zed.manifest` importing a unit, plus nonexistent entry file.
    let solo = mk_tmp("solo");
    let solo_entry = solo.join("solo.zed");
    fs::write(&solo_entry, "import nowhere;\nmain() -> int = 1;\n")?;
    let ws_solo = load_workspace_from_file(&solo_entry, &PackageConfig::default())?;
    assert!(ws_solo.package_root.is_none() && ws_solo.has_errors());
    assert!(
        load_workspace_from_file(&solo.join("no_such_entry.zed"), &PackageConfig::default())
            .is_err()
    );
    let _ = fs::remove_dir_all(&solo);

    // Invalid UTF-8 in root `zed.manifest`.
    let bad_root = mk_tmp("bad_root_manifest");
    fs::write(bad_root.join("zed.manifest"), [0xff, 0xfe])?;
    let br_entry = bad_root.join("main.zed");
    fs::write(&br_entry, "main() -> int = 1;\n")?;
    assert!(load_workspace_from_file(&br_entry, &PackageConfig::default()).is_err());
    let _ = fs::remove_dir_all(&bad_root);

    // Invalid UTF-8 in configured prelude unit.
    let bad_prel = mk_tmp("bad_prel_utf8");
    fs::create_dir_all(bad_prel.join("prelude"))?;
    fs::write(
        bad_prel.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"prelude.bad\";\n",
    )?;
    fs::write(bad_prel.join("prelude/bad.zed"), [0xff, 0xfe])?;
    let bp_entry = bad_prel.join("main.zed");
    fs::write(&bp_entry, "main() -> int = 1;\n")?;
    assert!(load_workspace_from_file(&bp_entry, &PackageConfig::default()).is_err());
    let _ = fs::remove_dir_all(&bad_prel);

    // Invalid UTF-8 in transitive imported unit, nested dependency manifest, and `zed.pins`.
    let bad_dep = mk_tmp("bad_dep_utf8");
    fs::create_dir_all(bad_dep.join("sub"))?;
    fs::write(bad_dep.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(bad_dep.join("broken.zed"), [0xff, 0xfe])?;
    let bd_entry = bad_dep.join("main.zed");
    fs::write(&bd_entry, "import broken;\nmain() -> int = 1;\n")?;
    assert!(load_workspace_from_file(&bd_entry, &PackageConfig::default()).is_err());

    fs::write(bad_dep.join("sub/zed.manifest"), [0xff, 0xfe])?;
    fs::write(bad_dep.join("sub/u.zed"), "k() -> int = 1;\n")?;
    let sub_entry = bad_dep.join("use_sub.zed");
    fs::write(&sub_entry, "import sub.u;\nmain() -> int = 1;\n")?;
    assert!(load_workspace_from_file(&sub_entry, &PackageConfig::default()).is_err());

    fs::write(bad_dep.join("zed.pins"), [0xff, 0xfe])?;
    let pin_entry = bad_dep.join("plain.zed");
    fs::write(&pin_entry, "main() -> int = 1;\n")?;
    assert!(
        load_workspace_from_file(
            &pin_entry,
            &PackageConfig {
                verify_pins: true,
                ..PackageConfig::default()
            }
        )
        .is_err()
    );
    let _ = fs::remove_dir_all(&bad_dep);
    Ok(())
}

#[test]
fn tool10_live_patch_tombstones_deleted_functions() -> TestResult {
    let mut eng = LivePatchEngine::new();
    let cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let v1 = "f() -> int = 10;\ng() -> int = 20;\n";
    let slots1 = eng.register_zed_source(&cap, "u.zed", v1)?;
    assert_eq!(slots1.len(), 2);
    let g_slot = slots1[1];
    assert_eq!(eng.code.slot_by_name("g"), Some(g_slot));

    let v2 = "f() -> int = 11;\n";
    let _plan = eng.apply_zed_source_edit(&cap, "u.zed", v2)?;
    assert!(
        eng.code.slot_by_name("g").is_none(),
        "deleted function g must be tombstoned after source edit"
    );
    Ok(())
}
