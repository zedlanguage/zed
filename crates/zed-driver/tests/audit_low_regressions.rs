//! Regression tests for `DRV-11` (prelude transitive non-prelude import) and `TOOL-10` (live-patch tombstoning).

#![forbid(unsafe_code)]

use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};
use zed_driver::live_patch::{LivePatchCap, LivePatchEngine};
use zed_driver::workspace_loader::{PackageConfig, load_workspace_from_file};
use zed_rt::PortCaps;

fn mk_tmp(tag: &str) -> std::path::PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_drv_low_{tag}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::create_dir_all(&dir);
    dir
}

#[test]
fn drv11_prelude_importing_non_prelude_unit_does_not_mark_dep_as_prelude() {
    let base = mk_tmp("drv11");
    let _ = fs::create_dir_all(base.join("prelude"));
    let _ = fs::write(
        base.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"prelude.std\";\n",
    );
    let _ = fs::write(base.join("helper.zed"), "h() -> int = 7;\n");
    let _ = fs::write(
        base.join("prelude/std.zed"),
        "import helper.{h};\np() -> int = h();\n",
    );
    let entry = base.join("main.zed");
    let _ = fs::write(&entry, "main() -> int = 1;\n");

    let ws = load_workspace_from_file(&entry, &PackageConfig::default()).expect("load workspace");
    assert!(!ws.has_errors(), "diags: {:?}", ws.diagnostics);
    let helper = ws
        .units
        .iter()
        .find(|u| u.dotted == "helper")
        .expect("helper unit loaded");
    assert!(
        !helper.is_prelude,
        "non-prelude unit imported by prelude must not inherit is_prelude=true"
    );
    let prel = ws
        .units
        .iter()
        .find(|u| u.dotted == "prelude.std")
        .expect("prelude unit loaded");
    assert!(prel.is_prelude);
    let _ = fs::remove_dir_all(&base);
}

#[test]
fn tool10_live_patch_tombstones_deleted_functions() {
    let mut eng = LivePatchEngine::new();
    let cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let v1 = "f() -> int = 10;\ng() -> int = 20;\n";
    let slots1 = eng
        .register_zed_source(&cap, "u.zed", v1)
        .expect("initial register_zed_source");
    assert_eq!(slots1.len(), 2);
    let g_slot = slots1[1];
    assert_eq!(eng.code.slot_by_name("g"), Some(g_slot));

    let v2 = "f() -> int = 11;\n";
    let _plan = eng
        .apply_zed_source_edit(&cap, "u.zed", v2)
        .expect("apply_zed_source_edit deleting g");
    assert!(
        eng.code.slot_by_name("g").is_none(),
        "deleted function g must be tombstoned after source edit"
    );
}
