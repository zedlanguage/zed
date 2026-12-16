//! Unit and regression tests for memory-lean AOT build compilation and consuming AOT emission.

use std::fs;

use crate::pipeline::{
    BuildConfig, CompileConfig, build_aot_consuming, compile_source, emit_aot_object_consuming,
};
use crate::unit_link::{build_workspace_aot, compile_workspace_for_build};
use crate::workspace_loader::PackageConfig;
use crate::{DriverError, MiddleEndLevel};

fn temp_dir(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "zed_build_lean_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    let _ = fs::create_dir_all(&dir);
    dir
}

#[test]
fn compile_workspace_for_build_covers_single_multi_and_error_paths() -> Result<(), DriverError> {
    let dir = temp_dir("ws_paths");

    // 1. Single-file fast path (no manifest, no imports).
    let single = dir.join("single.zed");
    let _ = fs::write(&single, "main() -> int = 40 + 2;\n");
    let (cw_single, _pol_single) = compile_workspace_for_build(&single, PackageConfig::default())?;
    assert!(!cw_single.has_errors());
    assert!(cw_single.workspace.is_none());
    assert!(cw_single.linked_source.is_none());
    let unit_single = cw_single.compiled.ok_or(DriverError::MissingEntry)?;
    let obj = emit_aot_object_consuming(unit_single, &BuildConfig::new(dir.join("single.bin")))?;
    assert!(!obj.bytes.is_empty());

    // 2. Multi-unit workspace happy path with manifest + dead helper + @fuel.
    let pkg = dir.join("pkg_ok");
    let _ = fs::create_dir_all(&pkg);
    let _ = fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(
        pkg.join("helper.zed"),
        "live_add(x: int) -> int = x + 1;\ndead_unused(x: int) -> int = x * 99;\n",
    );
    let entry = pkg.join("main.zed");
    let _ = fs::write(
        &entry,
        "import helper.{live_add};\nmain() -> int = live_add(41);\n",
    );
    let (cw_multi, _pol_multi) = compile_workspace_for_build(&entry, PackageConfig::default())?;
    assert!(!cw_multi.has_errors(), "diags: {:?}", cw_multi.diagnostics);
    assert!(cw_multi.workspace.is_none());
    let unit = cw_multi.compiled.ok_or(DriverError::MissingEntry)?;
    assert!(
        unit.staged
            .elaborated
            .as_ref()
            .is_some_and(|e| !e.func_ids.is_empty())
    );
    let obj_multi = emit_aot_object_consuming(unit, &BuildConfig::new(dir.join("multi.bin")))?;
    assert!(!obj_multi.bytes.is_empty());

    // 3. Multi-unit workspace with resolution error returns errors without panicking.
    let pkg_err = dir.join("pkg_err");
    let _ = fs::create_dir_all(&pkg_err);
    let _ = fs::write(pkg_err.join("zed.manifest"), "version = \"0.1.0\";\n");
    let err_entry = pkg_err.join("main.zed");
    let _ = fs::write(
        &err_entry,
        "import missing_mod.{nope};\nmain() -> int = 0;\n",
    );
    let (cw_err, _) = compile_workspace_for_build(&err_entry, PackageConfig::default())?;
    assert!(cw_err.has_errors());
    assert!(cw_err.compiled.is_none());

    // 4. Consuming AOT emission on a unit with compile errors fails closed.
    let bad = compile_source("bad.zed", "main() -> int = nope;", CompileConfig::default())?;
    assert!(matches!(
        emit_aot_object_consuming(bad, &BuildConfig::new(dir.join("bad.bin"))),
        Err(DriverError::CompileFailed { .. })
    ));

    // 5. Consuming AOT emission on a rootless module (no executable entry).
    let no_entry = compile_source(
        "lib_only.zed",
        "helper(x: int) -> int = x + 1;\n",
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let _ = emit_aot_object_consuming(no_entry, &BuildConfig::new(dir.join("lib.bin")));

    // 6. End-to-end build_workspace_aot + build_aot_consuming.
    let out_bin = dir.join("pkg_ok_bin");
    let mut bcfg = BuildConfig::new(&out_bin);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_workspace_aot(&entry, PackageConfig::default(), &bcfg)?;
    assert!(built.binary.size_bytes > 0);
    assert!(built.binary.size_bytes < 1_000_000);

    // 7. Direct build_aot_consuming error path.
    let bad2 = compile_source(
        "bad2.zed",
        "main() -> int = nope;",
        CompileConfig::default(),
    )?;
    assert!(build_aot_consuming(bad2, &bcfg).is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn linked_span_map_edge_cases() {
    use crate::unit_link_map::{LinkedSegment, LinkedSpanMap, demangle_linker_text};
    use zed_span::{BytePos, FileId, Span};

    let mut map = LinkedSpanMap::default();
    // Empty/inverted segment is ignored.
    map.push_segment(LinkedSegment {
        linked_start: 10,
        linked_end: 10,
        orig_file: FileId(1),
        orig_start: 0,
        orig_end: 0,
        is_edit: false,
    });
    map.push_segment(LinkedSegment {
        linked_start: 0,
        linked_end: 10,
        orig_file: FileId(1),
        orig_start: 20,
        orig_end: 30,
        is_edit: false,
    });
    // Zero-width span (e <= s) maps to orig_s..orig_s.
    let zero = Span::new(FileId(0), BytePos(4), BytePos(4));
    let mapped_zero = map.map_linked_span(zero);
    assert_eq!(mapped_zero, Span::new(FileId(1), BytePos(24), BytePos(24)));
    // Span extending past segment clamps to start_seg.orig_end.
    let cross = Span::new(FileId(0), BytePos(2), BytePos(25));
    let mapped_cross = map.map_linked_span(cross);
    assert_eq!(mapped_cross, Span::new(FileId(1), BytePos(22), BytePos(30)));
    // Unmapped span falls back to input unchanged.
    let unmapped = Span::new(FileId(0), BytePos(50), BytePos(55));
    assert_eq!(map.map_linked_span(unmapped), unmapped);
    // Demangler handles trailing non-digit after __zed_u cleanly.
    assert_eq!(demangle_linker_text("__zed_u_bad"), "__zed_u_bad");
    assert_eq!(demangle_linker_text("__zed_u0_pub_foo"), "foo");
    assert_eq!(demangle_linker_text("__zed_u0_xyz"), "__zed_u0_xyz");
    // Repair containing internal linker prefix is filtered out.
    let mut doc =
        zed_diag::DiagDoc::error("E9999", Span::new(FileId(0), BytePos(0), BytePos(4)), "err");
    doc.repairs.push(zed_diag::RepairOption {
        description: "bad".to_owned(),
        safety: zed_diag::RepairSafety::BehaviorPreserving,
        edits: vec![zed_diag::TextEdit {
            span: Span::new(FileId(0), BytePos(0), BytePos(4)),
            replacement: "__zed_u0_pub_x".to_owned(),
        }],
    });
    doc.derivation
        .push(zed_diag::DerivationStep::new(None, "__zed_u0_loc_y"));
    doc.repairs.push(zed_diag::RepairOption {
        description: "ov".to_owned(),
        safety: zed_diag::RepairSafety::BehaviorPreserving,
        edits: vec![zed_diag::TextEdit {
            span: Span::new(FileId(0), BytePos(0), BytePos(4)),
            replacement: "__zed_ov_x".to_owned(),
        }],
    });
    let remapped = map.remap_diag(&doc, FileId(0));
    assert!(remapped.repairs.is_empty());
    assert_eq!(remapped.derivation[0].message, "y");
}
