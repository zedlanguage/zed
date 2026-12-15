//! Live end-to-end verification of `zed/backend/arm64_full/mop_rules.zed` through
//! `LspWorkspaceSession` and `zedc lsp` workspace overlay resolution (`LinkedSpanMap`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use zed_driver::{LspSessionConfig, LspWorkspaceSession};
use zed_syntax::SyntaxMode;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map_or_else(|| PathBuf::from("."), PathBuf::from)
}

fn file_uri(path: &std::path::Path) -> String {
    format!("file://{}", path.to_string_lossy().replace(' ', "%20"))
}

#[test]
fn mop_rules_hover_on_inst_is_arm_inst_and_type_annot_resolves_to_encode_zed()
-> Result<(), Box<dyn std::error::Error>> {
    let root = repo_root();
    let mop_path = fs::canonicalize(root.join("zed/backend/arm64_full/mop_rules.zed"))?;
    let encode_path = fs::canonicalize(root.join("zed/backend/arm64_full/encode.zed"))?;
    let mop_src = fs::read_to_string(&mop_path)?;
    let mop_uri = file_uri(&mop_path);

    let (sig_line, sig_text) = mop_src
        .lines()
        .enumerate()
        .find(|(_, l)| l.starts_with("meets_is_prologue_op(inst: ArmInst"))
        .ok_or("missing meets_is_prologue_op signature")?;
    let inst_col = sig_text.find("inst").ok_or("missing inst param")?;
    let arm_inst_col = sig_text
        .find("ArmInst")
        .ok_or("missing ArmInst type annot")?;

    let mut sess = LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    });
    sess.open_unit(&mop_uri, &mop_src, &[])?;

    // 1. Hover on `inst` in `meets_is_prologue_op(inst: ArmInst, ...)` must resolve to `ArmInst`, NOT `never`.
    let inst_hover = sess
        .hover(&mop_uri, sig_line, inst_col + 1)
        .ok_or("missing hover on inst parameter")?;
    assert_eq!(inst_hover.name, "inst", "unexpected hover: {inst_hover:?}");
    let inst_ty = inst_hover.inferred_type.as_deref().unwrap_or("");
    assert!(
        (inst_ty.contains("ArmInst")
            || (inst_ty.contains("op: int")
                && inst_ty.contains("rd: int")
                && inst_ty.contains("shift: int")))
            && !inst_ty.contains("never"),
        "expected ArmInst (not never) for `inst`, got: {inst_hover:?}"
    );

    // 2. Hover on `ArmInst` in `inst: ArmInst` must resolve to `ArmInst` (struct/type, not never).
    let type_hover = sess
        .hover(&mop_uri, sig_line, arm_inst_col + 2)
        .ok_or("missing hover on ArmInst type annotation")?;
    assert_eq!(
        type_hover.name, "ArmInst",
        "unexpected hover: {type_hover:?}"
    );
    let ty_str = type_hover.inferred_type.as_deref().unwrap_or("");
    assert!(
        !ty_str.is_empty() && !ty_str.contains("never"),
        "expected real type for ArmInst annotation, got: {type_hover:?}"
    );

    // 3. Go-to-definition (F12) on `ArmInst` in `inst: ArmInst` must jump to `zed/backend/arm64_full/encode.zed`.
    let def_loc = sess
        .goto_definition(&mop_uri, sig_line, arm_inst_col + 2)
        .ok_or("missing goto_definition on ArmInst type annotation")?;
    assert!(
        def_loc.uri.ends_with("zed/backend/arm64_full/encode.zed"),
        "expected target URI ending in zed/backend/arm64_full/encode.zed, got: {def_loc:?}"
    );
    assert_eq!(
        def_loc.uri,
        file_uri(&encode_path),
        "expected exact canonical file:// URI for encode.zed"
    );
    let encode_src = fs::read_to_string(&encode_path)?;
    let def_line_text = encode_src
        .lines()
        .nth(def_loc.line)
        .ok_or("def line out of bounds in encode.zed")?;
    assert!(
        def_line_text.contains("ArmInst"),
        "expected def line in encode.zed to declare ArmInst, got line {}: `{def_line_text}`",
        def_loc.line + 1
    );
    Ok(())
}

#[test]
fn cross_dir_fallback_and_overlay_edge_cases() -> Result<(), Box<dyn std::error::Error>> {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    });
    // Non-sibling directory fallback for find_target_unit_idx
    sess.open_unit(
        "file:///pkg_b/helper.zed",
        "add1(x: int) -> int = x + 1;
",
        &[],
    )?;
    sess.open_unit(
        "file:///pkg_a/main.zed",
        "import helper.{add1};
main() -> int = add1(41);
",
        &["file:///pkg_b/helper.zed"],
    )?;
    let def = sess
        .goto_definition("file:///pkg_a/main.zed", 1, 17)
        .ok_or("missing cross-dir def")?;
    assert_eq!(def.uri, "file:///pkg_b/helper.zed");
    let hov = sess
        .hover("file:///pkg_a/main.zed", 1, 17)
        .ok_or("missing cross-dir hover")?;
    assert_eq!(hov.name, "add1");
    // Exercise live_ops UnknownLiveFunction error path
    let pcap = zed_driver::live_patch::LivePatchCap::new(zed_driver::PortCaps::deny_all(), true);
    let ecap = zed_driver::LivePatchCap::new(1, "mop-test");
    sess.enable_live_patch(pcap, ecap);
    assert!(
        sess.live_patch_function("file:///pkg_a/main.zed", "no_such_fn")
            .is_err()
    );
    // Exercise @foreign ABI hover/def formatting, annotated import, and never-typed fallback def.
    sess.open_unit(
        "file:///pkg_b/foreign_mod.zed",
        "@foreign(\"libm.so.6\", \"abs\")\nabs_c: (x: i32) -> i32;\nuse_abs(x: i32) -> i32 = abs_c(x);\nbad_ty: MissingTy = 0;\n",
        &[],
    )?;
    let fhov = sess
        .hover("file:///pkg_b/foreign_mod.zed", 2, 26)
        .ok_or("missing @foreign hover")?;
    assert!(
        fhov.markdown.contains("Foreign ABI"),
        "expected Foreign ABI in hover: {fhov:?}"
    );
    sess.open_unit(
        "file:///pkg_a/use_bad.zed",
        "@doc(\"annotated\")\nimport foreign_mod.{bad_ty};\ncall_bad(x: int) -> int = bad_ty(x);\n",
        &["file:///pkg_b/foreign_mod.zed"],
    )?;
    let _ = sess.goto_definition("file:///pkg_a/use_bad.zed", 2, 27);
    let _ = sess.hover("file:///pkg_a/use_bad.zed", 1, 22);
    // Exercise workspace overlay @foreign_sig in cross_file.rs.
    let tmp = std::env::temp_dir().join(format!("zed_mop_cov_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    fs::write(
        tmp.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let lib_p = tmp.join("flib.zed");
    let main_p = tmp.join("fmain.zed");
    fs::write(
        &lib_p,
        "@foreign(\"libm.so.6\", \"abs\")\nabs_c: (x: i32) -> i32;\n",
    )?;
    let main_src = "import flib.{id_i};\n@foreign(\"libm.so.6\", \"abs\")\nabs_c: (x: i32) -> i32;\ncall_f(x: i32) -> i32 = abs_c(x);\nuse_i() -> int = id_i(1);\n";
    fs::write(&main_p, main_src)?;
    let main_uri = file_uri(&main_p);
    sess.open_unit(&main_uri, main_src, &[])?;
    let _ = sess.hover(&main_uri, 1, 25);
    let _ = sess.goto_definition(&main_uri, 1, 25);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
