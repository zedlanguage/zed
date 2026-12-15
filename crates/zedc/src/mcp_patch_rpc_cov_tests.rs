//! Unit tests exercising all functions, error closures, path-confinement edge
//! cases, and fail-closed verification branches in `mcp_patch_rpc`.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU64, Ordering};

use super::*;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Result<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let raw =
            std::env::temp_dir().join(format!("zedc_mcp_cov_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&raw);
        fs::create_dir_all(&raw)?;
        Ok(Self(fs::canonicalize(&raw)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn base_req(file: Option<PathBuf>, source: Option<String>) -> PatchApplyRequest {
    PatchApplyRequest {
        file,
        source,
        expect_hash: None,
        repair_index: None,
        max_safety: RepairSafety::BehaviorPreserving,
        edits: Vec::new(),
        dry_run: true,
        force: false,
        syntax_mode: SyntaxMode::DotAssign,
    }
}

#[test]
fn session_with_root_rejects_file_and_tracks_dag_revisions() -> Result<()> {
    let dir = ScopedDir::new("root_dag")?;
    let div_src = "main() -> int = 10 div 0;\n";
    let div_file = dir.path().join("div_case.zed");
    fs::write(&div_file, div_src)?;

    assert!(McpPatchSession::with_root(&dir.path().join("missing_root")).is_err());
    let not_dir_err = McpPatchSession::with_root(&div_file);
    assert!(not_dir_err.is_err());

    let plain = McpPatchSession::new();
    assert!(plain.workspace_root().is_none());
    assert!(plain.dag().is_empty());
    assert_eq!(plain.revisions_applied(), 0);

    let mut sess = McpPatchSession::with_root(dir.path())?;
    assert_eq!(sess.workspace_root(), Some(dir.path()));

    let padded_upper = format!("  {}  ", hash_source_hex(div_src).to_ascii_uppercase());
    let dry_req = PatchApplyRequest {
        expect_hash: Some(padded_upper),
        repair_index: Some(0),
        max_safety: RepairSafety::LocalControlOrFallback,
        ..base_req(Some(PathBuf::from("./div_case.zed")), None)
    };
    let dry_out = sess.apply_verified_patch(&dry_req)?;
    let dry_snap = dry_out.clone();
    assert_eq!(dry_snap, dry_out);
    assert!(dry_out.applied && !dry_out.written && dry_out.dry_run);
    assert_eq!(dry_out.before_errors, 1);
    assert_eq!(dry_out.after_errors, 0);

    let oob_req = PatchApplyRequest {
        repair_index: Some(99),
        ..dry_req.clone()
    };
    assert!(sess.apply_verified_patch(&oob_req).is_err());

    let strict_req = PatchApplyRequest {
        repair_index: None,
        max_safety: RepairSafety::FormatOnly,
        ..dry_req.clone()
    };
    assert!(sess.apply_verified_patch(&strict_req).is_err());

    let commit_req = PatchApplyRequest {
        dry_run: false,
        ..dry_req
    };
    let commit_out = sess.apply_verified_patch(&commit_req)?;
    assert!(commit_out.written);
    assert_ne!(dry_snap, commit_out);
    let cloned_sess = sess.clone();
    assert_eq!(cloned_sess.revisions_applied(), sess.revisions_applied());
    assert_eq!(sess.revisions_applied(), 2);
    assert!(!sess.dag().is_empty());
    let json = render_patch_apply_json(&commit_out);
    assert!(json.contains("\"schema\":\"zedc.mcp.patch_apply.v1\""));
    Ok(())
}

#[test]
fn confined_path_resolution_covers_stat_and_canonicalize_errors() -> Result<()> {
    let outer = ScopedDir::new("confine")?;
    let root = outer.path().join("ws");
    fs::create_dir_all(root.join("nested"))?;
    let canon_root = fs::canonicalize(&root)?;
    let ok_file = canon_root.join("ok.zed");
    fs::write(&ok_file, "main() -> int = 1;\n")?;
    let outside = outer.path().join("outside.zed");
    fs::write(&outside, "main() -> int = 9;\n")?;

    assert_eq!(
        resolve_confined_mcp_path(&canon_root, Path::new("./ok.zed"))?,
        ok_file
    );
    assert_eq!(
        resolve_confined_mcp_path(&canon_root, Path::new("nested/../ok.zed"))?,
        ok_file
    );
    let deep_new = canon_root.join("new_a/new_b/created.zed");
    assert_eq!(resolve_confined_mcp_path(&canon_root, &deep_new)?, deep_new);

    let missing_root = outer.path().join("deleted_root");
    for (r, p) in [
        (&canon_root, Path::new("")),
        (&canon_root, Path::new(".")),
        (&canon_root, Path::new("nested/..")),
        (&canon_root, Path::new("../outside.zed")),
        (&canon_root, Path::new("ghost/../ok.zed")),
        (&canon_root, Path::new("/../outside.zed")),
        (&canon_root, Path::new("ok.zed/child.zed")),
        (&canon_root, outside.as_path()),
        (&missing_root, Path::new("../ok.zed")),
        (&missing_root, Path::new(".")),
    ] {
        assert!(
            resolve_confined_mcp_path(r, p).is_err(),
            "expected confinement rejection for {}",
            p.display()
        );
    }

    #[cfg(unix)]
    {
        let dangling = canon_root.join("dangling_link.zed");
        std::os::unix::fs::symlink(outer.path().join("absent_target.zed"), &dangling)?;
        assert!(resolve_confined_mcp_path(&canon_root, Path::new("dangling_link.zed")).is_err());
    }
    Ok(())
}

#[test]
fn load_patch_source_and_error_reduction_branches_cover_all_arms() -> Result<()> {
    let dir = ScopedDir::new("src_arms")?;
    let disk_file = dir.path().join("disk.zed");
    fs::write(&disk_file, "main() -> int = 1;\n")?;

    let (lbl_inline, _) = load_patch_source(
        &base_req(None, Some("main() -> int = 1;\n".to_owned())),
        None,
    )?;
    assert_eq!(lbl_inline, "<mcp-patch>");
    let (lbl_named, _) = load_patch_source(
        &base_req(
            Some(PathBuf::from("named.zed")),
            Some("main() -> int = 1;\n".to_owned()),
        ),
        None,
    )?;
    assert_eq!(lbl_named, "named.zed");
    assert!(load_patch_source(&base_req(None, None), None).is_err());
    assert!(load_patch_source(&base_req(None, None), Some(&dir.path().join("404.zed"))).is_err());
    let (lbl_fallback, src_disk) = load_patch_source(&base_req(None, None), Some(&disk_file))?;
    assert_eq!(lbl_fallback, disk_file.display().to_string());
    assert!(src_disk.contains("main"));
    let (lbl_file, _) =
        load_patch_source(&base_req(Some(disk_file.clone()), None), Some(&disk_file))?;
    assert_eq!(lbl_file, disk_file.display().to_string());
    Ok(())
}

#[test]
fn patch_apply_covers_error_reduction_forced_syntax_and_write_failure() -> Result<()> {
    let dir = ScopedDir::new("err_reduce")?;
    let mut sess = McpPatchSession::new();
    let inline_commit = PatchApplyRequest {
        edits: vec![PatchEditSpec {
            start: 16,
            end: 17,
            replacement: "2".to_owned(),
        }],
        dry_run: false,
        ..base_req(None, Some("main() -> int = 1;\n".to_owned()))
    };
    let out_inline = sess.apply_verified_patch(&inline_commit)?;
    assert!(out_inline.applied && !out_inline.written);

    let broken_forced = PatchApplyRequest {
        edits: vec![PatchEditSpec {
            start: 16,
            end: 17,
            replacement: "(".to_owned(),
        }],
        force: true,
        ..base_req(None, Some("main() -> int = 1;\n".to_owned()))
    };
    let out_forced = sess.apply_verified_patch(&broken_forced)?;
    assert!(out_forced.applied && out_forced.after_errors > 0);

    let two_errs = "f() -> int = true;\nmain() -> int = true;\n";
    let reduce_err = PatchApplyRequest {
        edits: vec![PatchEditSpec {
            start: 13,
            end: 17,
            replacement: "1".to_owned(),
        }],
        ..base_req(None, Some(two_errs.to_owned()))
    };
    let out_reduced = sess.apply_verified_patch(&reduce_err)?;
    assert_eq!(
        (out_reduced.before_errors, out_reduced.after_errors),
        (2, 1)
    );

    let same_err = PatchApplyRequest {
        edits: vec![PatchEditSpec {
            start: 16,
            end: 20,
            replacement: "false".to_owned(),
        }],
        ..base_req(None, Some("main() -> int = true;\n".to_owned()))
    };
    assert!(sess.apply_verified_patch(&same_err).is_err());

    let blocking_dir = dir.path().join("cannot_overwrite_dir");
    fs::create_dir(&blocking_dir)?;
    let bad_write = PatchApplyRequest {
        file: Some(blocking_dir),
        ..inline_commit
    };
    assert!(sess.apply_verified_patch(&bad_write).is_err());
    Ok(())
}

#[test]
fn json_rpc_handler_covers_repair_index_legacy_modes_and_arg_shapes() -> Result<()> {
    let dir = ScopedDir::new("rpc_json")?;
    let div_file = dir.path().join("div.zed");
    fs::write(&div_file, "main() -> int = 10 div 0;\n")?;
    let mut sess = McpPatchSession::with_root(dir.path())?;

    let req_legacy = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 1,
        "params": {
            "name": "patch_apply",
            "arguments": {
                "file": "div.zed",
                "repair_index": 0,
                "max_safety": "local-control-or-fallback",
                "legacy": true,
                "dry_run": true
            }
        }
    })
    .to_string();
    let res_legacy = handle_mcp_patch_apply(&req_legacy, &mut sess)?;
    assert!(res_legacy.contains("\"applied\":true"));

    let req_dot_false = serde_json::json!({
        "params": {
            "source": "main() -> int = 1;\n",
            "dot_assign": false,
            "dry_run": true,
            "force": false,
            "edits": [{"start": 16, "end": 17, "replacement": "7"}]
        }
    })
    .to_string();
    let res_dot = handle_mcp_patch_apply(&req_dot_false, &mut sess)?;
    assert!(res_dot.contains("\"after_errors\":0"));

    let req_force = serde_json::json!({
        "source": "main() -> int = 1;\n",
        "force": true,
        "dry_run": true,
        "edits": [{"start": 16, "end": 17, "replacement": "true"}]
    })
    .to_string();
    let res_force = handle_mcp_patch_apply(&req_force, &mut sess)?;
    assert!(res_force.contains("\"after_errors\":1"));

    for bad in [
        "{invalid",
        "{\"edits\":123}",
        "{\"edits\":[{\"start\":-1,\"end\":1,\"replacement\":\"x\"}]}",
        "{\"edits\":[{\"start\":0,\"end\":-1,\"replacement\":\"x\"}]}",
        "{\"edits\":[{\"start\":0,\"end\":1,\"replacement\":99}]}",
        "{\"source\":\"main() -> int = 1;\\n\",\"max_safety\":\"unknown-tier\"}",
        "{\"source\":\"main() -> int = 1;\\n\",\"edits\":[{\"start\":9,\"end\":2,\"replacement\":\"x\"}]}",
    ] {
        assert!(handle_mcp_patch_apply(bad, &mut sess).is_err());
    }
    Ok(())
}
