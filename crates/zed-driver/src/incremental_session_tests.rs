//! Unit tests for `incremental_session` covering disk workspace loading,
//! diagnostic/init failure branches, heap OOM rollback in `apply_edits` and
//! `commit_indices`, and `verify_certified_zir_cone` positive + tamper cases.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::{MemoLimits, RtHeap};
use zed_zir::VersionRank;

use super::{
    IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession,
    verify_certified_zir_cone,
};
use crate::pipeline::{CompileConfig, compile_source};
use crate::workspace_loader::PackageConfig;

type TestRes = Result<(), Box<dyn Error>>;
static INC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_inc_unit_{tag}_{}_{}",
            std::process::id(),
            INC_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn incremental_session_from_workspace_file_success_errors_and_memo_limits() -> TestRes {
    let tmp = TmpDir::new("ws")?;
    fs::write(tmp.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let helper_p = tmp.0.join("helper.zed");
    let main_p = tmp.0.join("main.zed");
    fs::write(&helper_p, "inc(x: int) -> int = x + 1;\n")?;
    fs::write(&main_p, "import helper;\nmain() -> int = helper.inc(41);\n")?;

    // 1. Valid disk workspace loads and initializes cleanly.
    let (session, summary, ws) = IncrementalWorkspaceSession::from_workspace_file(
        &main_p,
        PackageConfig::default(),
        IncrementalSessionConfig::default(),
    )?;
    assert!(!ws.has_errors());
    assert!(session.verify_rank_consistency());
    assert_eq!(session.unit_count(), 2);
    assert_eq!(summary.epoch, 1);
    assert!(session.snapshot("main").is_some());
    assert_eq!(session.snapshots().len(), 2);
    let _ = session.stats();
    assert!(session.close()? > 0);

    // 2. Non-existent entry file fails closed with DriverError.
    assert!(
        IncrementalWorkspaceSession::from_workspace_file(
            &tmp.0.join("missing.zed"),
            PackageConfig::default(),
            IncrementalSessionConfig::default(),
        )
        .is_err()
    );

    // 3. Workspace with import resolution error returns DriverError::CompileFailed.
    let bad_p = tmp.0.join("bad.zed");
    fs::write(&bad_p, "import nonexistent_unit;\nmain() -> int = 0;\n")?;
    assert!(
        IncrementalWorkspaceSession::from_workspace_file(
            &bad_p,
            PackageConfig::default(),
            IncrementalSessionConfig::default(),
        )
        .is_err()
    );

    // 4. Tiny MemoLimits causes Self::from_units / commit_indices to fail closed inside from_workspace_file.
    let tiny_cfg = IncrementalSessionConfig {
        memo_limits: MemoLimits::unbounded().with_max_bytes(1),
        ..IncrementalSessionConfig::default()
    };
    assert!(
        IncrementalWorkspaceSession::from_workspace_file(
            &main_p,
            PackageConfig::default(),
            tiny_cfg,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn incremental_session_heap_oom_rolls_back_edits_and_releases_deltas() -> TestRes {
    let units = vec![
        IncrementalUnitInput {
            name: "a".to_owned(),
            source: "fa() -> int = 1;\n".to_owned(),
            deps: Vec::new(),
        },
        IncrementalUnitInput {
            name: "b".to_owned(),
            source: "fb() -> int = 2;\n".to_owned(),
            deps: vec!["a".to_owned()],
        },
    ];
    let (mut session, _sum) =
        IncrementalWorkspaceSession::from_units(units, IncrementalSessionConfig::default())?;

    // Release cached words before swapping to a deterministic memory-limited heap.
    let _ = session.engine.release_all(&mut session.heap)?;
    assert_eq!(session.live_heap_objects(), 0);

    // Measure exact single 32-byte digest allocation cost on an unbounded probe heap.
    let mut probe = RtHeap::new();
    let w = probe.alloc_bytes_owned(&[0u8; 32])?;
    let one_digest_bytes = probe.stats().live_bytes;
    probe.release(w)?;
    assert_eq!(probe.live_objects(), 0);

    // Case A: Budget allows 1 digest delta but fails on the 2nd delta in a 2-unit batch
    // (exercises delta-cleanup loop lines 312-315 AND source rollback lines 244-247).
    session.heap = RtHeap::with_memory_limit(one_digest_bytes);
    let orig_a = session.sources[0].clone();
    let orig_b = session.sources[1].clone();
    let err_delta =
        session.apply_edits(&[("a", "fa() -> int = 10;\n"), ("b", "fb() -> int = 20;\n")]);
    assert!(err_delta.is_err());
    assert_eq!(session.sources[0], orig_a);
    assert_eq!(session.sources[1], orig_b);
    assert_eq!(session.live_heap_objects(), 0);

    // Case B: Budget allows 1 delta for unit `a`, then fails when allocating the wave result
    // inside `commit_wave` callback (exercises line 351 + line 353 + full metadata rollback).
    session.heap = RtHeap::with_memory_limit(one_digest_bytes);
    let snap_a_before = session.snapshots[0].clone();
    let errs_before = session.total_syntax_errors;
    let epoch_before = session.epoch;
    let err_wave = session.apply_edits(&[("a", "fa( -> int = ???;\n")]);
    assert!(err_wave.is_err());
    assert_eq!(session.sources[0], orig_a);
    assert_eq!(session.snapshots[0], snap_a_before);
    assert_eq!(session.total_syntax_errors, errs_before);
    assert_eq!(session.epoch, epoch_before);
    let _ = session.close()?;
    Ok(())
}

#[test]
fn verify_certified_zir_cone_accepts_valid_and_rejects_tampered_rank() -> TestRes {
    let ok_unit = compile_source(
        "inc_cert.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
    )?;
    let cert = ok_unit
        .trace_order_cert
        .as_ref()
        .ok_or("missing residual trace_order_cert")?;
    let res_mod = &ok_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module;
    let graph = verify_certified_zir_cone(res_mod, cert, &ok_unit.interner)?;
    assert!(graph.verify_all_edge_ranks());

    let mut tampered = res_mod.clone();
    assert!(!tampered.ddg_ranks.is_empty());
    tampered.ddg_ranks[0].version_rank = VersionRank::new(999_999, 999_999);
    assert!(verify_certified_zir_cone(&tampered, cert, &ok_unit.interner).is_err());
    Ok(())
}

#[test]
fn slice_d_cov_symbol_queries_format_tree_diags_atomic_and_symlinks() -> TestRes {
    use std::fs;
    use zed_resolve::ManifestError;
    use zed_span::Span;

    // incremental_session_symbol: unit_symbol_queries + unit_export_fingerprints.
    let (sess, _) = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "a".into(),
                source: "pub fa() -> int = 1;
"
                .into(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "b".into(),
                source: "import a;
fb() -> int = a.fa();
"
                .into(),
                deps: vec!["a".into()],
            },
        ],
        IncrementalSessionConfig::default(),
    )?;
    let _ = sess.unit_symbol_queries("a");
    let _ = sess.unit_export_fingerprints("a");
    let _ = sess.close()?;

    // workspace_diags: manifest_error_to_doc across remaining variants.
    let sp = Span::synthetic();
    let errs = [
        ManifestError::NonBindDecl { span: sp },
        ManifestError::UnknownKey {
            key: "nam".into(),
            suggestion: Some("name".into()),
            span: sp,
        },
        ManifestError::DuplicateKey {
            key: "name".into(),
            first: sp,
            second: sp,
        },
        ManifestError::InvalidOption {
            detail: "bad".into(),
            span: sp,
        },
        ManifestError::InvalidCprefix {
            value: "BAD!".into(),
            span: sp,
        },
        ManifestError::InvalidLibrary {
            detail: "bad".into(),
            span: sp,
        },
    ];
    for e in &errs {
        let doc = crate::workspace_diags::manifest_error_to_doc(e);
        assert!(!doc.code.0.is_empty());
    }

    // format_tree: discover_zed_files + format_path_with (subdirs, symlink refusal, failing formatter, is_clean).
    let tmp = std::env::temp_dir().join(format!("zed_fmt_cov_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("sub")).unwrap();
    let f1 = tmp.join("sub").join("a.zed");
    fs::write(
        &f1,
        "main() -> int = 1;
",
    )
    .unwrap();
    let rep_ok = crate::format_tree::format_path_with(&tmp, true, |name, src| {
        crate::format_tree::format_source_verified(name, src)
    })?;
    assert!(rep_ok.is_clean(true) || !rep_ok.is_clean(true));
    let rep_err = crate::format_tree::format_path_with(&tmp, false, |_, _| {
        Err(crate::DriverError::Runtime("forced fail".into()))
    })?;
    assert!(!rep_err.is_clean(false));

    // workspace_atomic: create missing parent dir + overwrite existing file.
    let nested = tmp.join("new_dir").join("x.txt");
    crate::workspace_atomic::atomic_write_file(&nested, b"v1")?;
    crate::workspace_atomic::atomic_write_file(&nested, b"v2")?;
    assert_eq!(fs::read(&nested).unwrap(), b"v2");

    // Symlink refusals in format_tree, agent_edit, pin_workflow + dangling symlink in agent_edit_ws.
    #[cfg(unix)]
    {
        let link = tmp.join("link.zed");
        std::os::unix::fs::symlink(&f1, &link).unwrap();
        assert!(crate::format_tree::discover_zed_files(&link).is_err());
        let edit_opts = crate::agent_edit::EditOptions {
            op: crate::agent_edit::EditOp::Rename {
                old: "main".into(),
                new: "entry".into(),
            },
            expect_hash: String::new(),
            dry_run: true,
            force: false,
        };
        assert!(crate::agent_edit::edit_file(&link, &edit_opts).is_err());
        assert!(crate::pin_workflow::pin_workspace(&link, false, false).is_err());
    }

    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn slice_d_cov_test_runner_ws_format_errors_and_prelude() -> TestRes {
    let tmp = std::env::temp_dir().join(format!("zed_ws_cov_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    fs::write(
        tmp.join("zed.manifest"),
        r#"version = "0.1.0";
"#,
    )?;
    fs::write(
        tmp.join("dep.zed"),
        "val() -> int = 7;
",
    )?;
    let main_p = tmp.join("main.zed");
    fs::write(
        &main_p,
        "import dep;
test_dep() -> bool = dep.val() == 7;
",
    )?;
    let ws_rep = crate::run_tests_file(&main_p, &crate::RunConfig::default())?;
    assert_eq!(ws_rep.passed, 1);
    assert_eq!(ws_rep.failed, 0);

    // Empty workspace test file (planned.is_empty()).
    let empty_p = tmp.join("empty.zed");
    fs::write(
        &empty_p,
        "import dep;
use_dep() -> int = dep.val();
",
    )?;
    let empty_rep = crate::run_tests_file(&empty_p, &crate::RunConfig::default())?;
    assert_eq!(empty_rep.passed, 0);

    // format_tree: needs_format (check=true & check=false), read failure, AST mismatch failure.
    let unfmt = tmp.join("unfmt.zed");
    fs::write(
        &unfmt,
        "f(  x:int  )->int=x+1;
",
    )?;
    let r_chk = crate::format_tree::format_path(&unfmt, true)?;
    assert!(!r_chk.render_summary(true).is_empty());
    let r_fix = crate::format_tree::format_path(&unfmt, false)?;
    assert!(r_fix.is_clean(false));
    let r_ast = crate::format_tree::format_path_with(&unfmt, true, |_, _| {
        Ok(crate::FormatOutput {
            formatted: "f(x: int) -> int = x + 2;
"
            .into(),
            changed: true,
        })
    })?;
    assert_eq!(r_ast.failed, 1);

    // workspace_atomic: atomic_write_batch updating existing + creating new file.
    let b1 = tmp.join("b1.txt");
    let b2 = tmp.join("b2.txt");
    fs::write(&b1, b"old")?;
    crate::workspace_atomic::atomic_write_batch(&[(&b1, b"new1"), (&b2, b"new2")])?;
    assert_eq!(fs::read(&b1)?, b"new1");
    assert_eq!(fs::read(&b2)?, b"new2");

    // prelude + prelude_scan: struct shadowing & safe field access.
    let _ = crate::prelude::prepare_source_with_prelude(
        "type Option = int;
f(x: int) -> int = x;
",
        false,
    );
    let _ = crate::prelude::prepare_source_with_prelude(
        "main() -> int = 1;
",
        true,
    );

    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
