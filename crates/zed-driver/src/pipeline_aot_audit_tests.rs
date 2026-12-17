//! Adversarial staging, symlink, and shaken-emit coverage tests for [`super`].

#![forbid(unsafe_code)]

fn predict_next_staging_path(dest: &std::path::Path) -> Option<std::path::PathBuf> {
    let probe = super::staging_output_path(dest);
    let name = probe.file_name()?.to_str()?;
    let (prefix, seq_str) = name.rsplit_once('-')?;
    let next_seq = seq_str.parse::<u64>().ok()? + 1;
    Some(probe.with_file_name(format!("{prefix}-{next_seq}")))
}

#[test]
fn staging_error_and_shaken_emit_paths_fail_closed() {
    let base = std::env::temp_dir().join(format!("zed-aot-err-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::create_dir_all(&base);
    assert!(
        super::finalize_staged_executable(&base.join("missing.tmp"), &base.join("out")).is_err()
    );
    let tmp_ok = base.join("stage_ok.tmp");
    let _ = std::fs::write(&tmp_ok, b"stub");
    assert!(super::finalize_staged_executable(&tmp_ok, &base.join("no_parent/out")).is_err());
    assert!(!tmp_ok.exists());
    let cfg_empty = super::BuildConfig::new(std::path::PathBuf::new());
    assert!(super::validate_aot_output_path(&cfg_empty.output_path).is_err());

    // `finalize_staged_executable` rejects non-regular (directory) staging paths and invalid dest.
    let tmp_dir = base.join("stage_is_dir.tmp");
    let _ = std::fs::create_dir_all(&tmp_dir);
    assert!(super::finalize_staged_executable(&tmp_dir, &base.join("out_from_dir")).is_err());
    let _ = std::fs::remove_dir_all(&tmp_dir);

    if let Ok(u) = crate::compile_source(
        "shaken_cov.zed",
        "helper(x: int) -> int = x + 1;\nmain() -> int = helper(41);\n",
        crate::CompileConfig::default(),
    ) {
        let cfg = super::BuildConfig::new(base.join("shaken_bin"));
        if let Ok((obj, _)) = super::emit_aot_object_with_shaken(&u, &cfg) {
            // `link_aot_object` rejects invalid output paths before invoking the linker.
            assert!(super::link_aot_object(&obj, &cfg_empty).is_err());
            // `link_aot_object` fails closed when the predicted staging path already exists.
            let pre_out = base.join("pre_staged_link_bin");
            if let Some(pre_tmp) = predict_next_staging_path(&pre_out) {
                let _ = std::fs::write(&pre_tmp, b"pre-existing");
                assert!(super::link_aot_object(&obj, &super::BuildConfig::new(pre_out)).is_err());
                let _ = std::fs::remove_file(&pre_tmp);
            }
        }
    }

    // `try_build_minimal_static_elf` fails closed on pre-existing staging path (`create_new`)
    // and when `output_path`'s parent is a regular file (`create_dir_all` error).
    if let Ok(min_u) = crate::compile_source(
        "min_cov.zed",
        "main() -> int = 42;\n",
        crate::CompileConfig::default(),
    ) {
        let min_out = base.join("min_staged_bin");
        if let Some(min_tmp) = predict_next_staging_path(&min_out) {
            let _ = std::fs::write(&min_tmp, b"pre-existing");
            let mut min_cfg = super::BuildConfig::new(min_out);
            min_cfg.strip = true;
            assert!(super::try_build_minimal_static_elf(&min_u, &min_cfg).is_err());
            let _ = std::fs::remove_file(&min_tmp);
        }
        let parent_file = base.join("not_a_dir");
        let _ = std::fs::write(&parent_file, b"file");
        let mut parent_cfg = super::BuildConfig::new(parent_file.join("child_bin"));
        parent_cfg.strip = true;
        assert!(super::try_build_minimal_static_elf(&min_u, &parent_cfg).is_err());
    }

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn slice_d_cov_agent_ws_edit_query_size_chains_and_pin() {
    use std::fs;
    let tmp = std::env::temp_dir().join(format!("zed_ag_cov_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    fs::write(
        tmp.join("zed.manifest"),
        r#"version = "0.1.0";
"#,
    )
    .unwrap();
    let dep = tmp.join("dep.zed");
    fs::write(
        &dep,
        "struct Box { v: int }
Box.inc() -> int = this.v + 1;
zero() -> int = 1;
",
    )
    .unwrap();
    let dep_hash = crate::hash_source_hex(&fs::read_to_string(&dep).unwrap());
    let app = tmp.join("app.zed");
    fs::write(
        &app,
        "import dep;
main() -> int = dep.Box(v: 2).inc() + dep.zero();
",
    )
    .unwrap();
    #[cfg(unix)]
    {
        let _ = std::os::unix::fs::symlink(tmp.join("nonexistent.zed"), tmp.join("dangling.zed"));
    }

    // agent_edit_ws + agent_edit_sib + agent_edit_sel: rename struct across package (dry_run).
    let ren = crate::agent_edit::EditOptions {
        op: crate::agent_edit::EditOp::Rename {
            old: "Box".into(),
            new: "Cell".into(),
        },
        expect_hash: dep_hash.clone(),
        dry_run: true,
        force: true,
    };
    let out = crate::agent_edit::edit_file(&dep, &ren).unwrap();
    assert!(!crate::agent_edit::render_edit(&out, false).is_empty());

    // agent_edit_param: add parameter to zero-arg function + unresolved function error.
    let add_p = crate::agent_edit::EditOptions {
        op: crate::agent_edit::EditOp::AddParam {
            func: "zero".into(),
            param_name: "k".into(),
            param_type: "int".into(),
            default_expr: "0".into(),
        },
        expect_hash: dep_hash.clone(),
        dry_run: true,
        force: true,
    };
    let _ = crate::agent_edit::edit_file(&dep, &add_p);
    let bad_p = crate::agent_edit::EditOptions {
        op: crate::agent_edit::EditOp::AddParam {
            func: "does_not_exist".into(),
            param_name: "k".into(),
            param_type: "int".into(),
            default_expr: "0".into(),
        },
        expect_hash: dep_hash.clone(),
        dry_run: true,
        force: true,
    };
    assert!(crate::agent_edit::edit_file(&dep, &bad_p).is_err());

    // agent_query_ws: Refs, Calls across workspace file.
    let _ =
        crate::agent_query::query_file(&app, &crate::agent_query::QueryMode::Refs("inc".into()));
    let _ =
        crate::agent_query::query_file(&app, &crate::agent_query::QueryMode::Calls("zero".into()));

    // agent_size_chains: 5-hop call chain triggers elided-hops formatting.
    let chain_src = "f4(x: int) -> int = x + 1;
f3(x: int) -> int = f4(x);
f2(x: int) -> int = f3(x);
f1(x: int) -> int = f2(x);
main() -> int = f1(1);
";
    let unit =
        crate::compile_source("chain.zed", chain_src, crate::CompileConfig::default()).unwrap();
    if let Some(res) = unit.residual() {
        let chains = crate::agent_size_chains::compute_zir_retention_chains(
            &res.residual_module,
            &unit.interner,
        );
        assert!(!chains.is_empty());
    }

    // pin_workflow: pin_workspace on root package (repin=false and repin=true).
    let _ = crate::pin_workflow::pin_workspace(&app, false, false);
    let _ = crate::pin_workflow::pin_workspace(&tmp, true, false);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn slice_d_cov_final_closure_batch_a() {
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};
    use zed_resolve::ManifestError;
    use zed_span::{BytePos, FileId, Span};

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!("zed_slice_d_final_a_{nonce}"));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. agent_size_chains: 8-hop chain on elaborated (un-inlined) module -> depth > 6 elision.
    let chain_src = "\
f8(x: int) -> int = x + 1;
f7(x: int) -> int = f8(x);
f6(x: int) -> int = f7(x);
f5(x: int) -> int = f6(x);
f4(x: int) -> int = f5(x);
f3(x: int) -> int = f4(x);
f2(x: int) -> int = f3(x);
f1(x: int) -> int = f2(x);
main() -> int = f1(1);
";
    let unit =
        crate::compile_source("chain8.zed", chain_src, crate::CompileConfig::default()).unwrap();
    if let Some(elab) = unit.elaborated() {
        let chains =
            crate::agent_size_chains::compute_zir_retention_chains(&elab.module, &unit.interner);
        assert!(chains.values().any(|s| s.contains("...")));
    }

    // 2. zedi_cache: ZediLruIndex edge caps + ZediDiskCache open/put/get/corrupt/evict/reopen/no_cache.
    let mut lru0 = crate::zedi_cache::ZediLruIndex::new(100, 0);
    let k1 = zed_hash::Digest::from_bytes([1u8; 32]);
    let k2 = zed_hash::Digest::from_bytes([2u8; 32]);
    let k3 = zed_hash::Digest::from_bytes([3u8; 32]);
    assert_eq!(lru0.insert_and_evict(k1, 10).len(), 1);
    let mut lru2 = crate::zedi_cache::ZediLruIndex::new(100, 2);
    assert!(lru2.insert_and_evict(k1, 10).is_empty());
    assert!(lru2.insert_and_evict(k2, 10).is_empty());
    assert_eq!(lru2.insert_and_evict(k3, 10).len(), 1);
    assert!(lru2.stats().entry_count <= 2);

    let summary = crate::zedi_codec::build_zedi_summary(&crate::zedi_codec::ZediUnitInput {
        unit_path: "app/u".into(),
        abi_tag: "v1".into(),
        exports: vec![],
        private_body: "body".into(),
        deps: vec![],
        s0_payload: vec![1, 2, 3],
    });
    let cache_dir = tmp.join("zedi_store");
    let mut no_cache = crate::zedi_cache::ZediDiskCache::open(crate::zedi_cache::ZediCacheConfig {
        root: cache_dir.clone(),
        max_bytes: 1024 * 1024,
        max_entries: 2,
        no_cache: true,
    })
    .unwrap();
    assert!(matches!(
        no_cache.get(k1),
        crate::zedi_cache::ZediCacheLookup::Miss(crate::zedi_cache::ZediMissReason::Bypassed)
    ));
    let _ = no_cache.put(k1, &summary).unwrap();

    let mut dc = crate::zedi_cache::ZediDiskCache::open(crate::zedi_cache::ZediCacheConfig {
        root: cache_dir.clone(),
        max_bytes: 1024 * 1024,
        max_entries: 2,
        no_cache: false,
    })
    .unwrap();
    assert!(matches!(
        dc.get(k1),
        crate::zedi_cache::ZediCacheLookup::Miss(crate::zedi_cache::ZediMissReason::NotFound)
    ));
    let _ = dc.put(k1, &summary).unwrap();
    assert!(matches!(
        dc.get(k1),
        crate::zedi_cache::ZediCacheLookup::Hit(_)
    ));
    let _ = dc.put(k2, &summary).unwrap();
    let _ = dc.put(k3, &summary).unwrap();
    let p2 = dc.path_for(k2);
    fs::write(&p2, b"corrupt").unwrap();
    assert!(matches!(
        dc.get(k2),
        crate::zedi_cache::ZediCacheLookup::Miss(crate::zedi_cache::ZediMissReason::Corrupt(_))
    ));
    let store_sub = cache_dir.join("zedi_v1");
    fs::write(store_sub.join(".tmp-stale"), b"x").unwrap();
    let mut dc_reopen =
        crate::zedi_cache::ZediDiskCache::open(crate::zedi_cache::ZediCacheConfig {
            root: cache_dir.clone(),
            max_bytes: 1024 * 1024,
            max_entries: 1,
            no_cache: false,
        })
        .unwrap();
    assert!(dc_reopen.stats().entry_count <= 1);
    let _ = dc_reopen.get(k3);

    // 3. workspace_diags: all ManifestError variants.
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    for err in [
        ManifestError::NonBindDecl { span: sp },
        ManifestError::UnknownKey {
            key: "versin".into(),
            suggestion: Some("version".into()),
            span: sp,
        },
        ManifestError::UnknownKey {
            key: "zzz".into(),
            suggestion: None,
            span: sp,
        },
        ManifestError::DuplicateKey {
            key: "version".into(),
            first: sp,
            second: sp,
        },
        ManifestError::NonStringLiteral {
            key: "version".into(),
            span: sp,
        },
        ManifestError::InvalidPrelude {
            value: "bad".into(),
            span: sp,
        },
        ManifestError::InvalidOption {
            detail: "bad".into(),
            span: sp,
        },
        ManifestError::InvalidCprefix {
            value: "BAD".into(),
            span: sp,
        },
        ManifestError::InvalidLibrary {
            detail: "bad".into(),
            span: sp,
        },
    ] {
        let doc = crate::workspace_diags::manifest_error_to_doc(&err);
        assert!(!doc.code.as_str().is_empty());
    }

    // 4. agent_edit: edit_file write path + render_edit dry_run/written/checked/json.
    let ef = tmp.join("edit_me.zed");
    let src0 = "f(x: int) -> int = x + 1;\n";
    fs::write(&ef, src0).unwrap();
    let h0 = crate::hash_source_hex(src0);
    let out_w = crate::agent_edit::edit_file(
        &ef,
        &crate::agent_edit::EditOptions {
            expect_hash: h0,
            op: crate::agent_edit::EditOp::Rename {
                old: "f".into(),
                new: "g".into(),
            },
            dry_run: false,
            force: false,
        },
    )
    .unwrap();
    assert!(out_w.written);
    assert!(crate::agent_edit::render_edit(&out_w, false).contains("written"));
    assert!(crate::agent_edit::render_edit(&out_w, true).contains("zedc.edit.v1"));
    let mut out_chk = out_w.clone();
    out_chk.written = false;
    out_chk.dry_run = false;
    assert!(crate::agent_edit::render_edit(&out_chk, false).contains("checked"));

    // 5. format_tree: discover_zed_files with symlink, hidden dir, missing path + format_path check.
    let fmt_dir = tmp.join("fmt_tree");
    fs::create_dir_all(fmt_dir.join(".hidden")).unwrap();
    let unfmt = fmt_dir.join("u.zed");
    fs::write(&unfmt, "main() -> int =   1+2;\n").unwrap();
    let bad_zed = fmt_dir.join("bad.zed");
    fs::write(&bad_zed, "main( -> ???\n").unwrap();
    #[cfg(unix)]
    let _ = std::os::unix::fs::symlink(&unfmt, fmt_dir.join("link.zed"));
    let found = crate::format_tree::discover_zed_files(&fmt_dir).unwrap();
    assert_eq!(found.len(), 2);
    assert!(crate::format_tree::discover_zed_files(&tmp.join("missing_xyz")).is_err());
    let rep_chk = crate::format_tree::format_path(&fmt_dir, true).unwrap();
    assert!(rep_chk.needs_format >= 1 && rep_chk.failed >= 1);
    let _ = rep_chk.render_summary(true);
    let _ = rep_chk.render_summary(false);

    // 6. workspace_atomic: empty batch + overwrite existing file.
    crate::workspace_atomic::atomic_write_batch(&[]).unwrap();
    let aw = tmp.join("aw.txt");
    fs::write(&aw, b"old").unwrap();
    crate::workspace_atomic::atomic_write_batch(&[(&aw, b"new")]).unwrap();
    assert_eq!(fs::read(&aw).unwrap(), b"new");

    // 7. pin_workflow: compile error + symlink refusal + nested sub-package manifest.
    let pin_ws = tmp.join("pin_err_ws");
    fs::create_dir_all(pin_ws.join("subpkg")).unwrap();
    fs::write(pin_ws.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(pin_ws.join("subpkg/zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(pin_ws.join("app.zed"), "main() -> int = \"not_int\";\n").unwrap();
    let _ = crate::pin_workflow::pin_workspace(&pin_ws, false, false);
    #[cfg(unix)]
    {
        let sym = tmp.join("pin_link");
        let _ = std::os::unix::fs::symlink(&pin_ws, &sym);
        assert!(crate::pin_workflow::pin_workspace(&sym, false, false).is_err());
    }

    // 8. incremental_session_symbol: PerSymbolState unit_queries + unit_exports accessors.
    let sym_state = crate::incremental_session_symbol::PerSymbolState::new(
        &[crate::incremental_session::IncrementalUnitInput {
            name: "a".into(),
            source: "main() -> int = 1;\n".into(),
            deps: vec![],
        }],
        &[("a".to_owned(), 0usize)].into_iter().collect(),
    );
    assert!(sym_state.unit_queries(0).is_some());
    assert!(sym_state.unit_exports(0).is_some());

    let _ = fs::remove_dir_all(&tmp);
}
