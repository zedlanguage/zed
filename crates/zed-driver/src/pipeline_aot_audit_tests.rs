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
