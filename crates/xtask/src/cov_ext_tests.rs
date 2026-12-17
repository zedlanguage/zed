//! Extended mock-executor coverage tests for `cov`.

use std::cell::RefCell;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};

use crate::cov::{
    CovExecutor, CovTools, SystemExecutor, discover_expected_prod_files, find_llvm_tools_in,
    format_metric, is_test_only_source, normalize_rel_path, run_cov, run_cov_with,
};
use crate::cov_json::MetricCounts;
use crate::cov_tests::RecordedCall;

pub(super) struct MockCovExecutor {
    pub(super) calls: RefCell<Vec<RecordedCall>>,
    pub(super) export_bytes: Vec<u8>,
    pub(super) emit_profraw: bool,
    pub(super) emit_binaries: bool,
    pub(super) fail_on_call: Option<usize>,
}

impl MockCovExecutor {
    fn check_fail(&self) -> Result<()> {
        let idx = self.calls.borrow().len().saturating_sub(1);
        if self.fail_on_call == Some(idx) {
            bail!("mock forced failure on call {idx}");
        }
        Ok(())
    }

    fn profraw_dir_from_envs(envs: &[(&str, &str)]) -> Option<PathBuf> {
        envs.iter()
            .find(|&&(k, _)| k == "LLVM_PROFILE_FILE")
            .and_then(|&(_, v)| Path::new(v).parent().map(Path::to_path_buf))
    }
}

impl CovExecutor for MockCovExecutor {
    fn run_output(
        &self,
        _root: &Path,
        program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<Vec<u8>> {
        let prog = program.to_string_lossy().into_owned();
        let owned_envs: Vec<(String, String)> = envs
            .iter()
            .map(|&(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        self.calls
            .borrow_mut()
            .push((prog.clone(), args.to_vec(), owned_envs));
        self.check_fail()?;
        if prog == "cargo" {
            // Simulate a build script / proc-macro writing a build-time profraw into prof_dir.
            if let Some(dir) = Self::profraw_dir_from_envs(envs)
                && dir.is_dir()
            {
                let _ = std::fs::write(dir.join("build_script.profraw"), b"build-profraw");
            }
            if !self.emit_binaries {
                return Ok(Vec::new());
            }
            if args.iter().any(|a| a == "--manifest-path") {
                return Ok(
                    br#"{"reason":"compiler-artifact","executable":"/mock/standalone_bin"}
"#
                    .to_vec(),
                );
            }
            if args.iter().any(|a| a == "--bins") {
                return Ok(
                    br#"{"reason":"compiler-artifact","executable":"/mock/cli_bin"}
{"reason":"compiler-artifact","executable":"/mock/test_bin"}
"#
                    .to_vec(),
                );
            }
            return Ok(
                br#"{"reason":"compiler-artifact","executable":"/mock/test_bin"}
"#
                .to_vec(),
            );
        }
        if args.iter().any(|a| a == "export") {
            return Ok(self.export_bytes.clone());
        }
        bail!("unexpected mock output call: {prog} {args:?}")
    }

    fn run_status(
        &self,
        _root: &Path,
        program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<()> {
        let prog = program.to_string_lossy().into_owned();
        let owned_envs: Vec<(String, String)> = envs
            .iter()
            .map(|&(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        self.calls
            .borrow_mut()
            .push((prog.clone(), args.to_vec(), owned_envs));
        self.check_fail()?;
        if prog == "cargo"
            && args.first().map(String::as_str) == Some("test")
            && self.emit_profraw
            && let Some(dir) = Self::profraw_dir_from_envs(envs)
        {
            std::fs::write(dir.join("mock.profraw"), b"profraw")?;
        }
        Ok(())
    }
}

#[test]
fn run_cov_with_enforces_all_features_cli_binaries_and_feature_gated_files() {
    let base = std::env::temp_dir().join(format!("xtask_cov_mock_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let p = base.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, body).unwrap();
    };
    write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"crates/demo\", \"crates/no_src\"]\n",
    );
    write(
        "crates/demo/src/lib.rs",
        "pub fn core_fn() -> u32 { 1 }\n#[cfg(feature = \"extra\")]\npub mod feat;\n",
    );
    write("crates/demo/src/main.rs", "fn main() {}\n");
    write(
        "crates/demo/src/sub/feat.rs",
        "#[cfg(feature = \"extra\")]\npub fn feature_gated() -> u32 { 2 }\n",
    );
    write("crates/demo/src/feat_tests.rs", "#[test]\nfn t() {}\n");

    let discovered = discover_expected_prod_files(&base).unwrap();
    assert_eq!(
        discovered,
        vec![
            PathBuf::from("crates/demo/src/lib.rs"),
            PathBuf::from("crates/demo/src/main.rs"),
            PathBuf::from("crates/demo/src/sub/feat.rs"),
        ]
    );
    assert_eq!(
        normalize_rel_path(Path::new("/unrelated"), Path::new("rel/a.rs")),
        PathBuf::from("rel/a.rs")
    );
    assert!(!is_test_only_source(Path::new("/")));

    // Exercise `SystemExecutor` (`run_output` and `run_status`, success, exit failure, and spawn error)
    // and `find_llvm_tools_in` (empty dir and nonexistent dir).
    assert!(
        SystemExecutor
            .run_output(&base, Path::new("true"), &[], &[("XTASK_COV_ENV", "1")])
            .is_ok()
    );
    assert!(
        SystemExecutor
            .run_output(&base, Path::new("false"), &[], &[])
            .is_err()
    );
    assert!(
        SystemExecutor
            .run_output(&base, Path::new("/nonexistent_zed_xtask_cmd"), &[], &[])
            .is_err()
    );
    assert!(
        SystemExecutor
            .run_status(&base, Path::new("true"), &[], &[("XTASK_COV_ENV", "1")])
            .is_ok()
    );
    assert!(
        SystemExecutor
            .run_status(&base, Path::new("false"), &[], &[])
            .is_err()
    );
    assert!(
        SystemExecutor
            .run_status(&base, Path::new("/nonexistent_zed_xtask_cmd"), &[], &[])
            .is_err()
    );
    assert!(find_llvm_tools_in(&base).is_err());
    assert!(find_llvm_tools_in(&base.join("does_not_exist")).is_err());
    // Exercise canonicalize path-normalization branch via `/crates/..` non-canonical root prefix
    // and zero-count metric formatting.
    let dotdot_root = base.join("crates/..");
    assert_eq!(
        normalize_rel_path(&dotdot_root, &base.join("crates/demo/src/lib.rs")),
        PathBuf::from("crates/demo/src/lib.rs")
    );
    assert_eq!(
        format_metric(
            "R",
            MetricCounts {
                count: 0,
                covered: 0
            }
        ),
        "R=0/0 (100.00%)"
    );
    assert!(discover_expected_prod_files(&base.join("does_not_exist")).is_err());
    let bad_toml_dir = base.join("bad_toml");
    std::fs::create_dir_all(&bad_toml_dir).unwrap();
    std::fs::write(bad_toml_dir.join("Cargo.toml"), "invalid === toml").unwrap();
    assert!(discover_expected_prod_files(&bad_toml_dir).is_err());
    // Also exercise `run_cov` wrapper cleanly on an isolated temp dir without a Cargo workspace.
    let empty_dir = base.join("empty_for_run_cov");
    std::fs::create_dir_all(&empty_dir).unwrap();
    assert!(run_cov(&empty_dir).is_err());

    let tools = CovTools {
        profdata: PathBuf::from("llvm-profdata"),
        cov: PathBuf::from("llvm-cov"),
    };
    let p_lib = base.join("crates/demo/src/lib.rs").display().to_string();
    let p_main = base.join("crates/demo/src/main.rs").display().to_string();
    let p_feat = base
        .join("crates/demo/src/sub/feat.rs")
        .display()
        .to_string();

    let ok_json = format!(
        r#"{{"data":[{{"files":[
            {{"filename":"{p_lib}","summary":{{"regions":{{"count":20,"covered":19}},"functions":{{"count":20,"covered":20}},"lines":{{"count":20,"covered":19}}}}}},
            {{"filename":"{p_main}","summary":{{"regions":{{"count":20,"covered":20}},"functions":{{"count":20,"covered":20}},"lines":{{"count":20,"covered":20}}}}}},
            {{"filename":"{p_feat}","summary":{{"regions":{{"count":20,"covered":19}},"functions":{{"count":20,"covered":19}},"lines":{{"count":20,"covered":19}}}}}}
        ]}}]}}"#
    );
    let mock_ok = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: ok_json.as_bytes().to_vec(),
        emit_profraw: true,
        emit_binaries: true,
        fail_on_call: None,
    };
    let summary = run_cov_with(&base, &tools, &mock_ok).unwrap();
    assert_eq!(summary.checked_files, 3);
    assert_eq!(summary.binaries_used, 2);
    // Per-invocation profraw/profdata staging dir is cleaned up completely on return,
    // and the legacy shared `build/cov/raw` / `build/cov/workspace.profdata` are never created.
    assert!(!base.join("build/cov/raw").exists());
    assert!(!base.join("build/cov/workspace.profdata").exists());
    let target_entries = std::fs::read_dir(base.join("build/cov/target"))
        .unwrap()
        .count();
    assert_eq!(
        target_entries, 0,
        "RAII guard must remove invocation profraw dir on success"
    );

    // Verify `--all-features`, `--bins`, unique per-invocation `LLVM_PROFILE_FILE` inside
    // `build/cov/target/profraw-xtask-<pid>-<nonce>/raw/zed-%p-%m.profraw`, and build-time
    // `.profraw` purge.
    let prof_prefix = base
        .join(format!(
            "build/cov/target/profraw-xtask-{}-",
            std::process::id()
        ))
        .to_string_lossy()
        .into_owned();
    let calls = mock_ok.calls.borrow();
    let observed_prof_env = calls
        .iter()
        .find_map(|(_, _, e)| {
            e.iter()
                .find(|(k, _)| k == "LLVM_PROFILE_FILE")
                .map(|(_, v)| v.clone())
        })
        .unwrap();
    assert!(
        observed_prof_env.starts_with(&prof_prefix)
            && observed_prof_env.ends_with("/raw/zed-%p-%m.profraw"),
        "unexpected per-invocation LLVM_PROFILE_FILE: {observed_prof_env}"
    );
    let has_prof_env = |envs: &[(String, String)]| {
        envs.iter()
            .any(|(k, v)| k == "LLVM_PROFILE_FILE" && v == &observed_prof_env)
    };
    assert!(calls.iter().any(|(p, a, e)| p == "cargo"
        && a.first().map(String::as_str) == Some("test")
        && a.contains(&"--no-run".to_owned())
        && a.contains(&"--all-features".to_owned())
        && has_prof_env(e)));
    assert!(calls.iter().any(|(p, a, e)| p == "cargo"
        && a.first().map(String::as_str) == Some("build")
        && a.contains(&"--all-features".to_owned())
        && a.contains(&"--bins".to_owned())
        && has_prof_env(e)));
    assert!(calls.iter().any(|(p, a, e)| p == "cargo"
        && a.first().map(String::as_str) == Some("test")
        && !a.contains(&"--no-run".to_owned())
        && a.contains(&"--all-features".to_owned())
        && has_prof_env(e)));
    let run_dir_prefix = observed_prof_env
        .strip_suffix("/raw/zed-%p-%m.profraw")
        .unwrap();
    let expected_merged = format!("{run_dir_prefix}/workspace.profdata");
    assert!(calls.iter().any(|(p, a, _)| p == "llvm-profdata"
        && a.contains(&expected_merged)
        && a.iter().all(|arg| !arg.ends_with("build_script.profraw"))));
    assert!(calls.iter().any(|(p, a, _)| p == "llvm-cov"
        && a.first().map(String::as_str) == Some("export")
        && a.contains(&"--summary-only".to_owned())
        && a.contains(&"/mock/cli_bin".to_owned())
        && a.contains(&"/mock/test_bin".to_owned())));
    drop(calls);

    // Concurrent invocations on the same root MUST receive distinct staging dirs and
    // never interfere with or delete each other's raw profiles or merged profdata.
    let (res_a, res_b) = std::thread::scope(|s| {
        let base_ref = &base;
        let tools_ref = &tools;
        let json_ref = &ok_json;
        let h1 = s.spawn(move || {
            let m = MockCovExecutor {
                calls: RefCell::new(Vec::new()),
                export_bytes: json_ref.as_bytes().to_vec(),
                emit_profraw: true,
                emit_binaries: true,
                fail_on_call: None,
            };
            let sum = run_cov_with(base_ref, tools_ref, &m).unwrap();
            let env_val = m.calls.borrow()[0]
                .2
                .iter()
                .find(|(k, _)| k == "LLVM_PROFILE_FILE")
                .map(|(_, v)| v.clone())
                .unwrap();
            (sum, env_val)
        });
        let h2 = s.spawn(move || {
            let m = MockCovExecutor {
                calls: RefCell::new(Vec::new()),
                export_bytes: json_ref.as_bytes().to_vec(),
                emit_profraw: true,
                emit_binaries: true,
                fail_on_call: None,
            };
            let sum = run_cov_with(base_ref, tools_ref, &m).unwrap();
            let env_val = m.calls.borrow()[0]
                .2
                .iter()
                .find(|(k, _)| k == "LLVM_PROFILE_FILE")
                .map(|(_, v)| v.clone())
                .unwrap();
            (sum, env_val)
        });
        (h1.join().unwrap(), h2.join().unwrap())
    });
    assert_eq!(res_a.0.checked_files, 3);
    assert_eq!(res_b.0.checked_files, 3);
    assert_ne!(
        res_a.1, res_b.1,
        "concurrent xtask cov runs must use distinct per-invocation profile directories"
    );
    assert_ne!(res_a.1, observed_prof_env);

    // Exercise failure propagation at each pipeline stage (build test/bin, cargo test, merge,
    // report, export), verifying RAII Drop guard cleans up the staging dir on EVERY error!
    for fail_step in 0..6 {
        let mock_fail = MockCovExecutor {
            calls: RefCell::new(Vec::new()),
            export_bytes: ok_json.as_bytes().to_vec(),
            emit_profraw: true,
            emit_binaries: true,
            fail_on_call: Some(fail_step),
        };
        assert!(run_cov_with(&base, &tools, &mock_fail).is_err());
        assert_eq!(
            std::fs::read_dir(base.join("build/cov/target"))
                .unwrap()
                .count(),
            0,
            "RAII guard leaked profraw dir after failure at stage {fail_step}"
        );
    }
    let mock_bad_utf8 = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: vec![0xff, 0xfe],
        emit_profraw: true,
        emit_binaries: true,
        fail_on_call: None,
    };
    assert!(run_cov_with(&base, &tools, &mock_bad_utf8).is_err());
    let mock_bad_json = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: b"not-json".to_vec(),
        emit_profraw: true,
        emit_binaries: true,
        fail_on_call: None,
    };
    assert!(run_cov_with(&base, &tools, &mock_bad_json).is_err());

    // Feature-gated file absent from export (simulating missing `--all-features`) -> MUST FAIL!
    let missing_feat_json = format!(
        r#"{{"data":[{{"files":[
            {{"filename":"{p_lib}","summary":{{"regions":{{"count":20,"covered":20}},"functions":{{"count":20,"covered":20}},"lines":{{"count":20,"covered":20}}}}}},
            {{"filename":"{p_main}","summary":{{"regions":{{"count":20,"covered":20}},"functions":{{"count":20,"covered":20}},"lines":{{"count":20,"covered":20}}}}}}
        ]}}]}}"#
    );
    let mock_missing = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: missing_feat_json.as_bytes().to_vec(),
        emit_profraw: true,
        emit_binaries: true,
        fail_on_call: None,
    };
    assert!(run_cov_with(&base, &tools, &mock_missing).is_err());

    // Missing binaries and missing profraw files also fail cleanly.
    let mock_no_bins = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: Vec::new(),
        emit_profraw: true,
        emit_binaries: false,
        fail_on_call: None,
    };
    assert!(run_cov_with(&base, &tools, &mock_no_bins).is_err());

    let mock_no_prof = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: Vec::new(),
        emit_profraw: false,
        emit_binaries: true,
        fail_on_call: None,
    };
    assert!(run_cov_with(&base, &tools, &mock_no_prof).is_err());

    // Also test discover_expected_prod_files error after export succeeds by using `bad_toml_dir`.
    let mock_bad_root = MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: ok_json.as_bytes().to_vec(),
        emit_profraw: true,
        emit_binaries: true,
        fail_on_call: None,
    };
    assert!(run_cov_with(&bad_toml_dir, &tools, &mock_bad_root).is_err());

    let _ = std::fs::remove_dir_all(&base);
}
