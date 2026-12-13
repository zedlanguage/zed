//! Unit tests for `cov_json` and `cov`: exact unrounded `95.0%` R/F/L threshold,
//! failing fixtures for Regions, Functions, Lines, absent expected file,
//! feature-gated production files, and end-to-end mock coverage execution.

use std::cell::RefCell;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};

use crate::cov::{
    CovExecutor, CovTools, SystemExecutor, discover_expected_prod_files, enforce_coverage_report,
    find_llvm_tools_in, format_metric, is_test_only_source, meets_min_coverage, normalize_rel_path,
    run_cov, run_cov_with, source_has_prod_fn,
};
use crate::cov_json::{FileCoverage, MetricCounts, extract_json_executable, parse_llvm_cov_export};
use crate::cov_standalone::{
    cov_cargo_invocations, discover_standalone_crates, is_standalone_package_manifest,
    standalone_crate_dirs,
};

fn cov_file(name: &str, r: (u64, u64), f: (u64, u64), l: (u64, u64)) -> FileCoverage {
    FileCoverage {
        filename: name.to_owned(),
        regions: MetricCounts {
            covered: r.0,
            count: r.1,
        },
        functions: MetricCounts {
            covered: f.0,
            count: f.1,
        },
        lines: MetricCounts {
            covered: l.0,
            count: l.1,
        },
    }
}

#[test]
fn unrounded_threshold_and_metric_failure_fixtures() {
    // Exact unrounded 95.0% boundary (`19/20`), zero-item pass, and `94.99%` MUST FAIL!
    assert!(meets_min_coverage(0, 0));
    assert!(meets_min_coverage(19, 20));
    assert!(meets_min_coverage(95, 100));
    assert!(meets_min_coverage(9_500, 10_000));
    assert!(!meets_min_coverage(9_499, 10_000));
    assert!(!meets_min_coverage(18, 20));

    let root = Path::new("/repo");
    let expected = vec![
        PathBuf::from("crates/demo/src/lib.rs"),
        PathBuf::from("crates/demo/src/main.rs"),
        PathBuf::from("crates/demo/src/feat.rs"),
    ];

    // 1. All 3 metrics >= 95.0% unrounded across all expected files -> PASS.
    let ok_obs = vec![
        cov_file(
            "/repo/crates/demo/src/lib.rs",
            (19, 20),
            (20, 20),
            (95, 100),
        ),
        cov_file(
            "/repo/crates/demo/src/main.rs",
            (100, 100),
            (19, 20),
            (19, 20),
        ),
        cov_file("/repo/crates/demo/src/feat.rs", (0, 0), (0, 0), (0, 0)),
    ];
    let ok = enforce_coverage_report(root, &expected, &ok_obs, 2).unwrap();
    assert_eq!(ok.checked_files, 3);
    assert_eq!(ok.binaries_used, 2);

    // 2. Failing fixture for Regions (`9499/10000 = 94.99%` unrounded).
    let mut bad_r = ok_obs.clone();
    bad_r[0].regions = MetricCounts {
        covered: 9_499,
        count: 10_000,
    };
    let err_r = enforce_coverage_report(root, &expected, &bad_r, 2)
        .unwrap_err()
        .to_string();
    assert!(err_r.contains("R=9499/10000"), "unexpected error: {err_r}");

    // 3. Failing fixture for Functions (`18/20 = 90.00%`).
    let mut bad_f = ok_obs.clone();
    bad_f[1].functions = MetricCounts {
        covered: 18,
        count: 20,
    };
    let err_f = enforce_coverage_report(root, &expected, &bad_f, 2)
        .unwrap_err()
        .to_string();
    assert!(err_f.contains("F=18/20"), "unexpected error: {err_f}");

    // 4. Failing fixture for Lines (`949/1000 = 94.90%`).
    let mut bad_l = ok_obs.clone();
    bad_l[0].lines = MetricCounts {
        covered: 949,
        count: 1_000,
    };
    let err_l = enforce_coverage_report(root, &expected, &bad_l, 2)
        .unwrap_err()
        .to_string();
    assert!(err_l.contains("L=949/1000"), "unexpected error: {err_l}");

    // 5. Failing fixture for absent expected production file (e.g., omitted CLI or feature-gated file).
    let missing_obs = vec![ok_obs[0].clone(), ok_obs[1].clone()];
    let err_missing = enforce_coverage_report(root, &expected, &missing_obs, 2)
        .unwrap_err()
        .to_string();
    assert!(
        err_missing.contains("crates/demo/src/feat.rs missing"),
        "unexpected error: {err_missing}"
    );

    // 6. Unexpected observed workspace prod file below 95% also fails; test-only files are skipped.
    let mut extra_bad = ok_obs.clone();
    extra_bad.push(cov_file(
        "/repo/crates/demo/src/extra_prod.rs",
        (1, 2),
        (1, 2),
        (1, 2),
    ));
    extra_bad.push(cov_file(
        "/repo/crates/demo/src/extra_tests.rs",
        (0, 10),
        (0, 10),
        (0, 10),
    ));
    assert!(enforce_coverage_report(root, &expected, &extra_bad, 2).is_err());

    assert!(is_test_only_source(Path::new("src/tests.rs")));
    assert!(is_test_only_source(Path::new("src/foo_tests.rs")));
    assert!(!is_test_only_source(Path::new("src/test_runner.rs")));
    assert!(source_has_prod_fn(
        "#[cfg(feature = \"extra\")]\npub fn f() {}\n"
    ));
    assert!(!source_has_prod_fn(
        "// fn comment()\nmod a;\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}\n"
    ));
}

#[test]
fn parses_llvm_cov_export_json_and_executable_lines_and_rejects_malformed() {
    let export = r#"{
      "data": [{
        "files": [{
          "filename": "/ws/crates/a/src/lib.rs",
          "summary": {
            "branches": {"count": 0, "covered": 0, "percent": 0.0},
            "functions": {"count": 10, "covered": 10, "percent": 100.0},
            "lines": {"count": 40, "covered": 39, "percent": 97.5},
            "regions": {"count": 50, "covered": 48, "percent": 96.0}
          }
        }],
        "totals": {"ok": true, "bad": false, "empty": null, "arr": [], "neg": -1.5e2}
      }],
      "note": "line\n\r\t\"\\\/\u0041é"
    }"#;
    let parsed = parse_llvm_cov_export(export).unwrap();
    assert_eq!(parsed.len(), 1);
    assert_eq!(parsed[0].filename, "/ws/crates/a/src/lib.rs");
    assert_eq!(
        parsed[0].regions,
        MetricCounts {
            count: 50,
            covered: 48
        }
    );
    assert_eq!(
        parsed[0].functions,
        MetricCounts {
            count: 10,
            covered: 10
        }
    );
    assert_eq!(
        parsed[0].lines,
        MetricCounts {
            count: 40,
            covered: 39
        }
    );

    assert_eq!(
        extract_json_executable(r#"{"reason":"compiler-artifact","executable":"/tmp/bin_a"}"#),
        Some("/tmp/bin_a".to_owned())
    );
    assert_eq!(extract_json_executable(r#"{"executable":""}"#), None);
    assert_eq!(extract_json_executable("not json"), None);

    let deep = format!("{}{}", "[".repeat(66), "]".repeat(66));
    for bad in [
        "",
        "{",
        "[]",
        &deep,
        r#"{"data": "bad"}"#,
        r#"{"data": [1]}"#,
        r#"{"data": [{}]}"#,
        r#"{"data": [{"files": [1]}]}"#,
        r#"{"data": [{"files": [{}]}]}"#,
        r#"{"data": [{"files": [{"filename": "a"}]}]}"#,
        r#"{"data": [{"files": [{"filename": "a", "summary": 1}]}]}"#,
        r#"{"data": [{"files": [{"filename": "a", "summary": {}}]}]}"#,
        r#"{"data": [{"files": [{"filename": "a", "summary": {"regions": {"count": "x"}}}]}]}"#,
        r#"{"k": tru}"#,
        r#"{"k": "\z"}"#,
        r#"{"k": "\"#,
        r#"{"k": "\u12"}"#,
        r#"{"k": 999999999999999999999999}"#,
        r#"{"k": [1 2]}"#,
        r#"{"k" 1}"#,
        r#"{"a": 1 "b": 2}"#,
        r#"{"k": "unterminated"#,
        "@",
    ] {
        assert!(
            parse_llvm_cov_export(bad).is_err(),
            "expected malformed JSON `{bad}` to error"
        );
    }
}

type RecordedCall = (String, Vec<String>, Vec<(String, String)>);

struct MockCovExecutor {
    calls: RefCell<Vec<RecordedCall>>,
    export_bytes: Vec<u8>,
    emit_profraw: bool,
    emit_binaries: bool,
    fail_on_call: Option<usize>,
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

fn standalone_export_json(entries: &[(&str, u64)]) -> String {
    let files: Vec<String> = entries
        .iter()
        .map(|(name, covered)| {
            format!(
                r#"{{"filename":"{name}","summary":{{"regions":{{"count":20,"covered":{covered}}},"functions":{{"count":20,"covered":{covered}}},"lines":{{"count":20,"covered":{covered}}}}}}}"#
            )
        })
        .collect();
    format!(r#"{{"data":[{{"files":[{}]}}]}}"#, files.join(","))
}

fn mock_with_export(export: &str, fail_on_call: Option<usize>) -> MockCovExecutor {
    MockCovExecutor {
        calls: RefCell::new(Vec::new()),
        export_bytes: export.as_bytes().to_vec(),
        emit_profraw: true,
        emit_binaries: true,
        fail_on_call,
    }
}

#[test]
fn standalone_excluded_crates_are_discovered_built_run_and_enforced() {
    let base = std::env::temp_dir().join(format!("xtask_cov_standalone_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let p = base.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, body).unwrap();
    };
    write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"crates/demo\"]\n\
         exclude = [\"tools/play\", \"tools/inherit\", \"tools/no_manifest\", \"tools/play\"]\n",
    );
    write("crates/demo/src/lib.rs", "pub fn core_fn() -> u32 { 1 }\n");
    // Standalone self-rooted package (own `[workspace]`): in coverage scope.
    write(
        "tools/play/Cargo.toml",
        "[package]\nname = \"play\"\nversion = \"0.1.0\"\n\n[workspace]\n",
    );
    write("tools/play/src/lib.rs", "pub fn play() -> u32 { 2 }\n");
    write("tools/play/src/lib_tests.rs", "#[test]\nfn t() {}\n");
    // Negative control: excluded package inheriting from the root workspace (no own
    // `[workspace]`, like retained fixture crates) and an excluded path without a manifest.
    write(
        "tools/inherit/Cargo.toml",
        "[package]\nname = \"inherit\"\nversion.workspace = true\n",
    );
    write(
        "tools/inherit/src/lib.rs",
        "pub fn inherit() -> u32 { 3 }\n",
    );
    write(
        "tools/no_manifest/src/lib.rs",
        "pub fn orphan() -> u32 { 4 }\n",
    );

    assert_eq!(
        standalone_crate_dirs(&base).unwrap(),
        vec![PathBuf::from("tools/play")]
    );
    assert_eq!(
        discover_expected_prod_files(&base).unwrap(),
        vec![
            PathBuf::from("crates/demo/src/lib.rs"),
            PathBuf::from("tools/play/src/lib.rs"),
        ]
    );
    assert!(is_standalone_package_manifest("[package]\nname = \"a\"\n[workspace]\n").unwrap());
    assert!(!is_standalone_package_manifest("[workspace]\nmembers = []\n").unwrap());
    assert!(!is_standalone_package_manifest("[package]\nname = \"a\"\n").unwrap());
    assert!(is_standalone_package_manifest("not = = toml").is_err());
    assert!(discover_standalone_crates(&base, &[]).unwrap().is_empty());

    // Workspace-only invocations stay unchanged when no standalone crate exists.
    let ws_only = cov_cargo_invocations(&base, &[], false);
    assert_eq!(
        ws_only,
        vec![vec![
            "test".to_owned(),
            "--workspace".to_owned(),
            "--all-targets".to_owned(),
            "--all-features".to_owned(),
        ]]
    );

    let play_manifest = base.join("tools/play/Cargo.toml").display().to_string();
    let p_demo = base.join("crates/demo/src/lib.rs").display().to_string();
    let p_play = base.join("tools/play/src/lib.rs").display().to_string();
    let tools = CovTools {
        profdata: PathBuf::from("llvm-profdata"),
        cov: PathBuf::from("llvm-cov"),
    };
    let ok_json = standalone_export_json(&[(&p_demo, 20), (&p_play, 19)]);
    let mock_ok = mock_with_export(&ok_json, None);
    let summary = run_cov_with(&base, &tools, &mock_ok).unwrap();
    assert_eq!(summary.checked_files, 2);
    assert_eq!(summary.binaries_used, 3);
    let calls = mock_ok.calls.borrow();
    let standalone_call = |no_run: bool| {
        calls.iter().any(|(p, a, e)| {
            p == "cargo"
                && a.first().map(String::as_str) == Some("test")
                && a.windows(2)
                    .any(|w| w[0] == "--manifest-path" && w[1] == play_manifest)
                && a.contains(&"--all-features".to_owned())
                && a.contains(&"--no-run".to_owned()) == no_run
                && e.iter().any(|(k, _)| k == "LLVM_PROFILE_FILE")
                && e.iter().any(|(k, _)| k == "RUSTFLAGS")
        })
    };
    assert!(standalone_call(true), "standalone crate binaries not built");
    assert!(standalone_call(false), "standalone crate tests not run");
    assert!(calls.iter().any(|(p, a, _)| p == "llvm-cov"
        && a.first().map(String::as_str) == Some("export")
        && a.contains(&"/mock/standalone_bin".to_owned())));
    drop(calls);

    // Negative controls: a standalone production file absent from the export or below
    // 95.0% MUST fail the gate.
    let missing = standalone_export_json(&[(&p_demo, 20)]);
    let err = run_cov_with(&base, &tools, &mock_with_export(&missing, None))
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("tools/play/src/lib.rs missing"),
        "unexpected error: {err}"
    );
    let low = standalone_export_json(&[(&p_demo, 20), (&p_play, 18)]);
    let err = run_cov_with(&base, &tools, &mock_with_export(&low, None))
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("tools/play/src/lib.rs below 95.0%"),
        "unexpected error: {err}"
    );

    // Failure while building (call 2) or running (call 4) the standalone crate propagates.
    for fail_step in [2, 4] {
        assert!(run_cov_with(&base, &tools, &mock_with_export(&ok_json, Some(fail_step))).is_err());
    }

    // A present but malformed excluded manifest fails closed instead of being skipped.
    write("tools/inherit/Cargo.toml", "[package\nname = ");
    assert!(standalone_crate_dirs(&base).is_err());
    assert!(discover_expected_prod_files(&base).is_err());
    assert!(run_cov_with(&base, &tools, &mock_with_export(&ok_json, None)).is_err());
    // A manifest that cannot be read as UTF-8 text also fails closed.
    std::fs::write(base.join("tools/inherit/Cargo.toml"), [0xff_u8, 0xfe]).unwrap();
    assert!(standalone_crate_dirs(&base).is_err());

    let _ = std::fs::remove_dir_all(&base);
}
