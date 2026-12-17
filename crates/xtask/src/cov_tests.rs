//! Unit tests for `cov_json` and `cov`: exact unrounded `95.0%` R/F/L threshold,
//! failing fixtures for Regions, Functions, Lines, absent expected file,
//! feature-gated production files, and end-to-end mock coverage execution.

use crate::cov_ext_tests::MockCovExecutor;
use std::cell::RefCell;
use std::path::{Path, PathBuf};

use crate::cov::{
    CovTools, discover_expected_prod_files, enforce_coverage_report, is_test_only_source,
    meets_min_coverage, run_cov_with, source_has_prod_fn,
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

pub(super) type RecordedCall = (String, Vec<String>, Vec<(String, String)>);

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
