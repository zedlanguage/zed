//! Unit tests for `xtask` CLI workspace DAG, layer checks, and command helpers.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::Path;

use anyhow::Result;

use clap::Parser;

use crate::cov::{CovExecutor, SystemExecutor, find_llvm_tools};
use crate::plan_dag::{
    PlanRow, PlanStatus, parse_plan_dag, parse_plan_status, summarize_plan_rows,
};
use crate::plan_dag_validate::validate_plan_rows;
use crate::{
    Cli, Task, check_workspace_dag, crate_layer, run_cmd_with, run_task, run_task_with,
    verify_acyclic, workspace_root,
};

pub(super) fn noop_cov(_: &Path) -> Result<()> {
    Ok(())
}

type RecordedCall = (Vec<String>, Vec<(String, String)>);

struct RecordingExec(RefCell<Vec<RecordedCall>>);

impl CovExecutor for RecordingExec {
    fn run_output(
        &self,
        _root: &Path,
        _program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<Vec<u8>> {
        let env_pairs = envs
            .iter()
            .map(|&(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        self.0.borrow_mut().push((args.to_vec(), env_pairs));
        Ok(Vec::new())
    }

    fn run_status(
        &self,
        _root: &Path,
        _program: &Path,
        args: &[String],
        envs: &[(&str, &str)],
    ) -> Result<()> {
        let env_pairs = envs
            .iter()
            .map(|&(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        self.0.borrow_mut().push((args.to_vec(), env_pairs));
        Ok(())
    }
}

#[test]
fn validates_workspace_plan_layers_and_tools() {
    let root = workspace_root();
    assert_eq!(crate_layer("zed-span"), Some(0));
    assert_eq!(crate_layer("zed-ds"), Some(0));
    assert_eq!(crate_layer("zed-kernel"), Some(1));
    assert_eq!(crate_layer("zed-zir"), Some(1));
    assert_eq!(crate_layer("zed-types"), Some(2));
    assert_eq!(crate_layer("zed-opt"), Some(3));
    assert_eq!(crate_layer("zed-rt"), Some(4));
    assert_eq!(crate_layer("xtask"), Some(5));
    assert_eq!(crate_layer("unknown"), None);

    assert_eq!(check_workspace_dag(&root).unwrap(), 22);
    assert!(run_task(&root, Task::CheckDag).is_ok());
    assert!(find_llvm_tools().is_ok());
    assert!(
        run_cmd_with(
            &SystemExecutor,
            &root,
            "true",
            &[],
            &[("XTASK_TEST_ENV", "1")]
        )
        .is_ok()
    );
    assert!(run_cmd_with(&SystemExecutor, &root, "false", &[], &[]).is_err());

    let rec = RecordingExec(RefCell::new(Vec::new()));
    assert!(noop_cov(&root).is_ok());
    assert!(
        RecordingExec(RefCell::new(Vec::new()))
            .run_output(&root, Path::new("true"), &[], &[("K", "V")])
            .is_ok()
    );
    assert!(run_task_with(&root, Task::Check, &rec, &mut noop_cov).is_ok());
    assert!(run_task_with(&root, Task::Bench, &rec, &mut noop_cov).is_ok());
    let mut cov_called = false;
    assert!(
        run_task_with(&root, Task::Cov, &rec, &mut |_| {
            cov_called = true;
            Ok(())
        })
        .is_ok()
    );
    assert!(cov_called);
    // Error-propagation coverage across `run_task_with` branches.
    struct FailingExec {
        fail_at: usize,
        count: RefCell<usize>,
    }
    impl CovExecutor for FailingExec {
        fn run_output(
            &self,
            _: &Path,
            _: &Path,
            _: &[String],
            _: &[(&str, &str)],
        ) -> Result<Vec<u8>> {
            anyhow::bail!("mock output fail")
        }
        fn run_status(&self, _: &Path, _: &Path, _: &[String], _: &[(&str, &str)]) -> Result<()> {
            let mut c = self.count.borrow_mut();
            let cur = *c;
            *c += 1;
            if cur == self.fail_at {
                anyhow::bail!("mock status fail at {cur}");
            }
            Ok(())
        }
    }
    assert!(
        FailingExec {
            fail_at: 0,
            count: RefCell::new(0)
        }
        .run_output(&root, Path::new("true"), &[], &[])
        .is_err()
    );
    for step in 0..5 {
        let fx = FailingExec {
            fail_at: step,
            count: RefCell::new(0),
        };
        assert!(run_task_with(&root, Task::Check, &fx, &mut noop_cov).is_err());
    }
    let fx_bench = FailingExec {
        fail_at: 0,
        count: RefCell::new(0),
    };
    assert!(run_task_with(&root, Task::Bench, &fx_bench, &mut noop_cov).is_err());
    assert!(run_task_with(&root, Task::Cov, &rec, &mut |_| anyhow::bail!("cov fail")).is_err());
    assert!(
        run_task_with(
            Path::new("/nonexistent_xtask_root"),
            Task::CheckDag,
            &rec,
            &mut noop_cov
        )
        .is_err()
    );
    assert!(
        run_task_with(
            Path::new("/nonexistent_xtask_root"),
            Task::Check,
            &rec,
            &mut noop_cov
        )
        .is_err()
    );

    type ExpectedCmd = (
        &'static [&'static str],
        &'static [(&'static str, &'static str)],
    );
    let recorded = rec.0.borrow();
    let expected_cmds: &[ExpectedCmd] = &[
        (&["fmt", "--all", "--", "--check"], &[]),
        (
            &[
                "clippy",
                "--workspace",
                "--all-targets",
                "--all-features",
                "--",
                "-D",
                "warnings",
            ],
            &[],
        ),
        (
            &[
                "test",
                "--workspace",
                "--all-targets",
                "--all-features",
                "--",
                "--test-threads=1",
            ],
            &[],
        ),
        (&["test", "--workspace", "--doc", "--all-features"], &[]),
        (
            &["doc", "--workspace", "--no-deps", "--all-features"],
            &[("RUSTDOCFLAGS", "-D warnings")],
        ),
        (
            &[
                "test",
                "--workspace",
                "--all-features",
                "--profile",
                "bench-test",
                "--",
                "--test-threads=1",
            ],
            &[("ZED_BENCH_REQUIRE_PMU", "1")],
        ),
    ];
    assert_eq!(recorded.len(), expected_cmds.len());
    for ((got_args, got_envs), &(exp_args, exp_envs)) in recorded.iter().zip(expected_cmds) {
        let exp_a: Vec<String> = exp_args.iter().map(|s| (*s).to_owned()).collect();
        let exp_e: Vec<(String, String)> = exp_envs
            .iter()
            .map(|&(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        assert_eq!(got_args, &exp_a);
        assert_eq!(got_envs, &exp_e);
    }
    for sub in ["check-dag", "check", "bench", "cov"] {
        let parsed = Cli::try_parse_from(["xtask", sub]).unwrap();
        assert!(!format!("{parsed:?}").is_empty());
    }
    assert!(Cli::try_parse_from(["xtask", "--unknown-flag"]).is_err());
}

#[test]
fn parses_plan_dag_and_catches_all_malformed_cases() {
    let md = "# Plan\n## Items by level\n| Level | Id | Title | Size | Hard | Needs | Files |\n|---|---|---|---|---|---|---|\n| 0 | A | Done: root | S | no | none | `a` |\n| 1 | B | child | S | no | A | `b` |\n## Trailing\n| 2 | Ignored | x | S | no | B | `c` |\n";
    let rows = parse_plan_dag(md).unwrap();
    assert_eq!(rows.len(), 2);
    assert!(validate_plan_rows(&rows).is_ok());
    assert!(parse_plan_dag("# No section").is_err());

    let dup = vec![rows[0].clone(), rows[0].clone()];
    assert!(validate_plan_rows(&dup).is_err());

    let unknown_need = vec![PlanRow {
        level: 1,
        id: "X".to_owned(),
        title: "x".to_owned(),
        needs: vec!["NOPE".to_owned()],
    }];
    assert!(validate_plan_rows(&unknown_need).is_err());

    let bad_level = vec![
        rows[0].clone(),
        PlanRow {
            level: 5,
            id: "B".to_owned(),
            title: "b".to_owned(),
            needs: vec!["A".to_owned()],
        },
    ];
    assert!(validate_plan_rows(&bad_level).is_err());

    let redundant = vec![
        rows[0].clone(),
        rows[1].clone(),
        PlanRow {
            level: 2,
            id: "C".to_owned(),
            title: "c".to_owned(),
            needs: vec!["A".to_owned(), "B".to_owned()],
        },
    ];
    assert!(validate_plan_rows(&redundant).is_err());

    let cyclic = BTreeMap::from([
        ("A".to_owned(), vec!["B".to_owned()]),
        ("B".to_owned(), vec!["A".to_owned()]),
    ]);
    assert!(verify_acyclic(&cyclic).is_err());

    assert_eq!(parse_plan_status("Done: ok"), PlanStatus::Done);
    assert_eq!(
        parse_plan_status("Verifying [verifier]: ok"),
        PlanStatus::Verifying
    );
    assert_eq!(
        parse_plan_status("Active [w-kernel]: ok"),
        PlanStatus::Active
    );
    assert_eq!(
        parse_plan_status("Blocked [design]: ok"),
        PlanStatus::Blocked
    );
    assert_eq!(parse_plan_status("Deferred: ok"), PlanStatus::Waiting);
    assert_eq!(parse_plan_status("Scheduled item"), PlanStatus::Scheduled);

    let status_rows = vec![
        PlanRow {
            level: 0,
            id: "R0-01".to_owned(),
            title: "Done: root".to_owned(),
            needs: vec![],
        },
        PlanRow {
            level: 1,
            id: "R0-02".to_owned(),
            title: "Verifying [verifier]: span".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
        PlanRow {
            level: 1,
            id: "R0-03".to_owned(),
            title: "Active [w-kernel]: kernel".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
        PlanRow {
            level: 1,
            id: "R0-04".to_owned(),
            title: "Ready item".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
        PlanRow {
            level: 1,
            id: "R0-05".to_owned(),
            title: "Blocked [q]: held".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
        PlanRow {
            level: 2,
            id: "R1-01".to_owned(),
            title: "Waiting on R0-02".to_owned(),
            needs: vec!["R0-02".to_owned()],
        },
    ];
    assert!(validate_plan_rows(&status_rows).is_ok());
    let summary = summarize_plan_rows(&status_rows, &[]);
    assert_eq!(summary.total, 6);
    assert_eq!(summary.done, 1);
    assert_eq!(summary.verifying, 1);
    assert_eq!(summary.active, 1);
    assert_eq!(summary.ready, 1);
    assert_eq!(summary.blocked, 1);

    let bad_done = vec![
        PlanRow {
            level: 0,
            id: "R0-01".to_owned(),
            title: "Active [w]: unfinished".to_owned(),
            needs: vec![],
        },
        PlanRow {
            level: 1,
            id: "R0-02".to_owned(),
            title: "Done: impossible".to_owned(),
            needs: vec!["R0-01".to_owned()],
        },
    ];
    assert!(validate_plan_rows(&bad_done).is_err());
}

#[test]
fn check_workspace_dag_catches_dylib_layer_isolation_and_clippy_violations() {
    let base = std::env::temp_dir().join(format!("xtask_dag_neg_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let path = base.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, body).unwrap();
    };

    // 1. Forbidden dylib
    write("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n");
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write(
        "a/Cargo.toml",
        "[package]\nname = \"zed-span\"\n[lib]\ncrate-type = [\"rlib\", \"dylib\"]\n",
    );
    assert!(check_workspace_dag(&base).is_err());

    // 2. Layer violation (layer 0 -> layer 1)
    write("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\n");
    write(
        "a/Cargo.toml",
        "[package]\nname = \"zed-span\"\n[dependencies]\nzed-kernel = { path = \"../b\" }\n",
    );
    write("b/Cargo.toml", "[package]\nname = \"zed-kernel\"\n");
    assert!(check_workspace_dag(&base).is_err());

    // 3. zed-rt isolation violation
    write(
        "a/Cargo.toml",
        "[package]\nname = \"zed-rt\"\n[dependencies]\nzed-kernel = { path = \"../b\" }\n",
    );
    assert!(check_workspace_dag(&base).is_err());

    // 4. zed-verify isolation violation
    write(
        "a/Cargo.toml",
        "[package]\nname = \"zed-verify\"\n[dependencies]\nzed-opt = { path = \"../b\" }\n",
    );
    write("b/Cargo.toml", "[package]\nname = \"zed-opt\"\n");
    assert!(check_workspace_dag(&base).is_err());

    // 5. Forbidden clippy ignore-interior-mutability exemption
    write("Cargo.toml", "[workspace]\nmembers = [\"b\"]\n");
    write("clippy.toml", "ignore-interior-mutability = [\"Foo\"]\n");
    assert!(check_workspace_dag(&base).is_err());

    // 6. Unassigned DAG layer (internal dependency + package), cyclic workspace DAG,
    // missing clippy.toml, malformed TOML manifests, and missing member manifest.
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\n");
    // `"zed-span"` < `"zz-unknown-pkg"` in BTreeMap order, so dependency layer check fires first.
    write(
        "a/Cargo.toml",
        "[package]\nname = \"zed-span\"\n[dependencies]\nzz-unknown-pkg = { path = \"../b\" }\n",
    );
    write("b/Cargo.toml", "[package]\nname = \"zz-unknown-pkg\"\n");
    assert!(check_workspace_dag(&base).is_err());
    // Same-layer cycle: zed-span <-> zed-intern.
    write(
        "a/Cargo.toml",
        "[package]\nname = \"zed-span\"\n[dependencies]\nzed-intern = { path = \"../b\" }\n",
    );
    write(
        "b/Cargo.toml",
        "[package]\nname = \"zed-intern\"\n[dependencies]\nzed-span = { path = \"../a\" }\n",
    );
    assert!(check_workspace_dag(&base).is_err());
    // Missing clippy.toml fails; absent (retired) docs/plan_dag.md succeeds cleanly,
    // while a malformed docs/plan_dag.md still fails closed under CheckDag / Check.
    write("b/Cargo.toml", "[package]\nname = \"zed-intern\"\n");
    let _ = std::fs::remove_file(base.join("clippy.toml"));
    assert!(check_workspace_dag(&base).is_err());
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    let rec = RecordingExec(RefCell::new(Vec::new()));
    assert!(run_task_with(&base, Task::CheckDag, &rec, &mut noop_cov).is_ok());
    assert!(run_task_with(&base, Task::Check, &rec, &mut noop_cov).is_ok());
    write("docs/plan_dag.md", "malformed without items table\n");
    assert!(run_task_with(&base, Task::CheckDag, &rec, &mut noop_cov).is_err());
    assert!(run_task_with(&base, Task::Check, &rec, &mut noop_cov).is_err());
    write(
        "docs/plan_dag.md",
        "# Plan\n## Items by level\n| Level | Id | Title | Size | Hard | Needs | Files |\n|---|---|---|---|---|---|---|\n| 0 | A | Done: root | S | no | none | `a` |\n",
    );
    assert!(run_task_with(&base, Task::CheckDag, &rec, &mut noop_cov).is_ok());
    assert!(run_task_with(&base, Task::Check, &rec, &mut noop_cov).is_ok());
    let _ = std::fs::remove_file(base.join("docs/plan_dag.md"));

    write("Cargo.toml", "[workspace]\nmembers = [\"b\"]\n");
    write("b/Cargo.toml", "[package]\nname = \"unknown-pkg\"\n");
    assert!(check_workspace_dag(&base).is_err());
    write("b/Cargo.toml", "not valid toml ===\n");
    assert!(check_workspace_dag(&base).is_err());
    write("Cargo.toml", "not valid toml ===\n");
    assert!(check_workspace_dag(&base).is_err());
    write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"missing_member\"]\n",
    );
    assert!(check_workspace_dag(&base).is_err());

    let _ = std::fs::remove_dir_all(&base);
}
