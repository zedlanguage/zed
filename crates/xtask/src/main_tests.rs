//! Unit tests for `xtask` CLI workspace DAG, layer checks, and command helpers.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::Path;

use anyhow::Result;

use clap::Parser;

use crate::cov::{CovExecutor, SystemExecutor, find_llvm_tools};
use crate::plan_dag::{
    PlanRow, PlanStatus, check_plan_dag, parse_plan_dag, parse_plan_status, summarize_plan_rows,
};
use crate::plan_dag_validate::validate_plan_rows;
use crate::{
    Cli, Task, check_workspace_dag, crate_layer, run_cmd_with, run_task, run_task_with,
    verify_acyclic, workspace_root,
};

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
    if root.join("docs/plan_dag.md").exists() {
        let plan = check_plan_dag(&root).unwrap();
        assert!(plan.total >= 50);
        assert!(plan.done >= 2);
        assert!(plan.sub_parents >= 25);
        assert!(plan.sub_total >= 120);
    }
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
    let mut ok_cov = |_: &Path| Ok(());
    assert!(run_task_with(&root, Task::Check, &rec, &mut ok_cov).is_ok());
    assert!(run_task_with(&root, Task::Bench, &rec, &mut ok_cov).is_ok());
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
    for step in 0..5 {
        let fx = FailingExec {
            fail_at: step,
            count: RefCell::new(0),
        };
        assert!(run_task_with(&root, Task::Check, &fx, &mut ok_cov).is_err());
    }
    let fx_bench = FailingExec {
        fail_at: 0,
        count: RefCell::new(0),
    };
    assert!(run_task_with(&root, Task::Bench, &fx_bench, &mut ok_cov).is_err());
    assert!(run_task_with(&root, Task::Cov, &rec, &mut |_| anyhow::bail!("cov fail")).is_err());
    assert!(
        run_task_with(
            Path::new("/nonexistent_xtask_root"),
            Task::CheckDag,
            &rec,
            &mut ok_cov
        )
        .is_err()
    );
    assert!(
        run_task_with(
            Path::new("/nonexistent_xtask_root"),
            Task::Check,
            &rec,
            &mut ok_cov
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
    let mut noop_cov = |_: &Path| Ok(());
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

#[test]
fn check_interior_mutability_catches_hidden_state_and_respects_exemptions() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Synthetic negative controls for every banned token.
    assert_eq!(
        find_forbidden_interior_mutability("fn f() {}\nstd::thread_local! { static X: u8 = 0; }\n"),
        Some((2, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("use std::cell::RefCell;\n"),
        Some((1, "RefCell"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("struct S(std::sync::Mutex<u32>);\n"),
        Some((1, "Mutex"))
    );
    assert_eq!(
        find_forbidden_interior_mutability(
            "static C: std::sync::OnceLock<u8> = OnceLock::new();\n"
        ),
        Some((1, "OnceLock"))
    );

    // Comments, strings, raw strings, char literals, lifetimes, and #[cfg(test)] tails are ignored.
    let benign = r##"
// thread_local! RefCell Mutex OnceLock
/* nested /* RefCell */ Mutex
   OnceLock */
fn ok<'a>(_x: &'a str) -> (&'static str, char, char) {
    let s = "thread_local! \"RefCell\"\nMutex";
    let raw = r#"OnceLock "RefCell"
Mutex"#;
    let _ = (s, raw);
    ("clean", 'a', '\'')
}
#[cfg(test)]
mod tests {
    thread_local! { static TEST_ONLY: std::cell::RefCell<u32> = const { std::cell::RefCell::new(0) }; }
}
"##;
    assert_eq!(find_forbidden_interior_mutability(benign), None);
    // Spaced macro bang, multiline quoted literal, and unterminated string/raw-string edge cases.
    assert_eq!(
        find_forbidden_interior_mutability("thread_local ! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("let s = \"line1\nline2\";\nlet u = \"unterminated"),
        None
    );
    assert_eq!(
        find_forbidden_interior_mutability("let r = r#\"unterminated raw"),
        None
    );

    // Mid-file `#[cfg(test)]` imports, chained attributes, consts, and test helpers MUST NOT blind
    // scanning of subsequent production code (`use`, `const`, `fn`, `mod` items).
    let mid_file_use_then_prod = r##"
#[cfg(test)]
use std::cell::{self, RefCell};
#[cfg(test)]
#[allow(dead_code)]
// comment before test helper
pub(crate) const TEST_OBJ: S = S { a: [1; 2] };
#[cfg(test)]
pub(crate) fn test_only_helper() {
    let _ = std::sync::Mutex::new(0);
}
#[inline]
pub fn prod_code() {
    thread_local! { static LEAK: u32 = const { 0 }; }
}
"##;
    assert_eq!(
        find_forbidden_interior_mutability(mid_file_use_then_prod),
        Some((14, "thread_local!"))
    );

    // Mid-file `#[cfg(test)]` fn with nested braces followed by clean prod code passes;
    // prod `Mutex` after `#[cfg(test)]` const fn is caught on the exact line.
    let mid_file_const_fn = r##"
#[cfg(test)]
const fn test_const_fn() -> usize { 1 }
pub fn prod_mutex() { let _ = Mutex::new(1); }
"##;
    assert_eq!(
        find_forbidden_interior_mutability(mid_file_const_fn),
        Some((4, "Mutex"))
    );

    // Raw byte (`br"\"`) and raw C (`cr"\"`) strings ending with backslash must not desync scanner!
    let raw_byte_and_c = r##"
pub fn bytes_ok() -> (&'static [u8], &'static std::ffi::CStr) {
    let a = br"\";
    let b = cr#"\""#;
    (a, b)
}
pub fn after_raw_bytes() {
    let _ = RefCell::new(0);
}
"##;
    assert_eq!(
        find_forbidden_interior_mutability(raw_byte_and_c),
        Some((8, "RefCell"))
    );
    assert_eq!(
        find_forbidden_interior_mutability(
            "#![forbid(unsafe_code)]\n#[cfg(unix)]\n#[cfg(not(test))]\nfn ok() {}\n"
        ),
        None
    );

    // End-to-end workspace check rejects synthetic `thread_local!` in a compiler crate,
    // while allowing runtime-exempt `zed-rt`, crates without `src/`, and `*_tests.rs` modules.
    let base = std::env::temp_dir().join(format!("xtask_hygiene_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let path = base.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, body).unwrap();
    };
    write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"syn\", \"rt\", \"empty\"]\n",
    );
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write("syn/Cargo.toml", "[package]\nname = \"zed-syntax\"\n");
    write("rt/Cargo.toml", "[package]\nname = \"zed-rt\"\n");
    write("empty/Cargo.toml", "[package]\nname = \"zed-span\"\n");
    write("rt/src/lib.rs", "use std::sync::Mutex;\npub fn ok() {}\n");
    write("syn/src/sub/foo_tests.rs", "use std::cell::RefCell;\n");
    write("syn/src/sub/notes.txt", "RefCell\n");
    write("syn/src/lib.rs", "pub fn clean() {}\n");
    assert_eq!(check_workspace_dag(&base).unwrap(), 3);

    // Inject synthetic `thread_local!` into compiler crate production source -> MUST FAIL.
    write(
        "syn/src/sub/bad.rs",
        "std::thread_local! { static BAD: u32 = const { 0 }; }\n",
    );
    let err = check_workspace_dag(&base)
        .expect_err("synthetic thread_local! in compiler crate must fail check-dag");
    assert!(
        err.to_string().contains("thread_local!"),
        "unexpected error: {err}"
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn check_interior_mutability_unicode_comments_banned_types_and_line_numbers() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Unicode identifier continuations, non-ASCII char literals, and `'static mut` lifetimes
    // must NOT trigger false positives.
    let unicode_benign = concat!(
        "struct Mutexé(u32);\n",
        "struct éMutex(u32);\n",
        "fn ok(x: &'static mut u32) -> (Mutexé, éMutex, char) { (Mutexé(*x), éMutex(0), 'é') }\n",
    );
    assert_eq!(find_forbidden_interior_mutability(unicode_benign), None);

    // Comment- and newline-separated `thread_local!` and `static mut`.
    assert_eq!(
        find_forbidden_interior_mutability("thread_local\n! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("thread_local /* gap */ ! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("thread_local // gap\n! { static X: u8 = 0; }\n"),
        Some((1, "thread_local!"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("static mut COUNTER: u32 = 0;\n"),
        Some((1, "static mut"))
    );
    assert_eq!(
        find_forbidden_interior_mutability("static /* note */\nmut COUNTER: u32 = 0;\n"),
        Some((1, "static mut"))
    );

    // Expanded forbidden interior-mutability primitives.
    for (src, expected) in [
        ("use std::cell::Cell;\n", "Cell"),
        ("use std::cell::UnsafeCell;\n", "UnsafeCell"),
        ("use std::cell::OnceCell;\n", "OnceCell"),
        ("use std::cell::LazyCell;\n", "LazyCell"),
        ("use std::sync::LazyLock;\n", "LazyLock"),
        ("use std::sync::RwLock;\n", "RwLock"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((1, expected)),
            "failed to reject `{expected}` in `{src}`"
        );
    }

    // `#[cfg(test)]` static mut is skipped, while subsequent production code is scanned.
    let cfg_static_mut = concat!(
        "#[cfg(test)]\n",
        "static mut TEST_ONLY: u32 = 0;\n",
        "pub fn prod() { let _ = Cell::new(0); }\n",
    );
    assert_eq!(
        find_forbidden_interior_mutability(cfg_static_mut),
        Some((3, "Cell"))
    );

    // Escaped newlines (`\\\n` and `\\\r\n`) inside quoted strings keep exact line numbers.
    let escaped_lf = "let s = \"line1\\\nline2\";\nlet _ = Mutex::new(0);\n";
    assert_eq!(
        find_forbidden_interior_mutability(escaped_lf),
        Some((3, "Mutex"))
    );
    let escaped_crlf = "let s = \"line1\\\r\nline2\";\nlet _ = RwLock::new(0);\n";
    assert_eq!(
        find_forbidden_interior_mutability(escaped_crlf),
        Some((3, "RwLock"))
    );

    // Additional `#[cfg(test)]` edge cases (EOF after attr, `pub(crate) type`, block comment,
    // malformed cfg attrs, and non-UTF-8 source file error in `check_workspace_dag`).
    assert_eq!(find_forbidden_interior_mutability("#[cfg(test)]   "), None);
    assert_eq!(
        find_forbidden_interior_mutability(
            "#[cfg(test)] /* doc */ pub(crate) type T = RefCell<u8>;\nlet _ = Mutex::new(0);\n"
        ),
        Some((2, "Mutex"))
    );
    assert_eq!(
        find_forbidden_interior_mutability(
            "#[cfg] #[cfg(test] #[cfg(test)] fn f() { let _ = (1, [2]); }\n#[cfg(test) fn g() {}\n"
        ),
        None
    );

    let bad_base = std::env::temp_dir().join(format!("xtask_hygiene_io_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&bad_base);
    std::fs::create_dir_all(bad_base.join("syn/src")).unwrap();
    std::fs::write(
        bad_base.join("Cargo.toml"),
        "[workspace]\nmembers = [\"syn\"]\n",
    )
    .unwrap();
    std::fs::write(
        bad_base.join("clippy.toml"),
        "allow-unwrap-in-tests = true\n",
    )
    .unwrap();
    std::fs::write(
        bad_base.join("syn/Cargo.toml"),
        "[package]\nname = \"zed-syntax\"\n",
    )
    .unwrap();
    std::fs::write(bad_base.join("syn/src/lib.rs"), [0xffu8, 0xfeu8]).unwrap();
    assert!(check_workspace_dag(&bad_base).is_err());
    let _ = std::fs::remove_dir_all(&bad_base);
}

#[test]
fn check_workspace_rc_arc_hygiene_ban_rejects_refs_and_allows_enum_variants_and_literals() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Forbidden `Rc`/`Arc` type, associated-call, and import forms MUST fail with exact lines.
    for (src, expected_line, expected_tok) in [
        ("struct S(Rc<u32>);\n", 1, "Rc"),
        ("fn f() { let _ = Rc::new(1); }\n", 1, "Rc"),
        ("fn f() { let _ = Rc :: <u8>::new(1); }\n", 1, "Rc"),
        ("struct S(Arc<str>);\n", 1, "Arc"),
        ("fn f() { let _ = Arc::new(1); }\n", 1, "Arc"),
        ("fn f(x: u8) { let _ = Arc::clone(&x); }\n", 1, "Arc"),
        ("use std::rc::Rc;\n", 1, "std::rc::Rc"),
        ("use alloc::rc::Rc;\n", 1, "std::rc::Rc"),
        ("use std::rc::{self, Rc};\n", 1, "std::rc::Rc"),
        ("use std::rc::{Weak, Rc as Shared};\n", 1, "std::rc::Rc"),
        ("use std::sync::Arc;\n", 1, "std::sync::Arc"),
        ("use alloc::sync::Arc;\n", 1, "std::sync::Arc"),
        ("use std::sync::{self, Arc};\n", 1, "std::sync::Arc"),
        (
            "use std::sync::{atomic::Ordering, /* ok */ Arc};\n",
            1,
            "std::sync::Arc",
        ),
        ("fn ok() {}\nlet _ = Arc::new(0);\n", 2, "Arc"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((expected_line, expected_tok)),
            "expected hygiene ban for `{src}`"
        );
    }

    // Benign `Rc(RcPlanError)` enum variant, `Self::Rc(e)`, comments, strings, non-Rc/Arc
    // `std::sync` imports, and `#[cfg(test)]` items MUST pass with zero false positives.
    let benign = r##"
// Rc<u32> Arc<u32> std::rc::Rc std::sync::Arc
/* Arc::new(1) Rc::clone(&x) */
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{self, atomic::{AtomicBool, AtomicU8}};
use std::sync::{MyArc, ArcHelper};
pub enum VerifyErr {
    Rc(RcPlanError),
}
impl VerifyErr {
    pub fn wrap(e: RcPlanError) -> Self {
        let s1 = "Arc<T>";
        let s2 = r#"Rc::new(0) std::sync::Arc"#;
        let _ = (s1, s2, AtomicU64::new(0), AtomicBool::new(false), Ordering::Relaxed);
        match Self::Rc(e) {
            Self::Rc(inner) => Self::Rc(inner),
        }
    }
}
#[cfg(test)]
mod tests {
    use std::rc::Rc;
    use std::sync::Arc;
    fn ok() { let _ = (Rc::new(1), Arc::new(2)); }
}
"##;
    assert_eq!(find_forbidden_interior_mutability(benign), None);
    assert_eq!(
        find_forbidden_interior_mutability("use std::sync::{foo"),
        None
    );

    // End-to-end `check_workspace_dag` allows `Arc` in `zed-rt` and rejects `Rc<T>`/`Arc::new`
    // in non-runtime compiler crates.
    let base = std::env::temp_dir().join(format!("xtask_rc_arc_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let path = base.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, body).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers = [\"res\", \"rt\"]\n");
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write("res/Cargo.toml", "[package]\nname = \"zed-resolve\"\n");
    write("rt/Cargo.toml", "[package]\nname = \"zed-rt\"\n");
    write(
        "rt/src/lib.rs",
        "use std::sync::Arc;\npub fn ok() { let _ = Arc::new(1); }\n",
    );
    write(
        "res/src/lib.rs",
        "pub enum E { Rc(u32) }\npub fn ok() -> E { E::Rc(1) }\n",
    );
    assert_eq!(check_workspace_dag(&base).unwrap(), 2);

    write(
        "res/src/bad.rs",
        "pub fn leak() { let _ = std::sync::Arc::new(1); }\n",
    );
    let err = check_workspace_dag(&base).expect_err("Arc in zed-resolve must fail check-dag");
    assert!(err.to_string().contains("Arc"), "unexpected error: {err}");

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn check_interior_mutability_unicode_xid_continue_and_pattern_whitespace() {
    use crate::hygiene::find_forbidden_interior_mutability;

    // Non-alphanumeric Unicode XID_Continue characters (combining mark U+0301,
    // connector punctuation U+203F, middle dot U+00B7) extend identifiers rather than
    // splitting `Mutex\u{0301}` into a false-positive `Mutex`.
    let xid_benign = concat!(
        "struct Mutex\u{0301}(u32);\n",
        "struct RefCell\u{203F}(u32);\n",
        "struct OnceCell\u{00B7}(u32);\n",
        "fn ok(a: Mutex\u{0301}, b: RefCell\u{203F}, c: OnceCell\u{00B7}) -> u32 { a.0 + b.0 + c.0 }\n",
    );
    assert_eq!(find_forbidden_interior_mutability(xid_benign), None);

    // Rust Pattern_White_Space separators (`\u{000B}`, `\u{000C}`, `\u{0085}`, `\u{200E}`,
    // `\u{200F}`, `\u{2028}`, `\u{2029}`) MUST be skipped like ASCII whitespace so hidden-state
    // and Rc/Arc constructs separated by Pattern_White_Space are always caught.
    for (src, expected_tok) in [
        (
            "thread_local\u{000C}! { static X: u8 = 0; }\n",
            "thread_local!",
        ),
        (
            "thread_local\u{000B}! { static X: u8 = 0; }\n",
            "thread_local!",
        ),
        ("static\u{200E}mut COUNTER: u32 = 0;\n", "static mut"),
        ("static\u{200F}mut COUNTER: u32 = 0;\n", "static mut"),
        ("fn f() { let _ = Rc\u{000C}::new(1); }\n", "Rc"),
        ("struct S(Arc\u{200E}<u8>);\n", "Arc"),
        ("use std::rc\u{0085}::\u{200F}Rc;\n", "std::rc::Rc"),
        ("use std::sync\u{2028}::\u{2029}Arc;\n", "std::sync::Arc"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((1, expected_tok)),
            "Pattern_White_Space must not bypass hygiene ban in `{src:?}`"
        );
    }

    // Pattern_White_Space inside `#[cfg(test)]` attributes is also recognized cleanly.
    let cfg_pws = "#[cfg\u{000B}(\u{200E}test\u{000C})]\nuse std::sync::Mutex;\npub fn ok() {}\n";
    assert_eq!(find_forbidden_interior_mutability(cfg_pws), None);

    // Katakana middle dots (`U+30FB`, `U+FF65`, `Other_ID_Continue`) are valid Rust
    // `XID_Continue` characters (no false positive on `Mutex\u{30FB}` / `Mutex\u{FF65}`),
    // while `U+00B2` (`²`, `No`, NOT `XID_Continue`) MUST NOT extend `Mutex`.
    let xid_middle_dots = concat!(
        "pub struct Mutex\u{30FB};\n",
        "pub struct Mutex\u{FF65};\n",
        "pub fn ok() -> (Mutex\u{30FB}, Mutex\u{FF65}) { (Mutex\u{30FB}, Mutex\u{FF65}) }\n",
    );
    assert_eq!(find_forbidden_interior_mutability(xid_middle_dots), None);
    assert_eq!(
        find_forbidden_interior_mutability("fn bad() { let _ = Mutex\u{00B2}; }\n"),
        Some((1, "Mutex"))
    );

    // Raw-identifier imports (`r#Rc`, `r#Arc`) in direct and grouped `use` paths MUST be caught,
    // while benign raw-identifier imports (`r#Weak`, `r#MyArc`) MUST NOT trigger false positives.
    for (src, expected_tok) in [
        ("use std::rc::r#Rc as MyPtr;\n", "std::rc::Rc"),
        ("use std::sync::r#Arc as MyArc;\n", "std::sync::Arc"),
        ("use std::rc::{Weak, r#Rc as MyPtr};\n", "std::rc::Rc"),
        ("use std::sync::{r#self, r#Arc};\n", "std::sync::Arc"),
    ] {
        assert_eq!(
            find_forbidden_interior_mutability(src),
            Some((1, expected_tok)),
            "raw-ident import must be caught in `{src}`"
        );
    }
    assert_eq!(
        find_forbidden_interior_mutability(
            "use std::rc::{r#Weak, r#};\nuse std::sync::{r#MyArc};\n"
        ),
        None
    );
}

#[test]
fn run_cli_dispatches_lean_baseline_check_and_update() {
    let tmp = std::env::temp_dir().join("zed_xtask_cli_lean_baseline_cov");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("verify/lean")).unwrap();
    std::fs::write(
        tmp.join("verify/lean/ZedVerify.lean"),
        "def inc (n : Nat) : Nat := n + 1\ntheorem inc_eq (n : Nat) : inc n = n + 1 := rfl\n#print axioms inc_eq\n",
    )
    .unwrap();
    let upd = Cli::try_parse_from(["xtask", "update-lean-baseline"]).unwrap();
    assert!(crate::run_cli(&tmp, upd).is_ok());
    let chk = Cli::try_parse_from(["xtask", "check-lean-gate"]).unwrap();
    assert!(crate::run_cli(&tmp, chk).is_ok());
    let _ = std::fs::remove_dir_all(&tmp);
    // Error paths for check-lean-gate, update-lean-baseline, and check-mathjax.
    let missing = tmp.join("does_not_exist");
    assert!(
        crate::run_cli(
            &missing,
            Cli::try_parse_from(["xtask", "check-lean-gate"]).unwrap()
        )
        .is_err()
    );
    assert!(
        crate::run_cli(
            &missing,
            Cli::try_parse_from(["xtask", "update-lean-baseline"]).unwrap()
        )
        .is_err()
    );
    assert!(
        crate::run_cli(
            &missing,
            Cli::try_parse_from(["xtask", "check-mathjax"]).unwrap()
        )
        .is_err()
    );
}
