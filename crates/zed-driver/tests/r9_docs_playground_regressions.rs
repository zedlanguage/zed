//! Node.js regression runner for P19 W1 (`test_reactive_regressions.mjs`)
//! and W2 (`test_workbench.mjs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;
use std::process::Command;

type TestRes = Result<(), Box<dyn Error>>;

fn run_node_suite(rel: &str, marker: &str) -> TestRes {
    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    let out = Command::new("node").arg(&script).output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "{rel} failed ({}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
        out.status
    );
    assert!(
        stdout.contains(marker),
        "{rel} missing `{marker}` in stdout:\n{stdout}"
    );
    Ok(())
}

#[test]
fn docs_playground_w1_regressions_pass() -> TestRes {
    run_node_suite(
        "docs/site/runtime/test_reactive_regressions.mjs",
        "REACTIVE_REGRESSIONS_OK",
    )
}

#[test]
fn docs_workbench_w2_regressions_pass() -> TestRes {
    run_node_suite("docs/site/test_workbench.mjs", "WORKBENCH_TESTS_OK")
}
