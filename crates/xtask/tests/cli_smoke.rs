//! Integration smoke test executing the compiled `xtask` CLI binary directly so
//! `main()` and argument parsing are exercised under ordinary `cargo test`.
#![forbid(unsafe_code)]

use std::process::Command;

#[test]
fn xtask_cli_check_dag_succeeds() {
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .arg("check-dag")
        .output()
        .expect("failed to execute xtask CLI binary");
    assert!(
        output.status.success(),
        "xtask check-dag failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("check-dag OK"),
        "unexpected xtask stdout: {stdout}"
    );
}
