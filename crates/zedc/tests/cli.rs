//! Integration test invoking the compiled `zedc` binary directly.

use std::process::Command;

#[test]
fn zedc_binary_info_and_check() {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let out = Command::new(bin).arg("info").output().unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.starts_with("zedc "));
}
