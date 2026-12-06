//! End-to-end CLI binary integration tests for `zedc rewrite --verify-equiv`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static BIN_SEQ: AtomicU64 = AtomicU64::new(0);

#[test]
fn zedc_cli_rewrite_verify_equiv_positive_and_fail_closed() -> TestRes {
    let seq = BIN_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zedc-bin-rw-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let file = dir.join("sample.zed");
    let orig = "add0(x: int) -> int = x + 0;\nmain() -> int = add0(42);\n";
    fs::write(&file, orig)?;

    let bin = env!("CARGO_BIN_EXE_zedc");
    let ok = Command::new(bin)
        .args(["rewrite", "$A + 0", "--to", "$A"])
        .arg(&file)
        .args(["--verify-equiv", "--json", "--apply"])
        .output()?;
    assert!(
        ok.status.success(),
        "expected exit 0, stderr={}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let stdout = String::from_utf8(ok.stdout)?;
    assert!(stdout.contains("\"schema\":\"zedc.rewrite.v1\""));
    assert!(stdout.contains("\"verified\":true"));
    assert!(stdout.contains("\"applied\":true"));
    let updated = fs::read_to_string(&file)?;
    assert!(!updated.contains("+ 0"));

    // Corrupted candidate via --after-file MUST exit non-zero and leave file untouched!
    let corrupt = dir.join("corrupt.zed");
    fs::write(
        &corrupt,
        "add0(x: int) -> int = x + 7;\nmain() -> int = add0(42);\n",
    )?;
    let fail = Command::new(bin)
        .arg("rewrite")
        .arg(&file)
        .arg("--after-file")
        .arg(&corrupt)
        .args(["--verify-equiv", "--apply", "--json"])
        .output()?;
    assert!(!fail.status.success(), "corrupted rewrite must fail closed");
    let stderr = String::from_utf8(fail.stderr)?;
    assert!(stderr.contains("zedc.rewrite.error.v1"));
    assert!(stderr.contains("counterexample_inputs"));
    assert_eq!(fs::read_to_string(&file)?, updated);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
