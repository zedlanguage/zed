//! Live `zedc query --holes [--json] [--dot-assign]` CLI binary integration tests (`R9-04c`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

type TestRes = Result<(), Box<dyn Error>>;

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zedc-r9-holes-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn zedc_query_holes_json_and_plain_legacy_and_dot_assign() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let dir = temp_dir("cli")?;

    let legacy_file = dir.join("legacy_holes.zed");
    fs::write(
        &legacy_file,
        "f(x: int) -> ? = x + 1;\ng(n: int, s: Utf8String) -> int = ?;\n",
    )?;
    let out_json = Command::new(bin)
        .args(["query", "--holes", "--json"])
        .arg(&legacy_file)
        .output()?;
    assert!(
        out_json.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let stdout = String::from_utf8(out_json.stdout)?;
    assert!(stdout.contains("\"holes\":["));
    assert!(stdout.contains("\"kind\":\"type\""));
    assert!(stdout.contains("\"kind\":\"expr\""));
    assert!(stdout.contains("\"enclosing\":\"f\""));
    assert!(stdout.contains("\"enclosing\":\"g\""));
    assert!(stdout.contains("\"expected_type\":\"int\""));
    assert!(stdout.contains("\"name\":\"n\""));
    assert!(!stdout.contains("\"name\":\"s\""));

    let dot_file = dir.join("dot_holes.zed");
    fs::write(
        &dot_file,
        "compute(a: int) -> ? {\n  b = a + 1;\n  b\n}\nfill(a: int) -> int {\n  b = a * 2;\n  ?\n}\n",
    )?;
    let out_dot = Command::new(bin)
        .args(["query", "--holes", "--dot-assign", "--json"])
        .arg(&dot_file)
        .output()?;
    assert!(
        out_dot.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_dot.stderr)
    );
    let dot_stdout = String::from_utf8(out_dot.stdout)?;
    assert!(dot_stdout.contains("\"enclosing\":\"compute\""));
    assert!(dot_stdout.contains("\"enclosing\":\"fill\""));
    assert!(dot_stdout.contains("\"name\":\"a\""));
    assert!(dot_stdout.contains("\"name\":\"b\""));

    let out_plain = Command::new(bin)
        .args(["query", "--holes", "--dot-assign"])
        .arg(&dot_file)
        .output()?;
    assert!(out_plain.status.success());
    let plain_stdout = String::from_utf8(out_plain.stdout)?;
    assert!(plain_stdout.contains("holes: 2"));
    assert!(plain_stdout.contains("[type] in `compute`"));
    assert!(plain_stdout.contains("[expr] in `fill`"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
