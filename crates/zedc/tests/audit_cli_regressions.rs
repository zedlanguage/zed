//! Regression tests for CLI manifest capability enforcement and LSP framing DoS protection.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> Result<PathBuf, Box<dyn Error>> {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zedc_cli_audit_{label}_{}_{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn zedc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_zedc")
}

#[test]
fn zedc_run_shebang_cannot_escalate_past_manifest_grants() -> TestRes {
    let dir = fresh_temp_dir("shebang_escalate")?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    // Program requires `@capability("clock")`, which `zed.manifest` does NOT grant.
    let body = "@capability(\"clock\")\nmain() -> int = 42;\n";
    let plain_path = dir.join("plain.zed");
    let shebang_path = dir.join("shebang.zed");
    fs::write(&plain_path, body)?;
    fs::write(&shebang_path, format!("#!/usr/bin/env zedc\n{body}"))?;

    let plain_out = Command::new(zedc_bin())
        .arg("run")
        .arg(&plain_path)
        .output()?;
    let plain_err = String::from_utf8_lossy(&plain_out.stderr);
    assert!(
        !plain_out.status.success() && plain_err.contains("E_CAP_UNGRANTED"),
        "plain.zed without clock grant must be denied by zed.manifest; stderr={plain_err:?}"
    );

    let shebang_out = Command::new(zedc_bin())
        .arg("run")
        .arg(&shebang_path)
        .output()?;
    let shebang_err = String::from_utf8_lossy(&shebang_out.stderr);
    assert!(
        !shebang_out.status.success() && shebang_err.contains("E_CAP_UNGRANTED"),
        "shebang.zed inside manifest package must NOT bypass zed.manifest; status={} stdout={:?} stderr={shebang_err:?}",
        shebang_out.status,
        String::from_utf8_lossy(&shebang_out.stdout),
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn zedc_lsp_rejects_oversized_content_length_frame() -> TestRes {
    let mut child = Command::new(zedc_bin())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;

    if let Some(stdin) = child.stdin.as_mut() {
        // 512 MiB declared Content-Length with 0 body bytes: must be rejected
        // immediately by a frame-size cap instead of attempting a 512 MiB allocation.
        stdin.write_all(b"Content-Length: 536870912\r\n\r\n")?;
    }

    let output = child.wait_with_output()?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success(),
        "oversized LSP Content-Length must fail cleanly"
    );
    assert!(
        stdout.contains("exceeds maximum"),
        "expected explicit max-frame-size JSON-RPC rejection, got stdout: {stdout:?}"
    );
    Ok(())
}
