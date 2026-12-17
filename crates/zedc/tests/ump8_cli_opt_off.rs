//! End-to-end CLI tests for UMP-8 max-opt defaults and explicit `--opt off`.
#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn zedc_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_zedc"))
}

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("zedc_ump8_cli_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn zedc_run_and_build_honor_max_opt_default_and_explicit_opt_off()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = temp_dir("opt_off")?;
    let src = dir.join("prog.zed");
    fs::write(&src, "main() -> int = 42;\n")?;

    let run_max = Command::new(zedc_bin())
        .args(["run", src.to_str().ok_or("non-utf8 path")?])
        .output()?;
    assert!(run_max.status.success());
    assert_eq!(String::from_utf8_lossy(&run_max.stdout).trim(), "42");

    let run_off = Command::new(zedc_bin())
        .args(["run", "--opt", "off", src.to_str().ok_or("non-utf8 path")?])
        .output()?;
    assert!(run_off.status.success());
    assert_eq!(String::from_utf8_lossy(&run_off.stdout).trim(), "42");

    let out_off = dir.join("prog_off_bin");
    let build_off = Command::new(zedc_bin())
        .args([
            "build",
            "--opt",
            "off",
            src.to_str().ok_or("non-utf8 path")?,
            "-o",
            out_off.to_str().ok_or("non-utf8 path")?,
        ])
        .output()?;
    assert!(build_off.status.success());
    assert!(out_off.exists());

    let p_str = src.to_str().ok_or("non-utf8 path")?;
    let out_str = out_off.to_str().ok_or("non-utf8 path")?;

    // Exercise replay missing-args error, test, wasm/target/gpu/pure-zed dispatch in lib.rs & commands.rs.
    let replay_err = Command::new(zedc_bin()).args(["replay", p_str]).output()?;
    assert!(!replay_err.status.success());

    let test_cmd = Command::new(zedc_bin()).args(["test", p_str]).output()?;
    assert!(test_cmd.status.success());

    for argv in [
        vec!["--standalone", "run", p_str],
        vec!["--wasi", "run", p_str],
        vec!["--target", "wasm", "--standalone", "run", p_str],
        vec!["--target", "wasm", "run", p_str],
        vec!["--target", "wasm", "build", p_str, "-o", out_str],
        vec![
            "--target",
            "wasm32-wasi",
            "build",
            "/nonexistent_ump8.zed",
            "-o",
            out_str,
        ],
        vec!["--target", "bogus-target", "run", p_str],
        vec![
            "--target",
            "gpu",
            "build",
            "/nonexistent_ump8.zed",
            "-o",
            out_str,
        ],
        vec![
            "build",
            "--backend",
            "pure-zed",
            "/nonexistent_ump8.zed",
            "-o",
            out_str,
        ],
        vec![
            "build",
            "--target",
            "wasm",
            "/nonexistent_ump8.zed",
            "-o",
            out_str,
        ],
        vec![
            "build",
            "--target",
            "gpu",
            "/nonexistent_ump8.zed",
            "-o",
            out_str,
        ],
        vec![
            "build",
            "--target",
            "wasm32-wasi",
            "/nonexistent_ump8.zed",
            "-o",
            out_str,
        ],
        vec!["doc", p_str],
        vec!["diff", p_str, p_str],
        vec!["kernel", "verify", p_str],
    ] {
        let _ = Command::new(zedc_bin()).args(&argv).output();
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
