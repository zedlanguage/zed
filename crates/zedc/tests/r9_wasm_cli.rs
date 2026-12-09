//! CLI, Preview 1 byte streams, guest status and standalone exports.
#![forbid(unsafe_code)]

use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use zed_driver::{OracleConfig, SyntaxMode, verify_cli_differential_with_mode};

type TestRes = Result<(), Box<dyn Error>>;
struct Files(PathBuf);
impl Drop for Files {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn dir(label: &str) -> Result<Files, Box<dyn Error>> {
    let path = std::env::temp_dir().join(format!("zed-wasm-{label}-{}", std::process::id()));
    fs::create_dir(&path)?;
    Ok(Files(path))
}
fn cli(root: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(root)
        .args(args)
        .output()
}
fn ok(out: &Output) {
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn preview1_streams_and_status_match_reference() -> TestRes {
    let files = dir("stdio")?;
    let src = r#"main(m: MainArgs) -> int {
        arg = m.args[1] else #outOfBounds -> "absent";
        m.stdout <- "π:" ++ arg;
        m.stderr <- "err\n";
        27
    }"#;
    fs::write(files.0.join("main.zed"), src)?;
    let reference = verify_cli_differential_with_mode(
        "wasm_stdio",
        src,
        &["main.zed", "λ"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(reference.kernel_stdout, "π:λ".as_bytes());
    assert_eq!(reference.kernel_stderr, b"err\n");
    assert_eq!(reference.exit_code, 27);
    assert!(reference.aot_size_bytes < 1_000_000);
    let args = [
        "build",
        "main.zed",
        "--target",
        "wasm",
        "--backend",
        "wami",
        "--wasi",
        "--dot-assign",
        "-o",
        "out.wasm",
    ];
    ok(&cli(&files.0, &args)?);
    let bin = files.0.join("out.wasm");
    assert!(fs::metadata(&bin)?.len() < 65536);
    ok(&Command::new("wasm-opt")
        .args(["--enable-simd", "--enable-bulk-memory"])
        .arg(&bin)
        .args(["-o", "/dev/null"])
        .output()?);
    let wt = Command::new("wasmtime")
        .args(["run", "--argv0", "main.zed"])
        .arg(&bin)
        .arg("λ")
        .output()?;
    let js = r#"const {WASI}=require('node:wasi');
    const w=new WASI({version:'preview1',args:['main.zed','λ'],returnOnExit:true});
    WebAssembly.instantiate(require('node:fs').readFileSync(process.argv[1]),w.getImportObject())
      .then(({instance})=>{process.exitCode=w.start(instance)});"#;
    let node = Command::new("node")
        .args(["--no-warnings", "-e", js])
        .arg(bin)
        .output()?;
    let run = cli(
        &files.0,
        &[
            "run",
            "main.zed",
            "--target",
            "wasm",
            "--dot-assign",
            "--",
            "λ",
        ],
    )?;
    for result in [wt, node, run] {
        assert_eq!(
            result.stdout,
            reference.kernel_stdout,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stderr, reference.kernel_stderr);
        assert_eq!(result.status.code(), Some(reference.exit_code));
    }
    ok(&cli(
        &files.0,
        &[
            "build",
            "main.zed",
            "--target",
            "wasm",
            "--standalone",
            "--dot-assign",
            "-o",
            "browser.wasm",
        ],
    )?);
    let js = r#"const fs=require('node:fs');let memory;const write=(fd,ptr,len)=>{
        fs.writeSync(fd,new Uint8Array(memory.buffer,ptr,len));};
        WebAssembly.instantiate(fs.readFileSync('browser.wasm'),{zed:{write}}).then(({instance})=>{
          memory=instance.exports.memory;process.exitCode=Number(instance.exports.main());});"#;
    let browser = Command::new("node")
        .current_dir(&files.0)
        .args(["-e", js])
        .output()?;
    assert_eq!(browser.stdout, "π:absent".as_bytes());
    assert_eq!(browser.stderr, b"err\n");
    assert_eq!(browser.status.code(), Some(27));
    Ok(())
}

#[test]
fn legacy_exports_and_unsupported_requests() -> TestRes {
    let files = dir("standalone")?;
    fs::write(files.0.join("pure.zed"), "main() -> int = 29 + 13;")?;
    ok(&cli(
        &files.0,
        &[
            "build",
            "pure.zed",
            "--target",
            "#wasm",
            "--standalone",
            "-o",
            "x.wasm",
        ],
    )?);
    let o=Command::new("node").current_dir(&files.0).args(["-e","WebAssembly.instantiate(require('fs').readFileSync('x.wasm')).then(x=>console.log(String(x.instance.exports.main())))"]).output()?;
    ok(&o);
    assert_eq!(o.stdout, b"42\n");
    let run = cli(&files.0, &["run", "pure.zed", "--target", "wasm"])?;
    ok(&run);
    assert_eq!(run.stdout, b"42\n");
    let bad = cli(
        &files.0,
        &[
            "build",
            "pure.zed",
            "--target",
            "wasm",
            "--backend",
            "cranelift",
            "-o",
            "bad",
        ],
    )?;
    assert!(!bad.status.success());
    assert!(!files.0.join("bad").exists());
    let report = cli(&files.0, &["targets", "--json"])?;
    ok(&report);
    let j: serde_json::Value = serde_json::from_slice(&report.stdout)?;
    assert!(j["targets"].as_array().is_some_and(|rows| {
        rows.iter()
            .any(|r| r["id"] == "wasm" && r["lifecycle"] == "release")
    }));
    Ok(())
}

#[test]
fn target_errors_preserve_diagnostics_and_output() -> TestRes {
    let files = dir("errors")?;
    fs::write(files.0.join("pure.zed"), "main() -> int = 1;")?;
    for args in [
        vec!["run", "pure.zed", "--target", "wasm", "--standalone"],
        vec!["run", "pure.zed", "--target", "wasm", "--interp"],
        vec!["run", "pure.zed", "--target", "missing"],
        vec!["run", "pure.zed", "--wasi"],
        vec!["info", "--target", "wasm"],
        vec![
            "build", "pure.zed", "--target", "wasm", "--debug", "-o", "bad",
        ],
        vec![
            "build",
            "pure.zed",
            "--target",
            "wasm",
            "--backend",
            "cranelift",
            "--json",
            "-o",
            "bad",
        ],
    ] {
        let result = cli(&files.0, &args)?;
        assert!(!result.status.success(), "{args:?}");
        assert!(!result.stderr.is_empty(), "{args:?}");
        assert!(!files.0.join("bad").exists());
    }
    ok(&cli(&files.0, &["run", "pure.zed", "--target", "cpu"])?);
    let tool = files.0.join("wat2wasm");
    std::os::unix::fs::symlink("/bin/false", &tool)?;
    let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(&files.0)
        .env("PATH", &files.0)
        .args(["build", "pure.zed", "--target", "wasm", "-o", "bad"])
        .output()?;
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Wasm validation failed"));
    Ok(())
}

#[test]
fn build_and_run_report_frontend_and_host_failures() -> TestRes {
    let files = dir("diagnostics")?;
    fs::write(
        files.0.join("warn.zed"),
        "main() -> int = (1 + 2) else #divByZero -> 0;",
    )?;
    fs::write(files.0.join("bad.zed"), "main() -> int = undefined_name;")?;
    for args in [
        vec!["run", "bad.zed", "--target", "wasm"],
        vec!["run", "missing.zed", "--target", "wasm"],
        vec![
            "build",
            "warn.zed",
            "--target",
            "wasm",
            "--deny-warnings",
            "-o",
            "out",
        ],
        vec!["build", "warn.zed", "--target", "wasm", "-o", "."],
        vec!["build", "bad.zed", "--target", "wasm", "-o", "out"],
    ] {
        let o = cli(&files.0, &args)?;
        assert!(!o.status.success(), "{args:?}");
        assert!(!o.stderr.is_empty());
    }
    let bin = env!("CARGO_BIN_EXE_zedc");
    let without = Command::new(bin)
        .current_dir(&files.0)
        .env("PATH", &files.0)
        .args(["build", "warn.zed", "--target", "wasm", "-o", "out"])
        .output()?;
    assert!(!without.status.success());
    std::os::unix::fs::symlink("/usr/bin/wat2wasm", files.0.join("wat2wasm"))?;
    let run = Command::new(bin)
        .current_dir(&files.0)
        .env("PATH", &files.0)
        .args(["run", "warn.zed", "--target", "wasm"])
        .output()?;
    assert!(!run.status.success());
    assert!(!run.stderr.is_empty());
    fs::create_dir(files.0.join("ld.lld"))?;
    for path in [None, Some(&files.0)] {
        let mut cmd = Command::new(bin);
        if let Some(path) = path {
            cmd.env("PATH", path);
        } else {
            cmd.env_remove("PATH");
        }
        let o = cmd.args(["targets", "--json"]).output()?;
        ok(&o);
    }
    Ok(())
}

#[test]
fn toolchain_diagnostics_and_host_tools_handle_wasm_artifacts() -> TestRes {
    let files = dir("toolchain")?;
    fs::write(files.0.join("pure.zed"), "main() -> int = 12;")?;
    for backend in ["pure-zed", "unknown-backend"] {
        let o = cli(
            &files.0,
            &[
                "build",
                "pure.zed",
                "--target",
                "wasm",
                "--backend",
                backend,
                "--json",
                "-o",
                "out",
            ],
        )?;
        assert!(!o.status.success());
        let j: serde_json::Value = serde_json::from_slice(&o.stderr)?;
        assert!(j.is_object());
    }
    let explain = cli(&files.0, &["explain", "E_UNHANDLED_FAILURE", "--json"])?;
    ok(&explain);
    let edit = cli(
        &files.0,
        &[
            "edit",
            "pure.zed",
            "--expect-hash",
            &"0".repeat(64),
            "--rename",
            "main",
            "other",
            "--json",
        ],
    )?;
    assert!(!edit.status.success());
    ok(&cli(
        &files.0,
        &["build", "pure.zed", "--target", "wasm", "-o", "out.wasm"],
    )?);
    let size = cli(&files.0, &["size", "pure.zed", "--json"])?;
    ok(&size);
    let report: serde_json::Value = serde_json::from_slice(&size.stdout)?;
    assert!(report.get("retentionReasons").is_some());
    let mock_dir = files.0.join("broken-tools");
    fs::create_dir(&mock_dir)?;
    std::os::unix::fs::symlink("/bin/true", mock_dir.join("wat2wasm"))?;
    fs::write(
        files.0.join("large.zed"),
        format!("main() -> Utf8String = \"{}\";", "z".repeat(131072)),
    )?;
    let early = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(&files.0)
        .env("PATH", mock_dir)
        .args(["build", "large.zed", "--target", "wasm", "-o", "truncated"])
        .output()?;
    assert!(!early.status.success());
    assert!(!files.0.join("truncated").exists());
    Ok(())
}
