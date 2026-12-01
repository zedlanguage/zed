//! End-to-end integration tests invoking the compiled `zedc` CLI binary
//! across all subcommands: `info`, `check`, `fmt`, `run`, `build`, `test`,
//! and `replay`.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static CLI_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zedc-e2e-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn zedc_binary_info_and_check() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let info = Command::new(bin).arg("info").output()?;
    assert!(info.status.success());
    assert!(String::from_utf8_lossy(&info.stdout).starts_with("zedc "));

    let tmp = TempDir::new("check")?;
    let ok_path = tmp.0.join("ok.zed");
    fs::write(&ok_path, "main() -> int = 20 + 22;\n")?;

    let chk_plain = Command::new(bin).args(["check"]).arg(&ok_path).output()?;
    assert!(chk_plain.status.success());
    let plain_out = String::from_utf8_lossy(&chk_plain.stdout);
    assert!(plain_out.contains("0 errors"));
    assert!(plain_out.contains("max_check_executions=1"));

    let chk_json = Command::new(bin)
        .args(["check", "--format", "json"])
        .arg(&ok_path)
        .output()?;
    assert!(chk_json.status.success());
    assert_eq!(String::from_utf8_lossy(&chk_json.stdout).trim(), "[]");

    // Warning-only file succeeds (0 errors) while preserving rendered warnings in plain & ansi.
    let warn_path = tmp.0.join("warn.zed");
    fs::write(
        &warn_path,
        "main() -> int = (1 + 2) else #divByZero -> 0;\n",
    )?;
    let warn_plain = Command::new(bin)
        .args(["check", "--format", "plain"])
        .arg(&warn_path)
        .output()?;
    assert!(warn_plain.status.success());
    let wp_out = String::from_utf8_lossy(&warn_plain.stdout);
    assert!(wp_out.contains("warning["), "missing warning: {wp_out}");
    assert!(wp_out.contains("0 errors"), "missing summary: {wp_out}");

    let warn_ansi = Command::new(bin)
        .args(["check", "--format", "ansi"])
        .arg(&warn_path)
        .output()?;
    assert!(warn_ansi.status.success());
    let wa_out = String::from_utf8_lossy(&warn_ansi.stdout);
    assert!(wa_out.contains("\x1b["), "missing ansi warning: {wa_out}");
    assert!(wa_out.contains("0 errors"), "missing summary: {wa_out}");

    let bad_path = tmp.0.join("bad.zed");
    fs::write(&bad_path, "main() -> bool = 42;\n")?;
    let bad_plain = Command::new(bin)
        .args(["check", "--format", "plain"])
        .arg(&bad_path)
        .output()?;
    assert!(!bad_plain.status.success());
    assert!(String::from_utf8_lossy(&bad_plain.stderr).contains("error["));

    let bad_ansi = Command::new(bin)
        .args(["check", "--format", "ansi"])
        .arg(&bad_path)
        .output()?;
    assert!(!bad_ansi.status.success());
    assert!(String::from_utf8_lossy(&bad_ansi.stderr).contains("\x1b["));

    let bad_json = Command::new(bin)
        .args(["check", "--format", "json"])
        .arg(&bad_path)
        .output()?;
    assert!(!bad_json.status.success());
    assert!(String::from_utf8_lossy(&bad_json.stderr).contains("\"code\":"));
    Ok(())
}

#[test]
fn zedc_binary_fmt_run_replay_build_and_test() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("full")?;

    // 1. `zedc fmt --check` -> fails on messy file, `zedc fmt` rewrites, `--check` succeeds.
    let fmt_file = tmp.0.join("prog.zed");
    fs::write(
        &fmt_file,
        "double(x: int) -> int = x*2 test { 3 -> 6, 21 -> 42 }\nmain() -> int = double(21);\n",
    )?;
    let fmt_chk_fail = Command::new(bin)
        .args(["fmt", "--check"])
        .arg(&fmt_file)
        .output()?;
    assert!(!fmt_chk_fail.status.success());

    let fmt_fix = Command::new(bin).args(["fmt"]).arg(&fmt_file).output()?;
    assert!(fmt_fix.status.success());

    let fmt_chk_ok = Command::new(bin)
        .args(["fmt", "--check"])
        .arg(&fmt_file)
        .output()?;
    assert!(fmt_chk_ok.status.success());

    let fmt_unchanged = Command::new(bin).args(["fmt"]).arg(&fmt_file).output()?;
    assert!(fmt_unchanged.status.success());
    assert!(String::from_utf8_lossy(&fmt_unchanged.stdout).contains("unchanged"));

    // 2. `zedc test` runs inline test table natively via Cranelift JIT.
    let test_ok = Command::new(bin).args(["test"]).arg(&fmt_file).output()?;
    assert!(
        test_ok.status.success(),
        "zedc test failed: {}",
        String::from_utf8_lossy(&test_ok.stderr)
    );
    let test_out = String::from_utf8_lossy(&test_ok.stdout);
    assert!(test_out.contains("PASS double[0]"));
    assert!(test_out.contains("2 passed, 0 failed"));

    let fail_test_file = tmp.0.join("fail_test.zed");
    fs::write(
        &fail_test_file,
        "f(x: int) -> int = x + 1\ntest { 1 -> 99 }\n",
    )?;
    let test_fail = Command::new(bin)
        .args(["test"])
        .arg(&fail_test_file)
        .output()?;
    assert!(!test_fail.status.success());
    assert!(String::from_utf8_lossy(&test_fail.stderr).contains("FAIL f[0]"));

    // 3. `zedc run` + `--replay-record` + `zedc replay`.
    let run_plain = Command::new(bin).args(["run"]).arg(&fmt_file).output()?;
    assert!(run_plain.status.success());
    assert_eq!(String::from_utf8_lossy(&run_plain.stdout).trim(), "42");

    let log_path = tmp.0.join("logs/run.zedrlog");
    let run_rec = Command::new(bin)
        .args(["run", "--stack-limit", "64", "--replay-record"])
        .arg(&log_path)
        .arg(&fmt_file)
        .output()?;
    assert!(run_rec.status.success());
    assert_eq!(String::from_utf8_lossy(&run_rec.stdout).trim(), "42");
    assert!(fs::read(&log_path)?.starts_with(b"ZEDRLOG2"));

    let replay_ok = Command::new(bin)
        .args(["replay"])
        .arg(&fmt_file)
        .arg(&log_path)
        .output()?;
    assert!(replay_ok.status.success());
    let rep_out = String::from_utf8_lossy(&replay_ok.stdout);
    assert!(rep_out.contains("42"));
    assert!(rep_out.contains("0 events verified"));

    // Corrupt replay log fails cleanly.
    let bad_log = tmp.0.join("corrupt.zedrlog");
    fs::write(&bad_log, b"NOT_A_LOG")?;
    let replay_bad = Command::new(bin)
        .args(["replay"])
        .arg(&fmt_file)
        .arg(&bad_log)
        .output()?;
    assert!(!replay_bad.status.success());

    // 4. `zedc build -o <bin> --strip` links a standalone < 1 MB native ELF executable.
    let out_bin = tmp.0.join("prog_bin");
    let build = Command::new(bin)
        .args(["build", "--strip", "-o"])
        .arg(&out_bin)
        .arg(&fmt_file)
        .output()?;
    assert!(
        build.status.success(),
        "zedc build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let bin_size = fs::metadata(&out_bin)?.len();
    assert!(
        bin_size < 1_000_000,
        "stripped binary must be < 1 MB, got {bin_size}"
    );
    let exec = Command::new(&out_bin).output()?;
    assert_eq!(exec.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "int:42");
    Ok(())
}

#[test]
fn zedc_binary_multi_unit_grants_and_pin_verification() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("r2-pkg")?;

    fs::write(tmp.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        tmp.0.join("math.zed"),
        "local offset = 2;\n@capability(\"clock\")\ntick_add(a: int, b: int) -> int = a + b + offset;\n",
    )?;
    let main_file = tmp.0.join("main.zed");
    fs::write(
        &main_file,
        "import math as m;\nmain() -> int = m.tick_add(19, 21);\n",
    )?;

    // 1. Ungranted `clock` capability is rejected by `zedc check`.
    let denied = Command::new(bin).args(["check"]).arg(&main_file).output()?;
    assert!(!denied.status.success());
    let denied_err = String::from_utf8_lossy(&denied.stderr);
    assert!(
        denied_err.contains("E_CAP_UNGRANTED") && denied_err.contains("clock"),
        "got: {denied_err}"
    );

    // 2. Grant `clock` to `math` in `zed.manifest`; now `zedc check` succeeds!
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ngrants = \"math: clock;\";\n",
    )?;
    let chk_unpinned = Command::new(bin)
        .args(["check", "--verify-pins"])
        .arg(&main_file)
        .output()?;
    assert!(!chk_unpinned.status.success());

    // 3. `zedc pin` writes canonical `zed.pins` and inline `@hash("...")`.
    let pin_ok = Command::new(bin).args(["pin"]).arg(&tmp.0).output()?;
    assert!(
        pin_ok.status.success(),
        "zedc pin failed: {}",
        String::from_utf8_lossy(&pin_ok.stderr)
    );
    assert!(tmp.0.join("zed.pins").is_file());

    // 4. `zedc pin --check`, `zedc check --verify-pins`, `zedc run --verify-pins`, `zedc build --verify-pins` all pass!
    let pin_chk = Command::new(bin)
        .args(["pin", "--check"])
        .arg(&tmp.0)
        .output()?;
    assert!(pin_chk.status.success());

    let chk_ok = Command::new(bin)
        .args(["check", "--verify-pins"])
        .arg(&main_file)
        .output()?;
    assert!(chk_ok.status.success());
    assert!(String::from_utf8_lossy(&chk_ok.stdout).contains("2 units, 0 errors"));

    let run_ok = Command::new(bin)
        .args(["run", "--verify-pins"])
        .arg(&main_file)
        .output()?;
    assert!(run_ok.status.success());
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout).trim(), "42");

    let out_bin = tmp.0.join("pkg_bin");
    let build_ok = Command::new(bin)
        .args(["build", "--strip", "--verify-pins", "-o"])
        .arg(&out_bin)
        .arg(&main_file)
        .output()?;
    assert!(build_ok.status.success());
    let exec = Command::new(&out_bin).output()?;
    assert!(exec.status.success());
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "int:42");

    // 5. Tamper `math.zed` -> `--verify-pins` fails with exact expected vs actual hash; `--repin` updates!
    fs::write(
        tmp.0.join("math.zed"),
        "local offset = 3;\n@capability(\"clock\")\ntick_add(a: int, b: int) -> int = a + b + offset;\n",
    )?;
    let stale = Command::new(bin)
        .args(["check", "--verify-pins"])
        .arg(&main_file)
        .output()?;
    assert!(!stale.status.success());
    let stale_err = String::from_utf8_lossy(&stale.stderr);
    assert!(
        stale_err.contains("E_PIN_MISMATCH")
            && stale_err.contains("expected:")
            && stale_err.contains("actual:"),
        "got: {stale_err}"
    );

    let repin_ok = Command::new(bin)
        .args(["pin", "--repin"])
        .arg(&main_file)
        .output()?;
    assert!(repin_ok.status.success());
    let run_after = Command::new(bin)
        .args(["run", "--verify-pins"])
        .arg(&main_file)
        .output()?;
    assert!(run_after.status.success());
    assert_eq!(String::from_utf8_lossy(&run_after.stdout).trim(), "43");

    // 6. Corrupt inline `@hash` causes `zedc pin --check` to exit non-zero with `E_PIN_DIGEST`.
    fs::write(
        &main_file,
        "import math @hash(\"NOT_HEX\");\nmain() -> int = math.tick_add(20, 20);\n",
    )?;
    let bad_chk = Command::new(bin)
        .args(["pin", "--check"])
        .arg(&main_file)
        .output()?;
    assert!(!bad_chk.status.success());
    assert!(
        String::from_utf8_lossy(&bad_chk.stderr).contains("E_PIN_DIGEST"),
        "got: {}",
        String::from_utf8_lossy(&bad_chk.stderr)
    );
    Ok(())
}
