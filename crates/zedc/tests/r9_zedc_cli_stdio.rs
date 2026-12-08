//! Real `zedc` CLI binary integration tests for `R9-05/aot-cli-stdio`:
//! `zedc build --dot-assign --strip` -> spawn ELF with CLI args,
//! `zedc run --dot-assign <file> -- <args>...`, non-zero exit propagation,
//! and `zedc check --dot-assign`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zedc-cli-stdio-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn zedc_build_run_check_dot_assign_cli_args_and_raw_stdio() -> TestRes {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let tmp = TmpDir::new("e2e")?;
    let src_path = tmp.0.join("cli_bench.zed");
    let bin_path = tmp.0.join("cli_bench_bin");

    let src = "\
main(m: MainArgs) {
    arg1 = m.args[1] else #outOfBounds -> \"default\";
    m.stdout <- \"out=\";
    m.stdout <- arg1;
    m.stdout <- \"\\n\";
    m.stderr <- \"err=\";
    m.stderr <- arg1;
    m.stderr <- \"\\n\";
}
";
    fs::write(&src_path, src)?;

    // 1. `zedc check --dot-assign` succeeds cleanly.
    let chk = Command::new(zedc)
        .args(["check", "--dot-assign"])
        .arg(&src_path)
        .output()?;
    assert!(
        chk.status.success(),
        "zedc check failed: {}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. `zedc run --dot-assign <file> -- 50000` prints raw UTF-8 stdout/stderr and exits 0 (no trailing `0`).
    let run = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&src_path)
        .args(["--", "50000"])
        .output()?;
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(run.stdout, b"out=50000\n");
    assert_eq!(run.stderr, b"err=50000\n");

    // 3. `zedc build --dot-assign --strip <file> -o <bin>` emits `< 1 MB` stripped ELF matching `zedc run`.
    let bld = Command::new(zedc)
        .args(["build", "--dot-assign", "--strip", "--no-dwarf"])
        .arg(&src_path)
        .arg("-o")
        .arg(&bin_path)
        .output()?;
    assert!(
        bld.status.success(),
        "zedc build failed: {}",
        String::from_utf8_lossy(&bld.stderr)
    );
    let size = fs::metadata(&bin_path)?.len();
    assert!(size < 1_000_000, "stripped ELF too large: {size} bytes");

    let exec = Command::new(&bin_path).arg("50000").output()?;
    assert_eq!(exec.status.code(), Some(0));
    assert_eq!(exec.stdout, b"out=50000\n");
    assert_eq!(exec.stderr, b"err=50000\n");

    // 4. Non-zero `int[0..=255]` exit status propagates cleanly from BOTH `zedc run` and AOT ELF.
    let exit_path = tmp.0.join("exit_code.zed");
    let exit_bin = tmp.0.join("exit_code_bin");
    fs::write(
        &exit_path,
        "main(m: MainArgs) -> int {\n    m.stdout <- \"bye\\n\";\n    7\n}\n",
    )?;
    let run_nz = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&exit_path)
        .output()?;
    assert_eq!(run_nz.status.code(), Some(7));
    assert_eq!(run_nz.stdout, b"bye\n");
    assert!(run_nz.stderr.is_empty());

    let bld_nz = Command::new(zedc)
        .args(["build", "--dot-assign", "--strip", "--no-dwarf"])
        .arg(&exit_path)
        .arg("-o")
        .arg(&exit_bin)
        .output()?;
    assert!(bld_nz.status.success());
    let exec_nz = Command::new(&exit_bin).output()?;
    assert_eq!(exec_nz.status.code(), Some(7));
    assert_eq!(exec_nz.stdout, b"bye\n");
    assert!(exec_nz.stderr.is_empty());

    // 5. Non-Unit/non-Int return prints surface value and exits 0; failure atom exits 1 silently.
    let str_path = tmp.0.join("str_ret.zed");
    fs::write(
        &str_path,
        "main(m: MainArgs) -> Utf8String {\n    m.args[1] else #outOfBounds -> \"d\"\n}\n",
    )?;
    let run_str = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&str_path)
        .args(["--", "echoed"])
        .output()?;
    assert_eq!(run_str.status.code(), Some(0));
    assert_eq!(run_str.stdout, b"\"echoed\"\n");

    let fail_path = tmp.0.join("fail_atom.zed");
    fs::write(
        &fail_path,
        "main(m: MainArgs) -> int | #boom {\n    #boom\n}\n",
    )?;
    let run_fail = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&fail_path)
        .output()?;
    assert_eq!(run_fail.status.code(), Some(1));
    assert!(run_fail.stdout.is_empty());

    // 6. `--cpu-tiers` multi-tier AOT build path through `cmd_build_pkg`.
    let tier_src = tmp.0.join("tier_ok.zed");
    let tier_bin = tmp.0.join("tier_ok_bin");
    fs::write(&tier_src, "main() -> int = 1;\n")?;
    let bld_tier = Command::new(zedc)
        .args([
            "build",
            "--cpu-tiers",
            "baseline,v3",
            "--strip",
            "--no-dwarf",
        ])
        .arg(&tier_src)
        .arg("-o")
        .arg(&tier_bin)
        .output()?;
    assert!(
        bld_tier.status.success(),
        "zedc build --cpu-tiers failed: {}",
        String::from_utf8_lossy(&bld_tier.stderr)
    );

    // 7. Warning-denial & JSON error paths in `cmd_run_pkg` and `cmd_build_pkg`.
    let warn_src = tmp.0.join("warn_unused.zed");
    let warn_bin = tmp.0.join("warn_unused_bin");
    fs::write(&warn_src, "main() -> int = (1 + 2) else #divByZero -> 0;\n")?;
    let run_dw = Command::new(zedc)
        .args(["run", "--deny-warnings"])
        .arg(&warn_src)
        .output()?;
    assert!(!run_dw.status.success());
    let bld_dw_json = Command::new(zedc)
        .args(["build", "--deny-warnings", "--json"])
        .arg(&warn_src)
        .arg("-o")
        .arg(&warn_bin)
        .output()?;
    assert!(!bld_dw_json.status.success());
    let bld_dw_plain = Command::new(zedc)
        .args(["build", "--deny-warnings"])
        .arg(&warn_src)
        .arg("-o")
        .arg(&warn_bin)
        .output()?;
    assert!(!bld_dw_plain.status.success());

    let bad_src = tmp.0.join("bad_err.zed");
    fs::write(&bad_src, "main(m: MainArgs) {\n    x = 1 + \"no\";\n}\n")?;
    let bld_bad_json = Command::new(zedc)
        .args(["build", "--dot-assign", "--json"])
        .arg(&bad_src)
        .arg("-o")
        .arg(&warn_bin)
        .output()?;
    assert!(!bld_bad_json.status.success());

    // 8. Error-propagation paths in `cmd_run_pkg` and `cmd_build_pkg` (missing files, bad flags, compile/run errors).
    let missing = tmp.0.join("does_not_exist.zed");
    for extra in [
        vec!["run", "--remarks=bogus"],
        vec!["run", "--dot-assign"],
        vec!["build", "--remarks=bogus", "-o", "/tmp/unused_out"],
        vec![
            "build",
            "--cpu-tiers",
            "bogus_tier",
            "-o",
            "/tmp/unused_out",
        ],
    ] {
        let out = Command::new(zedc).args(&extra).arg(&missing).output()?;
        assert!(!out.status.success());
    }
    let run_bad = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&bad_src)
        .output()?;
    assert!(!run_bad.status.success());
    let bld_bad_plain = Command::new(zedc)
        .args(["build", "--dot-assign", "-o"])
        .arg(&warn_bin)
        .arg(&bad_src)
        .output()?;
    assert!(!bld_bad_plain.status.success());
    let two_arg = tmp.0.join("two_arg.zed");
    fs::write(&two_arg, "main(a: int, b: int) -> int { a + b }\n")?;
    let run_two = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&two_arg)
        .output()?;
    assert!(!run_two.status.success());
    let bld_bad_tier = Command::new(zedc)
        .args(["build", "--cpu-tiers", "bogus_tier", "-o"])
        .arg(&warn_bin)
        .arg(&tier_src)
        .output()?;
    assert!(!bld_bad_tier.status.success());
    let bld_bad_out = Command::new(zedc)
        .args(["build", "-o", "/proc/nonexistent_zed_dir/bin"])
        .arg(&tier_src)
        .output()?;
    assert!(!bld_bad_out.status.success());
    let run_bad_rec = Command::new(zedc)
        .args([
            "run",
            "--replay-record",
            "/proc/nonexistent_zed_dir/log.bin",
        ])
        .arg(&tier_src)
        .output()?;
    assert!(!run_bad_rec.status.success());
    Ok(())
}
