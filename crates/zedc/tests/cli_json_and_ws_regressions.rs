//! Subprocess CLI regression tests covering clean RFC 8259 JSON error exits
//! across all `--json` / `--format json` subcommands (zero `Error: ` prefix),
//! multi-unit `test`/`replay`/`query`/`dev`/`mem`/`size`/`edit`, and atomic `fmt`.

#![forbid(unsafe_code)]

mod common;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use common::{JsonVal, parse_json};
use zed_driver::hash_source_hex;

type TestRes = Result<(), Box<dyn Error>>;
static CLI_REG_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = CLI_REG_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zedc-reg-e2e-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_clean_json_failure(out: &std::process::Output, label: &str) {
    assert!(
        !out.status.success(),
        "{label}: expected non-zero exit status"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    let trimmed = stderr.trim();
    assert!(
        !trimmed.starts_with("Error:"),
        "{label}: JSON stderr must not have `Error:` prefix, got:\n{trimmed}"
    );
    let parsed = parse_json(trimmed);
    assert!(
        parsed.is_ok(),
        "{label}: invalid RFC 8259 JSON on stderr ({:?}):\n{trimmed}",
        parsed.err()
    );
    if let Ok(val) = parsed {
        assert!(
            matches!(val, JsonVal::Object(_) | JsonVal::Array(_)),
            "{label}: expected JSON object/array on stderr, got: {val:?}"
        );
    }
}

#[test]
fn all_json_subcommands_emit_clean_rfc8259_json_on_failure_without_error_prefix() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("json_errors")?;
    let bad = tmp.write("bad.zed", "main() -> bool = 42;\n")?;
    let ok = tmp.write("ok.zed", "main() -> int = 1;\n")?;
    let missing = tmp.0.join("does_not_exist.zed");

    let check_json = Command::new(bin)
        .args(["check", "--json"])
        .arg(&bad)
        .output()?;
    assert_clean_json_failure(&check_json, "check --json");

    let check_fmt_json = Command::new(bin)
        .args(["check", "--format", "json"])
        .arg(&bad)
        .output()?;
    assert_clean_json_failure(&check_fmt_json, "check --format json");

    let build_target = Command::new(bin)
        .args(["build"])
        .arg(&ok)
        .args(["-o"])
        .arg(tmp.0.join("o1"))
        .args(["--target", "gpu", "--json"])
        .output()?;
    assert_clean_json_failure(&build_target, "build --target gpu --json");

    let build_compile = Command::new(bin)
        .args(["build"])
        .arg(&bad)
        .args(["-o"])
        .arg(tmp.0.join("o2"))
        .args(["--json"])
        .output()?;
    assert_clean_json_failure(&build_compile, "build compile error --json");

    let targets_blk = Command::new(bin)
        .args(["targets", "--check", "wasm", "--json"])
        .output()?;
    assert_clean_json_failure(&targets_blk, "targets --check wasm --json");

    let edit_drift = Command::new(bin)
        .args(["edit"])
        .arg(&ok)
        .args([
            "--expect-hash",
            "0000",
            "--rename",
            "main",
            "entry",
            "--json",
        ])
        .output()?;
    assert_clean_json_failure(&edit_drift, "edit hash mismatch --json");

    let ok_hash = hash_source_hex(&fs::read_to_string(&ok)?);
    let edit_bad = Command::new(bin)
        .args(["edit"])
        .arg(&ok)
        .args([
            "--expect-hash",
            &ok_hash,
            "--replace-decl",
            "main",
            "--body",
            "main() -> bool = 42;",
            "--json",
        ])
        .output()?;
    assert_clean_json_failure(&edit_bad, "edit compile fail --json");

    let query_err = Command::new(bin)
        .args(["query"])
        .arg(&ok)
        .args(["--handle", "#ffff", "--json"])
        .output()?;
    assert_clean_json_failure(&query_err, "query bad handle --json");

    let view_err = Command::new(bin)
        .args(["view"])
        .arg(&missing)
        .arg("--json")
        .output()?;
    assert_clean_json_failure(&view_err, "view missing file --json");

    let dev_err = Command::new(bin)
        .args(["dev"])
        .arg(&missing)
        .arg("--json")
        .output()?;
    assert_clean_json_failure(&dev_err, "dev missing file --json");

    let mem_err = Command::new(bin)
        .args(["mem"])
        .arg(&bad)
        .arg("--json")
        .output()?;
    assert_clean_json_failure(&mem_err, "mem compile fail --json");

    let size_err = Command::new(bin)
        .args(["size"])
        .arg(&missing)
        .arg("--json")
        .output()?;
    assert_clean_json_failure(&size_err, "size missing file --json");

    let explain_err = Command::new(bin)
        .args(["explain", "E_NO_SUCH_RULE", "--json"])
        .output()?;
    assert_clean_json_failure(&explain_err, "explain unknown rule --json");

    let skills_err = Command::new(bin)
        .args(["skills", "get", "no_such_topic", "--json"])
        .output()?;
    assert_clean_json_failure(&skills_err, "skills unknown topic --json");
    Ok(())
}

#[test]
fn multi_unit_cli_test_replay_agent_commands_and_atomic_fmt() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("ws_cli")?;
    tmp.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let lib_p = tmp.write("lib.zed", "inc(x: int) -> int = x + 1;\n")?;
    let main_p = tmp.write(
        "main.zed",
        "\
import lib.{inc};
struct Box { v: int }
Box.bump() -> int = inc(this.v)
test { Box(v: 41) -> 42 }
main() -> int = Box(v: 41).bump();
",
    )?;

    // 1. Multi-unit `zedc test` runs method test table using imported `inc`.
    let test_out = Command::new(bin).args(["test"]).arg(&main_p).output()?;
    assert!(
        test_out.status.success(),
        "multi-unit test failed: {}",
        String::from_utf8_lossy(&test_out.stderr)
    );
    let test_stdout = String::from_utf8_lossy(&test_out.stdout);
    assert!(test_stdout.contains("PASS Box.bump[0]"), "{test_stdout}");

    // 2. Multi-unit `zedc run --replay-record` followed by `zedc replay`.
    let log_p = tmp.0.join("run.zedrlog");
    let run_out = Command::new(bin)
        .args(["run", "--replay-record"])
        .arg(&log_p)
        .arg(&main_p)
        .output()?;
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "42");

    let replay_out = Command::new(bin)
        .args(["replay"])
        .arg(&main_p)
        .arg(&log_p)
        .output()?;
    assert!(
        replay_out.status.success(),
        "multi-unit replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    assert!(String::from_utf8_lossy(&replay_out.stdout).contains("42"));

    // 3. Multi-unit `zedc dev`, `query`, `mem`, `size`, and workspace `edit`.
    let dev_out = Command::new(bin)
        .args(["dev", "--json"])
        .arg(&main_p)
        .output()?;
    assert!(dev_out.status.success());
    let dev_json = parse_json(&String::from_utf8_lossy(&dev_out.stdout))?;
    assert_eq!(
        dev_json.field("error_count"),
        Some(&JsonVal::Num("0".to_owned()))
    );

    let q_out = Command::new(bin)
        .args(["query"])
        .arg(&main_p)
        .args(["--calls", "inc", "--json"])
        .output()?;
    assert!(q_out.status.success());
    let q_json = parse_json(&String::from_utf8_lossy(&q_out.stdout))?;
    assert_eq!(
        q_json.field("mode").and_then(JsonVal::as_str),
        Some("calls")
    );
    assert!(
        q_json
            .field("hits")
            .and_then(JsonVal::as_array)
            .is_some_and(|hits| !hits.is_empty()),
        "expected non-empty query hits in parsed JSON: {q_json:?}"
    );

    let mem_out = Command::new(bin)
        .args(["mem", "--json"])
        .arg(&main_p)
        .output()?;
    assert!(mem_out.status.success());
    let mem_json = parse_json(&String::from_utf8_lossy(&mem_out.stdout))?;
    assert!(mem_json.as_obj().is_some());

    let size_out = Command::new(bin)
        .args(["size", "--json"])
        .arg(&main_p)
        .output()?;
    assert!(size_out.status.success());
    let size_json = parse_json(&String::from_utf8_lossy(&size_out.stdout))?;
    assert!(size_json.as_obj().is_some());

    let lib_hash = hash_source_hex(&fs::read_to_string(&lib_p)?);
    let edit_out = Command::new(bin)
        .args(["edit"])
        .arg(&lib_p)
        .args([
            "--expect-hash",
            &lib_hash,
            "--rename",
            "inc",
            "step_up",
            "--json",
        ])
        .output()?;
    assert!(
        edit_out.status.success(),
        "workspace edit failed: {}",
        String::from_utf8_lossy(&edit_out.stderr)
    );
    assert!(fs::read_to_string(&main_p)?.contains("step_up"));

    // 4. Atomic `zedc fmt` preserves permissions and leaves no stray temp files.
    let messy = tmp.write("messy.zed", "f(x: int)->int=x+1;\n")?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&messy, fs::Permissions::from_mode(0o640))?;
    }
    let fmt_out = Command::new(bin).args(["fmt"]).arg(&messy).output()?;
    assert!(fmt_out.status.success());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&messy)?.permissions().mode() & 0o777;
        assert_eq!(mode, 0o640);
    }
    let leftovers: Vec<_> = fs::read_dir(&tmp.0)?
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().contains(".zedc-tmp-"))
        .collect();
    assert!(leftovers.is_empty(), "leftover temp files: {leftovers:?}");
    Ok(())
}
