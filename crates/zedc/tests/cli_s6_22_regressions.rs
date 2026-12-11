//! End-to-end `S6-22` CLI regression tests for `zedc`:
//! 1. Subprocess `zedc run --replay-record` + `zedc replay` happy path (`ZEDRLOG2` decode),
//!    non-empty `ZEDRLOG2` (2-event) & legacy `ZEDRLOG1` (1-event) port-log replay-mismatch
//!    failure (`consumed 0 of N events`), plus corrupt/missing log error paths.
//! 2. Subprocess `zedc edit --replace-decl`, `--dry-run`, and `--force` success/failure contracts.
//! 3. Strict RFC 8259 JSON parser validation across all `--json` / `--format json` subcommands.

#![forbid(unsafe_code)]

mod common;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use common::{JsonVal, parse_json};
use zed_driver::{ReplayLog, hash_source_hex};

type TestRes = Result<(), Box<dyn Error>>;
static S6_22_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = S6_22_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zedc-s6-22-{tag}-{}-{seq}", std::process::id()));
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

#[test]
fn strict_rfc8259_json_parser_self_checks_valid_and_rejects_malformed_inputs() {
    assert!(parse_json(r#"{"ok":true,"n":-12.5e+2,"arr":[null,false,"a\nb\u0041"]}"#).is_ok());
    for bad in [
        "",
        "{",
        r#"{"a":1,}"#,
        "[1 2]",
        r#""unterminated"#,
        r#"{"a":tru}"#,
        "{} trailing",
        "01",
        r#""\uZZZZ""#,
        "\"raw\nnewline\"",
    ] {
        assert!(
            parse_json(bad).is_err(),
            "strict JSON parser must reject `{bad}`"
        );
    }
}

fn encode_zedrlog2_stdout_writes(anchor_ns: u64, writes: &[&[u8]]) -> Vec<u8> {
    let mut raw = Vec::new();
    raw.extend_from_slice(b"ZEDRLOG2");
    raw.push(1);
    raw.extend_from_slice(&anchor_ns.to_le_bytes());
    raw.extend_from_slice(&(writes.len() as u64).to_le_bytes());
    for payload in writes {
        raw.push(4); // TAG_STDOUT_WRITE
        raw.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        raw.extend_from_slice(payload);
    }
    raw
}

fn encode_zedrlog1_stderr_writes(writes: &[&[u8]]) -> Vec<u8> {
    let mut raw = Vec::new();
    raw.extend_from_slice(b"ZEDRLOG1");
    raw.extend_from_slice(&(writes.len() as u64).to_le_bytes());
    for payload in writes {
        raw.push(5); // TAG_STDERR_WRITE
        raw.extend_from_slice(&(payload.len() as u64).to_le_bytes());
        raw.extend_from_slice(payload);
    }
    raw
}

#[test]
fn zedc_replay_verifies_recorded_log_and_rejects_port_event_replay_mismatch() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("replay")?;

    let prog = tmp.write("prog.zed", "main() -> int = 42;\n")?;
    let log_path = tmp.0.join("recorded.zedrlog");

    // 1. Subprocess `zedc run --replay-record` writes a valid `ZEDRLOG3` file and
    //    `zedc replay` reproduces the exact return value against it.
    let run_rec = Command::new(bin)
        .args(["run", "--replay-record"])
        .arg(&log_path)
        .arg(&prog)
        .output()?;
    assert!(
        run_rec.status.success(),
        "zedc run --replay-record failed: {}",
        String::from_utf8_lossy(&run_rec.stderr)
    );
    let rec_stdout = String::from_utf8_lossy(&run_rec.stdout);
    assert!(rec_stdout.contains("42"), "got stdout: {rec_stdout}");
    let rec_bytes = fs::read(&log_path)?;
    assert!(rec_bytes.starts_with(b"ZEDRLOG3"));
    let decoded = ReplayLog::decode(&rec_bytes)?;
    assert!(decoded.is_empty());

    let rep_ok = Command::new(bin)
        .args(["replay"])
        .arg(&prog)
        .arg(&log_path)
        .output()?;
    assert!(
        rep_ok.status.success(),
        "zedc replay failed: {}",
        String::from_utf8_lossy(&rep_ok.stderr)
    );
    let rep_stdout = String::from_utf8_lossy(&rep_ok.stdout);
    assert!(rep_stdout.contains("42"), "got replay stdout: {rep_stdout}");
    assert!(
        rep_stdout.contains("(0 events verified)"),
        "expected `(0 events verified)` for pure surface program, got: {rep_stdout}"
    );

    // 2. Non-empty 2-event `ZEDRLOG2` port log (real recorded stdout writes):
    //    `ReplayLog::decode` accepts both events, and subprocess `zedc replay`
    //    must reject the unconsumed port events with a `ReplayMismatch` error.
    let two_events_raw = encode_zedrlog2_stdout_writes(1_000_000, &[b"alpha\n", b"beta\n"]);
    let decoded_two = ReplayLog::decode(&two_events_raw)?;
    assert_eq!(decoded_two.len(), 2);
    assert_eq!(decoded_two.initial_monotonic_ns(), Some(1_000_000));
    let two_log = tmp.0.join("two_events.zedrlog");
    fs::write(&two_log, &two_events_raw)?;

    let rep_mismatch = Command::new(bin)
        .args(["replay"])
        .arg(&prog)
        .arg(&two_log)
        .output()?;
    assert!(
        !rep_mismatch.status.success(),
        "zedc replay must fail non-zero when 2 recorded port events are unconsumed"
    );
    let mismatch_err = String::from_utf8_lossy(&rep_mismatch.stderr);
    assert!(
        mismatch_err.contains("consumed 0 of 2 events")
            || mismatch_err.contains("replay stopped early"),
        "expected ReplayMismatch detail for 2 unconsumed events, got:\n{mismatch_err}"
    );

    // 3. Legacy 1-event `ZEDRLOG1` port log also decodes cleanly and fails mismatch check.
    let v1_raw = encode_zedrlog1_stderr_writes(&[b"warn\n"]);
    assert_eq!(ReplayLog::decode(&v1_raw)?.len(), 1);
    let v1_log = tmp.0.join("legacy_v1.zedrlog");
    fs::write(&v1_log, &v1_raw)?;
    let rep_v1 = Command::new(bin)
        .args(["replay"])
        .arg(&prog)
        .arg(&v1_log)
        .output()?;
    assert!(
        !rep_v1.status.success(),
        "zedc replay must reject unconsumed legacy ZEDRLOG1 port event"
    );
    let v1_err = String::from_utf8_lossy(&rep_v1.stderr);
    assert!(
        v1_err.contains("consumed 0 of 1 events"),
        "expected ReplayMismatch detail for legacy v1 log, got:\n{v1_err}"
    );

    // 4. Corrupt and missing replay logs fail with clear CLI diagnostics.
    let bad_log = tmp.0.join("corrupt.zedrlog");
    fs::write(&bad_log, b"NOTALOG!")?;
    let rep_bad = Command::new(bin)
        .args(["replay"])
        .arg(&prog)
        .arg(&bad_log)
        .output()?;
    assert!(!rep_bad.status.success());
    assert!(
        String::from_utf8_lossy(&rep_bad.stderr).contains("invalid replay log"),
        "expected invalid replay log error, got:\n{}",
        String::from_utf8_lossy(&rep_bad.stderr)
    );

    let missing_log = tmp.0.join("does_not_exist.zedrlog");
    let rep_missing = Command::new(bin)
        .args(["replay"])
        .arg(&prog)
        .arg(&missing_log)
        .output()?;
    assert!(!rep_missing.status.success());
    assert!(
        String::from_utf8_lossy(&rep_missing.stderr).contains("failed to read replay log"),
        "expected read error for missing replay log, got:\n{}",
        String::from_utf8_lossy(&rep_missing.stderr)
    );
    Ok(())
}

#[test]
fn zedc_edit_replace_decl_dry_run_and_force_cli_contracts() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("edit")?;
    let initial = "double(x: int) -> int = x * 2;\nmain() -> int = double(21);\n";
    let file = tmp.write("app.zed", initial)?;
    let h0 = hash_source_hex(initial);

    // 1. `--replace-decl` + `--dry-run --json` succeeds, parses strictly, reports written=false,
    //    and leaves the file on disk untouched.
    let dry = Command::new(bin)
        .args(["edit"])
        .arg(&file)
        .args([
            "--expect-hash",
            &h0,
            "--replace-decl",
            "double",
            "--body",
            "double(x: int) -> int = x * 3;",
            "--dry-run",
            "--json",
        ])
        .output()?;
    assert!(
        dry.status.success(),
        "zedc edit --dry-run failed: {}",
        String::from_utf8_lossy(&dry.stderr)
    );
    let dry_json = parse_json(&String::from_utf8_lossy(&dry.stdout))?;
    assert_eq!(dry_json.field("written"), Some(&JsonVal::Bool(false)));
    assert_eq!(
        fs::read_to_string(&file)?,
        initial,
        "--dry-run must not modify file on disk"
    );

    // 2. `--replace-decl --json` (live) succeeds, writes formatted code, and `zedc run` yields 63.
    let live = Command::new(bin)
        .args(["edit"])
        .arg(&file)
        .args([
            "--expect-hash",
            &h0,
            "--replace-decl",
            "double",
            "--body",
            "double(x: int) -> int = x * 3;",
            "--json",
        ])
        .output()?;
    assert!(
        live.status.success(),
        "zedc edit --replace-decl failed: {}",
        String::from_utf8_lossy(&live.stderr)
    );
    let live_json = parse_json(&String::from_utf8_lossy(&live.stdout))?;
    assert_eq!(live_json.field("written"), Some(&JsonVal::Bool(true)));
    let after_live = fs::read_to_string(&file)?;
    assert!(after_live.contains("x * 3"), "updated file:\n{after_live}");

    let run_63 = Command::new(bin).args(["run"]).arg(&file).output()?;
    assert!(run_63.status.success());
    assert_eq!(String::from_utf8_lossy(&run_63.stdout).trim(), "63");

    // 3. Type-broken `--replace-decl` WITHOUT `--force` is rejected (fail-closed) and file stays intact.
    let h1 = hash_source_hex(&after_live);
    let no_force = Command::new(bin)
        .args(["edit"])
        .arg(&file)
        .args([
            "--expect-hash",
            &h1,
            "--replace-decl",
            "main",
            "--body",
            "main() -> bool = 42;",
            "--json",
        ])
        .output()?;
    assert!(
        !no_force.status.success(),
        "type-broken edit without --force must fail"
    );
    let no_force_err = parse_json(&String::from_utf8_lossy(&no_force.stderr))?;
    assert!(no_force_err.as_obj().is_some());
    assert_eq!(
        fs::read_to_string(&file)?,
        after_live,
        "rejected edit must leave disk file untouched"
    );

    // 4. Same type-broken `--replace-decl` WITH `--force --json` succeeds and writes disk file.
    let forced = Command::new(bin)
        .args(["edit"])
        .arg(&file)
        .args([
            "--expect-hash",
            &h1,
            "--replace-decl",
            "main",
            "--body",
            "main() -> bool = 42;",
            "--force",
            "--json",
        ])
        .output()?;
    assert!(
        forced.status.success(),
        "zedc edit --force failed: {}",
        String::from_utf8_lossy(&forced.stderr)
    );
    let forced_json = parse_json(&String::from_utf8_lossy(&forced.stdout))?;
    assert_eq!(forced_json.field("written"), Some(&JsonVal::Bool(true)));
    let after_force = fs::read_to_string(&file)?;
    assert!(
        after_force.contains("main() -> bool = 42;"),
        "forced edit must write replacement to disk, got:\n{after_force}"
    );
    Ok(())
}

#[test]
fn zedc_all_json_subcommands_validate_with_strict_rfc8259_json_parser() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("json")?;
    let file = tmp.write(
        "sample.zed",
        "double(x: int) -> int = x * 2;\nmain() -> int = double(21);\n",
    )?;
    let div0 = tmp.write("div0.zed", "main() -> int = 10 div 0;\n")?;

    let sk_list = Command::new(bin)
        .args(["skills", "list", "--json"])
        .output()?;
    assert!(sk_list.status.success());
    let sk_list_j = parse_json(&String::from_utf8_lossy(&sk_list.stdout))?;
    assert_eq!(
        sk_list_j.field("schema").and_then(JsonVal::as_str),
        Some("zedc.skills.list.v1")
    );

    let sk_get = Command::new(bin)
        .args(["skills", "get", "core", "--section", "Functions", "--json"])
        .output()?;
    assert!(sk_get.status.success());
    let sk_get_j = parse_json(&String::from_utf8_lossy(&sk_get.stdout))?;
    assert_eq!(
        sk_get_j.field("schema").and_then(JsonVal::as_str),
        Some("zedc.skills.get.v1")
    );

    let vw = Command::new(bin)
        .args(["view"])
        .arg(&file)
        .args(["--outline", "--handles", "--json"])
        .output()?;
    assert!(vw.status.success());
    let vw_j = parse_json(&String::from_utf8_lossy(&vw.stdout))?;
    assert_eq!(
        vw_j.field("mode").and_then(JsonVal::as_str),
        Some("outline")
    );

    let qr = Command::new(bin)
        .args(["query"])
        .arg(&file)
        .args(["--refs", "double", "--json"])
        .output()?;
    assert!(qr.status.success());
    let qr_j = parse_json(&String::from_utf8_lossy(&qr.stdout))?;
    assert_eq!(qr_j.field("mode").and_then(JsonVal::as_str), Some("refs"));

    let dev = Command::new(bin)
        .args(["dev", "--json"])
        .arg(&file)
        .output()?;
    assert!(dev.status.success());
    let dev_j = parse_json(&String::from_utf8_lossy(&dev.stdout))?;
    assert_eq!(
        dev_j.field("schema").and_then(JsonVal::as_str),
        Some("zedc.dev.v1")
    );

    let mem = Command::new(bin)
        .args(["mem", "--json"])
        .arg(&file)
        .output()?;
    assert!(mem.status.success());
    let mem_j = parse_json(&String::from_utf8_lossy(&mem.stdout))?;
    assert_eq!(
        mem_j.field("schema").and_then(JsonVal::as_str),
        Some("zedc.mem.v1")
    );

    let sz = Command::new(bin)
        .args(["size", "--json"])
        .arg(&file)
        .output()?;
    assert!(sz.status.success());
    let sz_j = parse_json(&String::from_utf8_lossy(&sz.stdout))?;
    assert!(sz_j.field("retentionReasons").is_some());

    let tg = Command::new(bin).args(["targets", "--json"]).output()?;
    assert!(tg.status.success());
    let tg_j = parse_json(&String::from_utf8_lossy(&tg.stdout))?;
    assert_eq!(
        tg_j.field("schema").and_then(JsonVal::as_str),
        Some("zedc.targets.v1")
    );

    let exp = Command::new(bin)
        .args(["explain", "E_UNHANDLED_FAILURE", "--json"])
        .output()?;
    assert!(exp.status.success());
    let exp_j = parse_json(&String::from_utf8_lossy(&exp.stdout))?;
    assert_eq!(
        exp_j.field("code").and_then(JsonVal::as_str),
        Some("E_UNHANDLED_FAILURE")
    );

    let chk_ok = Command::new(bin)
        .args(["check", "--format", "json"])
        .arg(&file)
        .output()?;
    assert!(chk_ok.status.success());
    let chk_arr = parse_json(&String::from_utf8_lossy(&chk_ok.stdout))?;
    assert!(chk_arr.as_array().is_some_and(<[JsonVal]>::is_empty));

    let fp = Command::new(bin)
        .args(["check"])
        .arg(&div0)
        .args([
            "--fix-plan",
            "--max-safety",
            "local-control-or-fallback",
            "--json",
        ])
        .output()?;
    assert!(fp.status.success());
    let fp_j = parse_json(&String::from_utf8_lossy(&fp.stdout))?;
    assert_eq!(
        fp_j.field("max_safety").and_then(JsonVal::as_str),
        Some("local-control-or-fallback")
    );
    Ok(())
}
