//! End-to-end CLI & RPC tests for Batch 3 `R9` `zedc` subcommands:
//! 1. `zedc query --type <sig> [--pure] [--no-writes] [--json]`, `--by-hash <hex>`,
//!    and `--duplicates` against the real `zedc` binary.
//! 2. `zedc mcp` live verified `patch_apply` RPC over `CompileDag` (both compiler
//!    closed repairs via `DiagnosticFixPlan` and explicit verified span edits,
//!    with fail-closed hash-drift, safety-tier, span, and regression rejections).
//! 3. `zedc repl` inverse-Futamura engine (`zed-driver::live_eval` + W^X
//!    `LiveCodeTable`): single-line & multi-line declarations/expressions,
//!    `:type`, `:ir`, `:stats`, `:mode`, `:parity`, `:reset`, `:quit`, and
//!    scripted non-interactive stdin in both `Legacy` and `--dot-assign` modes.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context, Result, ensure};
use serde_json::Value;
use zed_diag::RepairSafety;
use zed_driver::{SyntaxMode, hash_source_hex};
use zedc::mcp_patch_rpc::{
    McpPatchSession, PatchApplyRequest, PatchEditSpec, handle_mcp_patch_apply,
    render_patch_apply_json,
};
use zedc::repl_cmd::{FutamuraMode, MultiLineBuffer, MultiLineStatus, run_repl_script};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("zedc-r9-b3-g6-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_zedc(dir: &Path, args: &[&str], stdin_data: &str, expect_ok: bool) -> Result<String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .context("stdin pipe")?
        .write_all(stdin_data.as_bytes())?;
    let out = child.wait_with_output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    ensure!(
        out.status.success() == expect_ok,
        "zedc {args:?} status={:?} expect_ok={expect_ok}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status.code()
    );
    Ok(if expect_ok { stdout } else { stderr })
}

#[test]
fn zedc_query_type_by_hash_and_duplicates_cli() -> Result<()> {
    let dir = TempDir::new("query_cli")?;
    let file = dir.0.join("lib.zed");
    fs::write(
        &file,
        "\
add_one(x: int) -> int = x + 1;
inc_val(y: int) -> int = y + 1;
scale(a: int, b: int) -> int = a * b;
emit_msg(m: MainArgs) -> Unit {
    m.stdout <- \"hi\";
    ()
}
main() -> int = add_one(1) + inc_val(2) + scale(3, 4);
",
    )?;
    let fstr = file.to_str().context("utf8 path")?;

    // 1. `--type "int -> int" --pure --json`
    let ty_out = run_zedc(
        &dir.0,
        &["query", fstr, "--type", "int -> int", "--pure", "--json"],
        "",
        true,
    )?;
    let ty_json: Value = serde_json::from_str(&ty_out)?;
    assert_eq!(ty_json["schema"], "zedc.query.v1");
    assert_eq!(ty_json["mode"], "type");
    let hits = ty_json["hits"].as_array().context("hits array")?;
    assert_eq!(hits.len(), 2);
    assert!(hits.iter().any(|h| h["name"] == "add_one"));
    assert!(hits.iter().any(|h| h["name"] == "inc_val"));

    // Multi-arg arrow query `(int, int) -> int` matches `scale`.
    let scale_out = run_zedc(
        &dir.0,
        &["query", fstr, "--type", "(int, int) -> int", "--json"],
        "",
        true,
    )?;
    let scale_json: Value = serde_json::from_str(&scale_out)?;
    assert_eq!(scale_json["count"], 1);
    assert_eq!(scale_json["hits"][0]["name"], "scale");

    // `emit_msg` matches without `--no-writes`, excluded by `--no-writes`.
    let io_all_out = run_zedc(
        &dir.0,
        &["query", fstr, "--type", "MainArgs -> Unit", "--json"],
        "",
        true,
    )?;
    let io_all_json: Value = serde_json::from_str(&io_all_out)?;
    assert_eq!(io_all_json["count"], 1);
    assert_eq!(io_all_json["hits"][0]["name"], "emit_msg");

    let io_out = run_zedc(
        &dir.0,
        &[
            "query",
            fstr,
            "--type",
            "MainArgs -> Unit",
            "--no-writes",
            "--json",
        ],
        "",
        true,
    )?;
    let io_json: Value = serde_json::from_str(&io_out)?;
    assert_eq!(io_json["count"], 0);

    // 2. `--duplicates --json` finds the α-equivalent `add_one` / `inc_val` pair!
    let dup_out = run_zedc(&dir.0, &["query", fstr, "--duplicates", "--json"], "", true)?;
    let dup_json: Value = serde_json::from_str(&dup_out)?;
    assert_eq!(dup_json["mode"], "duplicates");
    assert_eq!(dup_json["count"], 2);
    let snippet = dup_json["hits"][0]["snippet"]
        .as_str()
        .context("dup snippet")?;
    let hash_prefix = snippet
        .strip_prefix("dup_group=")
        .and_then(|s| s.split_whitespace().next())
        .context("extract dup_group prefix")?;

    // 3. `--by-hash <prefix> --json` retrieves both α-equivalent functions!
    let bh_out = run_zedc(
        &dir.0,
        &["query", fstr, "--by-hash", hash_prefix, "--json"],
        "",
        true,
    )?;
    let bh_json: Value = serde_json::from_str(&bh_out)?;
    assert_eq!(bh_json["mode"], "by-hash");
    assert_eq!(bh_json["count"], 2);

    // Invalid `--by-hash` fails closed.
    let _ = run_zedc(&dir.0, &["query", fstr, "--by-hash", "not-hex!"], "", false)?;
    Ok(())
}

#[test]
fn zedc_mcp_patch_apply_rpc_verifies_closed_repairs_over_compile_dag() -> Result<()> {
    let dir = TempDir::new("mcp_patch")?;
    let bad_file = dir.0.join("div.zed");
    let bad_src = "main() -> int = 10 div 0;\n";
    fs::write(&bad_file, bad_src)?;
    let orig_hash = hash_source_hex(bad_src);

    // 1. Direct API tests over `McpPatchSession`:
    let mut session = McpPatchSession::new();
    assert_eq!(session.revisions_applied(), 0);
    assert!(session.dag().is_empty());

    // (a) Fail closed on stale hash.
    let stale_req = PatchApplyRequest {
        file: Some(bad_file.clone()),
        source: None,
        expect_hash: Some("0".repeat(64)),
        repair_index: Some(0),
        max_safety: RepairSafety::LocalControlOrFallback,
        edits: Vec::new(),
        dry_run: true,
        force: false,
        syntax_mode: SyntaxMode::Legacy,
    };
    assert!(session.apply_verified_patch(&stale_req).is_err());

    // (b) Fail closed when `max_safety` (`FormatOnly`) excludes the `LocalControlOrFallback` repair.
    let strict_req = PatchApplyRequest {
        expect_hash: Some(orig_hash.clone()),
        max_safety: RepairSafety::FormatOnly,
        ..stale_req.clone()
    };
    assert!(session.apply_verified_patch(&strict_req).is_err());

    // (c) Dry-run verified closed repair under `LocalControlOrFallback`: fixes error, leaves disk untouched!
    let dry_req = PatchApplyRequest {
        expect_hash: Some(orig_hash.clone()),
        max_safety: RepairSafety::LocalControlOrFallback,
        dry_run: true,
        ..stale_req.clone()
    };
    let dry_out = session.apply_verified_patch(&dry_req)?;
    assert!(dry_out.applied && !dry_out.written && dry_out.dry_run);
    assert_eq!(dry_out.before_errors, 1);
    assert_eq!(dry_out.after_errors, 0);
    assert!(dry_out.dag_nodes >= 2 && dry_out.dag_edges >= 1);
    assert_eq!(fs::read_to_string(&bad_file)?, bad_src);
    let rendered = render_patch_apply_json(&dry_out);
    let rjson: Value = serde_json::from_str(&rendered)?;
    assert_eq!(rjson["schema"], "zedc.mcp.patch_apply.v1");
    assert_eq!(rjson["after_errors"], 0);
    assert!(rjson["diagnostics"].is_array());

    // (d) Live commit writes repaired source atomically to disk and advances `CompileDag`!
    let commit_req = PatchApplyRequest {
        dry_run: false,
        ..dry_req
    };
    let commit_out = session.apply_verified_patch(&commit_req)?;
    assert!(commit_out.written);
    assert_eq!(session.revisions_applied(), 2);
    assert!(commit_out.dag_nodes > dry_out.dag_nodes);
    let disk_after = fs::read_to_string(&bad_file)?;
    assert_ne!(disk_after, bad_src);
    assert_eq!(hash_source_hex(&disk_after), commit_out.new_hash);

    // (e) Explicit verified span edit failing closed when introducing a type error (`force: false`).
    let ok_src = "main() -> int = 41;\n";
    let ok_hash = hash_source_hex(ok_src);
    let reg_req = PatchApplyRequest {
        file: None,
        source: Some(ok_src.to_owned()),
        expect_hash: Some(ok_hash.clone()),
        repair_index: None,
        max_safety: RepairSafety::BehaviorPreserving,
        edits: vec![PatchEditSpec {
            start: 16,
            end: 18,
            replacement: "\"bad\"".to_owned(),
        }],
        dry_run: true,
        force: false,
        syntax_mode: SyntaxMode::Legacy,
    };
    assert!(session.apply_verified_patch(&reg_req).is_err());

    // (f) Explicit verified span edit succeeding cleanly (`41` -> `42`) via `handle_mcp_patch_apply`!
    let rpc_ok = serde_json::json!({
        "jsonrpc": "2.0",
        "id": "p1",
        "method": "tools/call",
        "params": {
            "name": "patch_apply",
            "arguments": {
                "source": ok_src,
                "expect_hash": ok_hash,
                "dry_run": true,
                "edits": [{"start": 16, "end": 18, "replacement": "42"}]
            }
        }
    })
    .to_string();
    let payload_str = handle_mcp_patch_apply(&rpc_ok, &mut session)?;
    let payload_val: Value = serde_json::from_str(&payload_str)?;
    assert_eq!(payload_val["applied"], true);
    assert_eq!(payload_val["after_errors"], 0);
    assert!(payload_val["source"].as_str().unwrap_or("").contains("42"));

    // Invalid JSON / missing file & source / bad edit fields fail closed.
    assert!(handle_mcp_patch_apply("{bad", &mut session).is_err());
    assert!(
        handle_mcp_patch_apply("{\"params\":{\"name\":\"patch_apply\"}}", &mut session).is_err()
    );

    // 2. Real `zedc mcp` subprocess stdio JSON-RPC 2.0 round-trip (`tools/list` + `patch_apply`)!
    let live_file = dir.0.join("live.zed");
    fs::write(&live_file, bad_src)?;
    let req_stream = format!(
        "{}\n{}\n",
        serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "patch_apply",
                "arguments": {
                    "file": live_file.display().to_string(),
                    "expect_hash": orig_hash,
                    "max_safety": "local-control-or-fallback",
                    "repair_index": 0
                }
            }
        })
    );
    let mcp_out = run_zedc(&dir.0, &["mcp"], &req_stream, true)?;
    let resp_lines: Vec<Value> = mcp_out
        .lines()
        .map(serde_json::from_str)
        .collect::<std::result::Result<_, _>>()?;
    assert_eq!(resp_lines.len(), 2);
    assert!(
        resp_lines[0]["result"]["tools"]
            .as_array()
            .context("tools")?
            .iter()
            .any(|t| t["name"] == "patch_apply" || t == "patch_apply")
    );
    assert_eq!(resp_lines[1]["result"]["isError"], false);
    let inner_out: Value = serde_json::from_str(
        resp_lines[1]["result"]["content"][0]["text"]
            .as_str()
            .context("patch_apply content text")?,
    )?;
    assert_eq!(inner_out["schema"], "zedc.mcp.patch_apply.v1");
    assert_eq!(inner_out["applied"], true);
    assert_eq!(inner_out["written"], true);
    assert_eq!(inner_out["after_errors"], 0);
    Ok(())
}

#[test]
fn zedc_repl_futamura_multiline_modes_ir_stats_and_cli_script() -> Result<()> {
    // 1. Unit checks for `FutamuraMode` and `MultiLineBuffer` edge cases.
    assert_eq!(FutamuraMode::parse("auto")?, FutamuraMode::Auto);
    assert_eq!(FutamuraMode::parse("interp")?, FutamuraMode::Interp);
    assert_eq!(FutamuraMode::parse("jit")?, FutamuraMode::Jit);
    assert!(FutamuraMode::parse("unknown").is_err());

    let mut ml = MultiLineBuffer::new();
    assert!(!ml.is_pending());
    assert_eq!(ml.push_line("/* block open"), MultiLineStatus::Incomplete);
    assert!(ml.is_pending());
    assert_eq!(
        ml.push_line("still comment */ f(x: int) -> int = {"),
        MultiLineStatus::Incomplete
    );
    assert_eq!(
        ml.push_line("    local s = \"{\" ++ \"}\"; // brace in string ignored"),
        MultiLineStatus::Incomplete
    );
    assert!(matches!(
        ml.push_line("    x + 1\n};"),
        MultiLineStatus::Complete(_)
    ));
    assert!(!ml.is_pending());
    assert_eq!(ml.push_line("(\"unclosed"), MultiLineStatus::Incomplete);
    assert!(ml.flush_eof().is_some());
    assert!(ml.flush_eof().is_none());

    // 2. Direct scripted inverse-Futamura session via `run_repl_script` (Legacy + DotAssign).
    let legacy_script = "\
add_ml(a: int, b: int) -> int = {
    s = a + b;
    s * 2
};
add_ml(3, 4)
add_ml(3, 4)
add_ml(3, 4)
:type add_ml(3, 4)
:ir add_ml(3, 4)
:stats
:mode interp
add_ml(10, 11)
:mode jit
add_ml(10, 11)
:mode
:parity add_ml(3, 4)
:reset
:stats
:quit
";
    let out_legacy = run_repl_script(legacy_script, false, false, 64)?;
    assert!(out_legacy.contains("add_ml"), "out:\n{out_legacy}");
    assert!(out_legacy.contains("14"), "out:\n{out_legacy}");
    assert!(out_legacy.contains("42"), "out:\n{out_legacy}");
    assert!(
        out_legacy.contains("ir entry=__zed_repl_value") && out_legacy.contains("rc_verified=true")
    );
    assert!(out_legacy.contains("promotions=1") && out_legacy.contains("live_code_pages=1"));
    assert!(out_legacy.contains("parity OK (4/4 modes): int:14"));
    assert!(out_legacy.contains("retired_code_pages=0"));

    // DotAssign scripted execution with multi-line block!
    let dot_script = "\
compute(n: int) -> int = {
    t = n * 3;
    t + 1
};
compute(5)
:ir compute(5)
:parity compute(5)
:quit
";
    let out_dot = run_repl_script(dot_script, true, true, 64)?;
    let dot_rows: Vec<Value> = out_dot
        .lines()
        .map(serde_json::from_str)
        .collect::<std::result::Result<_, _>>()?;
    assert_eq!(dot_rows.len(), 4, "{out_dot}");
    assert_eq!(dot_rows[1]["result"], "16");
    assert!(
        dot_rows[2]["result"]
            .as_str()
            .unwrap_or("")
            .contains("alpha_hash=")
    );
    assert!(
        dot_rows[3]["result"]
            .as_str()
            .unwrap_or("")
            .contains("parity OK (4/4 modes): int:16")
    );

    // 3. Real `zedc repl --batch --json` subprocess execution!
    let dir = TempDir::new("repl_cli")?;
    let cli_out = run_zedc(&dir.0, &["repl", "--batch", "--json"], legacy_script, true)?;
    let rows: Vec<Value> = cli_out
        .lines()
        .map(serde_json::from_str)
        .collect::<std::result::Result<_, _>>()?;
    assert!(
        rows.iter().all(|r| r["ok"] == true),
        "unexpected failure in repl:\n{cli_out}"
    );
    assert!(rows.iter().any(|r| r["result"] == "14"));
    assert!(
        rows.iter()
            .any(|r| r["result"].as_str().unwrap_or("").contains("parity OK"))
    );
    Ok(())
}
