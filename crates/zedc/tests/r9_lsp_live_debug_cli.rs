//! End-to-end integration tests for `zedc lsp` semantic/live-evolution JSON-RPC
//! wiring (`lsp_session_rpc.rs`) and `zedc live-debug` (`live_debug_commands.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode};
use zedc::LspServer;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zedc_r9_lsp_live_debug_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn lsp_server_json_rpc_hover_goto_tokens_inlay_watch_fast_link_and_live_patch() -> TestRes {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::Legacy);
    let init = srv
        .handle_message(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#)
        .ok_or("missing init response")?;
    assert!(init.contains(r#""hoverProvider":true"#), "{init}");
    assert!(init.contains(r#""definitionProvider":true"#), "{init}");
    assert!(init.contains(r#""inlayHintProvider":true"#), "{init}");
    assert!(init.contains(r#""semanticTokensProvider""#), "{init}");
    assert!(init.contains(r#""zeroLldSingleFnPatch":true"#), "{init}");

    // Open document with doc comment, helper, call site, and pure watch probe.
    let doc_v1 = "/// Doubles x.\nhelper(x: int) -> int = x * 2;\nmain() -> int = helper(21);\n//> helper(21)\n";
    let did_open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file:///app.zed","text":{}}}}}}}"#,
        serde_json::to_string(doc_v1)?
    );
    assert!(srv.handle_message(&did_open).is_none());

    // Hover on `helper` call site (line 2, char 18).
    let hover = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///app.zed"},"position":{"line":2,"character":18}}}"#,
        )
        .ok_or("missing hover")?;
    assert!(hover.contains(r#""symbol":"helper""#), "{hover}");

    // Go-to-definition from `helper` call site resolves to line 1.
    let def = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///app.zed"},"position":{"line":2,"character":18}}}"#,
        )
        .ok_or("missing definition")?;
    assert!(def.contains(r#""line":1"#), "{def}");

    // Semantic tokens return non-empty delta-encoded 5-tuple stream.
    let toks = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/semanticTokens/full","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing semantic tokens")?;
    assert!(
        toks.contains(r#""data":["#) && !toks.contains(r#""data":[]"#),
        "{toks}"
    );

    // Watch probes evaluate `//> helper(21)` -> `42` and cache hit on second query.
    let wp1 = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":5,"method":"zed/watchProbes","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing watch probes")?;
    assert!(
        wp1.contains(r#""status":"ok""#) && wp1.contains(r#""surface":"42""#),
        "{wp1}"
    );
    let wp2 = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":6,"method":"zed/watchProbes","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing cached watch probes")?;
    assert!(wp2.contains(r#""cacheHit":true"#), "{wp2}");

    // Inlay hints include Type and WatchProbe facts.
    let inlays = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":7,"method":"textDocument/inlayHint","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing inlay hints")?;
    assert!(inlays.contains(r#""kind":"type""#), "{inlays}");
    assert!(inlays.contains(r#""kind":"watch_probe""#), "{inlays}");

    // Fast dev link succeeds with 0 LLD invocations and 0 compiler symbols.
    let flink = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":8,"method":"zed/fastDevLink","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing fast dev link")?;
    assert!(flink.contains(r#""lldInvocations":0"#), "{flink}");
    assert!(flink.contains(r#""compilerSyms":0"#), "{flink}");

    // Negative control: zed/livePatch fails closed without LivePatchCap enabled.
    let denied = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":9,"method":"zed/livePatch","params":{"textDocument":{"uri":"file:///app.zed"},"function":"helper"}}"#,
        )
        .ok_or("missing denied livePatch")?;
    assert!(denied.contains(r#""error""#), "{denied}");

    // Enable live patching, patch `helper` v1 -> edit body -> patch v2 with 0 LLD.
    srv.enable_live_patch();
    let p1 = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":10,"method":"zed/livePatch","params":{"textDocument":{"uri":"file:///app.zed"},"function":"helper"}}"#,
        )
        .ok_or("missing livePatch v1")?;
    assert!(
        p1.contains(r#""execVersion":1"#) && p1.contains(r#""lldInvocations":0"#),
        "{p1}"
    );

    let doc_v2 = "/// Triples x.\nhelper(x: int) -> int = x * 3;\nmain() -> int = helper(21);\n//> helper(21)\n";
    let did_change = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"file:///app.zed"}},"contentChanges":[{{"text":{}}}]}}}}"#,
        serde_json::to_string(doc_v2)?
    );
    assert!(srv.handle_message(&did_change).is_none());
    let p2 = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":11,"method":"zed/livePatch","params":{"textDocument":{"uri":"file:///app.zed"},"function":"helper"}}"#,
        )
        .ok_or("missing livePatch v2")?;
    assert!(
        p2.contains(r#""execVersion":2"#)
            && p2.contains(r#""lldInvocations":0"#)
            && p2.contains(r#""retiredCodePages":0"#),
        "{p2}"
    );

    let status = srv
        .handle_message(r#"{"jsonrpc":"2.0","id":12,"method":"zed/liveStatus","params":{}}"#)
        .ok_or("missing liveStatus")?;
    assert!(
        status.contains(r#""livePatchEnabled":true"#)
            && status.contains(r#""totalLldInvocations":0"#),
        "{status}"
    );

    // Negative controls: unknown URI, missing position, missing function param.
    let bad_uri = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":13,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///missing.zed"},"position":{"line":0,"character":0}}}"#,
        )
        .ok_or("missing bad uri error")?;
    assert!(bad_uri.contains(r#""error""#), "{bad_uri}");
    let bad_pos = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":14,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing bad pos error")?;
    assert!(bad_pos.contains(r#""error""#), "{bad_pos}");
    let bad_fn = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":15,"method":"zed/livePatch","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .ok_or("missing bad fn error")?;
    assert!(bad_fn.contains(r#""error""#), "{bad_fn}");

    assert!(
        srv.handle_message(
            r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///app.zed"}}}"#,
        )
        .is_none()
    );
    assert_eq!(srv.session().open_unit_count(), 0);
    Ok(())
}

#[test]
fn zedc_live_debug_cli_nan_origin_and_replay_continue_both_syntax_modes() -> TestRes {
    let dir = TempDirGuard::new("cli")?;
    let bin = env!("CARGO_BIN_EXE_zedc");

    let nan_file = dir.0.join("nan_prog.zed");
    fs::write(
        &nan_file,
        "calc(x: f64) -> f64 = {\n  local z = x - x;\n  local bad = z / z;\n  bad + 1.0\n};\nmain() -> f64 = calc(5.0);\n",
    )?;
    let clean_file = dir.0.join("clean_prog.zed");
    fs::write(&clean_file, "main() -> f64 = 12.0 / 3.0;\n")?;
    let dot_file = dir.0.join("dot_edit.zed");
    fs::write(
        &dot_file,
        "calc(x: f64) -> f64 = {\n  y = x * 2.0;\n  y + 1.0\n};\nmain() -> f64 = calc(4.0);\n",
    )?;

    // 1. `--debug-nan-origin --json` pinpoints `op == "div"` on `nan_prog.zed`.
    let out_nan = Command::new(bin)
        .args(["live-debug", "--debug-nan-origin", "--json"])
        .arg(&nan_file)
        .output()?;
    assert!(out_nan.status.success(), "{out_nan:?}");
    let nan_json = String::from_utf8(out_nan.stdout)?;
    assert!(
        nan_json.contains(r#""schema":"zed.debug.nan_origin.v1""#),
        "{nan_json}"
    );
    assert!(nan_json.contains(r#""nan_detected":true"#), "{nan_json}");
    assert!(nan_json.contains(r#""op":"div""#), "{nan_json}");

    // 2. Disabled `--debug-nan-origin` reports zero overhead bypass cleanly.
    let out_off = Command::new(bin)
        .args(["live-debug"])
        .arg(&clean_file)
        .output()?;
    assert!(out_off.status.success(), "{out_off:?}");
    assert!(String::from_utf8(out_off.stdout)?.contains("nan-origin disabled"));

    // 3. `Replay` mode (`--edit-file` without `--continue-from`).
    let out_rep = Command::new(bin)
        .args(["live-debug", "--debug-nan-origin", "--edit-file"])
        .arg(&clean_file)
        .arg(&nan_file)
        .output()?;
    assert!(out_rep.status.success(), "{out_rep:?}");
    let rep_txt = String::from_utf8(out_rep.stdout)?;
    assert!(
        rep_txt.contains("live-debug replay: replayed=2 continued=0"),
        "{rep_txt}"
    );

    // 4. `Continue` mode (`--continue-from 2 --dot-assign --json`).
    let out_cont = Command::new(bin)
        .args([
            "live-debug",
            "--dot-assign",
            "--continue-from",
            "2",
            "--json",
            "--edit-file",
        ])
        .arg(&dot_file)
        .arg(&clean_file)
        .output()?;
    assert!(out_cont.status.success(), "{out_cont:?}");
    let cont_json = String::from_utf8(out_cont.stdout)?;
    assert!(
        cont_json.contains(r#""schema":"zed.debug.replay_continue.v1""#),
        "{cont_json}"
    );
    assert!(cont_json.contains(r#""mode":"continue""#), "{cont_json}");
    assert!(cont_json.contains(r#""waves_replayed":1"#), "{cont_json}");
    assert!(
        cont_json.contains(r#""live_waves_continued":1"#),
        "{cont_json}"
    );
    assert!(
        cont_json.contains(r#""edited_live_objects":0"#),
        "{cont_json}"
    );
    Ok(())
}
