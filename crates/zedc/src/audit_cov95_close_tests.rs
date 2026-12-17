//! Targeted coverage-closure unit tests (Part 3: inspect, LSP cross-file, WASM).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::SyntaxMode;

use crate::commands::{CliOutputMode, build_wasm};
use crate::inspect_commands::{TargetsArgs, cmd_targets};
use crate::lsp_commands::LspServer;
use crate::{BuildCliArgs, CliOptLevel, TargetSpecArgs};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-audit95-c-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn mk_wasm_build(file: PathBuf, output: PathBuf, deny_warnings: bool) -> BuildCliArgs {
    BuildCliArgs {
        file,
        output,
        verify_pins: false,
        opt: CliOptLevel::Fast,
        target: Some("wasm".into()),
        backend: None,
        c_library: false,
        cpu_tiers: None,
        debug: false,
        debug_info: false,
        strip: false,
        no_dwarf: false,
        dot_assign: true,
        deny_warnings,
        strict: false,
        remarks: None,
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        output_mode: CliOutputMode::Print,
        json: false,
        target_spec: TargetSpecArgs::default(),
    }
}

#[test]
fn close_inspect_lsp_crossfile_and_wasm_gaps() {
    // 1. inspect_commands line 113: explicit --backend with --check cpu
    let t = cmd_targets(TargetsArgs {
        check: Some("cpu".into()),
        backend: Some("cranelift".into()),
        json: false,
    })
    .unwrap();
    assert!(t.contains("cranelift"));

    // 2. lsp_session_rpc lines 254-262 + lsp_commands cross-file retry & didChange edge cases
    let dir = tmp_dir("lsp_xfile");
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let util_p = dir.join("util.zed");
    fs::write(&util_p, "dbl(x: int) -> int = x + x;\n").unwrap();
    let main_p = dir.join("main.zed");
    let main_src = "import util;\nmain() -> int = util.dbl(3);\n";
    fs::write(&main_p, main_src).unwrap();

    let root_uri = format!("file://{}", dir.display());
    let main_uri = format!("file://{}", main_p.display());
    let util_uri = format!("file://{}", util_p.display());

    let mut srv = LspServer::new(80, SyntaxMode::DotAssign);
    let init = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"{root_uri}"}}}}"#
    );
    assert!(srv.handle_message(&init).is_some());

    // Open main.zed (which imports util.zed)
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{main_uri}","text":"import util;\nmain() -> int = util.dbl(3);\n"}}}}}}"#
    );
    assert!(srv.handle_message(&open).is_none());

    // Hover & definition on `dbl` in main.zed -> triggers needs_cross_file_retry + open_scoped_import_deps
    let hov = format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":1,"character":22}}}}}}"#
    );
    assert!(srv.handle_message(&hov).is_some());
    let def = format!(
        r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":1,"character":22}}}}}}"#
    );
    assert!(srv.handle_message(&def).is_some());

    // Modify util.zed -> triggers flush_and_publish refresh_unit_overlay on importing main.zed
    let ch_util = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{util_uri}"}},"contentChanges":[{{"text":"dbl(x: int) -> int = x * 2;\n"}}]}}}}"#
    );
    assert!(srv.handle_message(&ch_util).is_none());

    // Close util.zed so docs does NOT contain util_uri, then ask definition from main.zed
    // -> hits lsp_session_rpc disk fallback inside workspace_roots!
    let close_util = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didClose","params":{{"textDocument":{{"uri":"{util_uri}"}}}}}}"#
    );
    assert!(srv.handle_message(&close_util).is_none());
    let def2 = format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":1,"character":22}}}}}}"#
    );
    assert!(srv.handle_message(&def2).is_some());

    // didChange malformed edge cases (no params, no uri, no contentChanges, no text) + inline text formatting
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"textDocument/didChange"}"#)
            .is_none()
    );
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{}}"#)
            .is_none()
    );
    assert!(srv.handle_message(r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x.zed"}}}"#).is_none());
    assert!(srv.handle_message(r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///x.zed"},"contentChanges":[{}]}}"#).is_none());
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"custom/notify"}"#)
            .is_none()
    );
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"textDocument/didSave"}"#)
            .is_none()
    );
    let fmt_via_msg = format!(
        r#"{{"jsonrpc":"2.0","id":50,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{main_uri}"}}}}}}"#
    );
    assert!(srv.handle_message(&fmt_via_msg).unwrap().contains("result"));
    let on_demand_p = dir.join("ondemand.zed");
    fs::write(&on_demand_p, "od() -> int = 9;\n").unwrap();
    let od_uri = format!("file://{}", on_demand_p.display());
    let od_req = format!(
        r#"{{"jsonrpc":"2.0","id":51,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{od_uri}"}}}}}}"#
    );
    assert!(srv.handle_message(&od_req).unwrap().contains("result"));
    let fmt_inline = r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/formatting","params":{"text":"main() -> int = 1;\n"}}"#;
    assert!(srv.handle_readonly_request(fmt_inline).contains("result"));

    // 3. commands_wasm: deny_warnings on file with warning + write_bytes failure (dir as output)
    let warn_f = dir.join("warn.zed");
    fs::write(
        &warn_f,
        "f(x: int) -> int = { a = x; 0 };\nmain() -> int = f(1);\n",
    )
    .unwrap();
    let mut wb = mk_wasm_build(warn_f, dir.join("out.wasm"), true);
    assert!(build_wasm(&wb, true).is_err());
    wb.deny_warnings = false;
    wb.output = dir.clone(); // writing to a directory triggers write_bytes Err
    assert!(build_wasm(&wb, true).is_err());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn close_remaining_property_proof_lsp_repl_and_harness_gaps() {
    use crate::Cli;
    use crate::commands::execute_target;
    use crate::lsp_commands::{LspServer, serve_lsp_io};
    use crate::repl::ReplArgs;
    use crate::repl::{native, run_io};
    use clap::Parser;
    use std::io::Cursor;

    let dir = tmp_dir("close_rem");
    let run_cli = |args: &[&str]| execute_target(Cli::try_parse_from(args).unwrap());

    // 1. info_and_test/property.rs: non-int param, origin fails, binary-search shrink loop
    let p_str = dir.join("p_str.zed");
    fs::write(&p_str, "prop_s(s: bool) -> bool = s;\nmain() -> int = 0;\n").unwrap();
    assert!(run_cli(&["zedc", "test", p_str.to_str().unwrap()]).is_err());

    let p_fail = dir.join("p_fail.zed");
    fs::write(
        &p_fail,
        "prop_origin(x: int) -> bool = x == 9999999999;\nprop_mid(x: int) -> bool = x < 50 && x > -50;\nmain() -> int = 0;\n",
    )
    .unwrap();
    assert!(run_cli(&["zedc", "test", p_fail.to_str().unwrap()]).is_err());
    let p_nb = dir.join("p_nb.zed");
    fs::write(&p_nb, "prop_nb(x: int) -> int = x;\nmain() -> int = 0;\n").unwrap();
    assert!(run_cli(&["zedc", "test", p_nb.to_str().unwrap()]).is_err());
    let p_oerr = dir.join("p_oerr.zed");
    fs::write(
        &p_oerr,
        "prop_oerr(x: int) -> bool | int = if x == 0 { 1 } else { false };\nmain() -> int = 0;\n",
    )
    .unwrap();
    assert!(
        run_cli(&[
            "zedc",
            "test",
            "--stack-limit",
            "16",
            p_oerr.to_str().unwrap()
        ])
        .is_err()
    );

    // 2. abi_and_proof/artifact.rs: multi-file workspace (ws.workspace.is_some()) + schema/source/zir mismatch
    let ws_dir = dir.join("pws");
    fs::create_dir_all(&ws_dir).unwrap();
    fs::write(ws_dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    fs::write(ws_dir.join("a.zed"), "helper(x: int) -> int = x + 1;\n").unwrap();
    let ws_main = ws_dir.join("main.zed");
    fs::write(&ws_main, "import a;\nmain() -> int = a.helper(41);\n").unwrap();
    let proof_path = ws_dir.join("zed.proof");
    let ws_main_s = ws_main.to_str().unwrap();
    let proof_s = proof_path.to_str().unwrap();
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "update",
            ws_main_s,
            "--proof-file",
            proof_s
        ])
        .is_ok()
    );
    let orig_proof = fs::read_to_string(&proof_path).unwrap();
    for (from, to) in [
        ("zed.proof.v2", "zed.proof.v999"),
        ("\"source_blake3\":\"", "\"source_blake3\":\"deadbeef"),
        ("\"zir_blake3\":\"", "\"zir_blake3\":\"deadbeef"),
    ] {
        if orig_proof.contains(from) {
            fs::write(&proof_path, orig_proof.replacen(from, to, 1)).unwrap();
            assert!(
                run_cli(&["zedc", "proof", "check", ws_main_s, "--proof-file", proof_s]).is_err()
            );
        }
    }
    fs::write(&proof_path, &orig_proof).unwrap();
    assert!(run_cli(&["zedc", "proof", "check", ws_main_s, "--proof-file", proof_s]).is_ok());
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "update",
            "--json",
            "--proof-file",
            proof_s,
            ws_main_s
        ])
        .is_ok()
    );
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "check",
            "--json",
            "--proof-file",
            proof_s,
            ws_main_s
        ])
        .is_ok()
    );
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "inspect",
            "--proof-file",
            proof_s,
            ws_main_s
        ])
        .is_ok()
    );
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "inspect",
            "--json",
            "--proof-file",
            proof_s,
            ws_main_s
        ])
        .is_ok()
    );
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "update",
            ws_main_s,
            "--proof-file",
            ws_dir.to_str().unwrap()
        ])
        .is_err()
    );
    let bad_src = ws_dir.join("bad_syntax.zed");
    fs::write(&bad_src, "main( = ;\n").unwrap();
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "check",
            bad_src.to_str().unwrap(),
            "--proof-file",
            proof_s
        ])
        .is_err()
    );
    fs::write(
        &proof_path,
        orig_proof.replacen("zed.proof v1", "corrupt_header", 1),
    )
    .unwrap();
    assert!(run_cli(&["zedc", "proof", "check", ws_main_s, "--proof-file", proof_s]).is_err());
    if let Some(pos) = orig_proof.find("trace_order_cert ") {
        let idx = pos + "trace_order_cert ".len();
        let mut bytes = orig_proof.clone().into_bytes();
        bytes[idx] = if bytes[idx] == b'0' { b'1' } else { b'0' };
        fs::write(&proof_path, bytes).unwrap();
        assert!(run_cli(&["zedc", "proof", "check", ws_main_s, "--proof-file", proof_s]).is_err());
    }
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "update",
            bad_src.to_str().unwrap(),
            "--proof-file",
            proof_s
        ])
        .is_err()
    );
    assert!(
        run_cli(&[
            "zedc",
            "proof",
            "inspect",
            bad_src.to_str().unwrap(),
            "--proof-file",
            proof_s
        ])
        .is_err()
    );
    let oob_dom = zed_domains::IntDomain::singleton((i128::from(i64::MAX) + 1).into());
    assert!(crate::info_and_test::property::IntegerSamples::new(&oob_dom).is_err());

    // 3. info_and_test/harness.rs: multi-file workspace with import hits decl_span continue
    let _ = run_cli(&["zedc", "test", ws_main_s]);
    let h_coll = dir.join("h_coll.zed");
    fs::write(&h_coll, "__zed_test_actual_0() -> int = 0;\nf(x: int) -> int = x test { (1) -> 1 }\nmain() -> int = f(1);\n").unwrap();
    assert!(run_cli(&["zedc", "test", h_coll.to_str().unwrap()]).is_ok());

    // 4. repl/native.rs + repl/session.rs: error path & load==false bare expression
    assert!(native::check("bad.zed", "main( = ;", SyntaxMode::DotAssign).is_err());
    let mut repl_out = Vec::new();
    let mut repl_err = Vec::new();
    let _ = run_io(
        &ReplArgs::scripted(true, false, zed_driver::DEFAULT_STACK_LIMIT),
        false,
        &mut Cursor::new(b"1 + 2\n_ = 1;\nx = 10;\nx + 5\n:quit\n"),
        &mut repl_out,
        &mut repl_err,
    );

    // 5. lsp_commands.rs: serve_lsp_io (EOF, initialize dup root, missing params, formatting/zed/format maxWidth + unknown URI, shutdown/exit)
    let mut out = Vec::new();
    assert!(
        serve_lsp_io(
            &mut Cursor::new(b""),
            &mut out,
            80,
            SyntaxMode::DotAssign,
            false,
            false
        )
        .unwrap()
    );

    let frame = |body: &str| format!("Content-Length: {}\r\n\r\n{}", body.len(), body);
    let u = format!("file://{}", ws_main.display());
    let u_unknown = format!("file://{}", dir.join("nope_missing_999.zed").display());
    let msgs = [
        format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"file://{}","workspaceFolders":[{{"uri":"file://{}"}}]}}}}"#,
            ws_dir.display(),
            ws_dir.display()
        ),
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{}}"#.into(),
        r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{}}"#.into(),
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{u}","text":"main() -> int = 1;\n"}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{u}"}},"options":{{"maxWidth":80}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{u_unknown}"}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"zed/format","params":{{"textDocument":{{"uri":"{u}"}},"maxWidth":80}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"zed/format","params":{{"textDocument":{{"uri":"{u_unknown}"}}}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":6,"method":"shutdown"}"#.into(),
        r#"{"jsonrpc":"2.0","method":"exit"}"#.into(),
    ];
    let wire: String = msgs.iter().map(|m| frame(m)).collect();
    let mut out2 = Vec::new();
    assert!(
        serve_lsp_io(
            &mut Cursor::new(wire.as_bytes()),
            &mut out2,
            80,
            SyntaxMode::DotAssign,
            false,
            false
        )
        .unwrap()
    );
    let out_str = String::from_utf8(out2).unwrap();
    assert!(out_str.contains("unknown document uri"));

    let mut srv = LspServer::new(80, SyntaxMode::DotAssign);
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{}}"#)
            .is_none()
    );

    let _ = fs::remove_dir_all(&dir);
}
