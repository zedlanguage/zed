//! Coverage-closure and audit regression tests for `crates/zedc` (Part 1:
//! LSP confinement & lifecycle, MCP `JsonVal` dispatch, `agent_commands`,
//! `agent_review_cmd`, `inspect_commands`, `commands_wasm`, `gpu_commands`).

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use clap::Parser;
use zed_driver::SyntaxMode;

use crate::agent_commands::{QueryArgs, cmd_query};
use crate::agent_review_cmd::{
    CheckExeArgs, ContextArgs, SpecArgs, cmd_check_exe, cmd_context, cmd_spec,
};
use crate::commands::{CliOutputMode, RunArgs};
use crate::commands::{build_wasm, run_wasm};
use crate::gpu_commands::dispatch as gpu_dispatch;
use crate::inspect_commands::{InspectArgs, TargetsArgs, cmd_inspect, cmd_targets};
use crate::lsp_commands::{LspServer, serve_lsp_io};
use crate::port_cli::RunPortArgs;
use crate::protocol_commands::serve_mcp_io_with_root;
use crate::{BuildCliArgs, Cli, CliOptLevel, TargetSpecArgs};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-audit95-a-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn frame(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{body}", body.len()).into_bytes()
}

fn mk_build_args(file: PathBuf, output: PathBuf) -> BuildCliArgs {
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
        deny_warnings: false,
        strict: false,
        remarks: None,
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        output_mode: CliOutputMode::Print,
        json: false,
        target_spec: TargetSpecArgs::default(),
    }
}

fn mk_run_args(file: &Path) -> RunArgs<'_> {
    RunArgs {
        file,
        stack_limit: zed_driver::DEFAULT_STACK_LIMIT,
        opt: CliOptLevel::Fast.into(),
        middle_end: Default::default(),
        target: TargetSpecArgs::default().spec(),
        interp: false,
        diff_interp: false,
        replay_record: None,
        port: RunPortArgs::default(),
        remarks: None,
        debug_nan_origin: false,
        enable_proof_opts: true,
        deny_warnings: false,
        cli_args: &[],
        syntax_mode: SyntaxMode::DotAssign,
    }
}

#[test]
fn lsp_server_lifecycle_confinement_and_readonly_paths() {
    let dir = tmp_dir("lsp");
    let root_dir = dir.join("ws");
    let outside_dir = dir.join("outside");
    fs::create_dir_all(&root_dir).unwrap();
    fs::create_dir_all(&outside_dir).unwrap();

    let dep_path = root_dir.join("helper.zed");
    fs::write(&dep_path, "add1(x: int) -> int = x + 1;\n").unwrap();
    let main_path = root_dir.join("main.zed");
    fs::write(
        &main_path,
        "// A very long comment line that should be reflowed when formatted at a narrow column width.\nmain() -> int = 1;\n",
    )
    .unwrap();
    let outside_path = outside_dir.join("secret.zed");
    fs::write(&outside_path, "secret() -> int = 42;\n").unwrap();

    let root_uri = format!("file://{}", root_dir.display());
    let main_uri = format!("file://{}", main_path.display());
    let outside_uri = format!("file://{}", outside_path.display());

    let mut srv = LspServer::new(60, SyntaxMode::DotAssign);
    srv.enable_live_patch();
    assert_eq!(srv.session().open_unit_count(), 0);
    let _ = srv.session_mut().open_unit_count();

    // Parse error & non-object JSON
    assert!(srv.handle_message("{").unwrap().contains("-32700"));
    assert!(srv.handle_message("[1,2]").unwrap().contains("-32600"));
    assert!(srv.handle_readonly_request("{").contains("-32700"));
    assert!(srv.handle_readonly_request("[]").contains("-32600"));

    // Initialize with workspace root
    let init = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"{root_uri}"}}}}"#
    );
    assert!(srv.handle_message(&init).unwrap().contains("capabilities"));
    assert!(srv.handle_readonly_request(&init).contains("capabilities"));

    // Notification: initialized + didOpen + didChange (range & full) + didSave
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"initialized"}"#)
            .is_none()
    );
    let open = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{main_uri}","text":"main() -> int = 1;\n"}}}}}}"#
    );
    assert!(srv.handle_message(&open).is_none());
    assert!(!srv.drain_notifications().is_empty());

    let change_range = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{main_uri}"}},"contentChanges":[{{"range":{{"start":{{"line":0,"character":16}},"end":{{"line":0,"character":17}}}},"text":"2"}}]}}}}"#
    );
    assert!(srv.handle_message(&change_range).is_none());
    let change_full = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{main_uri}"}},"contentChanges":[{{"text":"// long comment to reflow across lines when column limit is narrow enough to wrap cleanly\nmain() -> int = 3;\n"}}]}}}}"#
    );
    assert!(srv.handle_message(&change_full).is_none());
    let save = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didSave","params":{{"textDocument":{{"uri":"{main_uri}"}},"text":"// long comment to reflow across lines when column limit is narrow enough to wrap cleanly\nmain() -> int = 3;\n"}}}}"#
    );
    assert!(srv.handle_message(&save).is_none());

    // Readonly requests: diagnostic, formatting (ok + unknown), onTypeFormatting, reflowComment, unknown method
    let diag_req = format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/diagnostic","params":{{"textDocument":{{"uri":"{main_uri}"}}}}}}"#
    );
    assert!(srv.handle_readonly_request(&diag_req).contains("items"));

    let fmt_ok = format!(
        r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/formatting","params":{{"textDocument":{{"uri":"{main_uri}"}}}}}}"#
    );
    assert!(srv.handle_readonly_request(&fmt_ok).contains("result"));
    let fmt_err = r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/formatting","params":{"textDocument":{"uri":"file:///missing.zed"}}}"#;
    assert!(srv.handle_readonly_request(fmt_err).contains("-32602"));

    let on_type_ok = format!(
        r#"{{"jsonrpc":"2.0","id":5,"method":"textDocument/onTypeFormatting","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":0,"character":5}},"options":{{"maxWidth":30}}}}}}"#
    );
    assert!(srv.handle_readonly_request(&on_type_ok).contains("result"));
    let on_type_no_pos = format!(
        r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/onTypeFormatting","params":{{"textDocument":{{"uri":"{main_uri}"}}}}}}"#
    );
    assert!(
        srv.handle_readonly_request(&on_type_no_pos)
            .contains("-32602")
    );

    let reflow_ok = format!(
        r#"{{"jsonrpc":"2.0","id":7,"method":"zed/reflowComment","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":0,"character":5}},"maxWidth":30}}}}"#
    );
    assert!(srv.handle_readonly_request(&reflow_ok).contains("result"));
    let reflow_null = format!(
        r#"{{"jsonrpc":"2.0","id":8,"method":"zed/reflowComment","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":1,"character":2}},"maxWidth":30}}}}"#
    );
    assert!(srv.handle_readonly_request(&reflow_null).contains("null"));
    assert!(
        srv.handle_readonly_request(r#"{"jsonrpc":"2.0","id":9,"method":"unknown/op"}"#)
            .contains("-32601")
    );

    // Confinement regression: definition request targeting outside_uri MUST NOT read outside workspace_roots.
    let def_outside = format!(
        r#"{{"jsonrpc":"2.0","id":10,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{outside_uri}"}},"position":{{"line":0,"character":2}}}}}}"#
    );
    let def_resp = srv.handle_message(&def_outside).unwrap();
    assert!(
        def_resp.contains("unknown document uri") || def_resp.contains("\"result\":null"),
        "resp={def_resp}"
    );

    // didClose + shutdown + post-shutdown rejection + exit
    let close = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didClose","params":{{"textDocument":{{"uri":"{main_uri}"}}}}}}"#
    );
    assert!(srv.handle_message(&close).is_none());
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","id":11,"method":"shutdown"}"#)
            .unwrap()
            .contains("null")
    );
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","id":12,"method":"initialize"}"#)
            .unwrap()
            .contains("-32600")
    );
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"initialized"}"#)
            .is_none()
    );
    assert!(
        srv.handle_message(r#"{"jsonrpc":"2.0","method":"exit"}"#)
            .is_none()
    );

    // serve_lsp_io: valid once + framing error
    let mut out = Vec::new();
    let ok = serve_lsp_io(
        &mut Cursor::new(frame(&init)),
        &mut out,
        80,
        SyntaxMode::DotAssign,
        true,
        true,
    )
    .unwrap();
    assert!(ok);
    let mut bad_out = Vec::new();
    let bad = serve_lsp_io(
        &mut Cursor::new(b"Content-Length: nope\r\n\r\n".to_vec()),
        &mut bad_out,
        80,
        SyntaxMode::DotAssign,
        false,
        false,
    )
    .unwrap();
    assert!(!bad);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mcp_jsonval_dispatch_and_query_error_regression() {
    let dir = tmp_dir("mcp");
    let src_path = dir.join("sample.zed");
    fs::write(
        &src_path,
        "add(x: int) -> int = x + 1;\nmain() -> int = add(1);\n",
    )
    .unwrap();

    // Audit fix: cmd_query missing-mode error includes --relevant-laws
    let q_err = cmd_query(QueryArgs {
        file: src_path.clone(),
        refs: None,
        calls: None,
        uses_port: None,
        handle: None,
        type_sig: None,
        pure_only: false,
        no_writes: false,
        by_hash: None,
        duplicates: false,
        holes: false,
        relevant_laws: None,
        dot_assign: true,
        json: false,
    })
    .unwrap_err();
    assert!(q_err.to_string().contains("--relevant-laws"));

    // Audit fix: MCP tools/call with direct JsonVal extraction (including zed/patch_apply)
    let spec_req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"dev","arguments":{{"file":"{}"}}}}}}"#,
        src_path.display()
    );
    let patch_req = format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":"{}","old_text":"add(1)","new_text":"add(2)"}}}}}}"#,
        src_path.display()
    );
    let mut out = Vec::new();
    let handled = serve_mcp_io_with_root(
        &mut Cursor::new(format!("\n{spec_req}\n{patch_req}\n").into_bytes()),
        &mut out,
        false,
        Some(&dir),
    )
    .unwrap();
    assert_eq!(handled, 2);
    let out_str = String::from_utf8_lossy(&out);
    assert!(out_str.contains("add"), "out={out_str}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn agent_review_inspect_wasm_and_gpu_flag_coverage() {
    let dir = tmp_dir("review");
    let src_path = dir.join("app.zed");
    fs::write(
        &src_path,
        "@fuel(16)\ninc(x: int) -> int = x + 1;\nmain() -> int = inc(2);\n",
    )
    .unwrap();

    // agent_review_cmd: cmd_spec + cmd_context (plain + json)
    let sp = cmd_spec(SpecArgs {
        file: src_path.clone(),
        dot_assign: true,
        json: false,
    })
    .unwrap();
    assert!(sp.contains("inc"));
    let ctx_plain = cmd_context(ContextArgs {
        file: src_path.clone(),
        budget: 512,
        entry: Some("inc".into()),
        dot_assign: true,
        json: false,
    })
    .unwrap();
    assert!(ctx_plain.contains("contracts=["));
    let ctx_json = cmd_context(ContextArgs {
        file: src_path.clone(),
        budget: 512,
        entry: None,
        dot_assign: true,
        json: true,
    })
    .unwrap();
    assert!(ctx_json.contains("zedc.context.v1"));

    // agent_review_cmd: cmd_check_exe error branches (empty, bad text, binary/text ZIR, valid ELF)
    let empty_f = dir.join("empty.txt");
    fs::write(&empty_f, b"").unwrap();
    let fake_bin = dir.join("fake.elf");
    fs::write(&fake_bin, b"not-elf").unwrap();
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: fake_bin.clone(),
            source_or_zir: empty_f,
            max_bytes: 1_048_576,
            dot_assign: true,
            json: false,
        })
        .is_err()
    );
    let bad_art = dir.join("bad.dat");
    fs::write(&bad_art, b"hello").unwrap();
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: fake_bin.clone(),
            source_or_zir: bad_art,
            max_bytes: 1_048_576,
            dot_assign: true,
            json: false,
        })
        .is_err()
    );
    let bad_tzir = dir.join("bad.zir");
    fs::write(&bad_tzir, b"(zir-module broken").unwrap();
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: fake_bin.clone(),
            source_or_zir: bad_tzir,
            max_bytes: 1_048_576,
            dot_assign: true,
            json: false,
        })
        .is_err()
    );
    let bad_bzir = dir.join("bad.bzir");
    let mut bzir = zed_zir::BINARY_MAGIC.to_vec();
    bzir.extend_from_slice(&[0xff, 0xff]);
    fs::write(&bad_bzir, bzir).unwrap();
    assert!(
        cmd_check_exe(CheckExeArgs {
            binary: fake_bin,
            source_or_zir: bad_bzir,
            max_bytes: 1_048_576,
            dot_assign: true,
            json: false,
        })
        .is_err()
    );

    // inspect_commands: explicit release triple (plain + json + invalid backend) + relevant_laws + cpu_tiers
    let t_plain = cmd_targets(TargetsArgs {
        check: Some("x86_64-linux".into()),
        backend: None,
        json: false,
    })
    .unwrap();
    assert!(t_plain.contains("x86_64-linux"));
    let t_json = cmd_targets(TargetsArgs {
        check: Some("x86_64-linux".into()),
        backend: Some("pure-zed".into()),
        json: true,
    })
    .unwrap();
    assert!(t_json.contains("zedc.target_check.v1"));
    assert!(
        cmd_targets(TargetsArgs {
            check: Some("x86_64-linux".into()),
            backend: Some("cranelift".into()),
            json: false,
        })
        .is_err()
    );
    let laws = cmd_inspect(InspectArgs {
        emit: "vcode".into(),
        file: src_path.clone(),
        func: None,
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        json: false,
        cpu_tiers: None,
        relevant_laws: Some("inc".into()),
    })
    .unwrap();
    assert!(!laws.is_empty());
    let tiers = cmd_inspect(InspectArgs {
        emit: "clif".into(),
        file: src_path.clone(),
        func: Some("inc".into()),
        opt: CliOptLevel::Fast,
        no_proof_opts: false,
        json: false,
        cpu_tiers: Some("baseline,v3".into()),
        relevant_laws: None,
    })
    .unwrap();
    assert!(tiers.contains("inc"));

    // commands_wasm: standalone + wasi + error paths + run_wasm unsupported option
    let wasm_out = dir.join("app.wasm");
    let mut wb = mk_build_args(src_path.clone(), wasm_out.clone());
    assert!(build_wasm(&wb, true).unwrap().contains("built"));
    assert!(build_wasm(&wb, false).unwrap().contains("built"));
    wb.output = PathBuf::new();
    assert!(build_wasm(&wb, true).is_err());
    wb.output = wasm_out;
    wb.debug = true;
    assert!(build_wasm(&wb, true).is_err());
    wb.debug = false;
    wb.backend = Some("pure-zed".into());
    assert!(build_wasm(&wb, true).is_err());

    let mut rargs = mk_run_args(&src_path);
    rargs.interp = true;
    assert!(run_wasm(&rargs, false).is_err());

    // gpu_commands: flag validation branches
    let s = src_path.display().to_string();
    for line in [
        format!("zedc --emit-obj check {s}"),
        format!("zedc --pgo-generate /tmp/p check {s}"),
        format!("zedc --pgo-generate /tmp/p --pgo-use /tmp/q build {s} -o /tmp/x"),
        format!("zedc --gpu-backend cuda build {s} -o /tmp/x"),
        format!("zedc --pgo-generate /tmp/p --backend cranelift build {s} -o /tmp/x"),
        format!("zedc --emit-obj --backend cranelift build {s} -o /tmp/x"),
        format!("zedc --backend nonexistent-be run {s}"),
    ] {
        let cli = Cli::try_parse_from(line.split_whitespace()).unwrap();
        assert!(gpu_dispatch(&cli).unwrap().is_err(), "line={line}");
    }
    let _ = fs::remove_dir_all(&dir);
}
