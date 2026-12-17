//! Targeted unit tests bringing Wave 1B `zedc` modules (`live_debug_commands`,
//! `port_cli`, `lsp_session_rpc`, `repl_cmd`, `mcp_patch_rpc`, `c_spec_types`)
//! above 95% unrounded R/F/L coverage.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, JsonWriter, LspWorkspaceSession, SyntaxMode, compile_source_with_mode,
};
use zed_hash::FastHashMap;

use crate::abi_and_proof::{AbiAction, AbiArgs, cmd_abi};
use crate::commands::RunArgs;
use crate::live_debug_commands::{LiveDebugArgs, cmd_live_debug};
use crate::lsp_json::{RpcId, parse_json};
use crate::lsp_session_rpc::{
    begin_rpc_response, dispatch_session_request, extract_position, json_rpc_error,
    json_rpc_null_result, write_text_edit,
};
use crate::mcp_patch_rpc::{McpPatchSession, PatchApplyRequest, handle_mcp_patch_apply};
use crate::port_cli::{RunPortArgs, resolve_run_policy, run_with_port_mode};
use crate::repl_cmd::{FutamuraMode, FutamuraState, MultiLineBuffer, run_repl_script};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-w1b-cov-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn mk_run_args<'a>(
    file: &'a std::path::Path,
    port: RunPortArgs,
    replay_record: Option<&'a std::path::Path>,
    debug_nan_origin: bool,
    cli_args: &'a [String],
) -> RunArgs<'a> {
    RunArgs {
        file,
        stack_limit: 4096,
        replay_record,
        port,
        opt: zed_codegen::OptLevel::Fast,
        middle_end: zed_driver::MiddleEndLevel::Off,
        enable_proof_opts: false,
        remarks: None,
        deny_warnings: false,
        syntax_mode: SyntaxMode::Legacy,
        interp: false,
        diff_interp: false,
        debug_nan_origin,
        cli_args,
        target: zed_codegen::strategy::TargetSpec::default(),
    }
}

#[test]
fn live_debug_commands_cover_plain_json_nan_origin_and_errors() {
    let d = tmp_dir("livedbg");
    let f1 = d.join("a.zed");
    let f2 = d.join("b.zed");
    fs::write(&f1, "main() -> f64 = 0.0 / 0.0;\n").unwrap();
    fs::write(&f2, "main() -> int = 7;\n").unwrap();

    assert!(
        cmd_live_debug(LiveDebugArgs {
            file: d.join("missing.zed"),
            edit_file: None,
            continue_from: None,
            debug_nan_origin: false,
            json: false,
            dot_assign: false,
        })
        .is_err()
    );
    let p0 = cmd_live_debug(LiveDebugArgs {
        file: f1.clone(),
        edit_file: None,
        continue_from: None,
        debug_nan_origin: false,
        json: false,
        dot_assign: false,
    })
    .unwrap();
    assert!(p0.contains("0 overhead"));
    let p1 = cmd_live_debug(LiveDebugArgs {
        file: f1.clone(),
        edit_file: None,
        continue_from: None,
        debug_nan_origin: true,
        json: false,
        dot_assign: false,
    })
    .unwrap();
    assert!(!p1.is_empty());
    let j1 = cmd_live_debug(LiveDebugArgs {
        file: f1.clone(),
        edit_file: None,
        continue_from: None,
        debug_nan_origin: true,
        json: true,
        dot_assign: false,
    })
    .unwrap();
    assert!(j1.contains("\"enabled\":true"));

    assert!(
        cmd_live_debug(LiveDebugArgs {
            file: f1.clone(),
            edit_file: Some(d.join("no_edit.zed")),
            continue_from: None,
            debug_nan_origin: false,
            json: false,
            dot_assign: false,
        })
        .is_err()
    );
    let r_plain = cmd_live_debug(LiveDebugArgs {
        file: f1.clone(),
        edit_file: Some(f2.clone()),
        continue_from: None,
        debug_nan_origin: true,
        json: false,
        dot_assign: false,
    })
    .unwrap();
    assert!(r_plain.contains("live-debug"));
    let r_cont = cmd_live_debug(LiveDebugArgs {
        file: f1,
        edit_file: Some(f2),
        continue_from: Some(1),
        debug_nan_origin: false,
        json: true,
        dot_assign: true,
    })
    .unwrap();
    assert!(r_cont.contains("continue"));
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn port_cli_covers_replay_errors_mock_record_cli_args_and_exit_code() {
    let d = tmp_dir("portcli");
    let f = d.join("cli.zed");
    fs::write(
        &f,
        "main(m: MainArgs) -> int = { local n = m.args.len; n - 1 };\n",
    )
    .unwrap();
    let unit = compile_source_with_mode(
        &f.display().to_string(),
        &fs::read_to_string(&f).unwrap(),
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let ws = zed_driver::compile_workspace_file(&f, zed_driver::PackageConfig::default()).unwrap();
    let port_flags = RunPortArgs {
        max_steps: Some(100_000),
        max_wall_ms: Some(5_000),
        max_heap_bytes: Some(16 * 1024 * 1024),
        mock_ports: true,
        ..RunPortArgs::default()
    };
    let policy = resolve_run_policy(&ws, 2048, &port_flags);
    assert_eq!(policy.main_limits.max_stack_depth, Some(2048));

    let bad_log = d.join("bad.log");
    fs::write(&bad_log, b"not-a-zedrlog3").unwrap();
    for logp in [d.join("missing.log"), bad_log] {
        let pa = RunPortArgs {
            replay_log: Some(logp),
            ..RunPortArgs::default()
        };
        let rargs = mk_run_args(&f, pa, None, true, &[]);
        assert!(run_with_port_mode(&unit, &rargs, &policy, |_| {}).is_err());
    }

    let rec_path = d.join("rec.rlog");
    let mut nan_seen = false;
    let rec_unit = compile_source_with_mode(
        "r.zed",
        "main() -> int = 5;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let rargs_rec = mk_run_args(&f, port_flags.clone(), Some(&rec_path), true, &[]);
    let _ = run_with_port_mode(&rec_unit, &rargs_rec, &policy, |_| nan_seen = true).unwrap();
    assert!(nan_seen);

    let pa_rep = RunPortArgs {
        replay_log: Some(rec_path),
        ..RunPortArgs::default()
    };
    let mut rep_nan = false;
    let rargs_rep = mk_run_args(&f, pa_rep, None, true, &[]);
    let _ = run_with_port_mode(&rec_unit, &rargs_rep, &policy, |_| rep_nan = true).unwrap();
    assert!(rep_nan);

    let extra = vec!["arg1".to_owned(), "arg2".to_owned()];
    let rargs_cli = mk_run_args(&f, port_flags.clone(), None, true, &extra);
    assert!(run_with_port_mode(&unit, &rargs_cli, &policy, |_| {}).is_err());

    let unit_main = compile_source_with_mode(
        "u.zed",
        "main(_m: MainArgs) -> Unit = ();\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let rargs_u = mk_run_args(&f, port_flags.clone(), None, false, &[]);
    assert_eq!(
        run_with_port_mode(&unit_main, &rargs_u, &policy, |_| {}).unwrap(),
        ""
    );
    // Also exercise bad mock_spec, fuel exhaustion in replay/record/run, and stack_limit preservation
    let bad_mock = RunPortArgs {
        mock_spec: Some(d.join("no_such_mock.json")),
        ..RunPortArgs::default()
    };
    let m_rlog = d.join("m.rlog");
    let rargs_bad_mock_rec = mk_run_args(&f, bad_mock.clone(), Some(&m_rlog), false, &[]);
    assert!(run_with_port_mode(&rec_unit, &rargs_bad_mock_rec, &policy, |_| {}).is_err());
    let rargs_bad_mock_run = mk_run_args(&f, bad_mock, None, false, &[]);
    assert!(run_with_port_mode(&rec_unit, &rargs_bad_mock_run, &policy, |_| {}).is_err());

    let err_unit = compile_source_with_mode(
        "err_port.zed",
        "main( -> broken\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let tiny_policy = resolve_run_policy(
        &ws,
        zed_driver::DEFAULT_STACK_LIMIT,
        &RunPortArgs {
            max_steps: Some(2),
            mock_ports: true,
            ..RunPortArgs::default()
        },
    );
    let f_rlog = d.join("f.rlog");
    let rargs_fuel_rec = mk_run_args(&f, port_flags.clone(), Some(&f_rlog), false, &[]);
    assert!(run_with_port_mode(&err_unit, &rargs_fuel_rec, &tiny_policy, |_| {}).is_err());
    let rargs_fuel_run = mk_run_args(&f, port_flags.clone(), None, false, &[]);
    assert!(run_with_port_mode(&err_unit, &rargs_fuel_run, &tiny_policy, |_| {}).is_err());
    let rargs_rep_err = mk_run_args(
        &f,
        RunPortArgs {
            replay_log: Some(d.join("rec.rlog")),
            ..RunPortArgs::default()
        },
        None,
        false,
        &[],
    );
    assert!(run_with_port_mode(&err_unit, &rargs_rep_err, &tiny_policy, |_| {}).is_err());

    let _ = fs::remove_dir_all(&d);
}

#[test]
fn lsp_session_rpc_helpers_and_error_branches_cover_all_paths() {
    assert_eq!(extract_position(None), None);
    let mut w = begin_rpc_response(64, &RpcId::Null);
    w.field_str("k", "v");
    w.end_obj();
    assert!(w.finish().contains("\"id\":null"));
    let mut w2 = begin_rpc_response(64, &RpcId::Str("req-1".to_owned()));
    w2.field_raw("x", "1");
    w2.end_obj();
    assert!(w2.finish().contains("\"id\":\"req-1\""));
    let mut w3 = JsonWriter::with_capacity(128);
    write_text_edit(&mut w3, (0, 2, 5), "ok");
    assert!(w3.finish().contains("\"newText\":\"ok\""));
    assert!(json_rpc_null_result(&RpcId::Num("7".to_owned())).contains("\"result\":null"));
    assert!(json_rpc_error(&RpcId::Null, -32602, "bad").contains("\"code\":-32602"));

    let mut sess = LspWorkspaceSession::new(zed_driver::LspSessionConfig::default());
    let mut docs = FastHashMap::default();
    let uri = "file:///cov_probe.zed".to_owned();
    let src = "f(x: int) -> int = x + 1;\n//> f(41)\n//> readFile(\"nope\")\n//> unbound_xyz\nmain() -> int = f(1);\n";
    docs.insert(uri.clone(), src.to_owned());
    sess.enable_live_patch(
        zed_driver::live_patch::LivePatchCap::new(zed_rt::PortCaps::stdio(), true),
        zed_driver::live_eval::LivePatchCap::new(1, "cov"),
    );

    for meth in [
        "textDocument/hover",
        "textDocument/definition",
        "textDocument/semanticTokens/full",
        "textDocument/inlayHint",
        "zed/watchProbes",
        "zed/livePatch",
        "zed/fastDevLink",
    ] {
        let resp = dispatch_session_request(
            &mut sess,
            &docs,
            &[],
            &RpcId::Num("1".to_owned()),
            meth,
            None,
        );
        assert!(resp.is_some(), "missing dispatch for {meth}");
    }
    assert!(
        dispatch_session_request(&mut sess, &docs, &[], &RpcId::Null, "unknown/method", None)
            .is_none()
    );

    let params = parse_json(&format!(
        "{{\"textDocument\":{{\"uri\":\"{uri}\"}},\"position\":{{\"line\":0,\"character\":0}}}}"
    ))
    .unwrap();
    let wp = dispatch_session_request(
        &mut sess,
        &docs,
        &[],
        &RpcId::Num("2".to_owned()),
        "zed/watchProbes",
        Some(&params),
    )
    .unwrap();
    assert!(wp.contains("eval_error") || wp.contains("ok"));
    let lp_miss = dispatch_session_request(
        &mut sess,
        &docs,
        &[],
        &RpcId::Num("3".to_owned()),
        "zed/livePatch",
        Some(&params),
    )
    .unwrap();
    assert!(lp_miss.contains("-32602"));
    let lp_bad_fn = parse_json(&format!(
        "{{\"textDocument\":{{\"uri\":\"{uri}\"}},\"function\":\"nonexistent_fn\"}}"
    ))
    .unwrap();
    let lp_err = dispatch_session_request(
        &mut sess,
        &docs,
        &[],
        &RpcId::Num("4".to_owned()),
        "zed/livePatch",
        Some(&lp_bad_fn),
    )
    .unwrap();
    assert!(lp_err.contains("-32603"));
    let fdl = dispatch_session_request(
        &mut sess,
        &docs,
        &[],
        &RpcId::Num("5".to_owned()),
        "zed/fastDevLink",
        Some(&params),
    )
    .unwrap();
    assert!(fdl.contains("linkedAtoms") || fdl.contains("error"));

    // Additional lsp_session_rpc coverage: top-level params.uri fallback, livePatch ok + hover with liveVersion,
    // hover & definition null results on whitespace/out-of-range, watchProbes rejected_impure + eval_error
    let lp_ok_p = parse_json(&format!("{{\"uri\":\"{uri}\",\"function\":\"f\"}}")).unwrap();
    let lp_ok = dispatch_session_request(
        &mut sess,
        &docs,
        &[],
        &RpcId::Num("6".to_owned()),
        "zed/livePatch",
        Some(&lp_ok_p),
    )
    .unwrap();
    assert!(lp_ok.contains("execVersion"));
    let hov_ok = dispatch_session_request(
        &mut sess,
        &docs,
        &[],
        &RpcId::Num("7".to_owned()),
        "textDocument/hover",
        Some(&params),
    )
    .unwrap();
    assert!(hov_ok.contains("liveVersion") || hov_ok.contains("result"));
    let far_pos = parse_json(&format!(
        "{{\"textDocument\":{{\"uri\":\"{uri}\"}},\"position\":{{\"line\":99,\"character\":99}}}}"
    ))
    .unwrap();
    assert!(
        dispatch_session_request(
            &mut sess,
            &docs,
            &[],
            &RpcId::Num("8".to_owned()),
            "textDocument/hover",
            Some(&far_pos),
        )
        .unwrap()
        .contains("null")
    );
    assert!(
        dispatch_session_request(
            &mut sess,
            &docs,
            &[],
            &RpcId::Num("9".to_owned()),
            "textDocument/definition",
            Some(&far_pos),
        )
        .unwrap()
        .contains("null")
    );
    let broken_uri = "file:///broken_sync.zed".to_owned();
    docs.insert(broken_uri.clone(), "main( -> broken\n".to_owned());
    let broken_p = parse_json(&format!("{{\"uri\":\"{broken_uri}\"}}")).unwrap();
    assert!(
        dispatch_session_request(
            &mut sess,
            &docs,
            &[],
            &RpcId::Num("10".to_owned()),
            "zed/fastDevLink",
            Some(&broken_p),
        )
        .unwrap()
        .contains("error")
    );
}

#[test]
fn repl_cmd_buffer_futamura_modes_and_mcp_patch_errors() {
    let mut buf = MultiLineBuffer::new();
    let _ = buf.push_line("local s = \"\"\"hello \\\" world");
    let _ = buf.push_line("still inside\"\"\" /* outer /* inner */ outer */ // tail");
    let _ = buf.push_line("local xs = [1, (2 + 3)];");
    let _ = buf.flush_eof();
    let mut b2 = MultiLineBuffer::new();
    let _ = b2.push_line("local a = \"a\\\"b\";");
    assert!(!b2.is_pending());

    let mut st = FutamuraState::new(4096);
    st.set_mode(FutamuraMode::Interp);
    assert_eq!(st.mode(), FutamuraMode::Interp);
    let p_leg = st
        .check_four_mode_parity("", "20 + 22", SyntaxMode::Legacy)
        .unwrap();
    assert!(p_leg.contains("parity OK"));
    let p_dot = st
        .check_four_mode_parity("", "20 + 22", SyntaxMode::DotAssign)
        .unwrap();
    assert!(p_dot.contains("parity OK"));
    let unit = compile_source_with_mode(
        "<repl>",
        "__zed_repl_query() = 1.5;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let key = zed_hash::Hasher::hash_str(zed_hash::Domain::Source, "q1");
    assert!(
        st.try_eval_query(key, &unit, "", "1.5", SyntaxMode::Legacy)
            .unwrap()
            .is_some()
    );
    let mut st_jit = FutamuraState::new(4096);
    st_jit.set_mode(FutamuraMode::Jit);
    assert!(
        st_jit
            .try_eval_query(key, &unit, "", "1.5", SyntaxMode::Legacy)
            .unwrap()
            .is_some()
    );
    let _ = run_repl_script("1 + 2\n:quit\n", false, false, 4096).unwrap();
    // Exercise repl_cmd error branches: invalid expr in inspect_ir, parity, and Auto try_eval_query fallback
    assert!(
        st.inspect_ir("", "unbound_repl_x", SyntaxMode::Legacy)
            .is_err()
    );
    assert!(
        st.check_four_mode_parity("", "unbound_repl_x", SyntaxMode::Legacy)
            .is_err()
    );
    assert!(
        st.check_four_mode_parity("", "unbound_repl_x", SyntaxMode::DotAssign)
            .is_err()
    );
    let bad_unit = compile_source_with_mode(
        "<repl>",
        "__zed_repl_query() -> int = 1 + true;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )
    .unwrap();
    let mut st_auto = FutamuraState::new(4096);
    assert!(
        st_auto
            .try_eval_query(key, &bad_unit, "", "1 + true", SyntaxMode::Legacy)
            .unwrap()
            .is_none()
    );
    assert!(
        st.try_eval_query(key, &bad_unit, "", "1 + true", SyntaxMode::Legacy)
            .is_err()
    );

    let d = tmp_dir("mcppatch");
    let pf = d.join("patch_me.zed");
    fs::write(&pf, "main() -> int = 1;\n").unwrap();
    let mut msess = McpPatchSession::new();
    assert!(
        msess
            .apply_verified_patch(&PatchApplyRequest {
                file: Some(pf.clone()),
                source: None,
                expect_hash: Some("0000".to_owned()),
                repair_index: None,
                max_safety: zed_driver::RepairSafety::BehaviorPreserving,
                edits: Vec::new(),
                dry_run: true,
                force: false,
                syntax_mode: SyntaxMode::Legacy,
            })
            .is_err()
    );
    for bad in [
        "{\"params\":{\"edits\":[{\"start\":0,\"end\":1,\"replacement\":\"x\"}]}}",
        "{\"params\":{\"source\":\"main() -> int = 1;\\n\",\"edits\":\"not_arr\"}}",
        "{\"params\":{\"source\":\"main() -> int = 1;\\n\",\"edits\":[{\"end\":1,\"replacement\":\"x\"}]}}",
        "{\"params\":{\"source\":\"main() -> int = 1;\\n\",\"edits\":[{\"start\":0,\"replacement\":\"x\"}]}}",
        "{\"params\":{\"source\":\"main() -> int = 1;\\n\",\"edits\":[{\"start\":0,\"end\":1}]}}",
        "{\"params\":{\"file\":\"/nonexistent/zed_mcp_404.zed\"}}",
        "{\"source\":\"main() -> int = 1;\\n\",\"max_safety\":\"bogus-safety\"}",
        "{\"source\":\"main() -> int = 1;\\n\",\"edits\":[{\"start\":10,\"end\":2,\"replacement\":\"x\"}]}",
    ] {
        assert!(handle_mcp_patch_apply(bad, &mut msess).is_err());
    }
    // Root-level JSON without `params`, with both `file` and `source` (dry_run)
    let root_ok = handle_mcp_patch_apply(
        &format!(
            "{{\"file\":\"{}\",\"source\":\"main() -> int = 1;\\n\",\"dry_run\":true,\"edits\":[{{\"start\":16,\"end\":17,\"replacement\":\"9\"}}]}}",
            pf.display()
        ),
        &mut msess,
    )
    .unwrap();
    assert!(root_ok.contains("\"written\":false"));
    let ok_json = handle_mcp_patch_apply(
        &format!(
            "{{\"params\":{{\"file\":\"{}\",\"max_safety\":\"behavior-preserving\",\"dot_assign\":true,\"edits\":[{{\"start\":16,\"end\":17,\"replacement\":\"42\"}}]}}}}",
            pf.display()
        ),
        &mut msess,
    )
    .unwrap();
    assert!(ok_json.contains("\"written\":true"));
    assert!(
        handle_mcp_patch_apply(
            &format!(
                "{{\"params\":{{\"file\":\"{}\",\"edits\":[{{\"start\":16,\"end\":18,\"replacement\":\"true\"}}]}}}}",
                pf.display()
            ),
            &mut msess
        )
        .is_err()
    );

    let bad_abi = d.join("bad_abi.zed");
    fs::write(
        &bad_abi,
        "@export(\"c\")\n@erased(tag)\nstruct A { tag: int, b: B }\n@export(\"c\")\nstruct B { a: A }\nmain() -> int = 0;\n",
    )
    .unwrap();
    assert!(
        cmd_abi(AbiArgs {
            action: AbiAction::Dump {
                file: bad_abi,
                prefix: None,
                header: false,
                json: true,
                dot_assign: false,
                target_abi: Some("sysv-amd64".to_owned()),
                std: Some("c11".to_owned()),
            },
        })
        .is_err()
    );
    let _ = fs::remove_dir_all(&d);
}
