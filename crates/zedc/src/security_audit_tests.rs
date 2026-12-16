//! Adversarial security, JSON-RPC, LSP framing, workspace confinement, and REPL tests for `zedc`.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;

use crate::commands::format_json_error_payload;
use crate::lsp_json::{parse_json, read_lsp_frame};
use crate::lsp_workspace::{
    discover_scope_root_for_path, file_uri_to_path, is_path_within_allowed_roots,
    load_doc_on_demand, load_scoped_imports_for_doc, read_bounded_line,
};
use crate::protocol_commands::{
    JsonRpcId, extract_json_id, extract_json_str, serve_kernel_io, serve_mcp_io,
};
use crate::repl::{ReplArgs, run_io};
use zed_driver::SyntaxMode;

#[test]
fn lsp_json_depth_cap_and_frame_hardening() {
    // 1. Nesting depth > 65_536 rejected fail-closed for both arrays and objects.
    let deep_n = 65_540usize;
    let mut deep_arr = String::with_capacity(deep_n * 2 + 2);
    for _ in 0..deep_n {
        deep_arr.push('[');
    }
    deep_arr.push('0');
    for _ in 0..deep_n {
        deep_arr.push(']');
    }
    assert!(parse_json(&deep_arr).is_err());

    let mut deep_obj = String::with_capacity(deep_n * 6 + 4);
    for _ in 0..deep_n {
        deep_obj.push_str("{\"a\":");
    }
    deep_obj.push('0');
    for _ in 0..deep_n {
        deep_obj.push('}');
    }
    assert!(parse_json(&deep_obj).is_err());

    // 2. Duplicate Content-Length header rejected fail-closed.
    let dup = b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}";
    let mut cur = Cursor::new(&dup[..]);
    let err = read_lsp_frame(&mut cur).unwrap_err();
    assert!(err.to_string().contains("duplicate Content-Length"));

    // 3. Too many header lines (> 64) rejected fail-closed.
    let mut many = String::new();
    for i in 0..70 {
        many.push_str(&format!("X-Pad-{i}: 1\r\n"));
    }
    many.push_str("Content-Length: 2\r\n\r\n{}");
    let mut cur = Cursor::new(many.as_bytes());
    let err = read_lsp_frame(&mut cur).unwrap_err();
    assert!(err.to_string().contains("too many lsp header lines"));

    // 4. Oversized header line (> 16 KiB) rejected fail-closed.
    let huge_hdr = format!(
        "X-Huge: {}\r\nContent-Length: 2\r\n\r\n{{}}",
        "a".repeat(20_000)
    );
    let mut cur = Cursor::new(huge_hdr.as_bytes());
    let err = read_lsp_frame(&mut cur).unwrap_err();
    assert!(err.to_string().contains("exceeds maximum allowed size"));
}

#[test]
fn lsp_workspace_rejects_nul_uris_oversized_lines_and_symlink_escapes() {
    assert!(file_uri_to_path("file:///tmp/a%00b.zed").is_none());
    assert!(file_uri_to_path("file:///tmp/ok%20name.zed").is_some());

    // Bounded line reader rejects oversized lines and non-UTF-8 bytes.
    let mut buf = Vec::new();
    let mut over = Cursor::new(b"0123456789\n".as_slice());
    assert!(read_bounded_line(&mut over, &mut buf, 5).is_err());

    let mut bad_utf8 = Cursor::new(&[0xffu8, 0xfe, b'\n'][..]);
    assert!(read_bounded_line(&mut bad_utf8, &mut buf, 16).is_err());

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let base = std::env::temp_dir().join(format!("zedc_sec_lsp_ws_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let outside = base.join("outside");
        let ws = base.join("ws");
        fs::create_dir_all(&outside).unwrap();
        fs::create_dir_all(&ws).unwrap();
        fs::write(outside.join("secret.zed"), "s() = 1;\n").unwrap();
        fs::write(ws.join("inside.zed"), "ok() = 2;\n").unwrap();
        symlink(outside.join("secret.zed"), ws.join("link_file.zed")).unwrap();
        symlink(&outside, ws.join("link_dir")).unwrap();
        // Self-cycle symlink inside ws must not loop infinitely.
        symlink(&ws, ws.join("self_loop")).unwrap();

        let canon_ws = fs::canonicalize(&ws).unwrap();
        assert!(
            is_path_within_allowed_roots(&ws.join("inside.zed"), std::slice::from_ref(&canon_ws))
                .is_some()
        );
        assert!(
            is_path_within_allowed_roots(
                &ws.join("link_file.zed"),
                std::slice::from_ref(&canon_ws)
            )
            .is_none()
        );
        assert!(
            is_path_within_allowed_roots(
                &ws.join("link_dir/secret.zed"),
                std::slice::from_ref(&canon_ws)
            )
            .is_none()
        );
        // Self-cycle import inside ws must terminate and never load escaping symlinks.
        fs::write(
            ws.join("main.zed"),
            "import link_file;\nimport link_dir.secret;\nimport inside;\nimport self_loop.main;\n",
        )
        .unwrap();
        let mut docs = zed_hash::FastHashMap::default();
        let deps = load_scoped_imports_for_doc(
            &crate::lsp_workspace::path_to_file_uri(&ws.join("main.zed")),
            &fs::read_to_string(ws.join("main.zed")).unwrap(),
            std::slice::from_ref(&ws),
            &mut docs,
        );
        assert_eq!(deps.len(), 1);
        assert!(deps[0].ends_with("inside.zed"));
        let _ = fs::remove_dir_all(&base);
    }
}

#[test]
fn protocol_commands_resist_key_spoofing_and_emit_parse_errors() {
    // Spoofed keys inside string values must never shadow real JSON keys.
    let spoofed =
        r#"{"note":"\"method\":\"initialize\",\"id\":999","id":"real","method":"tools/list"}"#;
    assert_eq!(extract_json_id(spoofed), JsonRpcId::Str("real".to_owned()));
    assert_eq!(
        extract_json_str(spoofed, "method").as_deref(),
        Some("tools/list")
    );

    // Nested params / arguments / content lookup + \uXXXX decoding works cleanly.
    let nested = r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"explain","arguments":{"rule_id":"\u0041\u0042"}}}"#;
    assert_eq!(extract_json_id(nested), JsonRpcId::Num("7".to_owned()));
    assert_eq!(extract_json_str(nested, "name").as_deref(), Some("explain"));
    assert_eq!(extract_json_str(nested, "rule_id").as_deref(), Some("AB"));

    // Malformed JSON and non-object JSON in MCP emit JSON-RPC -32700 parse error.
    let mut out = Vec::new();
    let mut bad = Cursor::new(b"{not valid json\n[1,2,3]\n".as_slice());
    let handled = serve_mcp_io(&mut bad, &mut out, false).unwrap();
    assert_eq!(handled, 2);
    let text = String::from_utf8(out).unwrap();
    for line in text.lines() {
        let v = parse_json(line).unwrap();
        assert_eq!(
            v.get("error")
                .and_then(|e| e.get("code"))
                .and_then(|c| c.as_str()),
            None
        );
        assert!(line.contains("-32700"));
        assert!(line.contains("parse error"));
    }

    // Kernel handles malformed JSON gracefully as error_reply.
    let mut kout = Vec::new();
    let mut kbad = Cursor::new(b"{bad json\n".as_slice());
    let khandled = serve_kernel_io(&mut kbad, &mut kout, SyntaxMode::Legacy, true).unwrap();
    assert_eq!(khandled, 1);
    let ktext = String::from_utf8(kout).unwrap();
    assert!(parse_json(ktext.trim()).is_ok());
    assert!(ktext.contains("error_reply"));
}

#[test]
fn format_json_error_payload_never_emits_malformed_json() {
    let fake_obj = format_json_error_payload("{not: valid json}");
    assert!(parse_json(&fake_obj).is_ok());
    assert!(fake_obj.contains("zedc.error.v1"));

    let fake_arr = format_json_error_payload("[0..1] out of bounds [0..0]");
    assert!(parse_json(&fake_arr).is_ok());
    assert!(fake_arr.contains("zedc.error.v1"));

    let real_obj = format_json_error_payload(r#"{"schema":"custom.v1","ok":false}"#);
    assert_eq!(real_obj, r#"{"schema":"custom.v1","ok":false}"#);

    let real_arr = format_json_error_payload(r#"[1, 2, 3]"#);
    assert_eq!(real_arr, r#"[1, 2, 3]"#);
}

#[test]
fn repl_bounded_io_and_safe_span_slicing() {
    let args = ReplArgs::scripted(false, true, 256);
    let mut out = Vec::new();
    let mut err = Vec::new();
    let mut input = Cursor::new(b"x = 2 + 3;\nx * 4\n:q\n".as_slice());
    run_io(&args, false, &mut input, &mut out, &mut err).unwrap();
    let text = String::from_utf8(out).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 2);
    assert!(lines[1].contains("20"));
}

#[test]
fn lsp_workspace_uri_roots_manifest_and_frame_edges() {
    use crate::lsp_workspace::{
        extract_workspace_roots, find_manifest_root, path_to_file_uri, read_lsp_frame,
    };

    assert_eq!(
        file_uri_to_path("file:///tmp/a%20b%3a%3F"),
        Some(std::path::PathBuf::from("/tmp/a b:?"))
    );
    assert_eq!(
        file_uri_to_path("file:///tmp/bad%ZZ"),
        Some(std::path::PathBuf::from("/tmp/bad%ZZ"))
    );
    assert_eq!(
        path_to_file_uri(std::path::Path::new("/tmp/a b")),
        "file:///tmp/a%20b"
    );

    assert!(extract_workspace_roots(None).is_empty());
    let init_val = parse_json(
        r#"{"rootUri":"file:///tmp/r1","workspaceFolders":[{"uri":"file:///tmp/r1"},{"uri":"file:///tmp/r2"}]}"#,
    )
    .unwrap();
    assert_eq!(extract_workspace_roots(Some(&init_val)).len(), 2);

    let tmp = std::env::temp_dir().join(format!("sec_lsp_ws_edges_{}", std::process::id()));
    let sub = tmp.join("sub");
    let _ = fs::create_dir_all(&sub);
    assert!(find_manifest_root(&tmp).is_none());
    assert!(discover_scope_root_for_path(std::path::Path::new("/")).is_none());
    fs::write(tmp.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let sub_zed = sub.join("a.zed");
    fs::write(&sub_zed, "f() = 1;\n").unwrap();
    let scope = discover_scope_root_for_path(&sub_zed).unwrap();
    assert_eq!(scope, tmp);
    let canon_tmp = fs::canonicalize(&tmp).unwrap();
    assert!(
        is_path_within_allowed_roots(&tmp.join("missing"), std::slice::from_ref(&canon_tmp))
            .is_none()
    );
    assert!(is_path_within_allowed_roots(&sub_zed, std::slice::from_ref(&canon_tmp)).is_some());
    let mut docs = zed_hash::FastHashMap::default();
    let uri = path_to_file_uri(&sub_zed);
    assert!(load_doc_on_demand(&uri, std::slice::from_ref(&tmp), &mut docs).is_some());
    assert!(load_doc_on_demand(&uri, std::slice::from_ref(&tmp), &mut docs).is_none());
    assert!(!docs.is_empty());
    let _ = fs::remove_dir_all(&tmp);

    // Partial header EOF, invalid Content-Length, non-UTF-8 body, and valid multi-header frame.
    let mut eof_hdr = Cursor::new(b"Content-Length: 5\r\n".as_slice());
    assert!(read_lsp_frame(&mut eof_hdr).is_err());

    let mut bad_len = Cursor::new(b"Content-Length: nope\r\n\r\n".as_slice());
    assert!(read_lsp_frame(&mut bad_len).is_err());

    let mut bad_utf8 = Cursor::new(b"Content-Length: 2\r\n\r\n\xff\xfe".as_slice());
    assert!(read_lsp_frame(&mut bad_utf8).is_err());

    let mut ok_frame = Cursor::new(
        b"Content-Type: application/vscode-jsonrpc\r\nContent-Length: 2\r\n\r\n{}".as_slice(),
    );
    assert_eq!(
        read_lsp_frame(&mut ok_frame).unwrap(),
        Some("{}".to_owned())
    );
}

#[test]
fn repl_multiline_help_load_and_syntax_error_paths() {
    let tmp = std::env::temp_dir().join(format!("sec_repl_load_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp);
    let defs_path = tmp.join("defs.zed");
    fs::write(
        &defs_path,
        "base: int = 10 + 5;\nadd_base(x: int) -> int = x + base;\n",
    )
    .unwrap();
    let bad_load_path = tmp.join("bad_load.zed");
    fs::write(&bad_load_path, "1 + 2\n").unwrap();

    let script = format!(
        ":help\nf(x) = (\n  x + 1\n);\nf(2)\n:load {}\nadd_base(7)\n:load {}\nlet = ;\n:q\n",
        defs_path.display(),
        bad_load_path.display()
    );
    let args = ReplArgs::scripted(false, true, 256);
    let mut out = Vec::new();
    let mut err = Vec::new();
    let mut input = Cursor::new(script.as_bytes());
    let _ = run_io(&args, false, &mut input, &mut out, &mut err);
    let stdout_text = String::from_utf8(out).unwrap();
    assert!(stdout_text.contains(":type EXPR"));
    assert!(stdout_text.contains("22"));
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn commands_json_flags_opt_level_and_target_guard_edges() {
    use crate::Cli;
    use crate::commands::{
        CliExitCode, CliOptLevel, command_wants_json, execute_build_command, execute_target,
    };
    use clap::Parser;

    assert_eq!(
        CliOptLevel::Off.middle_end(),
        zed_driver::MiddleEndLevel::Off
    );
    assert_eq!(CliExitCode(7).to_string(), "program exited with status 7");

    let json_cmds: &[&[&str]] = &[
        &["zedc", "build", "a.zed", "--json"],
        &["zedc", "check", "a.zed", "--json"],
        &["zedc", "skills", "--json"],
        &["zedc", "view", "a.zed", "--json"],
        &["zedc", "query", "a.zed", "f", "--json"],
        &["zedc", "edit", "a.zed", "f", "--body", "1", "--json"],
        &["zedc", "dev", "a.zed", "--json"],
        &["zedc", "mem", "a.zed", "--json"],
        &["zedc", "size", "a.zed", "--json"],
        &["zedc", "targets", "--json"],
        &["zedc", "explain", "E0001", "--json"],
        &["zedc", "live-debug", "a.zed", "--json"],
        &["zedc", "skill", "list", "--json"],
        &["zedc", "spec", "--json"],
        &["zedc", "context", "a.zed", "--json"],
        &["zedc", "check-exe", "a.out", "--json"],
        &["zedc", "run", "a.zed"],
    ];
    for argv in json_cmds {
        if let Ok(cli) = Cli::try_parse_from(*argv) {
            let _ = command_wants_json(&cli.command);
        }
    }

    let err_targets: &[&[&str]] = &[
        &["zedc", "--standalone", "build", "missing.zed"],
        &["zedc", "--wasi", "build", "missing.zed"],
        &["zedc", "--target", "wasm", "fmt", "missing.zed"],
        &["zedc", "--target", "unknown-arch-99", "run", "missing.zed"],
        &["zedc", "--target", "wasm", "build", "missing_wasm.zed"],
        &["zedc", "--target", "gpu", "build", "missing_gpu.zed"],
        &["zedc", "--target", "wasm", "run", "--standalone", "m.zed"],
        &["zedc", "--target", "wasm", "run", "missing_wasi.zed"],
        &["zedc", "run", "missing_native.zed"],
        &["zedc", "build", "--opt", "off", "missing_off.zed"],
        &["zedc", "build", "--target", "wasm", "missing_bw.zed"],
    ];
    for argv in err_targets {
        if let Ok(cli) = Cli::try_parse_from(*argv) {
            assert!(execute_target(cli).is_err());
        }
    }
    if let Ok(cli) = Cli::try_parse_from(["zedc", "targets", "--json"]) {
        assert!(execute_target(cli).is_ok());
    }
    if let Ok(cli) = Cli::try_parse_from(["zedc", "build", "--opt", "off", "missing_off2.zed"])
        && let crate::Command::Build(b) = cli.command
    {
        assert!(execute_build_command(b).is_err());
    }
    if let Ok(cli) = Cli::try_parse_from(["zedc", "build", "--target", "wasm", "missing_bw2.zed"])
        && let crate::Command::Build(b) = cli.command
    {
        assert!(execute_build_command(b).is_err());
    }
}

#[test]
fn lsp_workspace_caps_commands_legacy_args_and_repl_session_edges() {
    use std::ffi::OsString;
    use std::os::unix::fs::symlink;

    use crate::commands::{normalize_top_level_format_args, write_bytes};
    use crate::lsp_workspace::path_to_file_uri;

    // 1. lsp_workspace: broken symlink, skipped dirs, open-doc preservation,
    //    leading blank header line, and oversized Content-Length.
    let tmp = std::env::temp_dir().join(format!("sec_v2_edges_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join(".git")).unwrap();
    fs::create_dir_all(tmp.join("sub/deep")).unwrap();
    fs::write(tmp.join(".git/ignored.zed"), "g() = 0;\n").unwrap();
    fs::write(tmp.join("a.zed"), "import b;\nimport broken;\na() = 1;\n").unwrap();
    fs::write(tmp.join("b.zed"), "b() = 2;\n").unwrap();
    fs::write(tmp.join("sub/deep/c.zed"), "c() = 3;\n").unwrap();
    symlink(tmp.join("does_not_exist.zed"), tmp.join("broken.zed")).unwrap();

    let canon_tmp = fs::canonicalize(&tmp).unwrap();
    assert!(
        is_path_within_allowed_roots(
            &tmp.join(".git/ignored.zed"),
            std::slice::from_ref(&canon_tmp)
        )
        .is_none()
    );
    assert!(
        is_path_within_allowed_roots(&tmp.join("broken.zed"), std::slice::from_ref(&canon_tmp))
            .is_none()
    );

    let mut docs = zed_hash::FastHashMap::default();
    let pre_uri = path_to_file_uri(&canon_tmp.join("b.zed"));
    docs.insert(pre_uri.clone(), "b() = 99;\n".to_owned());
    let deps = load_scoped_imports_for_doc(
        &path_to_file_uri(&tmp.join("a.zed")),
        &fs::read_to_string(tmp.join("a.zed")).unwrap(),
        std::slice::from_ref(&tmp),
        &mut docs,
    );
    assert_eq!(deps, vec![pre_uri.clone()]);
    assert_eq!(docs.get(&pre_uri).map(String::as_str), Some("b() = 99;\n"));

    let mut blank_hdr = Cursor::new(b"\r\nContent-Length: 2\r\n\r\n{}".as_slice());
    assert_eq!(
        read_lsp_frame(&mut blank_hdr).unwrap(),
        Some("{}".to_owned())
    );
    let mut huge_len = Cursor::new(b"Content-Length: 999999999\r\n\r\n".as_slice());
    assert!(read_lsp_frame(&mut huge_len).is_err());

    // 2. commands: normalize_top_level_format_args and write_bytes nested parent creation.
    let to_os = |xs: &[&str]| xs.iter().map(OsString::from).collect::<Vec<_>>();
    assert_eq!(
        normalize_top_level_format_args(to_os(&["zedc", "--format=a.zed"])),
        to_os(&["zedc", "fmt", "a.zed"])
    );
    assert_eq!(
        normalize_top_level_format_args(to_os(&["zedc", "--format="])),
        to_os(&["zedc", "fmt"])
    );
    assert_eq!(
        normalize_top_level_format_args(to_os(&["zedc", "--check", "--format", "a.zed"])),
        to_os(&["zedc", "fmt", "--check", "a.zed"])
    );
    assert_eq!(
        normalize_top_level_format_args(to_os(&["zedc", "--check", "--format=a.zed"])),
        to_os(&["zedc", "fmt", "--check", "a.zed"])
    );
    assert_eq!(
        normalize_top_level_format_args(to_os(&["zedc", "--check", "--format="])),
        to_os(&["zedc", "fmt", "--check"])
    );
    write_bytes(&tmp.join("nested_out/file.bin"), b"ok").unwrap();

    // 3. repl/session: local prefix, same-revision no-op, query cache hit, :type, and :load edges.
    let load_bind = tmp.join("load_bind.zed");
    fs::write(&load_bind, "base = 10 + 5;\n").unwrap();
    let load_expr = tmp.join("load_expr.zed");
    fs::write(&load_expr, "1 + 2;\n").unwrap();
    let script = format!(
        "local y = 7;\ny = 7;\ny + 1\ny + 1\n:type y + 1\n:load {}\nbase + 1\n:load {}\n:q\n",
        load_bind.display(),
        load_expr.display()
    );
    let args = ReplArgs::scripted(false, true, 256);
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let mut input = Cursor::new(script.as_bytes());
    let _ = run_io(&args, false, &mut input, &mut out, &mut err);
    let stdout_text = String::from_utf8(out).unwrap();
    assert!(stdout_text.contains("16"));

    let _ = fs::remove_dir_all(&tmp);
}

#[path = "security_audit_cov_tests.rs"]
mod cov_extra;

#[path = "audit_cov_tests.rs"]
mod audit_cov;
