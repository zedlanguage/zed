//! End-to-end stdio JSON-RPC regression tests for Gardel Tier-A P0-1 (`zedc lsp` push/pull
//! diagnostics) and P0-2 / P1-2 (`zedc mcp` 2024-11-05 conformance + `explain` `code` param).

#![forbid(unsafe_code)]

use std::error::Error;
use std::io::Write;
use std::process::{Command, Stdio};

type TestRes = Result<(), Box<dyn Error>>;

fn frame_msg(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{body}", body.len()).into_bytes()
}

fn parse_frames(raw: &[u8]) -> Result<Vec<String>, Box<dyn Error>> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < raw.len() {
        let Some(hdr_end) = raw[pos..].windows(4).position(|w| w == b"\r\n\r\n") else {
            return Err(format!("truncated LSP header at byte {pos}").into());
        };
        let hdr = std::str::from_utf8(&raw[pos..pos + hdr_end])?;
        let mut len: Option<usize> = None;
        for line in hdr.split("\r\n") {
            if let Some(rest) = line.strip_prefix("Content-Length:") {
                len = Some(rest.trim().parse::<usize>()?);
            }
        }
        let body_len = len.ok_or("missing Content-Length")?;
        let body_start = pos + hdr_end + 4;
        let body_end = body_start + body_len;
        out.push(std::str::from_utf8(&raw[body_start..body_end])?.to_owned());
        pos = body_end;
    }
    Ok(out)
}

fn run_zedc_stdio(args: &[&str], input: &[u8]) -> Result<(Option<i32>, Vec<u8>), Box<dyn Error>> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(input)?;
    }
    let out = child.wait_with_output()?;
    Ok((out.status.code(), out.stdout))
}

#[test]
fn lsp_stdio_push_and_pull_diagnostics_lifecycle_and_utf16_positions() -> TestRes {
    let uri = "file:///tmp/dx_lsp_diag_test.zed";
    let valid_src = "f(x: int) -> int = x + 1;\n";
    let broken_src = "// 😀\nf(x: int) -> int = x + \"bad\";\n";
    let warn_src = "f() -> int = { unused_v = 1; 2 };\n";

    let mut wire = Vec::new();
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":1,"capabilities":{}}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
    ));
    // 1. didOpen valid file -> publishDiagnostics with empty diagnostics: []
    wire.extend(frame_msg(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"zed","version":1,"text":{}}}}}}}"#,
        serde_json::to_string(valid_src)?
    )));
    // 2. didChange to broken file with emoji line -> publishDiagnostics with E_INVALID_OPERATOR
    wire.extend(frame_msg(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{uri}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
        serde_json::to_string(broken_src)?
    )));
    // 3. Pull diagnostics textDocument/diagnostic -> kind: "full", items: [...]
    wire.extend(frame_msg(&format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/diagnostic","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    )));
    // 4. didSave with warning source -> publishDiagnostics with severity 2 (Warning)
    wire.extend(frame_msg(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didSave","params":{{"textDocument":{{"uri":"{uri}"}},"text":{}}}}}"#,
        serde_json::to_string(warn_src)?
    )));
    // 5. didChange back to valid -> publishDiagnostics with empty diagnostics: []
    wire.extend(frame_msg(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{uri}","version":3}},"contentChanges":[{{"text":{}}}]}}}}"#,
        serde_json::to_string(valid_src)?
    )));
    // 6. didClose -> publishDiagnostics with empty diagnostics: []
    wire.extend(frame_msg(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didClose","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    )));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));

    let (code, raw) = run_zedc_stdio(&["lsp"], &wire)?;
    assert_eq!(code, Some(0));
    let frames = parse_frames(&raw)?;

    // Verify initialize advertises diagnosticProvider
    let init: serde_json::Value = serde_json::from_str(&frames[0])?;
    assert_eq!(
        init["result"]["capabilities"]["diagnosticProvider"]["interFileDependencies"],
        serde_json::json!(true)
    );
    assert_eq!(
        init["result"]["capabilities"]["diagnosticProvider"]["workspaceDiagnostics"],
        serde_json::json!(false)
    );

    // Collect all publishDiagnostics notifications
    let pubs: Vec<serde_json::Value> = frames
        .iter()
        .filter_map(|f| serde_json::from_str::<serde_json::Value>(f).ok())
        .filter(|v| v["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(pubs.len(), 5, "expected 5 publishDiagnostics notifications");

    // 1. valid open -> 0 diagnostics
    assert_eq!(pubs[0]["params"]["uri"], uri);
    assert_eq!(
        pubs[0]["params"]["diagnostics"]
            .as_array()
            .ok_or("array")?
            .len(),
        0
    );

    // 2. broken didChange -> E_INVALID_OPERATOR on line 1 (0-based), severity 1, source "zedc"
    let d_err = &pubs[1]["params"]["diagnostics"][0];
    assert_eq!(d_err["code"], "E_INVALID_OPERATOR");
    assert_eq!(d_err["severity"], 1);
    assert_eq!(d_err["source"], "zedc");
    assert_eq!(d_err["range"]["start"]["line"], 1);
    assert!(d_err["range"]["start"]["character"].as_u64().ok_or("u64")? >= 19);

    // 3. Pull diagnostics response (id == 2)
    let pull = frames
        .iter()
        .filter_map(|f| serde_json::from_str::<serde_json::Value>(f).ok())
        .find(|v| v["id"] == 2)
        .ok_or("missing pull diagnostic response")?;
    assert_eq!(pull["result"]["kind"], "full");
    assert_eq!(pull["result"]["items"][0]["code"], "E_INVALID_OPERATOR");
    assert_eq!(pull["result"]["items"][0]["source"], "zedc");

    // 4. didSave with warning -> severity 2 (W_UNUSED_VALUE)
    let d_warn = &pubs[2]["params"]["diagnostics"][0];
    assert_eq!(d_warn["code"], "W_UNUSED_VALUE");
    assert_eq!(d_warn["severity"], 2);

    // 5 & 6. fixed didChange and didClose -> empty diagnostics
    assert_eq!(
        pubs[3]["params"]["diagnostics"]
            .as_array()
            .ok_or("array")?
            .len(),
        0
    );
    assert_eq!(
        pubs[4]["params"]["diagnostics"]
            .as_array()
            .ok_or("array")?
            .len(),
        0
    );
    Ok(())
}

#[test]
fn mcp_stdio_2024_11_05_conformance_and_explain_code_param() -> TestRes {
    let dir = std::env::temp_dir().join(format!("zedc_mcp_2024_{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let fpath = dir.join("sample.zed");
    std::fs::write(&fpath, "main() -> int = 42;\n")?;
    let fstr = fpath.to_str().ok_or("utf8 path")?;

    let reqs = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"explain","arguments":{"code":"E_TYPE_MISMATCH"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"explain","arguments":{"rule_id":"E_TYPE_MISMATCH"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"explain","arguments":{}}}"#.to_owned(),
        format!(r#"{{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{{"name":"dev","arguments":{{"file":{}}}}}}}"#, serde_json::to_string(fstr)?),
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"skills","arguments":{}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"no_such_tool","arguments":{}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"bogus/method","params":{}}"#.to_owned(),
    ]
    .join("\n")
        + "\n";

    let dir_str = dir.to_str().ok_or("utf8 dir")?;
    let (code, raw) = run_zedc_stdio(&["mcp", "--root", dir_str], reqs.as_bytes())?;
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(code, Some(0));

    let lines: Vec<serde_json::Value> = std::str::from_utf8(&raw)?
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    assert_eq!(lines.len(), 9);

    // 1. initialize -> protocolVersion, capabilities.tools, serverInfo
    assert_eq!(lines[0]["result"]["protocolVersion"], "2024-11-05");
    assert!(lines[0]["result"]["capabilities"]["tools"].is_object());
    assert_eq!(lines[0]["result"]["serverInfo"]["name"], "zedc-mcp");
    assert!(lines[0]["result"]["serverInfo"]["version"].is_string());

    // 2. tools/list -> array of Tool schema objects
    let tools = lines[1]["result"]["tools"]
        .as_array()
        .ok_or("tools array")?;
    assert_eq!(tools.len(), 19);
    for t in tools {
        assert!(t["name"].is_string());
        assert!(t["description"].is_string());
        assert_eq!(t["inputSchema"]["type"], "object");
        assert!(t["inputSchema"]["properties"].is_object());
        assert!(t["inputSchema"]["required"].is_array());
    }
    let explain_tool = tools
        .iter()
        .find(|t| t["name"] == "explain")
        .ok_or("explain tool")?;
    assert!(explain_tool["inputSchema"]["properties"]["code"].is_object());
    assert!(explain_tool["inputSchema"]["properties"]["rule_id"].is_object());

    // 3 & 4. explain with `code` and `rule_id` produce identical single-rule explanation
    assert_eq!(lines[2]["result"]["isError"], false);
    assert_eq!(lines[2]["result"]["content"][0]["type"], "text");
    let exp_code = lines[2]["result"]["content"][0]["text"]
        .as_str()
        .ok_or("text")?;
    let exp_rule = lines[3]["result"]["content"][0]["text"]
        .as_str()
        .ok_or("text")?;
    assert_eq!(exp_code, exp_rule);
    assert!(exp_code.contains("E_TYPE_MISMATCH"));
    assert!(
        !exp_code.contains("E_AD_ARITY_MISMATCH"),
        "must not dump full catalog"
    );

    // 5. explain with empty args -> full catalog
    let exp_all = lines[4]["result"]["content"][0]["text"]
        .as_str()
        .ok_or("text")?;
    assert!(exp_all.contains("E_AD_ARITY_MISMATCH"));

    // 6 & 7. dev and skills -> MCP CallToolResult with isError: false
    assert_eq!(lines[5]["result"]["isError"], false);
    assert!(
        lines[5]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("zedc.dev.v1")
    );
    assert_eq!(lines[6]["result"]["isError"], false);
    assert!(
        lines[6]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("zedc.skills.list.v1")
    );

    // 8. unknown tool -> MCP CallToolResult with isError: true
    assert_eq!(lines[7]["result"]["isError"], true);
    assert!(
        lines[7]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("unknown MCP tool")
    );

    // 9. unknown JSON-RPC method -> -32601
    assert_eq!(lines[8]["error"]["code"], -32601);
    Ok(())
}

#[test]
fn cli_lsp_live_patch_mcp_patch_apply_kernel_and_tooling_dispatch_paths() -> TestRes {
    let dir = std::env::temp_dir().join(format!("zedc_dx_dispatch_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    let zed_file = dir.join("sample.zed");
    std::fs::write(&zed_file, "main() -> int = 42;\n")?;
    let zed_str = zed_file.to_string_lossy().to_string();
    let bin = env!("CARGO_BIN_EXE_zedc");

    // 1. zedc lsp --live-patch + malformed didSave/didClose without uri (hits lsp_commands branches)
    let mut lsp_in = Vec::new();
    lsp_in.extend_from_slice(&frame_msg(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
    ));
    lsp_in.extend_from_slice(&frame_msg(
        r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{}}"#,
    ));
    lsp_in.extend_from_slice(&frame_msg(
        r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{}}"#,
    ));
    lsp_in.extend_from_slice(&frame_msg(
        r#"{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}"#,
    ));
    lsp_in.extend_from_slice(&frame_msg(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));
    let (code, _) = run_zedc_stdio(&["lsp", "--live-patch"], &lsp_in)?;
    assert_eq!(code, Some(0));

    // 2. zedc kernel --once
    let (kcode, _) = run_zedc_stdio(&["kernel", "--once"], b"{\"id\":1,\"code\":\"1 + 2\"}\n")?;
    assert_eq!(kcode, Some(0));

    // 3. zedc mcp with patch_apply
    let req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":"{}","edits":[]}}}}}}"#,
        zed_str.replace('\\', "\\\\")
    );
    let mut mchild = Command::new(bin)
        .args(["mcp", "--once"])
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = mchild.stdin.take() {
        writeln!(stdin, "{req}")?;
    }
    let mout = mchild.wait_with_output()?;
    assert!(mout.status.success());

    // 4. ToolingCommand dispatch arms in lib.rs
    for args in [
        vec!["skill"],
        vec!["spec", &zed_str],
        vec!["context", &zed_str],
        vec!["check-exe", &zed_str, &zed_str],
        vec!["live-debug", &zed_str],
        vec!["run", &zed_str],
        vec!["fmt", "--check", &zed_str],
        vec!["explain", "E_TYPE_MISMATCH"],
        vec!["ports", &zed_str],
        vec!["cover", &zed_str],
        vec!["dev", &zed_str],
        vec!["info", &zed_str],
        vec!["test", &zed_str],
        vec!["view", &zed_str],
        vec!["targets"],
        vec!["skills"],
        vec!["mem", &zed_str],
        vec!["size", &zed_str],
        vec!["query", &zed_str],
        vec!["diff", &zed_str, &zed_str],
        vec!["replay", &zed_str],
        vec!["pin", "--check", &zed_str],
        vec!["doc", &zed_str],
        vec!["proof", &zed_str],
        vec!["inspect", &zed_str],
        vec![
            "build",
            &zed_str,
            "-o",
            dir.join("out_bin").to_string_lossy().as_ref(),
        ],
        vec!["--wasm", "run", &zed_str],
        vec!["run", "--target", "wasm", &zed_str],
        vec!["abi", &zed_str],
        vec!["edit", &zed_str],
        vec!["rewrite", &zed_str],
        vec!["merge-driver", &zed_str, &zed_str, &zed_str],
        vec!["replay", &zed_str, &zed_str],
        vec!["replay", "--check", &zed_str, &zed_str],
        vec!["check", "--json", "/nonexistent_dx_cov_file_xyz.zed"],
        vec!["check", "/nonexistent_dx_cov_file_xyz.zed"],
    ] {
        let _ = Command::new(bin).args(&args).output()?;
    }

    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
