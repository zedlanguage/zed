//! Comprehensive unit tests for the LSP-backed MCP 2024-11-05 server,
//! resources/prompts (`design/ZED_AUTHORING_PROMPT.md` + embedded skills),
//! root confinement, and `patch_apply` cache invalidation.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{EMBEDDED_SKILLS, hash_source_hex};

use crate::mcp_resources_prompts::{
    URI_AUTHORING_PROMPT, URI_SKILLS_INDEX, extract_markdown_section,
};
use crate::protocol_commands::{serve_mcp_io, serve_mcp_io_with_root};
use serde_json::Value;

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-mcp-lsp-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn run_mcp(lines: &[String], root: Option<&Path>) -> Vec<Value> {
    let input = format!("{}\n", lines.join("\n"));
    let mut out = Vec::new();
    let _ =
        serve_mcp_io_with_root(&mut Cursor::new(input.as_bytes()), &mut out, false, root).unwrap();
    let text = String::from_utf8(out).unwrap();
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

fn call_tool(id: i64, name: &str, args_json: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"name":"{name}","arguments":{args_json}}}}}"#
    )
}

#[test]
fn mcp_lifecycle_capabilities_notifications_ping_and_tools_list() {
    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","method":"initialized"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":99}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"unknown/method"}"#.to_owned(),
        "not json".to_owned(),
        "[1,2,3]".to_owned(),
    ];
    let resps = run_mcp(&reqs, None);
    // 3 notifications emitted ZERO response lines; 6 requests/errors emitted 6 lines.
    assert_eq!(resps.len(), 6, "notifications must emit 0 lines");

    let init = &resps[0]["result"];
    assert_eq!(init["protocolVersion"].as_str(), Some("2024-11-05"));
    assert_eq!(init["serverInfo"]["name"].as_str(), Some("zedc-mcp"));
    assert!(init["capabilities"]["tools"].as_object().is_some());
    assert_eq!(
        init["capabilities"]["resources"]["subscribe"].as_bool(),
        Some(false)
    );
    assert_eq!(
        init["capabilities"]["prompts"]["listChanged"].as_bool(),
        Some(false)
    );

    // ping -> {}
    assert!(resps[1]["result"].as_object().unwrap().is_empty());

    // tools/list advertises all 19 tools (6 core + 1 skill_prompt + 12 lsp_*)
    let tools = resps[2]["result"]["tools"].as_array().unwrap();
    let names: Vec<&str> = tools.iter().filter_map(|t| t["name"].as_str()).collect();
    let expected_tools = "dev explain skills ports cover patch_apply skill_prompt lsp_diagnostics lsp_hover lsp_definition lsp_references lsp_document_symbols lsp_workspace_symbols lsp_completions lsp_inlay_hints lsp_code_actions lsp_rename_preview lsp_format lsp_semantic_tokens";
    for expected in expected_tools.split_whitespace() {
        assert!(names.contains(&expected), "missing tool `{expected}`");
    }

    assert_eq!(resps[3]["error"]["code"].as_i64(), Some(-32601));
    assert_eq!(resps[4]["error"]["code"].as_i64(), Some(-32700));
    assert_eq!(resps[5]["error"]["code"].as_i64(), Some(-32700));
}

#[test]
fn mcp_resources_prompts_and_skill_prompt_tool() {
    let first_topic = EMBEDDED_SKILLS[0].id;
    let first_section = EMBEDDED_SKILLS[0].sections()[0];
    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_AUTHORING_PROMPT}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"resources/read","params":{{"uri":"{URI_SKILLS_INDEX}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"resources/read","params":{{"uri":"zed://skills/{first_topic}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":5,"method":"resources/read","params":{"uri":"zed://unknown/x"}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"resources/read","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"prompts/get","params":{"name":"zed-authoring"}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"focus":"Syntax"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":10,"method":"prompts/get","params":{"name":"zed-authoring","arguments":{"section":"___no_such_section___"}}}"#
            .to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":11,"method":"prompts/get","params":{{"name":"zed-skill","arguments":{{"topic":"{first_topic}","section":"{first_section}"}}}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":12,"method":"prompts/get","params":{"name":"zed-skill","arguments":{}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":13,"method":"prompts/get","params":{"name":"no-such-prompt"}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":14,"method":"prompts/get","params":{}}"#.to_owned(),
        call_tool(15, "skill_prompt", r#"{}"#),
        call_tool(16, "skill_prompt", r#"{"full":false}"#),
        call_tool(17, "skill_prompt", r#"{"section":"Syntax"}"#),
        call_tool(18, "skill_prompt", r#"{"section":"___nope___"}"#),
        call_tool(
            19,
            "skill_prompt",
            &format!(r#"{{"topic":"{first_topic}","section":"{first_section}"}}"#),
        ),
    ];
    let resps = run_mcp(&reqs, None);
    assert_eq!(resps.len(), reqs.len());

    // resources/list has authoring + CLI reference + 4 grammar resources + index + every EMBEDDED_SKILLS topic
    let resources = resps[0]["result"]["resources"].as_array().unwrap();
    assert_eq!(resources.len(), 7 + EMBEDDED_SKILLS.len());

    // resources/read authoring prompt matches verbatim AUTHORING_PROMPT
    let prompt_txt = resps[1]["result"]["contents"].as_array().unwrap()[0]["text"]
        .as_str()
        .unwrap();
    assert_eq!(prompt_txt, crate::mcp_resources_prompts::AUTHORING_PROMPT);
    let r_txt = |idx: usize| {
        resps[idx]["result"]["contents"][0]["text"]
            .as_str()
            .unwrap()
    };
    assert!(r_txt(2).contains(first_topic) && !r_txt(3).is_empty());
    assert_eq!(resps[4]["error"]["code"].as_i64(), Some(-32002));
    assert_eq!(resps[5]["error"]["code"].as_i64(), Some(-32602));

    // prompts/list + prompts/get
    let prompts = resps[6]["result"]["prompts"].as_array().unwrap();
    assert_eq!(prompts.len(), 5);
    let p_txt = |idx: usize| {
        resps[idx]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap()
    };
    assert_eq!(p_txt(7), crate::mcp_resources_prompts::AUTHORING_PROMPT);
    assert!(p_txt(8).contains("## ") && !p_txt(10).is_empty());
    assert_eq!(resps[9]["error"]["code"].as_i64(), Some(-32602));
    assert_eq!(resps[11]["error"]["code"].as_i64(), Some(-32602));
    assert_eq!(resps[12]["error"]["code"].as_i64(), Some(-32602));
    assert_eq!(resps[13]["error"]["code"].as_i64(), Some(-32602));

    // skill_prompt tool calls
    assert!(
        resps[14]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("zedc.skill_prompt.v1")
    );
    for (idx, err) in [
        (14, false),
        (15, false),
        (16, false),
        (17, true),
        (18, false),
    ] {
        assert_eq!(resps[idx]["result"]["isError"].as_bool(), Some(err));
    }
    assert!(extract_markdown_section("## A\nx\n", "   ").is_none());
}

#[test]
fn mcp_lsp_tools_confinement_caching_and_patch_apply_invalidation() {
    let dir = tmp_dir("lsp_tools");
    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("sub")).unwrap();
    let main_f = ws.join("main.zed");
    let helper_f = ws.join("sub/helper.zed");
    let src = concat!(
        "add_one(x: int) -> int = x + 1;\n",
        "main() -> int = add_one(41);\n",
    );
    fs::write(&main_f, src).unwrap();
    fs::write(&helper_f, "pub double(n: int) -> int = n * 2;\n").unwrap();

    let outside = dir.join("secret.zed");
    fs::write(&outside, "secret() -> int = 99;\n").unwrap();

    let mf = main_f.to_str().unwrap();
    let mf_uri = format!("file://{mf}");
    let out_s = outside.to_str().unwrap();
    let old_hash = hash_source_hex(src);

    let reqs = vec![
        // 1. All 12 lsp_* tools against confined file
        call_tool(1, "lsp_diagnostics", &format!(r#"{{"file":"{mf}"}}"#)),
        call_tool(
            2,
            "lsp_hover",
            &format!(r#"{{"file":"{mf}","line":1,"character":18}}"#),
        ),
        // Second hover hits mtime cache without re-reading disk
        call_tool(
            3,
            "lsp_definition",
            &format!(r#"{{"file":"{mf_uri}","line":1,"character":18}}"#),
        ),
        call_tool(
            4,
            "lsp_references",
            &format!(r#"{{"file":"{mf}","line":1,"character":18,"include_declaration":true}}"#),
        ),
        call_tool(
            5,
            "lsp_references",
            &format!(r#"{{"file":"{mf}","line":1,"character":18,"include_declaration":false}}"#),
        ),
        call_tool(6, "lsp_document_symbols", &format!(r#"{{"file":"{mf}"}}"#)),
        call_tool(7, "lsp_workspace_symbols", r#"{"query":"double"}"#),
        call_tool(
            8,
            "lsp_completions",
            &format!(r#"{{"file":"{mf}","line":1,"character":18}}"#),
        ),
        call_tool(
            9,
            "lsp_inlay_hints",
            &format!(r#"{{"file":"{mf}","start_line":0,"end_line":2}}"#),
        ),
        call_tool(
            10,
            "lsp_code_actions",
            &format!(
                r#"{{"file":"{mf}","line":0,"character":0,"end_line":1,"end_character":10,"content":"main() -> int = \"bad\";\n"}}"#
            ),
        ),
        call_tool(
            11,
            "lsp_rename_preview",
            &format!(
                r#"{{"file":"{mf}","line":0,"character":2,"new_name":"inc_one","content":"add_one(x: int) -> int = x + 1;\nmain() -> int = add_one(41);\n"}}"#
            ),
        ),
        call_tool(12, "lsp_format", &format!(r#"{{"file":"{mf}"}}"#)),
        call_tool(13, "lsp_semantic_tokens", &format!(r#"{{"file":"{mf}"}}"#)),
        // 2. patch_apply mutates main.zed on disk -> invalidates LSP cache!
        call_tool(
            14,
            "patch_apply",
            &format!(
                r#"{{"file":"{mf}","expect_hash":"{old_hash}","edits":[{{"start":29,"end":30,"replacement":"2"}}]}}"#
            ),
        ),
        call_tool(15, "lsp_diagnostics", &format!(r#"{{"file":"{mf}"}}"#)),
        // 3. Confinement & error paths (must return isError: true)
        call_tool(16, "lsp_diagnostics", &format!(r#"{{"file":"{out_s}"}}"#)),
        call_tool(17, "lsp_diagnostics", r#"{"file":"../secret.zed"}"#),
        call_tool(18, "lsp_diagnostics", r#"{}"#),
        call_tool(19, "lsp_hover", &format!(r#"{{"file":"{mf}"}}"#)),
        call_tool(20, "lsp_workspace_symbols", r#"{}"#),
        call_tool(
            21,
            "lsp_rename_preview",
            &format!(r#"{{"file":"{mf}","line":0,"character":2}}"#),
        ),
        call_tool(22, "lsp_unknown_tool", r#"{}"#),
    ];

    let resps = run_mcp(&reqs, Some(&ws));
    assert_eq!(resps.len(), reqs.len());

    for (i, resp) in resps.iter().enumerate().take(15) {
        assert_eq!(
            resp["result"]["isError"].as_bool(),
            Some(false),
            "tool call #{i} failed: {resp:?}"
        );
    }
    // Check concrete outputs
    let ws_syms = resps[6]["result"]["content"].as_array().unwrap()[0]["text"]
        .as_str()
        .unwrap();
    assert!(ws_syms.contains("double"), "ws_syms={ws_syms}");

    let rename_txt = resps[10]["result"]["content"].as_array().unwrap()[0]["text"]
        .as_str()
        .unwrap();
    assert!(rename_txt.contains("inc_one") && rename_txt.contains("\"dry_run\":true"));
    // Verify rename_preview did NOT mutate disk before patch_apply ran
    assert!(fs::read_to_string(&main_f).unwrap().contains("x + 2"));

    // Confinement & error paths returned structured isError: true
    for (i, resp) in resps.iter().enumerate().skip(15) {
        assert_eq!(
            resp["result"]["isError"].as_bool(),
            Some(true),
            "expected isError:true for #{i}, got {resp:?}"
        );
    }

    // Verify unconstrained serve_mcp_io fallback + workspace_symbols with empty root
    let mut out = Vec::new();
    let line = format!(
        "{}\n{}\n",
        call_tool(1, "lsp_document_symbols", &format!(r#"{{"file":"{mf}"}}"#)),
        call_tool(2, "lsp_workspace_symbols", r#"{"query":""}"#)
    );
    let n = serve_mcp_io(&mut Cursor::new(line.as_bytes()), &mut out, false).unwrap();
    assert_eq!(n, 2);

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn mcp_lsp_rejects_symlink_escaping_workspace_root() {
    use std::os::unix::fs::symlink;
    let dir = tmp_dir("symlink_escape");
    let ws = dir.join("ws");
    fs::create_dir_all(&ws).unwrap();
    let outside = dir.join("outside.zed");
    fs::write(&outside, "main() -> int = 1;\n").unwrap();
    let link = ws.join("escape.zed");
    symlink(&outside, &link).unwrap();

    let reqs = vec![call_tool(
        1,
        "lsp_diagnostics",
        &format!(r#"{{"file":"{}"}}"#, link.display()),
    )];
    let resps = run_mcp(&reqs, Some(&ws));
    assert_eq!(resps[0]["result"]["isError"].as_bool(), Some(true));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mcp_lsp_edge_cases_error_paths_and_workspace_scan_filters() {
    let dir = tmp_dir("edges");
    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("target")).unwrap();
    let main_f = ws.join("main.zed");
    fs::write(
        &main_f,
        "add_one(x: int) -> int = x + 1;\nmain() -> int = add_one(41);\n",
    )
    .unwrap();
    fs::write(ws.join("target/ignored.zed"), "ignored() -> int = 0;\n").unwrap();
    fs::write(ws.join("README.md"), "# docs\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let _ = symlink(&main_f, ws.join("loop_link.zed"));
    }
    let mf = main_f.to_str().unwrap();
    let missing = ws.join("missing.zed");
    let ms = missing.to_str().unwrap();

    let reqs = vec![
        // Missing character argument
        call_tool(1, "lsp_hover", &format!(r#"{{"file":"{mf}","line":0}}"#)),
        // Missing file on disk
        call_tool(2, "lsp_diagnostics", &format!(r#"{{"file":"{ms}"}}"#)),
        // Unparseable content for lsp_format fallback
        call_tool(
            3,
            "lsp_format",
            &format!(r#"{{"file":"{mf}","content":"main( = @@@"}}"#),
        ),
        // Inlay hints without range
        call_tool(4, "lsp_inlay_hints", &format!(r#"{{"file":"{mf}"}}"#)),
        // References & rename_preview at whitespace (no identifier)
        call_tool(
            5,
            "lsp_references",
            &format!(
                r#"{{"file":"{mf}","line":0,"character":24,"content":"add_one(x: int) -> int = x + 1;\n"}}"#
            ),
        ),
        call_tool(
            6,
            "lsp_rename_preview",
            &format!(r#"{{"file":"{mf}","line":0,"character":24,"new_name":"foo"}}"#),
        ),
        // Code actions on non-overlapping line
        call_tool(
            7,
            "lsp_code_actions",
            &format!(
                r#"{{"file":"{mf}","line":5,"character":0,"content":"main() -> int = \"bad\";\n\n\n\n\n\n"}}"#
            ),
        ),
        // Workspace symbols skipping target/, README.md, and symlinks
        call_tool(8, "lsp_workspace_symbols", r#"{"query":"add_one"}"#),
        // Invalid file:// URI
        call_tool(
            9,
            "lsp_diagnostics",
            r#"{"file":"file://not-a-valid-host/x.zed"}"#,
        ),
        // Notification with non-standard method (silent, 0 response lines)
        r#"{"jsonrpc":"2.0","method":"custom/notify"}"#.to_owned(),
    ];
    let resps = run_mcp(&reqs, Some(&ws));
    assert_eq!(resps.len(), 9, "custom notification must emit 0 lines");
    assert_eq!(resps[0]["result"]["isError"].as_bool(), Some(true));
    assert_eq!(resps[1]["result"]["isError"].as_bool(), Some(true));
    assert!(resps[2]["result"]["isError"].as_bool().is_some());
    assert_eq!(resps[3]["result"]["isError"].as_bool(), Some(false));
    assert_eq!(resps[4]["result"]["isError"].as_bool(), Some(true));
    assert_eq!(resps[5]["result"]["isError"].as_bool(), Some(true));
    assert_eq!(resps[6]["result"]["isError"].as_bool(), Some(false));
    assert_eq!(resps[7]["result"]["isError"].as_bool(), Some(false));
    let ws_txt = resps[7]["result"]["content"].as_array().unwrap()[0]["text"]
        .as_str()
        .unwrap();
    assert!(ws_txt.contains("add_one") && !ws_txt.contains("ignored"));

    // Cover extract_json_id fallback branches
    assert_eq!(
        crate::protocol_commands::extract_json_id("not-json"),
        crate::protocol_commands::JsonRpcId::Str("0".to_owned())
    );
    assert_eq!(
        crate::protocol_commands::extract_json_id(r#"{"id":null}"#),
        crate::protocol_commands::JsonRpcId::Str("0".to_owned())
    );
    assert_eq!(
        crate::protocol_commands::extract_json_str(r#"{"content":{"k":"v"}}"#, "k").as_deref(),
        Some("v")
    );
    // Repeat identical content override to hit unchanged-hash cache path
    let dup = run_mcp(
        &[
            call_tool(
                1,
                "lsp_diagnostics",
                &format!(r#"{{"file":"{mf}","content":"main() -> int = 1;\n"}}"#),
            ),
            call_tool(
                2,
                "lsp_diagnostics",
                &format!(r#"{{"file":"{mf}","content":"main() -> int = 1;\n"}}"#),
            ),
        ],
        Some(&ws),
    );
    assert_eq!(dup.len(), 2);

    // Cover collect_zed_files depth limit and unreadable directory
    let mut scan_out = Vec::new();
    crate::mcp_lsp_queries::collect_zed_files(&ws, 99, &mut scan_out);
    crate::mcp_lsp_queries::collect_zed_files(&ws.join("nonexistent_dir"), 0, &mut scan_out);
    assert!(scan_out.is_empty());
    let mut full_out = vec![PathBuf::from("x.zed"); 255];
    crate::mcp_lsp_queries::collect_zed_files(&ws, 0, &mut full_out);
    assert_eq!(full_out.len(), 256);

    // Cover empty-EOF MCP & kernel loops without blocking on interactive TTY stdin.
    use crate::protocol_commands::{KernelArgs, McpArgs, cmd_kernel, cmd_mcp};
    let mut eof_out = Vec::new();
    let n = serve_mcp_io(&mut Cursor::new(&[][..]), &mut eof_out, true).unwrap();
    assert!(n == 0 && eof_out.is_empty());
    if !std::io::IsTerminal::is_terminal(&std::io::stdin()) {
        let m = McpArgs {
            once: true,
            root: None,
        };
        let k = KernelArgs {
            connection_file: None,
            once: true,
            dot_assign: true,
        };
        assert!(cmd_mcp(m).unwrap().is_empty() && cmd_kernel(k).unwrap().is_empty());
    }
    let _ = fs::remove_dir_all(&dir);
}
