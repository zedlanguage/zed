//! Unit tests verifying full normative Zed PEG grammar exposure via MCP
//! `resources/*`, `prompts/*`, `skill_prompt`, and `design/ZED_AUTHORING_PROMPT.md`.

#![forbid(unsafe_code)]

use std::io::Cursor;

use serde_json::Value;

use crate::mcp_resources_prompts::{
    AUTHORING_PROMPT, CLI_REFERENCE, GRAMMAR_LEXICAL, GRAMMAR_NOTATION, GRAMMAR_SYNTAX,
    URI_CLI_REFERENCE, URI_GRAMMAR_FULL, URI_GRAMMAR_LEXICAL, URI_GRAMMAR_NOTATION,
    URI_GRAMMAR_SYNTAX, render_full_grammar,
};
use crate::protocol_commands::serve_mcp_io;

fn run_mcp(lines: &[String]) -> Vec<Value> {
    let input = format!("{}\n", lines.join("\n"));
    let mut out = Vec::new();
    let mut reader = Cursor::new(input.as_bytes());
    serve_mcp_io(&mut reader, &mut out, false).expect("serve_mcp_io");
    String::from_utf8(out)
        .expect("utf8")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("json"))
        .collect()
}

#[test]
fn mcp_exposes_full_normative_peg_grammar_and_prompt_links() {
    assert!(AUTHORING_PROMPT.contains("zed/grammar/syntax.peg"));
    assert!(AUTHORING_PROMPT.contains("zed/grammar/lexical.peg"));
    assert!(AUTHORING_PROMPT.contains("zed/grammar/notation.peg"));
    assert!(AUTHORING_PROMPT.contains(URI_GRAMMAR_FULL));

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_FULL}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_SYNTAX}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_LEXICAL}"}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"resources/read","params":{{"uri":"{URI_GRAMMAR_NOTATION}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-grammar"}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"syntax"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":8,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"lexical"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":9,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"notation"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":10,"method":"prompts/get","params":{"name":"zed-grammar","arguments":{"part":"bogus"}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":false}}}"#
            .to_owned(),
        r#"{"jsonrpc":"2.0","id":12,"method":"prompts/get","params":{"name":"zed-engineering"}}"#
            .to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let uris: Vec<&str> = resps[0]["result"]["resources"]
        .as_array()
        .expect("resources")
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    for u in [
        URI_GRAMMAR_FULL,
        URI_GRAMMAR_SYNTAX,
        URI_GRAMMAR_LEXICAL,
        URI_GRAMMAR_NOTATION,
    ] {
        assert!(uris.contains(&u), "missing grammar resource {u}");
    }

    let r_txt = |idx: usize| {
        resps[idx]["result"]["contents"][0]["text"]
            .as_str()
            .unwrap()
    };
    let full = render_full_grammar();
    assert_eq!(r_txt(1), full);
    assert_eq!(r_txt(2), GRAMMAR_SYNTAX);
    assert_eq!(r_txt(3), GRAMMAR_LEXICAL);
    assert_eq!(r_txt(4), GRAMMAR_NOTATION);

    let p_txt = |idx: usize| {
        resps[idx]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap()
    };
    assert_eq!(p_txt(5), full);
    assert_eq!(p_txt(6), GRAMMAR_SYNTAX);
    assert_eq!(p_txt(7), GRAMMAR_LEXICAL);
    assert_eq!(p_txt(8), GRAMMAR_NOTATION);
    assert_eq!(resps[9]["error"]["code"].as_i64(), Some(-32602));
    assert!(
        resps[10]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains(URI_GRAMMAR_FULL)
    );
    let eng = p_txt(11);
    for needle in [
        "Durable Software Engineering Standards",
        "make-no-mistakes",
        "<= 500",
        "DRY",
        ">= 95.0%",
        "1x -> 8x",
        "<= 9.0x",
        "normative-docstring--commenting-standard",
        "Static totality",
    ] {
        assert!(eng.contains(needle), "missing engineering rule `{needle}`");
    }
}

#[test]
fn mcp_exposes_cli_switches_reference_and_prompt_links() {
    assert!(AUTHORING_PROMPT.contains("docs/CLI_REFERENCE.md"));
    assert!(AUTHORING_PROMPT.contains(URI_CLI_REFERENCE));
    assert!(AUTHORING_PROMPT.contains("zed-cli"));

    for cmd in [
        "`zedc run`",
        "`zedc build`",
        "`zedc check`",
        "`zedc fmt`",
        "`zedc pin`",
        "`zedc test`",
        "`zedc bench`",
        "`zedc trace`",
        "`zedc replay`",
        "`zedc cover`",
        "`zedc live-debug`",
        "`zedc mem`",
        "`zedc size`",
        "`zedc inspect`",
        "`zedc targets`",
        "`zedc ports`",
        "`zedc proof`",
        "`zedc abi`",
        "`zedc check-exe`",
        "`zedc info`",
        "`zedc dev`",
        "`zedc view`",
        "`zedc query`",
        "`zedc edit`",
        "`zedc rewrite`",
        "`zedc diff`",
        "`zedc merge-driver`",
        "`zedc explain`",
        "`zedc spec`",
        "`zedc context`",
        "`zedc skill`",
        "`zedc skills`",
        "`zedc doc`",
        "`zedc mcp`",
        "`zedc lsp`",
        "`zedc kernel`",
        "`zedc repl`",
    ] {
        assert!(CLI_REFERENCE.contains(cmd), "CLI_REFERENCE missing {cmd}");
    }

    let reqs = vec![
        r#"{"jsonrpc":"2.0","id":1,"method":"resources/list"}"#.to_owned(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"resources/read","params":{{"uri":"{URI_CLI_REFERENCE}"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":3,"method":"prompts/list"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":4,"method":"prompts/get","params":{"name":"zed-cli"}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":5,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"Global"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":6,"method":"prompts/get","params":{"name":"zed-cli","arguments":{"section":"NoSuchSection"}}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"skill_prompt","arguments":{"full":false}}}"#.to_owned(),
    ];
    let resps = run_mcp(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let uris: Vec<&str> = resps[0]["result"]["resources"]
        .as_array()
        .expect("resources")
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    assert!(uris.contains(&URI_CLI_REFERENCE));
    assert_eq!(
        resps[1]["result"]["contents"][0]["text"].as_str().unwrap(),
        CLI_REFERENCE
    );
    let prompts: Vec<&str> = resps[2]["result"]["prompts"]
        .as_array()
        .expect("prompts")
        .iter()
        .filter_map(|p| p["name"].as_str())
        .collect();
    assert!(prompts.contains(&"zed-cli"));
    assert_eq!(
        resps[3]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap(),
        CLI_REFERENCE
    );
    assert!(
        resps[4]["result"]["messages"][0]["content"]["text"]
            .as_str()
            .unwrap()
            .contains("--cpu-tiers")
            || resps[4]["result"]["messages"][0]["content"]["text"]
                .as_str()
                .unwrap()
                .contains("--pgo-generate")
    );
    assert_eq!(resps[5]["error"]["code"].as_i64(), Some(-32602));
    assert!(
        resps[6]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains(URI_CLI_REFERENCE)
    );
}
