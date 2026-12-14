//! End-to-end JSON-RPC 2.0 regression tests for UTF-16 output positions in
//! `textDocument/definition` and `textDocument/inlayHint` (`crates/zedc/src/lsp_session_rpc.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use zed_syntax::SyntaxMode;
use zedc::LspServer;

fn open_doc(srv: &mut LspServer, uri: &str, src: &str) {
    let escaped = src
        .replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('"', "\\\"");
    let msg = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","text":"{escaped}"}}}}}}"#
    );
    assert!(srv.handle_message(&msg).is_none());
}

#[test]
fn definition_and_inlay_hint_emit_utf16_columns_after_emoji() -> Result<(), Box<dyn Error>> {
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);
    let src = "/* 🚀 */ demo() -> int {\n    let a = \"🚀\"; let target = 42;\n    _ = a;\n    target\n}\n";
    open_doc(&mut srv, "file:///utf16_rpc.zed", src);

    let line0 = src.lines().next().ok_or("missing line 0")?;
    // `collect_inlay_facts` anchors at scalar col `d.signature.chars().count()` (13 for `demo() -> int`).
    // Because `line0` starts with `/* 🚀 */`, scalar col 13 maps to UTF-16 col 14.
    let expected_hint_scalar = "demo() -> int".chars().count();
    let expected_hint_utf16: usize = line0
        .chars()
        .take(expected_hint_scalar)
        .map(char::len_utf16)
        .sum();
    assert_eq!(expected_hint_utf16, expected_hint_scalar + 1);

    let line1 = src.lines().nth(1).ok_or("missing line 1")?;
    let stmt_byte = line1
        .find("let target = 42;")
        .ok_or("missing let target stmt")?;
    let stmt_utf16_start = line1[..stmt_byte].encode_utf16().count();
    let stmt_utf16_end = stmt_utf16_start + "let target = 42;".encode_utf16().count();
    let stmt_scalar_start = line1[..stmt_byte].chars().count();
    assert_eq!(stmt_utf16_start, stmt_scalar_start + 1);

    // `textDocument/definition` on `target` at line 3, char 4.
    let def_resp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":1,"method":"textDocument/definition","params":{"textDocument":{"uri":"file:///utf16_rpc.zed"},"position":{"line":3,"character":4}}}"#,
        )
        .ok_or("missing definition response")?;
    let expected_start = format!(r#""start":{{"line":1,"character":{stmt_utf16_start}}}"#);
    let expected_end = format!(r#""end":{{"line":1,"character":{stmt_utf16_end}}}"#);
    assert!(
        def_resp.contains(&expected_start) && def_resp.contains(&expected_end),
        "expected UTF-16 range {expected_start}..{expected_end}, got: {def_resp}"
    );
    let scalar_start = format!(r#""start":{{"line":1,"character":{stmt_scalar_start}}}"#);
    assert!(
        !def_resp.contains(&scalar_start),
        "must not emit scalar start `{scalar_start}`: {def_resp}"
    );

    // `textDocument/inlayHint` for `/* 🚀 */ demo() -> int`: hint col must be UTF-16, not scalar.
    let hint_resp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/inlayHint","params":{"textDocument":{"uri":"file:///utf16_rpc.zed"}}}"#,
        )
        .ok_or("missing inlayHint response")?;
    let expected_hint_pos = format!(r#""position":{{"line":0,"character":{expected_hint_utf16}}}"#);
    assert!(
        hint_resp.contains(&expected_hint_pos),
        "expected UTF-16 inlay hint `{expected_hint_pos}`, got: {hint_resp}"
    );
    let scalar_hint_pos = format!(r#""position":{{"line":0,"character":{expected_hint_scalar}}}"#);
    assert!(
        !hint_resp.contains(&scalar_hint_pos),
        "must not emit scalar inlay hint `{scalar_hint_pos}`: {hint_resp}"
    );

    Ok(())
}
