//! End-to-end JSON-RPC 2.0 verification of `completionProvider` capability and
//! `textDocument/completion` handler in `zedc lsp` (`R9-02c/scope-graph-resolver`).

#![forbid(unsafe_code)]

use zed_syntax::SyntaxMode;
use zedc::LspServer;

#[test]
fn zedc_lsp_initialize_and_completion_rpc_roundtrip() {
    let mut srv = LspServer::new(110, SyntaxMode::DotAssign);

    // 1. `initialize` advertises `completionProvider` with trigger characters `.` and `?`.
    let init_resp = srv
        .handle_message(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#)
        .expect("init response");
    assert!(init_resp.contains("\"completionProvider\""), "{init_resp}");
    assert!(
        init_resp.contains("\"triggerCharacters\":[\".\",\"?\"]"),
        "{init_resp}"
    );

    // 2. `didOpen` a module with a typed hole `?` and a `struct Point` with method `norm`.
    let src = "struct Point { x: int, y: int }\nPoint.norm() -> int = this.x + this.y;\nfill(n: int, msg: Utf8String, p: Point) -> int {\n  _ = (msg, p);\n  ?\n}\nuse_p(p: Point) -> int = p.x + p.norm();\n";
    let escaped = src.replace('\n', "\\n").replace('"', "\\\"");
    let open_msg = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file:///demo.zed","text":"{escaped}"}}}}}}"#
    );
    assert!(srv.handle_message(&open_msg).is_none());

    // 3. `textDocument/completion` at typed hole `?` (line 4, char 2).
    let hole_resp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///demo.zed"},"position":{"line":4,"character":2}}}"#,
        )
        .expect("hole completion response");
    assert!(hole_resp.contains("\"isIncomplete\":false"), "{hole_resp}");
    assert!(hole_resp.contains("\"label\":\"n\""), "{hole_resp}");
    assert!(
        hole_resp.contains("\"subtypeCompatible\":true"),
        "{hole_resp}"
    );
    let n_idx = hole_resp.find("\"label\":\"n\"").expect("n item");
    let msg_idx = hole_resp.find("\"label\":\"msg\"").expect("msg item");
    assert!(
        n_idx < msg_idx,
        "subtype-compatible `n` must rank before `msg` in JSON-RPC"
    );

    // 4. `textDocument/completion` on dot member `p.x` (line 6, char 27).
    let dot_resp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///demo.zed"},"position":{"line":6,"character":27}}}"#,
        )
        .expect("dot completion response");
    assert!(dot_resp.contains("\"label\":\"x\""), "{dot_resp}");
    assert!(dot_resp.contains("\"label\":\"y\""), "{dot_resp}");
    assert!(dot_resp.contains("\"label\":\"norm\""), "{dot_resp}");

    // 5. Negative controls: missing position and unknown document return JSON-RPC -32602.
    let err_pos = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///demo.zed"}}}"#,
        )
        .expect("error response");
    assert!(err_pos.contains("-32602"), "{err_pos}");
    let err_uri = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":5,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///ghost.zed"},"position":{"line":0,"character":0}}}"#,
        )
        .expect("error response");
    assert!(err_uri.contains("-32602"), "{err_uri}");
}
