//! End-to-end integration tests for `zedc lsp` (`Content-Length` JSON-RPC 2.0
//! framing, `initialize`, `didOpen`/`didChange`/`didClose`, `zed/reflowComment`,
//! `textDocument/onTypeFormatting`, `textDocument/formatting`, UTF-16 astral
//! emoji cursors, EOF with/without `\n`, CRLF, malformed input fail-closed) and
//! zero-dependency Node behavioral tests for `zed/tooling/vscode_ext/src/extension.js`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::io::Write;
use std::process::{Command, Stdio};

use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode};
use zedc::{LspServer, bench_lsp_non_comment_reflow_check};

type TestRes = Result<(), Box<dyn Error>>;

fn frame_msg(body: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{body}", body.len()).into_bytes()
}

fn parse_frames(raw: &[u8]) -> Result<Vec<String>, Box<dyn Error>> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while off < raw.len() {
        let rem = &raw[off..];
        let sep = rem
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
            .ok_or("missing LSP header terminator")?;
        let hdr = std::str::from_utf8(&rem[..sep])?;
        let mut len: Option<usize> = None;
        for line in hdr.split("\r\n") {
            if let Some((k, v)) = line.split_once(':')
                && k.trim().eq_ignore_ascii_case("Content-Length")
            {
                len = Some(v.trim().parse()?);
            }
        }
        let body_len = len.ok_or("missing Content-Length in server response")?;
        let start = off + sep + 4;
        let end = start + body_len;
        if end > raw.len() {
            return Err("truncated server LSP frame".into());
        }
        out.push(std::str::from_utf8(&raw[start..end])?.to_owned());
        off = end;
    }
    Ok(out)
}

fn run_zedc_lsp(args: &[&str], input: &[u8]) -> Result<(Option<i32>, Vec<String>), Box<dyn Error>> {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let mut child = Command::new(zedc)
        .arg("lsp")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(input)?;
    }
    let output = child.wait_with_output()?;
    let frames = parse_frames(&output.stdout)?;
    Ok((output.status.code(), frames))
}

#[test]
fn lsp_stdio_initialize_did_open_change_close_and_shutdown_lifecycle() -> TestRes {
    let mut wire = Vec::new();
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":1,"capabilities":{}}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///a.zed","languageId":"zed","version":1,"text":"// first line\n// second\nf(x: int) -> int = x;\n"}}}"#,
    ));
    // Incremental didChange replacing `second` with `short` on line 1.
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///a.zed","version":2},"contentChanges":[{"range":{"start":{"line":1,"character":3},"end":{"line":1,"character":9}},"text":"short"}]}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","id":2,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///a.zed"},"position":{"line":1,"character":6}}}"#,
    ));
    // Full-text didChange then didClose.
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///a.zed","version":3},"contentChanges":[{"text":"// only\n"}]}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///a.zed"}}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","id":3,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///a.zed"},"position":{"line":0,"character":3}}}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","id":4,"method":"shutdown","params":null}"#,
    ));
    wire.extend(frame_msg(
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ));

    let (code, all_frames) = run_zedc_lsp(&["--max-width", "110", "--dot-assign"], &wire)?;
    assert_eq!(code, Some(0));
    let diag_notifs: Vec<&String> = all_frames
        .iter()
        .filter(|f| f.contains(r#""method":"textDocument/publishDiagnostics""#))
        .collect();
    assert_eq!(
        diag_notifs.len(),
        4,
        "expected 4 publishDiagnostics, got {diag_notifs:?}"
    );
    let frames: Vec<String> = all_frames
        .into_iter()
        .filter(|f| !f.contains(r#""method":"textDocument/publishDiagnostics""#))
        .collect();
    assert_eq!(frames.len(), 4, "frames={frames:?}");
    assert!(
        frames[0].contains(r#""textDocumentSync":1"#),
        "{}",
        frames[0]
    );
    assert!(
        frames[0].contains(r#""documentFormattingProvider":true"#),
        "{}",
        frames[0]
    );
    assert!(
        frames[0].contains(r#""firstTriggerCharacter":" ""#),
        "{}",
        frames[0]
    );
    assert!(
        frames[0].contains(r#""method":"zed/reflowComment""#),
        "{}",
        frames[0]
    );
    assert!(
        frames[0].contains(r#""defaultMaxWidth":110"#),
        "{}",
        frames[0]
    );
    assert!(
        frames[1].contains(r#""newText":"// first line short\n""#),
        "{}",
        frames[1]
    );
    assert!(
        frames[1].contains(r#""cursor":{"line":0,"character":17}"#),
        "{}",
        frames[1]
    );
    assert!(frames[2].contains(r#""code":-32602"#), "{}", frames[2]);
    assert!(frames[3].contains(r#""result":null"#), "{}", frames[3]);
    Ok(())
}

#[test]
fn lsp_stdio_exit_codes_and_once_flag() -> TestRes {
    // `exit` without prior `shutdown` returns exit code 1 per LSP spec.
    let exit_only = frame_msg(r#"{"jsonrpc":"2.0","method":"exit","params":null}"#);
    let (bad_code, empty) = run_zedc_lsp(&[], &exit_only)?;
    assert_eq!(bad_code, Some(1));
    assert!(empty.is_empty());

    // `--once` exits 0 after a single request even without `shutdown`/`exit`.
    let once_req = frame_msg(r#"{"jsonrpc":"2.0","id":"init-1","method":"initialize"}"#);
    let (once_code, once_frames) = run_zedc_lsp(&["--once"], &once_req)?;
    assert_eq!(once_code, Some(0));
    assert_eq!(once_frames.len(), 1);
    assert!(once_frames[0].contains(r#""id":"init-1""#));

    // Clean EOF without `exit` returns exit code 0.
    let (eof_code, eof_frames) = run_zedc_lsp(&[], b"")?;
    assert_eq!(eof_code, Some(0));
    assert!(eof_frames.is_empty());
    Ok(())
}

#[test]
fn lsp_reflow_comment_wrap_unwrap_deletion_barriers_fences_crlf_and_eof() -> TestRes {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);

    // 1. Auto-wrap when typing past maxWidth -> cursor moves to line 1.
    let r_wrap = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":1,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///w.zed"},"position":{"line":0,"character":23},"maxWidth":20,"text":"// alpha beta gamma delta\nx = 1;\n"}}"#,
        )
        .ok_or("expected wrap response")?;
    assert!(
        r_wrap.contains(r#""newText":"// alpha beta gamma\n// delta\n""#),
        "{r_wrap}"
    );
    assert!(
        r_wrap.contains(r#""end":{"line":1,"character":0}"#),
        "{r_wrap}"
    );
    assert!(
        r_wrap.contains(r#""cursor":{"line":1,"character":6}"#),
        "{r_wrap}"
    );

    // 2. Auto-unwrap on deletion + blank comment line acts as hard paragraph barrier.
    let r_bar = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":2,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///b.zed"},"position":{"line":1,"character":7},"text":"/// para one\n/// shor\n///\n/// para two\n"}}"#,
        )
        .ok_or("expected barrier response")?;
    assert!(
        r_bar.contains(r#""newText":"/// para one shor\n""#),
        "{r_bar}"
    );
    assert!(
        r_bar.contains(r#""end":{"line":2,"character":0}"#),
        "{r_bar}"
    );
    assert!(
        r_bar.contains(r#""cursor":{"line":0,"character":16}"#),
        "{r_bar}"
    );

    // 3. Fenced code, display math, heading, table, and code line all return `result: null`.
    let non_reflow = concat!(
        "/// # Heading\n",
        "/// ```zed\n",
        "///   code(1)\n",
        "/// ```\n",
        "/// $$\n",
        "///   x + y\n",
        "/// $$\n",
        "/// | a | b |\n",
        "f(x: int) -> int = x;\n",
    );
    let open_msg = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file:///nr.zed","text":{:?}}}}}}}"#,
        non_reflow
    );
    assert!(srv.handle_message(&open_msg).is_none());
    for line in [0usize, 1, 2, 3, 4, 5, 6, 7, 8] {
        let req = format!(
            r#"{{"jsonrpc":"2.0","id":{},"method":"zed/reflowComment","params":{{"textDocument":{{"uri":"file:///nr.zed"}},"position":{{"line":{line},"character":5}}}}}}"#,
            10 + line
        );
        let resp = srv.handle_message(&req).ok_or("expected null response")?;
        assert!(
            resp.contains(r#""result":null"#),
            "line {line} unexpected: {resp}"
        );
    }
    Ok(())
}

#[test]
fn lsp_reflow_comment_eof_without_newline_and_crlf() -> TestRes {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);

    // EOF with NO trailing `\n` uses `(end_line_exclusive - 1, last_line_utf16_len)`.
    let r_eof = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":30,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///e.zed"},"position":{"line":1,"character":4},"text":"// a\n// b"}}"#,
        )
        .ok_or("expected eof response")?;
    assert!(r_eof.contains(r#""newText":"// a b""#), "{r_eof}");
    assert!(
        r_eof.contains(r#""end":{"line":1,"character":4}"#),
        "{r_eof}"
    );
    assert!(
        r_eof.contains(r#""cursor":{"line":0,"character":6}"#),
        "{r_eof}"
    );

    // CRLF preserves `\r\n`, and already-canonical CRLF returns `result: null` (no loop!).
    let r_crlf = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":31,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///c.zed"},"position":{"line":1,"character":4},"text":"// a\r\n// b\r\n"}}"#,
        )
        .ok_or("expected crlf response")?;
    assert!(r_crlf.contains(r#""newText":"// a b\r\n""#), "{r_crlf}");
    let r_crlf_noop = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":32,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///c.zed"},"position":{"line":0,"character":5},"text":"// hello\r\n"}}"#,
        )
        .ok_or("expected crlf noop response")?;
    assert!(
        r_crlf_noop.contains(r#""result":null"#),
        "CRLF canonical emitted no-op edit: {r_crlf_noop}"
    );
    // CRLF file with NO trailing `\r\n` at EOF and cursor on line 1 preserves `\r\n` internally.
    let r_crlf_eof = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":33,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///ce.zed"},"position":{"line":1,"character":5},"maxWidth":20,"text":"// alpha beta gamma delta\r\n// tail"}}"#,
        )
        .ok_or("expected crlf eof wrap")?;
    assert!(
        r_crlf_eof.contains(r#""newText":"// alpha beta gamma\r\n// delta tail""#),
        "{r_crlf_eof}"
    );
    Ok(())
}

#[test]
fn round2_p0_1_trailing_space_preserved_for_live_typing_wrap_and_unwrap() -> TestRes {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);

    // 1. Pressing Spacebar on `// hello ` preserves the space in BOTH onType and reflowComment.
    let otf_sp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":1,"method":"textDocument/onTypeFormatting","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":0,"character":9},"ch":" ","text":"// hello \n"}}"#,
        )
        .ok_or("expected onType empty")?;
    assert!(otf_sp.contains(r#""result":[]"#), "{otf_sp}");
    let ref_sp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":2,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":0,"character":9},"text":"// hello \n"}}"#,
        )
        .ok_or("expected reflow null")?;
    assert!(ref_sp.contains(r#""result":null"#), "{ref_sp}");

    // 2. Unwrap preserves trailing space and is a strict fixed point on re-check.
    let unwrap_sp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":3,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":1,"character":10},"text":"// first\n// second \n"}}"#,
        )
        .ok_or("expected unwrap space")?;
    assert!(
        unwrap_sp.contains(r#""newText":"// first second \n""#),
        "{unwrap_sp}"
    );
    assert!(
        unwrap_sp.contains(r#""cursor":{"line":0,"character":16}"#),
        "{unwrap_sp}"
    );
    let unwrap_fp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":4,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":0,"character":16},"text":"// first second \n"}}"#,
        )
        .ok_or("expected unwrap fixed point")?;
    assert!(unwrap_fp.contains(r#""result":null"#), "{unwrap_fp}");

    // 3. Wrap preserves trailing space and is a strict fixed point on re-check.
    let wrap_sp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":5,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":0,"character":26},"maxWidth":20,"text":"// alpha beta gamma delta \n"}}"#,
        )
        .ok_or("expected wrap space")?;
    assert!(
        wrap_sp.contains(r#""newText":"// alpha beta gamma\n// delta \n""#),
        "{wrap_sp}"
    );
    assert!(
        wrap_sp.contains(r#""cursor":{"line":1,"character":9}"#),
        "{wrap_sp}"
    );
    let wrap_fp = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":6,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":1,"character":9},"maxWidth":20,"text":"// alpha beta gamma\n// delta \n"}}"#,
        )
        .ok_or("expected wrap fixed point")?;
    assert!(wrap_fp.contains(r#""result":null"#), "{wrap_fp}");

    // 4. Past-EOL cursor WITHOUT trailing whitespace does NOT invent a spurious space.
    let past_eol = srv
        .handle_message(
            r#"{"jsonrpc":"2.0","id":7,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///s.zed"},"position":{"line":1,"character":99},"text":"// a\n// b\n"}}"#,
        )
        .ok_or("expected past-eol unwrap")?;
    assert!(past_eol.contains(r#""newText":"// a b\n""#), "{past_eol}");
    Ok(())
}

#[test]
fn lsp_reflow_comment_utf16_astral_emoji_cursor_roundtrip() -> TestRes {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);

    // 1. Astral emoji `😀` (2 UTF-16 code units, 1 scalar) + JSON surrogate pair `\uD83D\uDE00`.
    // `"// 😀 first\n// 🚀 second\n"`: cursor after `🚀` on line 1 is UTF-16 col 5 (`// `(3)+`🚀`(2)).
    // Unwrapped line 0 is `"// 😀 first 🚀 second"`: UTF-16 col after `🚀` is 3+2+7+2 = 14!
    let req_unwrap = concat!(
        r#"{"jsonrpc":"2.0","id":1,"method":"zed/reflowComment","params":{"#,
        r#""textDocument":{"uri":"file:///u.zed"},"position":{"line":1,"character":5},"#,
        r#""text":"// \uD83D\uDE00 first\n// \uD83D\uDE80 second\n"}}"#,
    );
    let resp = srv
        .handle_message(req_unwrap)
        .ok_or("expected utf16 unwrap response")?;
    assert!(
        resp.contains(r#""cursor":{"line":0,"character":14}"#),
        "{resp}"
    );
    assert!(resp.contains("first"), "{resp}");

    // 2. Mid-surrogate UTF-16 offset (`character: 4` inside `😀`) snaps cleanly before `😀`.
    let req_mid = r#"{"jsonrpc":"2.0","id":2,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///u.zed"},"position":{"line":0,"character":4},"text":"// 😀 a\n// b\n"}}"#;
    let resp_mid = srv
        .handle_message(req_mid)
        .ok_or("expected mid-surrogate response")?;
    assert!(
        resp_mid.contains(r#""cursor":{"line":0,"character":3}"#),
        "{resp_mid}"
    );

    // 3. Astral emoji at EOF with NO trailing `\n`: end character is UTF-16 length 5 (`// `(3)+`😀`(2)).
    let req_eof = r#"{"jsonrpc":"2.0","id":3,"method":"zed/reflowComment","params":{"textDocument":{"uri":"file:///u.zed"},"position":{"line":1,"character":5},"text":"// a\n// 😀"}}"#;
    let resp_eof = srv
        .handle_message(req_eof)
        .ok_or("expected emoji eof response")?;
    assert!(
        resp_eof.contains(r#""end":{"line":1,"character":5}"#),
        "{resp_eof}"
    );
    assert!(
        resp_eof.contains(r#""cursor":{"line":0,"character":7}"#),
        "{resp_eof}"
    );

    // 4. Direct non-comment bench helper check (covers `zedc::lib.rs` entrypoint).
    assert!(!bench_lsp_non_comment_reflow_check(
        "// a\n// b\nf(x: int) -> int = x;\n",
        2,
        4,
        CANON_LINE_WIDTH
    ));
    assert!(bench_lsp_non_comment_reflow_check(
        "// a\n// b\nf(x: int) -> int = x;\n",
        1,
        4,
        CANON_LINE_WIDTH
    ));
    Ok(())
}
