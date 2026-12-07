//! Regression tests for `A17` WP-F (`P1-12`): fail-closed comment-anchor verification
//! in `zed_syntax::format::{format_source_canonical, verify_formatted_ast_equality}`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    CanonicalFormatError, TokenKind, format_source_canonical, lex_recovering,
    verify_formatted_ast_equality,
};

type TestRes = Result<(), Box<dyn Error>>;

fn is_anchor_tok(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_)
            | TokenKind::Kw(_)
            | TokenKind::Underscore
            | TokenKind::Atom(_)
            | TokenKind::WildAtom
            | TokenKind::Annot(_)
            | TokenKind::Infix(_)
            | TokenKind::IntLit
            | TokenKind::RatLit
            | TokenKind::FloatLit
            | TokenKind::StringLit
    )
}

fn scan_comments_in_gap(
    source: &str,
    gap_start: usize,
    gap_end: usize,
    anchor: u32,
    out: &mut Vec<(u32, String)>,
) {
    let bytes = source.as_bytes();
    let mut pos = gap_start;
    while pos < gap_end {
        if bytes[pos] == b'/' && pos + 1 < gap_end && bytes[pos + 1] == b'/' {
            let start = pos;
            pos += 2;
            while pos < gap_end && !matches!(bytes[pos], b'\n' | b'\r') {
                pos += 1;
            }
            out.push((anchor, source[start..pos].trim_end().to_owned()));
        } else if bytes[pos] == b'/' && pos + 1 < gap_end && bytes[pos + 1] == b'*' {
            let start = pos;
            pos += 2;
            let mut depth = 1usize;
            while pos < gap_end && depth > 0 {
                if bytes[pos] == b'/' && pos + 1 < gap_end && bytes[pos + 1] == b'*' {
                    depth += 1;
                    pos += 2;
                } else if bytes[pos] == b'*' && pos + 1 < gap_end && bytes[pos + 1] == b'/' {
                    depth -= 1;
                    pos += 2;
                } else {
                    pos += 1;
                }
            }
            out.push((anchor, source[start..pos].trim_end().to_owned()));
        } else {
            pos += 1;
        }
    }
}

fn independent_comment_anchors(source: &str) -> Vec<(u32, String)> {
    let mut interner = Interner::new();
    let lexed = lex_recovering(FileId(0), source, &mut interner);
    let mut anchor = 0u32;
    let mut prev_end = 0usize;
    let mut out = Vec::new();
    for tok in &lexed.tokens {
        if tok.kind == TokenKind::Eof {
            break;
        }
        let start = tok.span.start.as_usize();
        if start > prev_end {
            scan_comments_in_gap(source, prev_end, start, anchor, &mut out);
        }
        if is_anchor_tok(tok.kind) {
            anchor = anchor.saturating_add(1);
        }
        prev_end = tok.span.end.as_usize();
    }
    if prev_end < source.len() {
        scan_comments_in_gap(source, prev_end, source.len(), anchor, &mut out);
    }
    out
}

#[test]
fn direct_verify_rejects_relocated_and_dropped_comments() -> TestRes {
    let orig = "x: /* m/s */ int = 1;\ny = 2;\n";
    let moved = "x: int = 1;\n/* m/s */\ny = 2;\n";
    assert_ne!(
        independent_comment_anchors(orig),
        independent_comment_anchors(moved)
    );
    let err = verify_formatted_ast_equality(FileId(0), orig, moved);
    assert!(
        matches!(
            err,
            Err(CanonicalFormatError::CommentRelocated { index: 0, .. })
        ),
        "expected CommentRelocated(0), got {err:?}"
    );
    if let Err(e) = err {
        let msg = e.to_string();
        assert!(msg.contains("comment index 0"), "unexpected Display: {msg}");
    }

    let dropped = "x: int = 1;\ny = 2;\n";
    let err_drop = verify_formatted_ast_equality(FileId(0), orig, dropped);
    assert!(
        matches!(
            err_drop,
            Err(CanonicalFormatError::CommentRelocated { index: 0, .. })
        ),
        "expected CommentRelocated(0) on dropped comment, got {err_drop:?}"
    );
    Ok(())
}

#[test]
fn end_to_end_format_never_returns_ok_with_moved_comment() -> TestRes {
    let cases = [
        ("comment_in_type", "x: /* m/s */ int = 1;\ny = 2;\n"),
        (
            "comment_in_params",
            "f(a: int, /* note */ b: int) -> int = a + b;\n",
        ),
        (
            "comment_in_pattern",
            "f(x: int) -> int = match x { /* zero */ 0 -> 1, _ -> 2 };\n",
        ),
        (
            "comment_in_call_args",
            "g(a: int, b: int) -> int = a + b;\nmain() -> int = g(1, /* arg2 */ 2);\n",
        ),
    ];
    for (name, src) in cases {
        let orig_anchors = independent_comment_anchors(src);
        assert!(!orig_anchors.is_empty(), "{name}: expected comment anchor");
        match format_source_canonical(FileId(0), src) {
            Ok(out) => {
                let got_anchors = independent_comment_anchors(&out.formatted);
                assert_eq!(
                    orig_anchors, got_anchors,
                    "{name}: formatter returned Ok with relocated comment:\n{}",
                    out.formatted
                );
            }
            Err(CanonicalFormatError::CommentRelocated { .. }) => {}
            Err(other) => {
                return Err(format!("{name}: unexpected format error: {other:?}").into());
            }
        }
    }
    Ok(())
}
