//! Zed-default code fence auto-formatting and lexer-driven HTML syntax
//! highlighting (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    SyntaxMode, TokenKind, format_expr_with_mode, format_source_canonical_with_mode,
    lex_recovering, parse_expr_with_mode,
};

use super::latex_tables::push_xml_escaped;

/// Formats a Zed documentation code fence using Zed's canonical formatter,
/// falling back to expression formatting or verbatim text for partial snippets.
#[must_use]
pub fn format_zed_fence_code(code: &str, mode: SyntaxMode) -> String {
    let trimmed = code.trim();
    if trimmed.is_empty() {
        return String::new();
    }
    if let Ok(out) = format_source_canonical_with_mode(FileId(0), code, mode) {
        return out.formatted.trim_end_matches('\n').to_owned();
    }
    let mut interner = Interner::new();
    let (arena, expr_id, errors) = parse_expr_with_mode(FileId(0), trimmed, &mut interner, mode);
    if errors.is_empty() {
        return format_expr_with_mode(&arena, &interner, expr_id, mode);
    }
    code.trim_end_matches('\n').to_owned()
}

/// Highlights Zed source code into `<span class="zed-*">` HTML markup using
/// `zed_syntax::lex_recovering`, preserving comments and whitespace verbatim.
#[must_use]
pub fn highlight_zed_code(code: &str, _mode: SyntaxMode) -> String {
    let mut interner = Interner::new();
    let lexed = lex_recovering(FileId(0), code, &mut interner);
    let mut out = String::with_capacity(code.len().saturating_mul(2));
    let mut cursor = 0usize;
    for tok in &lexed.tokens {
        if matches!(tok.kind, TokenKind::Eof) {
            break;
        }
        let start = tok.span.start.as_usize().min(code.len());
        let end = tok.span.end.as_usize().min(code.len());
        if start > cursor {
            emit_gap_with_comments(&mut out, &code[cursor..start]);
        }
        if end > start {
            let slice = &code[start..end];
            if let Some(cls) = token_css_class(tok.kind, slice) {
                let _ = write!(out, "<span class=\"{cls}\">");
                push_xml_escaped(&mut out, slice);
                out.push_str("</span>");
            } else {
                push_xml_escaped(&mut out, slice);
            }
            cursor = end;
        }
    }
    if cursor < code.len() {
        emit_gap_with_comments(&mut out, &code[cursor..]);
    }
    out
}

fn token_css_class(kind: TokenKind, text: &str) -> Option<&'static str> {
    match kind {
        TokenKind::Kw(_) | TokenKind::Annot(_) => Some("zed-kw"),
        TokenKind::Atom(_) | TokenKind::WildAtom => Some("zed-atom"),
        TokenKind::StringLit => Some("zed-str"),
        TokenKind::IntLit | TokenKind::RatLit | TokenKind::FloatLit => Some("zed-num"),
        TokenKind::Ident(_) if is_type_like_ident(text) => Some("zed-ty"),
        _ => None,
    }
}

fn is_type_like_ident(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "f16"
            | "bf16"
            | "f32"
            | "f64"
            | "rat"
            | "bool"
            | "Utf8String"
            | "Byte"
            | "MainArgs"
    ) || name.chars().next().is_some_and(char::is_uppercase)
}

fn emit_gap_with_comments(out: &mut String, gap: &str) {
    let mut rest = gap;
    while !rest.is_empty() {
        let Some(pos) = rest.find("//") else {
            push_xml_escaped(out, rest);
            break;
        };
        if pos > 0 {
            push_xml_escaped(out, &rest[..pos]);
        }
        let after = &rest[pos..];
        let end = after.find('\n').unwrap_or(after.len());
        out.push_str("<span class=\"zed-cmt\">");
        push_xml_escaped(out, &after[..end]);
        out.push_str("</span>");
        rest = &after[end..];
    }
}
