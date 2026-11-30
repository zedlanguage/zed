//! Zero-allocation lexer-faithful identifier scanner and declaration rewriter
//! for the embedded standard Zed prelude (`R2-04` `prelude-load`).
//!
//! Mirrors `zed-syntax`'s lexical rules for `//` line comments, nested
//! `/* ... */` block comments, single-line `"..."` strings (closing at `"` or
//! `\n`), triple-quoted `"""..."""` strings, `${...}` string interpolation
//! holes, `#atom` tags, and `@annotation` names so prelude detection and
//! hygienic rewriting never drift from the parser.

use std::collections::BTreeSet;

use zed_resolve::EMBEDDED_PRELUDE_EXPORT_NAMES;
use zed_span::Span;

use crate::prelude::PRELUDE_MANGLE_PREFIX;

/// Fast-path zero-allocation `O(|source| log |exports|)` scan checking whether
/// `source` contains any identifier that could reference an embedded prelude export.
#[must_use]
pub fn might_reference_embedded_prelude(source: &str) -> bool {
    let mut found = false;
    visit_ident_tokens(source, |ident, _, _| {
        if found {
            return;
        }
        let lookup = ident.strip_prefix(PRELUDE_MANGLE_PREFIX).unwrap_or(ident);
        if EMBEDDED_PRELUDE_EXPORT_NAMES.binary_search(&lookup).is_ok() {
            found = true;
        }
    });
    found
}

pub(crate) fn slice_span(source: &str, span: Span) -> &str {
    let s = span.start.as_usize();
    let e = span.end.as_usize();
    source.get(s..e).unwrap_or("")
}

pub(crate) fn rewrite_prelude_decl(raw: &str, mangled_names: &BTreeSet<String>) -> String {
    let trimmed = raw.trim_start();
    let stripped = trimmed.strip_prefix("local ").unwrap_or(trimmed);
    if mangled_names.is_empty() {
        return stripped.to_owned();
    }
    let mut out = String::with_capacity(stripped.len() + 32);
    let mut cursor = 0usize;
    visit_ident_tokens(stripped, |tok, start, end| {
        if mangled_names.contains(tok) {
            out.push_str(&stripped[cursor..start]);
            out.push_str(PRELUDE_MANGLE_PREFIX);
            out.push_str(tok);
            cursor = end;
        }
    });
    out.push_str(&stripped[cursor..]);
    out
}

#[derive(Clone, Copy)]
struct InterpFrame {
    brace_depth: usize,
    triple: bool,
}

/// Visits every code-position identifier token `(ident, start, end)` in `source`
/// without heap allocation unless a `${...}` string interpolation is encountered.
pub(crate) fn visit_ident_tokens(source: &str, mut f: impl FnMut(&str, usize, usize)) {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut interp_stack: Vec<InterpFrame> = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(top) = interp_stack.last_mut() {
            if !top.triple && b == b'\n' {
                interp_stack.pop();
                i += 1;
                continue;
            }
            if b == b'{' {
                top.brace_depth += 1;
                i += 1;
                continue;
            }
            if b == b'}' {
                top.brace_depth -= 1;
                i += 1;
                if top.brace_depth == 0 {
                    let frame = interp_stack.pop();
                    if let Some(f_done) = frame {
                        i = scan_string_body(bytes, i, f_done.triple, &mut interp_stack);
                    }
                }
                continue;
            }
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i = skip_line_comment(bytes, i + 2);
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i = skip_block_comment(bytes, i + 2);
            continue;
        }
        if b == b'"' {
            let triple = bytes.get(i + 1) == Some(&b'"') && bytes.get(i + 2) == Some(&b'"');
            i = scan_string_body(
                bytes,
                i + if triple { 3 } else { 1 },
                triple,
                &mut interp_stack,
            );
            continue;
        }
        if b == b'#' || b == b'@' {
            i = skip_ident_tail(bytes, i + 1);
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i = skip_ident_tail(bytes, i + 1);
            f(&source[start..i], start, i);
            continue;
        }
        i += 1;
    }
}

fn skip_line_comment(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

fn skip_block_comment(bytes: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    while i < bytes.len() && depth > 0 {
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            depth += 1;
            i += 2;
        } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn scan_string_body(
    bytes: &[u8],
    mut i: usize,
    triple: bool,
    interp_stack: &mut Vec<InterpFrame>,
) -> usize {
    while i < bytes.len() {
        let b = bytes[i];
        if triple {
            if b == b'"' && bytes.get(i + 1) == Some(&b'"') && bytes.get(i + 2) == Some(&b'"') {
                return i + 3;
            }
        } else {
            if b == b'"' {
                return i + 1;
            }
            if b == b'\n' {
                return i + 1;
            }
        }
        if b == b'\\' && i + 1 < bytes.len() {
            i += 2;
        } else if b == b'$' && bytes.get(i + 1) == Some(&b'{') {
            interp_stack.push(InterpFrame {
                brace_depth: 1,
                triple,
            });
            return i + 2;
        } else {
            i += 1;
        }
    }
    i
}

fn skip_ident_tail(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    i
}
