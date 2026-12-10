//! Zero-allocation lexer-faithful code-position identifier scanner shared by
//! prelude interface indexing and hygienic source linking (`R2-04` `prelude-load`).
//!
//! Mirrors `zed-syntax` lexical rules for `//` line comments, nested
//! `/* ... */` block comments, single-line `"..."` strings (closing at `"` or
//! `\n`), triple-quoted `"""..."""` strings, `${...}` string interpolation
//! holes, `#atom` tags, and `@annotation` names.

#[derive(Clone, Copy)]
struct InterpFrame {
    brace_depth: usize,
    triple: bool,
}

/// Visits every code-position identifier token `(ident, start, end)` in `source`
/// without heap allocation unless a `${...}` string interpolation is entered.
pub fn visit_code_ident_tokens(source: &str, mut f: impl FnMut(&str, usize, usize)) {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut interp_stack: Vec<InterpFrame> = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(next_i) = step_interp_delim(bytes, i, b, &mut interp_stack) {
            i = next_i;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i = skip_line_comment(bytes, i + 2);
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i = skip_block_comment(bytes, i + 2);
        } else if b == b'"' {
            let triple = bytes.get(i + 1) == Some(&b'"') && bytes.get(i + 2) == Some(&b'"');
            let body_start = i + if triple { 3 } else { 1 };
            i = scan_string_body(bytes, body_start, triple, &mut interp_stack);
        } else if b == b'#' || b == b'@' {
            i = skip_ident_tail(bytes, i + 1);
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i = skip_ident_tail(bytes, i + 1);
            f(&source[start..i], start, i);
        } else {
            i += 1;
        }
    }
}

fn step_interp_delim(
    bytes: &[u8],
    i: usize,
    b: u8,
    interp_stack: &mut Vec<InterpFrame>,
) -> Option<usize> {
    let top = interp_stack.last_mut()?;
    if !top.triple && b == b'\n' {
        interp_stack.pop();
        return Some(i + 1);
    }
    if b == b'{' {
        top.brace_depth += 1;
        return Some(i + 1);
    }
    if b == b'}' {
        top.brace_depth -= 1;
        let next = i + 1;
        if top.brace_depth == 0
            && let Some(done) = interp_stack.pop()
        {
            return Some(scan_string_body(bytes, next, done.triple, interp_stack));
        }
        return Some(next);
    }
    None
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
        } else if b == b'"' || b == b'\n' {
            return i + 1;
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
