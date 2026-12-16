//! Lean 4 comment, string, interpolated-string (`s!"... {expr} ..."`), and char-literal
//! stripper for [`crate::lean_gate`], preserving newlines for exact 1-based line numbers.

#![forbid(unsafe_code)]

pub(crate) fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

fn step_lean_str(
    bytes: &[u8],
    i: &mut usize,
    in_str: &mut bool,
    interp: &mut Vec<usize>,
    out: &mut String,
) {
    if bytes[*i] == b'\\' && *i + 1 < bytes.len() {
        if bytes[*i + 1] == b'\n' {
            out.push('\n');
        }
        *i += 2;
    } else if !interp.is_empty() && bytes[*i] == b'{' {
        if let Some(top) = interp.last_mut() {
            *top = 1;
        }
        *in_str = false;
        out.push(' ');
        *i += 1;
    } else {
        if bytes[*i] == b'"' {
            *in_str = false;
            if interp.last() == Some(&0) {
                interp.pop();
            }
            out.push(' ');
        } else if bytes[*i] == b'\n' {
            out.push('\n');
        }
        *i += 1;
    }
}

fn try_skip_lean_raw_str(
    bytes: &[u8],
    i: usize,
    out: &mut String,
) -> Result<Option<usize>, String> {
    if bytes[i] != b'r' {
        return Ok(None);
    }
    let mut j = i + 1;
    while bytes.get(j) == Some(&b'#') {
        j += 1;
    }
    let hashes = j - (i + 1);
    if hashes == 0 || bytes.get(j) != Some(&b'"') {
        return Ok(None);
    }
    j += 1;
    while j < bytes.len() {
        if bytes[j] == b'"'
            && bytes
                .get(j + 1..j + 1 + hashes)
                .is_some_and(|s| s.iter().all(|&b| b == b'#'))
        {
            out.push(' ');
            return Ok(Some(j + 1 + hashes));
        }
        if bytes[j] == b'\n' {
            out.push('\n');
        }
        j += 1;
    }
    Err("unterminated Lean raw string literal".to_owned())
}

fn try_skip_lean_char_lit(src: &str, i: usize) -> Option<usize> {
    let b = src.as_bytes();
    if b.get(i + 1) == Some(&b'\\') {
        let mut j = i + 2;
        if b.get(j).copied().is_none_or(|c| c == b'\n') {
            return None;
        }
        j += 1;
        while j < b.len() && j <= i + 10 && b[j] != b'\'' && b[j] != b'\n' {
            j += 1;
        }
        return (b.get(j) == Some(&b'\'')).then_some(j + 1);
    }
    let ch = src.get(i + 1..)?.chars().next()?;
    if ch == '\n' || ch == '\'' {
        return None;
    }
    let end = i + 1 + ch.len_utf8();
    (b.get(end) == Some(&b'\'')).then_some(end + 1)
}

/// Strips Lean 4 `--` line comments, nested `/- ... -/` block comments, and `"..."`
/// string literals (while preserving `{...}` code inside `s!"..."` interpolated strings)
/// and preserving newlines for exact 1-based line numbers.
pub(crate) fn strip_lean_comments_and_strings(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let (mut i, mut depth, mut in_str, mut prev_ident) = (0usize, 0usize, false, false);
    let mut interp: Vec<usize> = Vec::new();
    while i < bytes.len() {
        if in_str {
            step_lean_str(bytes, &mut i, &mut in_str, &mut interp, &mut out);
            prev_ident = false;
        } else if depth > 0 {
            if bytes.get(i..i + 2) == Some(b"/-") {
                (depth, i) = (depth + 1, i + 2);
            } else if bytes.get(i..i + 2) == Some(b"-/") {
                depth -= 1;
                if depth == 0 {
                    out.push(' ');
                }
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if bytes.get(i..i + 2) == Some(b"/-") {
            (depth, prev_ident, i) = (1, false, i + 2);
        } else if bytes.get(i..i + 2) == Some(b"--") {
            prev_ident = false;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if !prev_ident
            && bytes[i] == b'\''
            && let Some(ni) = try_skip_lean_char_lit(src, i)
        {
            out.push(' ');
            (prev_ident, i) = (false, ni);
        } else if !prev_ident && matches!(bytes.get(i..i + 3), Some(b"s!\"" | b"m!\"")) {
            interp.push(0);
            (in_str, prev_ident, i) = (true, false, i + 3);
        } else if !prev_ident
            && bytes[i] == b'r'
            && let Some(ni) = try_skip_lean_raw_str(bytes, i, &mut out)?
        {
            (prev_ident, i) = (false, ni);
        } else if bytes[i] == b'"' {
            (in_str, prev_ident, i) = (true, false, i + 1);
        } else if let Some(bd) = interp.last_mut().filter(|d| **d > 0)
            && bytes[i] == b'{'
        {
            *bd += 1;
            (prev_ident, i) = (false, i + 1);
            out.push('{');
        } else if let Some(bd) = interp.last_mut().filter(|d| **d > 0)
            && bytes[i] == b'}'
        {
            *bd -= 1;
            prev_ident = false;
            if *bd == 0 {
                in_str = true;
                out.push(' ');
            } else {
                out.push('}');
            }
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap_or(' ');
            prev_ident = ch.is_ascii() && is_ident_byte(ch as u8);
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    if depth > 0 {
        return Err("unterminated nested Lean block comment `/- ... -/`".to_owned());
    }
    if in_str || !interp.is_empty() {
        return Err("unterminated Lean string literal".to_owned());
    }
    Ok(out)
}
