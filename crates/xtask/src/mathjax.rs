//! Pure-Rust Markdown MathJax validator (`cargo run -q -p xtask -- check-mathjax`).
//!
//! Validates every inline (`$...$`), display (`$$...$$`), and fenced ` ```math `
//! expression across all Markdown documents in the repository:
//! - Balanced fenced code blocks, `$$` display blocks, and inline `$` delimiters.
//! - Balanced TeX braces (`{` / `}`), `\begin{env}` / `\end{env}`, and `\left` / `\right`.
//! - Zero raw non-ASCII Unicode characters inside TeX math spans.

use std::fs;
use std::path::{Path, PathBuf};

/// Summary returned when all Markdown files pass MathJax validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct MathjaxSummary {
    pub(crate) files_checked: usize,
    pub(crate) expressions_checked: usize,
}

fn collect_md_rec(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for entry in fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))? {
        let path = entry.map_err(|e| format!("entry: {e}"))?.path();
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if path.is_dir() && !matches!(name, ".git" | "build" | "target" | "node_modules") {
            collect_md_rec(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("md") {
            out.push(path);
        }
    }
    Ok(())
}

/// Validates a single TeX math expression for brace, environment, `\left`/`\right`, and ASCII hygiene.
pub(crate) fn validate_tex_expr(label: &str, line: usize, expr: &str) -> Result<(), String> {
    let trimmed = expr.trim();
    if trimmed.is_empty() {
        return Err(format!("{label}:{line}: empty math expression"));
    }
    if let Some(ch) = trimmed.chars().find(|c| !c.is_ascii()) {
        return Err(format!("{label}:{line}: raw non-ASCII `{ch}` in TeX math"));
    }
    let bytes = trimmed.as_bytes();
    let (mut i, mut brace_depth, mut left_depth) = (0usize, 0i32, 0i32);
    let mut env_stack: Vec<&str> = Vec::new();
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => {
                i += 1;
                if i >= bytes.len() {
                    return Err(format!("{label}:{line}: trailing backslash in TeX math"));
                }
                if !bytes[i].is_ascii_alphabetic() {
                    i += 1;
                    continue;
                }
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                    i += 1;
                }
                let cmd = &trimmed[start..i];
                match cmd {
                    "left" => left_depth += 1,
                    "right" => {
                        left_depth -= 1;
                        if left_depth < 0 {
                            return Err(format!("{label}:{line}: unmatched `\\right`"));
                        }
                    }
                    "begin" => {
                        let (env, next_i) = parse_env_arg(label, line, trimmed, i)?;
                        env_stack.push(env);
                        i = next_i;
                    }
                    "end" => {
                        let (env, next_i) = parse_env_arg(label, line, trimmed, i)?;
                        match env_stack.pop() {
                            Some(open) if open == env => i = next_i,
                            Some(o) => {
                                return Err(format!(
                                    "{label}:{line}: mismatched `\\end{{{env}}}` for `\\begin{{{o}}}`"
                                ));
                            }
                            None => {
                                return Err(format!("{label}:{line}: unmatched `\\end{{{env}}}`"));
                            }
                        }
                    }
                    _ => {}
                }
            }
            b'{' => {
                brace_depth += 1;
                i += 1;
            }
            b'}' => {
                brace_depth -= 1;
                if brace_depth < 0 {
                    return Err(format!("{label}:{line}: unmatched `}}` in TeX math"));
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    if brace_depth != 0 {
        return Err(format!("{label}:{line}: unclosed `{{` in TeX math"));
    }
    if left_depth != 0 {
        return Err(format!("{label}:{line}: unclosed `\\left` in TeX math"));
    }
    if let Some(open) = env_stack.pop() {
        return Err(format!("{label}:{line}: unclosed `\\begin{{{open}}}`"));
    }
    Ok(())
}

fn parse_env_arg<'a>(
    label: &str,
    line: usize,
    src: &'a str,
    pos: usize,
) -> Result<(&'a str, usize), String> {
    let rest = &src[pos..];
    if !rest.starts_with('{') {
        return Err(format!("{label}:{line}: expected `{{env}}`"));
    }
    let Some(close) = rest[1..].find('}') else {
        return Err(format!("{label}:{line}: unclosed `{{env}}`"));
    };
    let env = &rest[1..1 + close];
    if env.is_empty() {
        return Err(format!("{label}:{line}: empty environment name"));
    }
    Ok((env, pos + close + 2))
}

/// Validates all math expressions in a single Markdown document, returning the count checked.
pub(crate) fn validate_markdown_mathjax(label: &str, text: &str) -> Result<usize, String> {
    let (mut count, mut in_code, mut in_math_fence, mut in_display) = (0usize, false, false, false);
    let (mut fence_line, mut display_line, mut code_ticks, mut code_line) =
        (0usize, 0usize, 0usize, 0usize);
    let mut buf = String::new();
    for (idx, line) in text.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") && code_ticks == 0 {
            let lang = trimmed.trim_start_matches('`').trim();
            if in_math_fence {
                validate_tex_expr(label, fence_line, &buf)?;
                buf.clear();
                count += 1;
                in_math_fence = false;
            } else if in_code {
                in_code = false;
            } else if lang == "math" {
                in_math_fence = true;
                fence_line = ln;
                buf.clear();
            } else {
                in_code = true;
                fence_line = ln;
            }
            continue;
        }
        if in_math_fence {
            buf.push_str(line);
            buf.push('\n');
            continue;
        }
        if in_code {
            continue;
        }
        if trimmed == "$$" && code_ticks == 0 {
            if in_display {
                validate_tex_expr(label, display_line, &buf)?;
                buf.clear();
                count += 1;
                in_display = false;
            } else {
                in_display = true;
                display_line = ln;
                buf.clear();
            }
            continue;
        }
        if in_display {
            buf.push_str(line);
            buf.push('\n');
            continue;
        }
        if trimmed.is_empty() && code_ticks > 0 {
            return Err(format!(
                "{label}:{code_line}: unclosed inline backtick span"
            ));
        }
        count += scan_line_math(label, ln, line, &mut code_ticks, &mut code_line)?;
    }
    if in_code || in_math_fence {
        return Err(format!("{label}:{fence_line}: unclosed fenced code block"));
    }
    if in_display {
        return Err(format!("{label}:{display_line}: unclosed `$$` math block"));
    }
    if code_ticks > 0 {
        return Err(format!(
            "{label}:{code_line}: unclosed inline backtick span"
        ));
    }
    Ok(count)
}

fn scan_line_math(
    label: &str,
    ln: usize,
    line: &str,
    code_ticks: &mut usize,
    code_line: &mut usize,
) -> Result<usize, String> {
    let bytes = line.as_bytes();
    let (mut i, mut count) = (0usize, 0usize);
    while i < bytes.len() {
        if *code_ticks > 0 {
            if bytes[i] == b'`' {
                let run = bytes[i..].iter().take_while(|&&b| b == b'`').count();
                i += run;
                if run == *code_ticks {
                    *code_ticks = 0;
                }
            } else {
                i += 1;
            }
            continue;
        }
        match bytes[i] {
            b'`' => {
                let run = bytes[i..].iter().take_while(|&&b| b == b'`').count();
                *code_ticks = run;
                *code_line = ln;
                i += run;
            }
            b'\\' => i += 2,
            b'$' => {
                let is_double = bytes.get(i + 1) == Some(&b'$');
                let delim_len = if is_double { 2 } else { 1 };
                let start = i + delim_len;
                let end = find_closing_dollar(bytes, start, is_double)
                    .ok_or_else(|| format!("{label}:{ln}: unclosed math delimiter"))?;
                validate_tex_expr(label, ln, &line[start..end])?;
                count += 1;
                i = end + delim_len;
            }
            _ => i += 1,
        }
    }
    Ok(count)
}

fn find_closing_dollar(bytes: &[u8], start: usize, is_double: bool) -> Option<usize> {
    let mut i = start;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 2;
            continue;
        }
        if bytes[i] == b'$' {
            if is_double {
                if bytes.get(i + 1) == Some(&b'$') {
                    return Some(i);
                }
            } else if bytes.get(i + 1) != Some(&b'$') {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// Validates MathJax expressions across every Markdown document in `root`.
pub(crate) fn check_repo_mathjax(root: &Path) -> Result<MathjaxSummary, String> {
    let mut files = Vec::new();
    collect_md_rec(root, &mut files)?;
    files.sort();
    let mut expressions_checked = 0usize;
    for path in &files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let text = fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", rel))?;
        expressions_checked += validate_markdown_mathjax(&rel, &text)?;
    }
    Ok(MathjaxSummary {
        files_checked: files.len(),
        expressions_checked,
    })
}
