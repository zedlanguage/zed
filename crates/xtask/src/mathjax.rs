//! Pure-Rust Markdown MathJax & GitHub-GFM validator (`cargo run -q -p xtask -- check-mathjax`).
//!
//! Validates every inline (`$...$`), GitHub backtick-inline (`` $`...`$ ``), display (`$$...$$`),
//! and fenced ` ```math ` expression across all Markdown documents in the repository:
//! - Balanced fenced code blocks, `$$` display blocks, `` $`...`$ ``, and inline `$` delimiters.
//! - Balanced TeX braces (`{` / `}`), `\begin{env}` / `\end{env}`, and `\left` / `\right`.
//! - Zero raw non-ASCII Unicode, `\textunderscore`, or unescaped `_` inside `\text{...}`.
//! - Zero GitHub GFM-vs-MathJax hazards (emphasis `_`/`*`, backslash unescaping in `$`/`$$`,
//!   `($...$)` paren conflicts, alphanumeric-glued `$`, table `|`, or double-escaped `<`/`>`/`&`).

use std::fs;
use std::path::{Path, PathBuf};

use crate::gfm_width::validate_markdown_zed_line_widths;
use crate::mathjax_gfm::{
    check_gfm_backtick_inline, check_gfm_dollar_display, check_gfm_plain_inline, fence_marker,
    validate_markdown_tables,
};

/// Summary returned when all Markdown files pass MathJax and GFM table validation.
#[derive(Debug)]
pub(crate) struct MathjaxSummary {
    pub(crate) files_checked: usize,
    pub(crate) expressions_checked: usize,
    pub(crate) tables_checked: usize,
}

fn io_err(e: std::io::Error) -> String {
    format!("io error: {e}")
}

fn collect_md_rec(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for entry in fs::read_dir(dir).map_err(io_err)? {
        let entry = entry.map_err(io_err)?;
        let ft = entry.file_type().map_err(io_err)?;
        let path = entry.path();
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if ft.is_dir() && !matches!(name, ".git" | "build" | "target" | "node_modules") {
            collect_md_rec(&path, out)?;
        } else if !ft.is_dir() && path.extension().and_then(|s| s.to_str()) == Some("md") {
            out.push(path);
        }
    }
    Ok(())
}

fn check_text_cmd_arg(label: &str, line: usize, src: &str, pos: usize) -> Result<usize, String> {
    let bytes = src.as_bytes();
    if bytes.get(pos) != Some(&b'{') {
        return Ok(pos);
    }
    let (mut i, mut depth) = (pos + 1, 1i32);
    while i < bytes.len() && depth > 0 {
        match bytes[i] {
            b'\\' => i += 2,
            b'{' => {
                depth += 1;
                i += 1;
            }
            b'}' => {
                depth -= 1;
                i += 1;
            }
            b'_' => {
                return Err(format!(
                    "{label}:{line}: unescaped `_` inside `\\text{{...}}` (use `\\_`)"
                ));
            }
            _ => i += 1,
        }
    }
    Ok(pos)
}

fn handle_tex_command<'a>(
    label: &str,
    line: usize,
    trimmed: &'a str,
    cmd: &str,
    pos: usize,
    left_depth: &mut i32,
    env_stack: &mut Vec<&'a str>,
) -> Result<usize, String> {
    match cmd {
        "textunderscore" => Err(format!(
            "{label}:{line}: `\\textunderscore` fails in MathJax text mode (use `\\_`)"
        )),
        "text" | "texttt" | "textrm" | "textbf" => check_text_cmd_arg(label, line, trimmed, pos),
        "left" => {
            *left_depth += 1;
            Ok(pos)
        }
        "right" => {
            *left_depth -= 1;
            if *left_depth < 0 {
                return Err(format!("{label}:{line}: unmatched `\\right`"));
            }
            Ok(pos)
        }
        "begin" => {
            let (env, next_i) = parse_env_arg(label, line, trimmed, pos)?;
            env_stack.push(env);
            Ok(next_i)
        }
        "end" => {
            let (env, next_i) = parse_env_arg(label, line, trimmed, pos)?;
            match env_stack.pop() {
                Some(open) if open == env => Ok(next_i),
                Some(o) => Err(format!(
                    "{label}:{line}: mismatched `\\end{{{env}}}` for `\\begin{{{o}}}`"
                )),
                None => Err(format!("{label}:{line}: unmatched `\\end{{{env}}}`")),
            }
        }
        _ => Ok(pos),
    }
}

/// Validates a single TeX math expression for brace, environment, `\left`/`\right`, and hygiene.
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
                i = handle_tex_command(
                    label,
                    line,
                    trimmed,
                    cmd,
                    i,
                    &mut left_depth,
                    &mut env_stack,
                )?;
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

struct MdMathState {
    count: usize,
    fence: Option<(u8, usize, bool)>,
    in_display: bool,
    fence_line: usize,
    display_line: usize,
    code_ticks: usize,
    code_line: usize,
    prev_blank: bool,
    buf: String,
}

impl MdMathState {
    fn new() -> Self {
        Self {
            count: 0,
            fence: None,
            in_display: false,
            fence_line: 0,
            display_line: 0,
            code_ticks: 0,
            code_line: 0,
            prev_blank: true,
            buf: String::new(),
        }
    }

    fn step_fence(
        &mut self,
        label: &str,
        ln: usize,
        ch: u8,
        len: usize,
        rest: &str,
    ) -> Result<bool, String> {
        if let Some((fch, flen, is_math)) = self.fence {
            if fch != ch || len < flen || !rest.is_empty() {
                return Ok(false);
            }
            if is_math {
                validate_tex_expr(label, self.fence_line, &self.buf)?;
                self.buf.clear();
                self.count += 1;
            }
            self.fence = None;
        } else {
            self.fence = Some((ch, len, rest == "math"));
            self.fence_line = ln;
            self.buf.clear();
        }
        self.prev_blank = false;
        Ok(true)
    }

    fn step_display(
        &mut self,
        label: &str,
        ln: usize,
        line: &str,
        trimmed: &str,
    ) -> Result<(), String> {
        if self.in_display {
            check_gfm_dollar_display(label, self.display_line, &self.buf)?;
            validate_tex_expr(label, self.display_line, &self.buf)?;
            self.buf.clear();
            self.count += 1;
            self.in_display = false;
        } else {
            if line.len() != trimmed.len() {
                return Err(format!(
                    "{label}:{ln}: indented `$$` breaks GitHub display math (use ```math)"
                ));
            }
            if !self.prev_blank {
                return Err(format!(
                    "{label}:{ln}: `$$` without preceding blank line breaks GitHub GFM"
                ));
            }
            self.in_display = true;
            self.display_line = ln;
            self.buf.clear();
        }
        self.prev_blank = false;
        Ok(())
    }
}

/// Validates all math expressions and GFM tables in a single Markdown document,
/// returning the number of math expressions checked.
#[cfg(test)]
pub(crate) fn validate_markdown_mathjax(label: &str, text: &str) -> Result<usize, String> {
    validate_markdown_mathjax_with_tables(label, text).map(|(exprs, _)| exprs)
}

fn step_html_pre(trimmed: &str, in_html_pre: &mut bool) -> bool {
    if !*in_html_pre && (trimmed.starts_with("<pre>") || trimmed.starts_with("<pre ")) {
        *in_html_pre = !trimmed.contains("</pre>");
        return true;
    }
    if *in_html_pre {
        *in_html_pre = !trimmed.contains("</pre>");
        return true;
    }
    false
}

fn validate_markdown_mathjax_with_tables(
    label: &str,
    text: &str,
) -> Result<(usize, usize), String> {
    let (tables, table_lines) = validate_markdown_tables(label, text)?;
    let mut st = MdMathState::new();
    let mut in_html_pre = false;
    for (idx, line) in text.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = line.trim_start();
        if st.fence.is_none()
            && !st.in_display
            && st.code_ticks == 0
            && step_html_pre(trimmed, &mut in_html_pre)
        {
            continue;
        }
        if !st.in_display
            && st.code_ticks == 0
            && let Some((ch, len, rest)) = fence_marker(trimmed)
            && st.step_fence(label, ln, ch, len, rest)?
        {
            continue;
        }
        if st.fence.is_some_and(|(_, _, is_math)| is_math) || st.in_display {
            if st.in_display && trimmed.trim_end() == "$$" && st.code_ticks == 0 {
                st.step_display(label, ln, line, trimmed)?;
            } else {
                st.buf.push_str(line);
                st.buf.push('\n');
            }
            continue;
        }
        if st.fence.is_some() {
            continue;
        }
        if trimmed.trim_end() == "$$" && st.code_ticks == 0 {
            st.step_display(label, ln, line, trimmed)?;
            continue;
        }
        if trimmed.is_empty() && st.code_ticks > 0 {
            return Err(format!(
                "{label}:{}: unclosed inline backtick span",
                st.code_line
            ));
        }
        st.count += scan_line_math(
            label,
            ln,
            line,
            trimmed.starts_with('|') || table_lines.contains(&ln),
            &mut st.code_ticks,
            &mut st.code_line,
        )?;
        st.prev_blank = trimmed.is_empty();
    }
    if st.fence.is_some() {
        return Err(format!(
            "{label}:{}: unclosed fenced code block",
            st.fence_line
        ));
    }
    if st.in_display {
        return Err(format!(
            "{label}:{}: unclosed `$$` math block",
            st.display_line
        ));
    }
    if st.code_ticks > 0 {
        return Err(format!(
            "{label}:{}: unclosed inline backtick span",
            st.code_line
        ));
    }
    Ok((st.count, tables))
}

fn scan_line_math(
    label: &str,
    ln: usize,
    line: &str,
    is_table: bool,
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
            b'$' if bytes.get(i + 1) == Some(&b'`') => {
                let start = i + 2;
                let rel = line[start..]
                    .find("`$")
                    .ok_or_else(|| format!("{label}:{ln}: unclosed backtick math delimiter"))?;
                let end = start + rel;
                let expr = &line[start..end];
                check_gfm_backtick_inline(label, ln, expr, is_table)?;
                validate_tex_expr(label, ln, expr)?;
                count += 1;
                i = end + 2;
            }
            b'$' => {
                let is_double = bytes.get(i + 1) == Some(&b'$');
                let delim_len = if is_double { 2 } else { 1 };
                let start = i + delim_len;
                let end = find_closing_dollar(bytes, start, is_double)
                    .ok_or_else(|| format!("{label}:{ln}: unclosed math delimiter"))?;
                let expr = &line[start..end];
                if is_double {
                    check_gfm_dollar_display(label, ln, expr)?;
                } else {
                    check_gfm_plain_inline(label, ln, line, i, end, is_table)?;
                }
                validate_tex_expr(label, ln, expr)?;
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

/// Validates MathJax expressions and Markdown tables across every `.md` file in `root`.
pub(crate) fn check_repo_mathjax(root: &Path) -> Result<MathjaxSummary, String> {
    let mut files = Vec::new();
    collect_md_rec(root, &mut files)?;
    files.sort();
    let (mut expressions_checked, mut tables_checked) = (0usize, 0usize);
    for path in &files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let text = fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", rel))?;
        let (exprs, tables) = validate_markdown_mathjax_with_tables(&rel, &text)?;
        validate_markdown_zed_line_widths(&rel, &text)?;
        expressions_checked += exprs;
        tables_checked += tables;
    }
    Ok(MathjaxSummary {
        files_checked: files.len(),
        expressions_checked,
        tables_checked,
    })
}
