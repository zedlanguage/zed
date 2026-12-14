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

fn has_gfm_backslash_escape(expr: &str) -> bool {
    let bytes = expr.as_bytes();
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' {
            if matches!(
                bytes[i + 1],
                b'_' | b'&' | b';' | b'{' | b'}' | b'\\' | b'|' | b'*' | b'[' | b']'
            ) {
                return true;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    false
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

fn check_gfm_plain_inline(
    label: &str,
    ln: usize,
    line: &str,
    open_idx: usize,
    close_idx: usize,
    is_table: bool,
) -> Result<(), String> {
    let expr = &line[open_idx + 1..close_idx];
    if expr.starts_with(' ') || expr.ends_with(' ') {
        return Err(format!(
            "{label}:{ln}: leading/trailing space inside plain `$...$` breaks GitHub MathJax"
        ));
    }
    let prev = line[..open_idx].chars().next_back().unwrap_or(' ');
    let next = line[close_idx + 1..].chars().next().unwrap_or(' ');
    if prev.is_alphanumeric() || next.is_alphanumeric() {
        return Err(format!(
            "{label}:{ln}: plain `$...$` glued to alphanumeric `{prev}`/`{next}` breaks GitHub"
        ));
    }
    if prev == '(' || next == ')' {
        return Err(format!(
            "{label}:{ln}: plain `$...$` inside `(...)` breaks GitHub MathJax (use backtick math)"
        ));
    }
    if expr.contains(['_', '*', '<', '>', '&', '~']) || has_gfm_backslash_escape(expr) {
        return Err(format!(
            "{label}:{ln}: GFM-sensitive punctuation/escape in plain `$...$` (use backtick math)"
        ));
    }
    if is_table && expr.contains('|') {
        return Err(format!(
            "{label}:{ln}: raw `|` inside table-row inline math splits GFM cell (use `\\vert`)"
        ));
    }
    Ok(())
}

fn check_gfm_backtick_inline(
    label: &str,
    ln: usize,
    expr: &str,
    is_table: bool,
) -> Result<(), String> {
    if expr.contains(['<', '>', '&']) {
        return Err(format!(
            "{label}:{ln}: raw `<`/`>`/`&` in backtick math double-escapes on GitHub (use `\\lt`)"
        ));
    }
    if is_table && expr.contains('|') {
        return Err(format!(
            "{label}:{ln}: raw `|` inside table-row inline math splits GFM cell (use `\\vert`)"
        ));
    }
    Ok(())
}

fn check_gfm_dollar_display(label: &str, ln: usize, expr: &str) -> Result<(), String> {
    if has_gfm_backslash_escape(expr) || expr.contains(['<', '>', '&']) {
        return Err(format!(
            "{label}:{ln}: `$$...$$` with escapes or `<`/`>`/`&` is mangled by GitHub (use ```math)"
        ));
    }
    Ok(())
}

struct MdMathState {
    count: usize,
    in_code: bool,
    in_math_fence: bool,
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
            in_code: false,
            in_math_fence: false,
            in_display: false,
            fence_line: 0,
            display_line: 0,
            code_ticks: 0,
            code_line: 0,
            prev_blank: true,
            buf: String::new(),
        }
    }

    fn step_fence(&mut self, label: &str, ln: usize, trimmed: &str) -> Result<(), String> {
        let lang = trimmed.trim_start_matches('`').trim();
        if self.in_math_fence {
            validate_tex_expr(label, self.fence_line, &self.buf)?;
            self.buf.clear();
            self.count += 1;
            self.in_math_fence = false;
        } else if self.in_code {
            self.in_code = false;
        } else if lang == "math" {
            self.in_math_fence = true;
            self.fence_line = ln;
            self.buf.clear();
        } else {
            self.in_code = true;
            self.fence_line = ln;
        }
        self.prev_blank = false;
        Ok(())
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

/// Validates all math expressions in a single Markdown document, returning the count checked.
pub(crate) fn validate_markdown_mathjax(label: &str, text: &str) -> Result<usize, String> {
    let mut st = MdMathState::new();
    for (idx, line) in text.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") && st.code_ticks == 0 {
            st.step_fence(label, ln, trimmed)?;
            continue;
        }
        if st.in_math_fence || st.in_display {
            if st.in_display && trimmed == "$$" && st.code_ticks == 0 {
                st.step_display(label, ln, line, trimmed)?;
            } else {
                st.buf.push_str(line);
                st.buf.push('\n');
            }
            continue;
        }
        if st.in_code {
            continue;
        }
        if trimmed == "$$" && st.code_ticks == 0 {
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
            trimmed.starts_with('|'),
            &mut st.code_ticks,
            &mut st.code_line,
        )?;
        st.prev_blank = trimmed.is_empty();
    }
    if st.in_code || st.in_math_fence {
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
    Ok(st.count)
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
