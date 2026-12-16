//! Permanent `<= 92`-column visible-width gate for Markdown Zed code blocks.
//!
//! Enforces `MAX_GFM_ZED_LINE_WIDTH = 92` across both GFM-highlighted
//! `<pre><code>...</code></pre>` blocks and raw ```` ```zed ```` fenced blocks
//! (including `design/ZED_AUTHORING_PROMPT.md`) in a single zero-allocation `O(n)` pass.

#![forbid(unsafe_code)]

use crate::mathjax_gfm::fence_marker;

/// Maximum permitted visible column width for Markdown Zed code blocks on GitHub.
pub(crate) const MAX_GFM_ZED_LINE_WIDTH: usize = 92;

fn is_zed_fence(rest: &str) -> bool {
    rest.split([',', ' ', '\t']).next() == Some("zed")
}

fn strip_indent(line: &str, max_spaces: usize) -> &str {
    let spaces = line
        .bytes()
        .take(max_spaces)
        .take_while(|&b| b == b' ')
        .count();
    &line[spaces..]
}

/// Returns the visible Unicode scalar width of a GFM-highlighted HTML code line
/// after stripping `<b>`/`</b>`/`<i>`/`</i>` tags and unescaping `&lt;`, `&gt;`,
/// `&quot;`, and `&amp;`. Runs in a single zero-allocation `O(n)` pass.
#[must_use]
pub(crate) fn visible_gfm_html_width(s: &str) -> usize {
    let mut width = 0usize;
    let mut rest = s;
    while !rest.is_empty() {
        if let Some(after) = rest
            .strip_prefix("<b>")
            .or_else(|| rest.strip_prefix("</b>"))
            .or_else(|| rest.strip_prefix("<i>"))
            .or_else(|| rest.strip_prefix("</i>"))
        {
            rest = after;
        } else if let Some(after) = rest
            .strip_prefix("&lt;")
            .or_else(|| rest.strip_prefix("&gt;"))
            .or_else(|| rest.strip_prefix("&quot;"))
            .or_else(|| rest.strip_prefix("&#39;"))
            .or_else(|| rest.strip_prefix("&apos;"))
            .or_else(|| rest.strip_prefix("&amp;"))
        {
            width += 1;
            rest = after;
        } else {
            let ch = rest.chars().next().unwrap_or('\0');
            width += 1;
            rest = &rest[ch.len_utf8()..];
        }
    }
    width
}

fn check_width(label: &str, ln: usize, cols: usize) -> Result<(), String> {
    if cols > MAX_GFM_ZED_LINE_WIDTH {
        return Err(format!(
            "{label}:{ln}: Zed code block line has {cols} visible columns \
             (max {MAX_GFM_ZED_LINE_WIDTH})"
        ));
    }
    Ok(())
}

/// Validates that every line inside `<pre><code>...</code></pre>` blocks and raw
/// ```` ```zed ```` / `~~~zed` fenced blocks has at most `MAX_GFM_ZED_LINE_WIDTH`
/// visible Unicode scalar columns. Returns the number of checked code lines.
pub(crate) fn validate_markdown_zed_line_widths(label: &str, text: &str) -> Result<usize, String> {
    let mut checked = 0usize;
    let mut fence: Option<(u8, usize, bool, usize)> = None;
    let mut pre_open_line: Option<usize> = None;
    for (idx, raw_line) in text.lines().enumerate() {
        let ln = idx + 1;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if let Some((fch, flen, is_zed, base_indent)) = fence {
            if let Some((ch, len, rest)) = fence_marker(trimmed)
                && ch == fch
                && len >= flen
                && rest.is_empty()
            {
                fence = None;
            } else if is_zed {
                check_width(label, ln, strip_indent(line, base_indent).chars().count())?;
                checked += 1;
            }
        } else if pre_open_line.is_some() {
            if let Some(before) = line.trim_end().strip_suffix("</code></pre>") {
                check_width(label, ln, visible_gfm_html_width(before))?;
                pre_open_line = None;
            } else {
                check_width(label, ln, visible_gfm_html_width(line))?;
            }
            checked += 1;
        } else if let Some((ch, len, rest)) = fence_marker(trimmed) {
            fence = Some((ch, len, is_zed_fence(rest), indent));
        } else if let Some(rest) = trimmed.strip_prefix("<pre><code>") {
            if let Some(inner) = rest.trim_end().strip_suffix("</code></pre>") {
                check_width(label, ln, visible_gfm_html_width(inner))?;
            } else {
                check_width(label, ln, visible_gfm_html_width(rest))?;
                pre_open_line = Some(ln);
            }
            checked += 1;
        }
    }
    if let Some(open_ln) = pre_open_line {
        return Err(format!("{label}:{open_ln}: unclosed `<pre><code>` block"));
    }
    Ok(checked)
}
