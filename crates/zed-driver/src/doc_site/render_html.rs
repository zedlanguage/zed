//! HTML5 serialization of CommonMark blocks, inlines, checked cross-links,
//! LaTeX MathML equations, and Zed-formatted/highlighted code fences
//! (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_syntax::SyntaxMode;

use super::DocWorkspace;
use super::code_fmt::{format_zed_fence_code, highlight_zed_code};
use super::latex::render_latex_to_mathml;
use super::latex_tables::push_xml_escaped;
use super::links::{LinkContext, ResolvedLink};
use super::markdown::{MdBlock, TableAlign};
use super::md_inline::MdInline;
use super::verify::eval_directive_preview;

/// Context for rendering Markdown AST nodes inside a module or item card.
#[derive(Clone, Copy)]
pub(super) struct HtmlRenderCtx<'a> {
    pub(super) ws: &'a DocWorkspace,
    pub(super) link_ctx: LinkContext<'a>,
    pub(super) mode: SyntaxMode,
}

/// Renders a slice of [`MdBlock`] nodes to HTML into `out`.
pub(super) fn render_blocks_html(out: &mut String, blocks: &[MdBlock], ctx: &HtmlRenderCtx<'_>) {
    for b in blocks {
        match b {
            MdBlock::Heading { level, text, .. } => {
                let lv = (*level).clamp(1, 6);
                let _ = write!(out, "<h{lv}>");
                render_inlines_html(out, text, ctx);
                let _ = writeln!(out, "</h{lv}>");
            }
            MdBlock::Paragraph(inlines) => {
                out.push_str("<p>");
                render_inlines_html(out, inlines, ctx);
                out.push_str("</p>\n");
            }
            MdBlock::CodeBlock { lang, flags, code } => {
                render_code_block_html(out, lang, flags, code, ctx.mode);
            }
            MdBlock::MathBlock(latex) => {
                out.push_str("<div class=\"math-block\">");
                out.push_str(&render_latex_to_mathml(latex, true));
                out.push_str("</div>\n");
            }
            MdBlock::List {
                ordered,
                start,
                items,
            } => {
                if *ordered {
                    if *start == 1 {
                        out.push_str("<ol>\n");
                    } else {
                        let _ = writeln!(out, "<ol start=\"{start}\">");
                    }
                } else {
                    out.push_str("<ul>\n");
                }
                for item in items {
                    out.push_str("<li>");
                    render_blocks_html(out, item, ctx);
                    out.push_str("</li>\n");
                }
                out.push_str(if *ordered { "</ol>\n" } else { "</ul>\n" });
            }
            MdBlock::BlockQuote(inner) => {
                out.push_str("<blockquote>\n");
                render_blocks_html(out, inner, ctx);
                out.push_str("</blockquote>\n");
            }
            MdBlock::Table {
                headers,
                alignments,
                rows,
            } => render_table_html(out, headers, alignments, rows, ctx),
            MdBlock::ThematicBreak => out.push_str("<hr/>\n"),
        }
    }
}

fn render_code_block_html(
    out: &mut String,
    lang: &str,
    flags: &[String],
    code: &str,
    mode: SyntaxMode,
) {
    let is_zed = lang.is_empty() || lang == "zed";
    let is_pseudo = flags.iter().any(|f| f == "pseudo");
    if is_zed {
        let display_code = if !is_pseudo && !code.contains('✗') {
            format_zed_fence_code(code, mode)
        } else {
            code.to_owned()
        };
        let highlighted = highlight_zed_code(&display_code, mode);
        let _ = writeln!(
            out,
            "<pre class=\"code-block lang-zed\"><code>{highlighted}</code></pre>"
        );
    } else {
        out.push_str("<pre class=\"code-block lang-");
        push_xml_escaped(out, lang);
        out.push_str("\"><code>");
        push_xml_escaped(out, code);
        out.push_str("</code></pre>\n");
    }
}

fn render_table_html(
    out: &mut String,
    headers: &[Vec<MdInline>],
    alignments: &[TableAlign],
    rows: &[Vec<Vec<MdInline>>],
    ctx: &HtmlRenderCtx<'_>,
) {
    out.push_str("<table><thead><tr>");
    for (idx, cell) in headers.iter().enumerate() {
        let align = alignments.get(idx).copied().unwrap_or(TableAlign::None);
        write_cell_open(out, "th", align);
        render_inlines_html(out, cell, ctx);
        out.push_str("</th>");
    }
    out.push_str("</tr></thead><tbody>\n");
    for row in rows {
        out.push_str("<tr>");
        for (idx, cell) in row.iter().enumerate() {
            let align = alignments.get(idx).copied().unwrap_or(TableAlign::None);
            write_cell_open(out, "td", align);
            render_inlines_html(out, cell, ctx);
            out.push_str("</td>");
        }
        out.push_str("</tr>\n");
    }
    out.push_str("</tbody></table>\n");
}

fn write_cell_open(out: &mut String, tag: &str, align: TableAlign) {
    match align {
        TableAlign::None => {
            let _ = write!(out, "<{tag}>");
        }
        TableAlign::Left => {
            let _ = write!(out, "<{tag} style=\"text-align:left\">");
        }
        TableAlign::Center => {
            let _ = write!(out, "<{tag} style=\"text-align:center\">");
        }
        TableAlign::Right => {
            let _ = write!(out, "<{tag} style=\"text-align:right\">");
        }
    }
}

/// Renders a slice of [`MdInline`] nodes to HTML into `out`.
pub(super) fn render_inlines_html(out: &mut String, inlines: &[MdInline], ctx: &HtmlRenderCtx<'_>) {
    for node in inlines {
        match node {
            MdInline::Text(s) => push_xml_escaped(out, s),
            MdInline::Code(s) => {
                out.push_str("<code>");
                push_xml_escaped(out, s);
                out.push_str("</code>");
            }
            MdInline::MathInline(latex) => out.push_str(&render_latex_to_mathml(latex, false)),
            MdInline::Emph(c) => {
                out.push_str("<em>");
                render_inlines_html(out, c, ctx);
                out.push_str("</em>");
            }
            MdInline::Strong(c) => {
                out.push_str("<strong>");
                render_inlines_html(out, c, ctx);
                out.push_str("</strong>");
            }
            MdInline::Strike(c) => {
                out.push_str("<del>");
                render_inlines_html(out, c, ctx);
                out.push_str("</del>");
            }
            MdInline::Link { label, url } => {
                let safe_url = sanitize_link_url(url);
                out.push_str("<a href=\"");
                push_xml_escaped(out, safe_url);
                out.push_str("\">");
                render_inlines_html(out, label, ctx);
                out.push_str("</a>");
            }
            MdInline::CrossLink { label, target } => {
                render_cross_link_html(out, label, target, ctx)
            }
            MdInline::Directive { tag, arg } => render_directive_html(out, tag, arg, ctx),
            MdInline::SoftBreak => out.push('\n'),
            MdInline::HardBreak => out.push_str("<br/>\n"),
        }
    }
}

fn render_cross_link_html(out: &mut String, label: &str, target: &str, ctx: &HtmlRenderCtx<'_>) {
    match ctx.ws.index.resolve_link(&ctx.link_ctx, target) {
        ResolvedLink::Param { href, .. } => emit_chip_link(out, "chip param-chip", &href, label),
        ResolvedLink::TypeParam { href, .. } => {
            emit_chip_link(out, "chip tparam-chip", &href, label);
        }
        ResolvedLink::Field { href, .. } => emit_chip_link(out, "chip field-chip", &href, label),
        ResolvedLink::Atom { .. } => {
            out.push_str("<span class=\"chip atom-pill\">");
            push_xml_escaped(out, label);
            out.push_str("</span>");
        }
        ResolvedLink::Item { href, .. } | ResolvedLink::Module { href } => {
            emit_chip_link(out, "sym-link", &href, label);
        }
        ResolvedLink::Unresolved { .. } => {
            out.push_str("<span class=\"unresolved-link\" title=\"unresolved symbol\">");
            push_xml_escaped(out, label);
            out.push_str("</span>");
        }
    }
}

fn emit_chip_link(out: &mut String, class: &str, href: &str, label: &str) {
    let _ = write!(out, "<a class=\"{class}\" href=\"");
    push_xml_escaped(out, href);
    out.push_str("\">");
    push_xml_escaped(out, label);
    out.push_str("</a>");
}

fn render_directive_html(out: &mut String, tag: &str, arg: &str, ctx: &HtmlRenderCtx<'_>) {
    match tag {
        "link" => render_cross_link_html(out, arg, arg, ctx),
        "sig" | "type" => {
            let sig = ctx
                .ws
                .index
                .lookup_signature(&ctx.link_ctx, arg)
                .unwrap_or(arg);
            let hl = highlight_zed_code(sig, ctx.mode);
            let _ = write!(out, "<code class=\"inline-sig\">{hl}</code>");
        }
        "eval" => {
            let val = eval_directive_preview(arg, ctx.mode).unwrap_or_else(|| arg.to_owned());
            out.push_str("<code class=\"inline-eval\">");
            push_xml_escaped(out, &val);
            out.push_str("</code>");
        }
        _ => {
            out.push_str("<code>");
            push_xml_escaped(out, arg);
            out.push_str("</code>");
        }
    }
}

/// Returns a safe HTML `href` value, blocking XSS schemes (`javascript:`,
/// `vbscript:`, `data:`, protocol-relative `//`, and whitespace/control obfuscations).
fn sanitize_link_url(raw: &str) -> &str {
    let trimmed = raw.trim();
    if is_safe_link_url(trimmed) {
        trimmed
    } else {
        "#"
    }
}

fn is_safe_link_url(raw: &str) -> bool {
    let cleaned: String = raw
        .chars()
        .filter(|c| !c.is_ascii_whitespace() && !c.is_control())
        .collect();
    if cleaned.is_empty() || cleaned.starts_with("//") || cleaned.contains('\\') {
        return false;
    }
    if cleaned.starts_with('#')
        || cleaned.starts_with('/')
        || cleaned.starts_with("./")
        || cleaned.starts_with("../")
    {
        return true;
    }
    let lower = cleaned.to_ascii_lowercase();
    if lower.starts_with("https://") || lower.starts_with("http://") || lower.starts_with("mailto:")
    {
        return true;
    }
    let prefix = lower.split(['/', '?', '#']).next().unwrap_or("");
    !prefix.contains(':')
}

#[cfg(test)]
#[path = "render_html_tests.rs"]
mod tests;
