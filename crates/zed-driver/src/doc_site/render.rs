//! Whole-codebase deterministic static HTML documentation site builder
//! (`zedc doc --out <dir>`) (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use zed_hash::{FastHashMap, FastHashSet};
use zed_syntax::SyntaxMode;

use super::assets::{SEARCH_JS, STYLE_CSS, build_search_index_json};
use super::code_fmt::highlight_zed_code;
use super::extract::{DocField, DocItem, DocItemKind, DocModule};
use super::latex_tables::push_xml_escaped;
use super::links::{
    LinkContext, field_anchor_id, item_anchor_id, module_href_from_root, param_anchor_id,
    safe_path_segment, tparam_anchor_id,
};
use super::parse_doc::{DocEntry, DocSections};
use super::render_html::{HtmlRenderCtx, render_blocks_html, render_inlines_html};
use super::trust_box::render_trust_boundary_html;
use super::verify::{format_doc_issue, validate_workspace_links_and_sections};
use super::{DocBuildReport, DocSiteConfig, DocWorkspace};
use crate::{DriverError, io_err};

/// Builds a complete deterministic offline HTML site from `ws` into `out_dir`.
pub fn build_doc_site_from_workspace(
    ws: &DocWorkspace,
    out_dir: &Path,
    config: DocSiteConfig,
) -> Result<DocBuildReport, DriverError> {
    let (_checked, issues) = validate_workspace_links_and_sections(ws);
    if config.strict_links && !issues.is_empty() {
        let rendered = issues
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n");
        return Err(DriverError::CompileFailed {
            error_count: issues.len(),
            rendered,
        });
    }
    let assets_dir = ensure_confined_dir(out_dir, &["assets"])?;
    let mut files_written = Vec::new();
    write_site_file(&assets_dir.join("style.css"), STYLE_CSS, &mut files_written)?;
    write_site_file(&assets_dir.join("search.js"), SEARCH_JS, &mut files_written)?;
    let search_json = build_search_index_json(ws);
    write_site_file(
        &assets_dir.join("search_index.json"),
        &search_json,
        &mut files_written,
    )?;

    let index_html = render_index_page(ws);
    write_site_file(&out_dir.join("index.html"), &index_html, &mut files_written)?;
    let mut total_items = 0usize;
    for m in &ws.modules {
        total_items += m.items.len();
        let pkg_seg = safe_path_segment(&m.pkg);
        let mod_dir = ensure_confined_dir(out_dir, &["modules", &pkg_seg])?;
        let page_path = mod_dir.join(format!("{}.html", safe_path_segment(&m.mod_path)));
        let page_html = render_module_page(ws, m, config.syntax_mode);
        write_site_file(&page_path, &page_html, &mut files_written)?;
    }

    Ok(DocBuildReport {
        out_dir: out_dir.to_path_buf(),
        modules: ws.modules.len(),
        items: total_items,
        files_written,
        link_warnings: issues,
    })
}

fn ensure_confined_dir(root: &Path, segs: &[&str]) -> Result<PathBuf, DriverError> {
    if fs::symlink_metadata(root).is_ok_and(|md| md.file_type().is_symlink()) {
        return Err(io_err("refusing symlinked doc output root"));
    }
    fs::create_dir_all(root).map_err(io_err)?;
    let mut cur = root.to_path_buf();
    for seg in segs {
        cur.push(seg);
        match fs::symlink_metadata(&cur) {
            Ok(md) if !md.file_type().is_symlink() && md.is_dir() => {}
            Ok(_) => return Err(io_err("refusing symlink or non-dir in doc output")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                fs::create_dir(&cur).map_err(io_err)?
            }
            Err(e) => return Err(io_err(e)),
        }
    }
    Ok(cur)
}

fn write_site_file(
    path: &Path,
    content: &str,
    written: &mut Vec<PathBuf>,
) -> Result<(), DriverError> {
    if fs::symlink_metadata(path).is_ok_and(|md| md.file_type().is_symlink()) {
        return Err(io_err("refusing to overwrite symlink in doc output"));
    }
    fs::write(path, content).map_err(io_err)?;
    written.push(path.to_path_buf());
    Ok(())
}

/// Renders the workspace root `index.html` page deterministically.
#[must_use]
pub(super) fn render_index_page(ws: &DocWorkspace) -> String {
    let mut pkgs: BTreeMap<&str, Vec<&DocModule>> = BTreeMap::new();
    let mut total_items = 0usize;
    for m in &ws.modules {
        total_items += m.items.len();
        pkgs.entry(m.pkg.as_str()).or_default().push(m);
    }
    let mut out = String::with_capacity(4096);
    write_page_head(&mut out, "Zed Documentation", "");
    out.push_str("<div class=\"layout\"><aside class=\"sidebar\">\n");
    write_sidebar_search(&mut out);
    write_sidebar_nav(&mut out, &pkgs, true);
    out.push_str("</aside><main class=\"content\">\n");
    let _ = writeln!(
        out,
        "<h1>Zed Documentation</h1>\n<p>{} package(s), {} module(s), {} item(s).</p>",
        pkgs.len(),
        ws.modules.len(),
        total_items
    );
    for (pkg, mods) in &pkgs {
        out.push_str("<section class=\"item-card\"><h2>Package ");
        push_xml_escaped(&mut out, pkg);
        out.push_str("</h2>\n<table class=\"doc-table\"><thead><tr><th>Module</th><th>Items</th><th>Summary</th></tr></thead><tbody>\n");
        for m in mods {
            let href = module_href_from_root(&m.pkg, &m.mod_path);
            out.push_str("<tr><td><a href=\"");
            push_xml_escaped(&mut out, &href);
            out.push_str("\">");
            push_xml_escaped(&mut out, &m.mod_path);
            let _ = write!(out, "</a></td><td>{}</td><td>", m.items.len());
            push_xml_escaped(&mut out, &m.module_doc.summary_text);
            out.push_str("</td></tr>\n");
        }
        out.push_str("</tbody></table></section>\n");
    }
    out.push_str("</main></div>\n<script src=\"assets/search.js\"></script>\n</body></html>\n");
    out
}

/// Renders a single module HTML page (`modules/<pkg>/<mod>.html`) in strictly
/// `O(module_items)` time (avoiding `O(M^2)` full-workspace sidebar duplication).
#[must_use]
pub(super) fn render_module_page(ws: &DocWorkspace, m: &DocModule, mode: SyntaxMode) -> String {
    let title = format!("{}.{} — Zed Docs", m.pkg, m.mod_path);
    let mut out = String::with_capacity(8192);
    write_page_head(&mut out, &title, "../../");
    out.push_str("<div class=\"layout\"><aside class=\"sidebar\">\n");
    out.push_str("<p><a href=\"../../index.html\">← Workspace Index</a></p>\n");
    write_sidebar_search(&mut out);
    write_module_sidebar_toc(&mut out, m);
    out.push_str("</aside><main class=\"content\">\n");
    out.push_str("<h1>Module ");
    push_xml_escaped(&mut out, &m.pkg);
    out.push('.');
    push_xml_escaped(&mut out, &m.mod_path);
    out.push_str("</h1>\n");

    let mod_ctx = HtmlRenderCtx {
        ws,
        link_ctx: LinkContext {
            module: m,
            item: None,
        },
        mode,
    };
    if !m.module_doc.summary.is_empty() {
        out.push_str("<p class=\"doc-summary\">");
        render_inlines_html(&mut out, &m.module_doc.summary, &mod_ctx);
        out.push_str("</p>\n");
    }
    render_blocks_html(&mut out, &m.module_doc.body, &mod_ctx);
    render_trust_boundary_html(&mut out, "module", &m.trust_boundary);
    render_doc_sections(&mut out, None, &m.module_doc.sections, &mod_ctx);
    render_module_items(&mut out, ws, m, mode);

    out.push_str(
        "</main></div>\n<script src=\"../../assets/search.js\"></script>\n</body></html>\n",
    );
    out
}

fn write_page_head(out: &mut String, title: &str, root_prefix: &str) {
    out.push_str("<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"/>\n");
    out.push_str(
        "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"/>\n<title>",
    );
    push_xml_escaped(out, title);
    let _ = writeln!(
        out,
        "</title>\n<link rel=\"stylesheet\" href=\"{root_prefix}assets/style.css\"/>\n</head><body data-root=\"{root_prefix}\">"
    );
}

fn write_sidebar_search(out: &mut String) {
    out.push_str("<input id=\"zed-search\" class=\"search-box\" type=\"search\" placeholder=\"Search symbols...\"/>\n");
    out.push_str("<ul id=\"zed-search-results\" class=\"search-results\"></ul>\n");
}

fn write_sidebar_nav(out: &mut String, pkgs: &BTreeMap<&str, Vec<&DocModule>>, _from_root: bool) {
    for (pkg, mods) in pkgs {
        out.push_str("<h2>");
        push_xml_escaped(out, pkg);
        out.push_str("</h2><ul>\n");
        for m in mods {
            let href = module_href_from_root(&m.pkg, &m.mod_path);
            out.push_str("<li><a href=\"");
            push_xml_escaped(out, &href);
            out.push_str("\">");
            push_xml_escaped(out, &m.mod_path);
            out.push_str("</a></li>\n");
        }
        out.push_str("</ul>\n");
    }
}

fn write_module_sidebar_toc(out: &mut String, m: &DocModule) {
    if m.items.is_empty() {
        return;
    }
    out.push_str("<h2>On This Page</h2><ul>\n");
    for it in &m.items {
        let anchor = item_anchor_id(it);
        let _ = write!(
            out,
            "<li><span class=\"badge\">{}</span><a href=\"#{anchor}\">",
            it.kind.as_str()
        );
        push_xml_escaped(out, &it.qualified_name);
        out.push_str("</a></li>\n");
    }
    out.push_str("</ul>\n");
}

fn render_module_items(out: &mut String, ws: &DocWorkspace, m: &DocModule, mode: SyntaxMode) {
    let mut struct_methods: BTreeMap<&str, Vec<&DocItem>> = BTreeMap::new();
    let struct_names: FastHashSet<&str> = m
        .items
        .iter()
        .filter(|i| i.kind == DocItemKind::Struct)
        .map(|i| i.name.as_str())
        .collect();
    for it in &m.items {
        if it.kind == DocItemKind::Method
            && let Some(r) = it.receiver.as_deref()
            && struct_names.contains(r)
        {
            struct_methods.entry(r).or_default().push(it);
        }
    }
    for (heading, kind) in [
        ("Structs", DocItemKind::Struct),
        ("Interfaces", DocItemKind::Interface),
        ("Type Aliases", DocItemKind::TypeAlias),
        ("Functions", DocItemKind::Function),
        ("Methods", DocItemKind::Method),
    ] {
        let group: Vec<&DocItem> = m
            .items
            .iter()
            .filter(|i| {
                i.kind == kind
                    && !(kind == DocItemKind::Method
                        && i.receiver
                            .as_deref()
                            .is_some_and(|r| struct_names.contains(r)))
            })
            .collect();
        if group.is_empty() {
            continue;
        }
        let _ = writeln!(out, "<h2>{heading}</h2>");
        for it in group {
            let methods = if kind == DocItemKind::Struct {
                struct_methods
                    .get(it.name.as_str())
                    .map(Vec::as_slice)
                    .unwrap_or(&[])
            } else {
                &[]
            };
            render_item_card(out, ws, m, it, methods, mode);
        }
    }
}

fn render_item_card(
    out: &mut String,
    ws: &DocWorkspace,
    m: &DocModule,
    item: &DocItem,
    methods: &[&DocItem],
    mode: SyntaxMode,
) {
    let ctx = HtmlRenderCtx {
        ws,
        link_ctx: LinkContext {
            module: m,
            item: Some(item),
        },
        mode,
    };
    let anchor = item_anchor_id(item);
    let hl_sig = highlight_zed_code(&item.signature, mode);
    let _ = writeln!(
        out,
        "<article class=\"item-card\" id=\"{anchor}\">\n<pre class=\"item-sig\"><code>{hl_sig}</code></pre>"
    );
    if !item.doc.summary.is_empty() {
        out.push_str("<p class=\"doc-summary\">");
        render_inlines_html(out, &item.doc.summary, &ctx);
        out.push_str("</p>\n");
    }
    if matches!(item.kind, DocItemKind::Function | DocItemKind::Method) {
        render_trust_boundary_html(out, &item.qualified_name, &item.trust_boundary);
    }
    render_blocks_html(out, &item.doc.body, &ctx);
    render_declared_fields_table(out, item, &item.fields, &ctx);
    render_doc_sections(out, Some(item), &item.doc.sections, &ctx);
    render_interface_laws(out, item, &ctx);
    if !methods.is_empty() {
        out.push_str("<h3>Methods</h3>\n");
        for meth in methods {
            render_item_card(out, ws, m, meth, &[], mode);
        }
    }
    out.push_str("</article>\n");
}

fn render_declared_fields_table(
    out: &mut String,
    item: &DocItem,
    fields: &[DocField],
    ctx: &HtmlRenderCtx<'_>,
) {
    if fields.is_empty() {
        return;
    }
    let field_entries: FastHashMap<&str, &DocEntry> = item
        .doc
        .sections
        .fields
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();
    out.push_str("<h4>Fields</h4>\n<table class=\"doc-table\"><thead><tr><th>Field</th><th>Type</th><th>Description</th></tr></thead><tbody>\n");
    for f in fields {
        let fid = field_anchor_id(item, &f.name);
        let ty_hl = highlight_zed_code(&f.ty, ctx.mode);
        let _ = write!(out, "<tr id=\"{fid}\"><td><span class=\"chip field-chip\">");
        push_xml_escaped(out, &f.name);
        out.push_str("</span>");
        if f.is_local {
            out.push_str(" <span class=\"badge\">local</span>");
        }
        let _ = write!(out, "</td><td><code>{ty_hl}</code>");
        if let Some(def) = &f.default {
            out.push_str(" = <code>");
            push_xml_escaped(out, def);
            out.push_str("</code>");
        }
        out.push_str("</td><td>");
        if let Some(entry) = field_entries.get(f.name.as_str()) {
            render_inlines_html(out, &entry.description, ctx);
            render_blocks_html(out, &entry.extra_blocks, ctx);
        }
        out.push_str("</td></tr>\n");
    }
    out.push_str("</tbody></table>\n");
}

fn render_interface_laws(out: &mut String, item: &DocItem, ctx: &HtmlRenderCtx<'_>) {
    if item.laws.is_empty() {
        return;
    }
    out.push_str("<h4>Interface Laws</h4>\n");
    for law in &item.laws {
        let hl = highlight_zed_code(&law.signature, ctx.mode);
        let _ = writeln!(out, "<pre class=\"item-sig\"><code>{hl}</code></pre>");
        if !law.doc.summary.is_empty() {
            out.push_str("<p>");
            render_inlines_html(out, &law.doc.summary, ctx);
            out.push_str("</p>\n");
        }
        render_blocks_html(out, &law.doc.body, ctx);
    }
}

fn render_doc_sections(
    out: &mut String,
    item: Option<&DocItem>,
    sec: &DocSections,
    ctx: &HtmlRenderCtx<'_>,
) {
    render_entry_table(
        out,
        "Type Parameters",
        &sec.type_params,
        item,
        EntryStyle::TypeParam,
        ctx,
    );
    render_entry_table(out, "Parameters", &sec.params, item, EntryStyle::Param, ctx);
    if item.is_none_or(|i| i.fields.is_empty()) {
        render_entry_table(out, "Fields", &sec.fields, item, EntryStyle::Field, ctx);
    }
    render_entry_table(out, "Variants", &sec.variants, item, EntryStyle::Plain, ctx);
    render_block_section(out, "Returns", &sec.returns, ctx);
    render_entry_table(
        out,
        "Failure Atoms",
        &sec.fails,
        item,
        EntryStyle::Atom,
        ctx,
    );
    render_block_section(out, "Invariants", &sec.invariants, ctx);
    render_block_section(out, "Laws", &sec.laws, ctx);
    render_block_section(out, "Examples", &sec.examples, ctx);
    render_block_section(out, "Notes", &sec.notes, ctx);
}

#[derive(Clone, Copy)]
enum EntryStyle {
    Param,
    TypeParam,
    Field,
    Atom,
    Plain,
}

fn render_entry_table(
    out: &mut String,
    title: &str,
    entries: &[DocEntry],
    item: Option<&DocItem>,
    style: EntryStyle,
    ctx: &HtmlRenderCtx<'_>,
) {
    if entries.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "<h4>{title}</h4>\n<table class=\"doc-table\"><thead><tr><th>Name</th><th>Description</th></tr></thead><tbody>"
    );
    for e in entries {
        let row_id = item.and_then(|it| match style {
            EntryStyle::Param => Some(param_anchor_id(it, &e.name)),
            EntryStyle::TypeParam => Some(tparam_anchor_id(it, &e.name)),
            EntryStyle::Field => Some(field_anchor_id(it, &e.name)),
            EntryStyle::Atom | EntryStyle::Plain => None,
        });
        let chip = match style {
            EntryStyle::Param => "chip param-chip",
            EntryStyle::TypeParam => "chip tparam-chip",
            EntryStyle::Field => "chip field-chip",
            EntryStyle::Atom => "chip atom-pill",
            EntryStyle::Plain => "chip",
        };
        if let Some(id) = row_id {
            let _ = write!(out, "<tr id=\"{id}\">");
        } else {
            out.push_str("<tr>");
        }
        let _ = write!(out, "<td><span class=\"{chip}\">");
        push_xml_escaped(out, &e.name);
        out.push_str("</span></td><td>");
        render_inlines_html(out, &e.description, ctx);
        render_blocks_html(out, &e.extra_blocks, ctx);
        out.push_str("</td></tr>\n");
    }
    out.push_str("</tbody></table>\n");
}

fn render_block_section(
    out: &mut String,
    title: &str,
    blocks: &[super::markdown::MdBlock],
    ctx: &HtmlRenderCtx<'_>,
) {
    if blocks.is_empty() {
        return;
    }
    let _ = writeln!(out, "<h4>{title}</h4>");
    render_blocks_html(out, blocks, ctx);
}
