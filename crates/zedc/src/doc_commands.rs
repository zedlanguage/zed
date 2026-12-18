//! Structured `ZedDoc` static documentation site compiler and executable
//! fence/cross-link tester (`zedc doc <path> [--out <dir>] [--test] [--json]
//! [--document-private] [--strict-links] [--dot-assign]`, honoring `@docHidden`)
//! (`R9-04c`, `design/06-01 §1.1–1.2`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{
    DocBuildReport, DocItem, DocSiteConfig, DocTestReport, DocTrustBoundary, DocWorkspace,
    JsonWriter, SyntaxMode, build_doc_site_from_workspace, extract_doc_module_source,
    extract_doc_workspace, format_doc_issue, render_module_markdown, verify_doc_workspace,
};
use zed_intern::Interner;
use zed_syntax::ast::{AstArena, Decl, DeclId};

/// CLI arguments for `zedc doc`.
#[derive(Debug, Args)]
pub(crate) struct DocArgs {
    /// Path to a `.zed` source file or workspace/package directory.
    pub(crate) file: PathBuf,
    /// Generate a self-contained static HTML documentation site in `<dir>`.
    #[arg(long)]
    pub(crate) out: Option<PathBuf>,
    /// Check `[sym]`/`[param]`/`[field]` cross-links, `{@...}` directives, and execute Zed fences.
    #[arg(long)]
    pub(crate) test: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Render Markdown documentation including Trust-Boundary Summary Boxes.
    #[arg(long)]
    pub(crate) markdown: bool,
    /// Include `local` declarations in extracted docs and generated HTML.
    #[arg(long)]
    pub(crate) document_private: bool,
    /// Fail `--out` site generation on unresolved `[sym]` cross-links or bogus section entries.
    #[arg(long)]
    pub(crate) strict_links: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

/// Executes `zedc doc <path> [--out <dir>] [--test] [--json] [--document-private] [--strict-links] [--dot-assign]`.
pub(crate) fn cmd_doc(args: DocArgs) -> Result<String> {
    doc_with_options(args, Default::default())
}
pub(crate) fn doc_with_options(
    args: DocArgs,
    options: crate::info_and_test::CacheOptions,
) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let config = DocSiteConfig {
        syntax_mode: mode,
        document_private: args.document_private,
        strict_links: args.strict_links,
    };
    let ws = extract_doc_workspace(&args.file, config)?;
    let test_report = if args.test {
        let rep = verify_cached(&ws, mode, &options.open(&args.file))?;
        if !rep.errors.is_empty() {
            let rendered = rep
                .errors
                .iter()
                .map(format_doc_issue)
                .collect::<Vec<_>>()
                .join("\n");
            bail!("doc verification failed:\n{rendered}");
        }
        Some(rep)
    } else {
        None
    };
    let build_report = match &args.out {
        Some(out_dir) => Some(build_doc_site_from_workspace(&ws, out_dir, config)?),
        None => None,
    };
    if args.markdown {
        if let [single] = ws.modules.as_slice() {
            return Ok(render_module_markdown(single));
        }
        let mut out = String::with_capacity(ws.modules.len() * 256);
        for (idx, module) in ws.modules.iter().enumerate() {
            if idx > 0 {
                out.push_str("\n---\n\n");
            }
            out.push_str(&render_module_markdown(module));
        }
        return Ok(out);
    }
    if args.json {
        return Ok(render_doc_json(
            &args.file,
            &ws,
            test_report.as_ref(),
            build_report.as_ref(),
        ));
    }
    Ok(render_doc_plain(
        &args.file,
        &ws,
        test_report.as_ref(),
        build_report.as_ref(),
        args.document_private,
    ))
}

fn render_doc_plain(
    path: &Path,
    ws: &DocWorkspace,
    test_rep: Option<&DocTestReport>,
    build_rep: Option<&DocBuildReport>,
    document_private: bool,
) -> String {
    let vis_label = if document_private {
        "item"
    } else {
        "public item"
    };
    let total = ws.total_items();
    let mut out = String::with_capacity(64 + total * 64);
    let _ = write!(out, "doc {}: {total} {vis_label}(s)", path.display());
    if ws.modules.len() > 1 {
        let _ = write!(out, " across {} module(s)", ws.modules.len());
    }
    if let Some(tr) = test_rep {
        let _ = write!(
            out,
            " (fences_ok={}, directives_ok={}, links_checked={})",
            tr.fences_ok, tr.directives_ok, tr.links_checked
        );
    }
    if let Some(br) = build_rep {
        let _ = write!(
            out,
            " -> site {} ({} file(s))",
            br.out_dir.display(),
            br.files_written.len()
        );
    }
    for m in &ws.modules {
        for item in &m.items {
            let _ = write!(out, "\n  {} {}", item.kind.as_str(), item.signature);
            if !item.doc.summary_text.is_empty() {
                let _ = write!(out, " -- {}", item.doc.summary_text);
            }
        }
    }
    out
}

fn render_doc_json(
    path: &Path,
    ws: &DocWorkspace,
    test_rep: Option<&DocTestReport>,
    build_rep: Option<&DocBuildReport>,
) -> String {
    let mut w = JsonWriter::with_capacity(256 + ws.total_items() * 192);
    w.begin_obj();
    w.field_str("schema", "zedc.doc.v1");
    let path_str = path.to_string_lossy();
    w.field_str("file", &path_str);
    w.field_u64("modules", ws.modules.len() as u64);
    w.field_u64("fences_ok", test_rep.map_or(0, |r| r.fences_ok as u64));
    w.field_u64(
        "directives_ok",
        test_rep.map_or(0, |r| r.directives_ok as u64),
    );
    w.field_u64(
        "links_checked",
        test_rep.map_or(0, |r| r.links_checked as u64),
    );
    if let Some(br) = build_rep {
        let out_dir_str = br.out_dir.to_string_lossy();
        w.field_str("out_dir", &out_dir_str);
        w.field_u64("files_written", br.files_written.len() as u64);
    }
    w.begin_field_arr("items");
    for m in &ws.modules {
        for it in &m.items {
            w.begin_obj();
            w.field_str("module", &m.mod_path);
            w.field_str("name", &it.qualified_name);
            w.field_str("kind", it.kind.as_str());
            w.field_str("signature", &it.signature);
            w.field_str("summary", &it.doc.summary_text);
            write_trust_boundary_json(&mut w, &it.trust_boundary);
            w.end_obj();
        }
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn write_trust_boundary_json(w: &mut JsonWriter, tb: &DocTrustBoundary) {
    w.begin_field_obj("trust_boundary");
    w.begin_field_arr("required_ports");
    for p in &tb.required_ports {
        w.str_val(p);
    }
    w.end_arr();
    w.begin_field_arr("foreign_boundaries");
    for f in &tb.foreign_boundaries {
        w.str_val(f);
    }
    w.end_arr();
    w.field_bool("cryptosafe", tb.cryptosafe);
    w.begin_field_arr("unhandled_failure_atoms");
    for a in &tb.unhandled_failure_atoms {
        w.str_val(a);
    }
    w.end_arr();
    w.end_obj();
}

pub(crate) fn has_doc_hidden(ast: &AstArena, mut id: DeclId, interner: &Interner) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("docHidden"))
        {
            return true;
        }
        id = *decl;
    }
    false
}

pub(crate) fn unwrap_annotated_id(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

pub(crate) fn collect_public_doc_items(
    source: &str,
    _ast: &AstArena,
    _top_decls: &[DeclId],
    _interner: &Interner,
) -> Vec<DocItem> {
    extract_doc_module_source("root", "unit", "unit.zed", source, DocSiteConfig::default())
        .map(|m| m.items)
        .unwrap_or_default()
}

fn verify_cached(
    ws: &DocWorkspace,
    mode: SyntaxMode,
    cache: &crate::info_and_test::verdict::Cache,
) -> Result<DocTestReport> {
    let mut remaining = ws.clone();
    let mut fence_hits = 0;
    let mut eval_hits = 0;
    let mut pending = Vec::new();
    let mut replay = |code: &str, hits: &mut usize| {
        if let Some(key) = doc_key(code, mode) {
            if cache.read(key).is_some() {
                *hits += 1;
                return true;
            }
            pending.push(key);
        }
        false
    };
    for module in &mut remaining.modules {
        let docs = std::iter::once(&mut module.module_doc).chain(module.items.iter_mut().flat_map(
            |item| std::iter::once(&mut item.doc).chain(item.laws.iter_mut().map(|l| &mut l.doc)),
        ));
        for doc in docs {
            doc.code_fences.retain(|f| {
                !f.is_zed()
                    || f.is_pseudo()
                    || f.is_no_run()
                    || f.code.contains('✗')
                    || !replay(&f.code, &mut fence_hits)
            });
            let mut eval_buf = String::new();
            doc.directives.retain(|dir| {
                if dir.tag != "eval" {
                    return true;
                }
                eval_buf.clear();
                eval_buf.push_str("main() = ");
                eval_buf.push_str(&dir.arg);
                eval_buf.push_str(";\n");
                !replay(&eval_buf, &mut eval_hits)
            });
        }
    }
    let mut report = verify_doc_workspace(&remaining, mode)?;
    if report.errors.is_empty() {
        for key in pending {
            cache.write(key, "pass", "pass")?;
        }
    }
    report.fences_ok += fence_hits;
    report.directives_ok += eval_hits;
    Ok(report)
}

fn doc_key(code: &str, mode: SyntaxMode) -> Option<zed_hash::Digest> {
    let unit = crate::repl::native::check("doc_fence.zed", code, mode).ok()?;
    let main = unit.interner.get("main")?;
    crate::info_and_test::verdict::UnitKeys::new(&unit, mode, zed_driver::DEFAULT_STACK_LIMIT)
        .ok()?
        .key("fence", &[main], &[])
}
