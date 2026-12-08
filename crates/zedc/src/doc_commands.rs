//! Documentation generator and executable fence tester (`zedc doc [--test]`,
//! honoring `@docHidden`) (`R9-04c` `A9`, `design/06-01 §1.1`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Result, bail};
use clap::Args;
use zed_driver::{
    CompileConfig, JsonWriter, RunConfig, SyntaxMode, compile_source_with_mode, run_jit,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId};

use crate::commands::read_source;

/// CLI arguments for `zedc doc`.
#[derive(Debug, Args)]
pub(crate) struct DocArgs {
    /// Path to a `.zed` source file or Markdown file.
    pub(crate) file: PathBuf,
    /// Check `{@link}`/`{@sig}`/`{@type}`/`{@eval}` directives and execute ```` ```zed ```` fences.
    #[arg(long)]
    pub(crate) test: bool,
    /// Emit deterministic JSON instead of concise plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct DocItem {
    name: String,
    kind: &'static str,
    signature: String,
    docs: Vec<String>,
}

/// Executes `zedc doc <file> [--test] [--json] [--dot-assign]`.
pub(crate) fn cmd_doc(args: DocArgs) -> Result<String> {
    let (_, source) = read_source(&args.file)?;
    let mode = if args.dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(FileId(0), &source, &mut interner, mode);
    if !parsed.errors.is_empty() {
        bail!(
            "parse failed in `{}` ({} error(s))",
            args.file.display(),
            parsed.errors.len()
        );
    }
    let items = collect_public_doc_items(&source, &parsed.arena, &parsed.top_decls, &interner);
    let mut verified_fences = 0usize;
    let mut verified_directives = 0usize;
    if args.test {
        let defined: BTreeSet<String> = items.iter().map(|i| i.name.clone()).collect();
        let (f_ok, d_ok) = verify_doc_fences_and_directives(&items, &defined, mode)?;
        verified_fences = f_ok;
        verified_directives = d_ok;
    }
    if args.json {
        return Ok(render_doc_json(
            &args.file,
            &items,
            verified_fences,
            verified_directives,
        ));
    }
    let mut out = format!(
        "doc {}: {} public item(s)",
        args.file.display(),
        items.len()
    );
    if args.test {
        let _ = write!(
            out,
            " (fences_ok={verified_fences}, directives_ok={verified_directives})"
        );
    }
    for item in &items {
        let _ = write!(out, "\n  {} {}", item.kind, item.signature);
        if let Some(first) = item.docs.first() {
            let _ = write!(out, " -- {first}");
        }
    }
    Ok(out)
}

pub(crate) fn collect_public_doc_items(
    source: &str,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Vec<DocItem> {
    let lines: Vec<&str> = source.lines().collect();
    let mut line_starts = Vec::with_capacity(lines.len() + 1);
    line_starts.push(0usize);
    for (idx, &b) in source.as_bytes().iter().enumerate() {
        if b == b'\n' {
            line_starts.push(idx + 1);
        }
    }
    let mut items = Vec::new();
    for &raw in top_decls {
        if has_doc_hidden(ast, raw, interner) {
            continue;
        }
        let id = unwrap_annotated_id(ast, raw);
        let Some((kind, name, sig)) = decl_doc_summary(source, ast, id, interner) else {
            continue;
        };
        let docs = ast
            .decl_span(raw)
            .map(|sp| extract_preceding_doc_lines(&line_starts, &lines, sp.start.as_usize()))
            .unwrap_or_default();
        items.push(DocItem {
            name,
            kind,
            signature: sig,
            docs,
        });
    }
    items
}

pub(crate) fn has_doc_hidden(ast: &AstArena, mut id: DeclId, interner: &Interner) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        for ann in annots {
            if interner.resolve(ann.name) == Some("docHidden") {
                return true;
            }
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

fn decl_doc_summary(
    source: &str,
    ast: &AstArena,
    id: DeclId,
    interner: &Interner,
) -> Option<(&'static str, String, String)> {
    let (kind, name, local) = match ast.decl(id)? {
        Decl::Function { name, local, .. } => ("fn", interner.resolve_or_empty(*name), *local),
        Decl::Method { name, local, .. } => ("method", interner.resolve_or_empty(*name), *local),
        Decl::Struct { name, local, .. } => ("struct", interner.resolve_or_empty(*name), *local),
        Decl::TypeAlias { name, local, .. } => ("type", interner.resolve_or_empty(*name), *local),
        _ => return None,
    };
    if local {
        return None;
    }
    let sp = ast.decl_span(id)?;
    let slice = source
        .get(sp.start.as_usize()..sp.end.as_usize().min(source.len()))
        .unwrap_or("");
    let header = slice.lines().next().unwrap_or(name).trim().to_owned();
    Some((kind, name.to_owned(), header))
}

fn extract_preceding_doc_lines(
    line_starts: &[usize],
    lines: &[&str],
    byte_start: usize,
) -> Vec<String> {
    let line_idx = line_starts
        .partition_point(|&pos| pos <= byte_start)
        .saturating_sub(1);
    let mut rev = Vec::new();
    let mut cur = line_idx;
    while cur > 0 {
        cur -= 1;
        let trimmed = lines.get(cur).copied().unwrap_or("").trim();
        if let Some(rest) = trimmed.strip_prefix("///") {
            rev.push(rest.trim().to_owned());
        } else if trimmed.starts_with('@') {
            continue;
        } else {
            break;
        }
    }
    rev.reverse();
    rev
}

fn verify_doc_fences_and_directives(
    items: &[DocItem],
    defined: &BTreeSet<String>,
    mode: SyntaxMode,
) -> Result<(usize, usize)> {
    let mut fences_ok = 0usize;
    let mut dirs_ok = 0usize;
    for item in items {
        for line in &item.docs {
            dirs_ok += check_inline_directives(line, defined, mode)?;
        }
        let mut in_fence = false;
        let mut no_run = false;
        let mut pseudo = false;
        let mut buf = String::new();
        for line in &item.docs {
            if !in_fence {
                if let Some(tag) = line.strip_prefix("```zed") {
                    in_fence = true;
                    no_run = tag.contains("no-run");
                    pseudo = tag.contains("pseudo");
                    buf.clear();
                }
            } else if line.starts_with("```") {
                in_fence = false;
                if !pseudo {
                    verify_one_fence(&buf, no_run, mode)?;
                    fences_ok += 1;
                }
            } else {
                buf.push_str(line);
                buf.push('\n');
            }
        }
    }
    Ok((fences_ok, dirs_ok))
}

fn check_inline_directives(
    line: &str,
    defined: &BTreeSet<String>,
    mode: SyntaxMode,
) -> Result<usize> {
    let mut count = 0usize;
    let mut rest = line;
    while let Some(pos) = rest.find("{@") {
        let after = &rest[pos + 2..];
        let Some(end) = after.find('}') else {
            bail!("unclosed doc directive in `{line}`");
        };
        let body = after[..end].trim();
        let (tag, arg) = body.split_once(' ').unwrap_or((body, ""));
        let target = arg.trim();
        match tag {
            "link" | "sig" | "source" | "type" => {
                if !defined.contains(target) {
                    bail!("unresolved doc directive `{{@{tag} {target}}}`");
                }
                count += 1;
            }
            "eval" => {
                let src = format!("main() = {target};\n");
                let unit =
                    compile_source_with_mode("doc_eval.zed", &src, CompileConfig::default(), mode)?;
                if unit.has_errors() {
                    bail!("doc `{{@eval {target}}}` failed type-checking");
                }
                let _ = run_jit(&unit, &RunConfig::default(), None)?;
                count += 1;
            }
            other => bail!("unknown doc directive `{{@{other}}}`"),
        }
        rest = &after[end + 1..];
    }
    Ok(count)
}

fn verify_one_fence(code: &str, no_run: bool, mode: SyntaxMode) -> Result<()> {
    let expect_fail = code.contains('✗');
    let cleaned: String = code
        .lines()
        .map(|l| l.split('✗').next().unwrap_or(l))
        .collect::<Vec<_>>()
        .join("\n");
    let unit = compile_source_with_mode("doc_fence.zed", &cleaned, CompileConfig::default(), mode)?;
    if expect_fail {
        if !unit.has_errors() {
            bail!("doc fence marked `✗` unexpectedly succeeded");
        }
        return Ok(());
    }
    if unit.has_errors() {
        bail!(
            "doc fence failed checking:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    if !no_run
        && unit
            .residual()
            .and_then(|r| r.residual_module.entry)
            .is_some()
    {
        let _ = run_jit(&unit, &RunConfig::default(), None)?;
    }
    Ok(())
}

fn render_doc_json(
    file: &Path,
    items: &[DocItem],
    fences_ok: usize,
    directives_ok: usize,
) -> String {
    let mut w = JsonWriter::with_capacity(512);
    w.begin_obj();
    w.field_str("schema", "zedc.doc.v1");
    w.field_str("file", &file.display().to_string());
    w.field_u64("fences_ok", fences_ok as u64);
    w.field_u64("directives_ok", directives_ok as u64);
    w.begin_field_arr("items");
    for it in items {
        w.begin_obj();
        w.field_str("name", &it.name);
        w.field_str("kind", it.kind);
        w.field_str("signature", &it.signature);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}
