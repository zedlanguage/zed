//! `zedc doc --test` verification of structured `ZedDoc` cross-links,
//! parameter/field sections, `{@...}` directives, and executable Zed code
//! fences (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use zed_syntax::SyntaxMode;

use super::extract::{DocItem, DocModule};
use super::links::{LinkContext, ResolvedLink, bounded_levenshtein};
use super::parse_doc::{CodeFenceSpec, DocDirective, DocEntry};
use super::{DocIssue, DocIssueKind, DocTestReport, DocWorkspace};
use crate::{
    CompileConfig, DiagFormat, DriverError, OracleConfig, OracleReport, RunConfig,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};

/// Verifies every cross-link, structured section entry, `{@...}` directive,
/// and executable Zed code fence across all modules in `ws`.
pub fn verify_doc_workspace(
    ws: &DocWorkspace,
    mode: SyntaxMode,
) -> Result<DocTestReport, DriverError> {
    let (links_checked, mut errors) = validate_workspace_links_and_sections(ws);
    let mut fences_ok = 0usize;
    let mut directives_ok = 0usize;
    let mut total_items = 0usize;
    for m in &ws.modules {
        let m_ctx = LinkContext {
            module: m,
            item: None,
        };
        check_doc_unit(
            ws,
            &m_ctx,
            "<module>",
            &m.module_doc.unclosed_directives,
            &m.module_doc.directives,
            &m.module_doc.code_fences,
            mode,
            &mut fences_ok,
            &mut directives_ok,
            &mut errors,
        );
        for item in &m.items {
            total_items += 1;
            let ctx = LinkContext {
                module: m,
                item: Some(item),
            };
            check_item_doc_unit(
                ws,
                &ctx,
                item,
                mode,
                &mut fences_ok,
                &mut directives_ok,
                &mut errors,
            );
        }
    }
    Ok(DocTestReport {
        modules: ws.modules.len(),
        items: total_items,
        fences_ok,
        directives_ok,
        links_checked,
        errors,
    })
}

fn check_item_doc_unit(
    ws: &DocWorkspace,
    ctx: &LinkContext<'_>,
    item: &DocItem,
    mode: SyntaxMode,
    fences_ok: &mut usize,
    directives_ok: &mut usize,
    errors: &mut Vec<DocIssue>,
) {
    check_doc_unit(
        ws,
        ctx,
        &item.qualified_name,
        &item.doc.unclosed_directives,
        &item.doc.directives,
        &item.doc.code_fences,
        mode,
        fences_ok,
        directives_ok,
        errors,
    );
    for law in &item.laws {
        check_doc_unit(
            ws,
            ctx,
            &format!("{}.{}", item.qualified_name, law.name),
            &law.doc.unclosed_directives,
            &law.doc.directives,
            &law.doc.code_fences,
            mode,
            fences_ok,
            directives_ok,
            errors,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies unclosed directives, checked directives, and executable code fences for one doc owner"
)]
fn check_doc_unit(
    ws: &DocWorkspace,
    ctx: &LinkContext<'_>,
    owner: &str,
    unclosed: &[String],
    directives: &[DocDirective],
    fences: &[CodeFenceSpec],
    mode: SyntaxMode,
    fences_ok: &mut usize,
    directives_ok: &mut usize,
    errors: &mut Vec<DocIssue>,
) {
    for raw in unclosed {
        errors.push(DocIssue {
            module: ctx.module.mod_path.clone(),
            item: owner.to_owned(),
            kind: DocIssueKind::DirectiveError,
            message: format!("unclosed doc directive in `{raw}`"),
            suggestion: None,
        });
    }
    for dir in directives {
        match verify_directive(ws, ctx, dir, mode) {
            Ok(()) => *directives_ok += 1,
            Err((msg, suggestion)) => errors.push(DocIssue {
                module: ctx.module.mod_path.clone(),
                item: owner.to_owned(),
                kind: DocIssueKind::DirectiveError,
                message: msg,
                suggestion,
            }),
        }
    }
    for fence in fences {
        if !fence.is_zed() || fence.is_pseudo() {
            continue;
        }
        match verify_one_fence_in_module(
            &fence.code,
            fence.is_no_run(),
            mode,
            Some(&ctx.module.source),
        ) {
            Ok(()) => *fences_ok += 1,
            Err(msg) => errors.push(DocIssue {
                module: ctx.module.mod_path.clone(),
                item: owner.to_owned(),
                kind: DocIssueKind::FenceError,
                message: msg,
                suggestion: None,
            }),
        }
    }
}

fn verify_directive(
    ws: &DocWorkspace,
    ctx: &LinkContext<'_>,
    dir: &DocDirective,
    mode: SyntaxMode,
) -> Result<(), (String, Option<String>)> {
    match dir.tag.as_str() {
        "link" | "sig" | "source" | "type" => match ws.index.resolve_link(ctx, &dir.arg) {
            ResolvedLink::Unresolved { suggestion } => Err((
                format!("unresolved doc directive `{{@{} {}}}`", dir.tag, dir.arg),
                suggestion,
            )),
            _ => Ok(()),
        },
        "eval" => {
            let src = format!("main() = {};\n", dir.arg);
            let unit = match compile_source_with_mode(
                "doc_eval.zed",
                &src,
                CompileConfig::default(),
                mode,
            ) {
                Ok(u) => u,
                Err(e) => return Err((format!("doc `{{@eval {}}}` failed: {e}", dir.arg), None)),
            };
            if unit.has_errors() {
                return Err((
                    format!("doc `{{@eval {}}}` failed type-checking", dir.arg),
                    None,
                ));
            }
            if let Err(e) = run_jit(&unit, &RunConfig::default(), None) {
                return Err((
                    format!("doc `{{@eval {}}}` failed execution: {e}", dir.arg),
                    None,
                ));
            }
            Ok(())
        }
        other => Err((format!("unknown doc directive `{{@{other}}}`"), None)),
    }
}

/// Checks and optionally executes a Zed doc fence, falling back to enclosing module scope.
pub(super) fn verify_one_fence_in_module(
    code: &str,
    no_run: bool,
    mode: SyntaxMode,
    module_source: Option<&str>,
) -> Result<(), String> {
    let expect_fail = code.contains('✗');
    let cleaned: String = code
        .lines()
        .map(|l| l.split('✗').next().unwrap_or(l))
        .collect::<Vec<_>>()
        .join("\n");
    let mut unit =
        match compile_source_with_mode("doc_fence.zed", &cleaned, CompileConfig::default(), mode) {
            Ok(u) => u,
            Err(e) => return Err(format!("doc fence compile error: {e}")),
        };
    if expect_fail {
        return if unit.has_errors() {
            Ok(())
        } else {
            Err("doc fence marked `✗` unexpectedly succeeded".to_owned())
        };
    }
    if unit.has_errors()
        && let Some(mod_src) = module_source
    {
        let scoped = build_scoped_fence_source(mod_src, &cleaned);
        if let Ok(scoped_unit) =
            compile_source_with_mode("doc_fence.zed", &scoped, CompileConfig::default(), mode)
            && !scoped_unit.has_errors()
        {
            unit = scoped_unit;
        }
    }
    if unit.has_errors() {
        return Err(format!(
            "doc fence failed checking:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        ));
    }
    if !no_run
        && unit
            .residual()
            .and_then(|r| r.residual_module.entry)
            .is_some()
        && let Err(e) = run_jit(&unit, &RunConfig::default(), None)
    {
        return Err(format!("doc fence runtime error: {e}"));
    }
    Ok(())
}

/// Prepends non-`main` declarations from `module_source` ahead of a doc fence snippet.
fn build_scoped_fence_source(module_source: &str, cleaned_fence: &str) -> String {
    let (mut prefix, mut skip, mut depth) =
        (String::with_capacity(module_source.len()), false, 0usize);
    for line in module_source.lines() {
        let trim = line.trim_start();
        let (opens, closes) = (line.matches('{').count(), line.matches('}').count());
        if !skip && trim.starts_with("main(") {
            depth = opens.saturating_sub(closes);
            skip = !(depth == 0 && trim.ends_with(';'));
            continue;
        }
        if skip {
            depth = depth.saturating_add(opens).saturating_sub(closes);
            skip = !(depth == 0 && (trim.ends_with('}') || trim.ends_with(';')));
            continue;
        }
        prefix.push_str(line);
        prefix.push('\n');
    }
    let trim_fence = cleaned_fence.trim();
    if trim_fence.contains("main(") || trim_fence.contains("->") {
        format!("{prefix}\n{trim_fence}\n")
    } else {
        format!("{prefix}\nmain() = {};\n", trim_fence.trim_end_matches(';'))
    }
}

/// Verifies an executable Zed documentation fence across the full 4-way
/// differential oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
pub fn verify_doc_fence_four_way_parity(
    tag: &str,
    code: &str,
    mode: SyntaxMode,
) -> Result<OracleReport, DriverError> {
    verify_differential_with_mode(tag, code, &OracleConfig::default(), mode)
}

/// Resolves whether a `{@eval expr}` evaluates cleanly for a single module (`doc_site::render`).
pub(super) fn eval_directive_preview(expr: &str, mode: SyntaxMode) -> Option<String> {
    let src = format!("main() = {expr};\n");
    let unit =
        compile_source_with_mode("doc_eval.zed", &src, CompileConfig::default(), mode).ok()?;
    if unit.has_errors() {
        return None;
    }
    let out = run_jit(&unit, &RunConfig::default(), None).ok()?;
    Some(out.surface)
}

/// Formats a [`DocIssue`] into a clear single-line diagnostic string with suggestion.
#[must_use]
pub fn format_doc_issue(issue: &DocIssue) -> String {
    let mut s = format!("[{}::{}] {}", issue.module, issue.item, issue.message);
    if let Some(sug) = &issue.suggestion {
        s.push_str(&format!(" (did you mean `{sug}`?)"));
    }
    s
}

/// Collects all executable Zed fences from `m` (skipping `pseudo`, `no-run`, and `✗`).
#[must_use]
pub fn collect_runnable_zed_fences(m: &DocModule) -> Vec<&str> {
    let mut out = Vec::new();
    for f in &m.module_doc.code_fences {
        if f.is_zed() && !f.is_pseudo() && !f.is_no_run() && !f.code.contains('✗') {
            out.push(f.code.as_str());
        }
    }
    for it in &m.items {
        for f in &it.doc.code_fences {
            if f.is_zed() && !f.is_pseudo() && !f.is_no_run() && !f.code.contains('✗') {
                out.push(f.code.as_str());
            }
        }
    }
    out
}

/// Validates all cross-links and `## Params` / `## Type Params` / `## Fields`
/// section entries across a [`DocWorkspace`].
#[must_use]
pub fn validate_workspace_links_and_sections(ws: &DocWorkspace) -> (usize, Vec<DocIssue>) {
    let mut checked = 0usize;
    let mut issues = Vec::new();
    for m in &ws.modules {
        let m_ctx = LinkContext {
            module: m,
            item: None,
        };
        for target in &m.module_doc.cross_links {
            checked += 1;
            if let ResolvedLink::Unresolved { suggestion } = ws.index.resolve_link(&m_ctx, target) {
                issues.push(DocIssue {
                    module: m.mod_path.clone(),
                    item: "<module>".to_owned(),
                    kind: DocIssueKind::UnresolvedLink,
                    message: format!("unresolved doc cross-link `[{target}]`"),
                    suggestion,
                });
            }
        }
        for item in &m.items {
            validate_item_links_and_sections(ws, m, item, &mut checked, &mut issues);
        }
    }
    (checked, issues)
}

fn validate_links_slice(
    ws: &DocWorkspace,
    ctx: &LinkContext<'_>,
    mod_path: &str,
    owner: &str,
    links: &[String],
    checked: &mut usize,
    issues: &mut Vec<DocIssue>,
) {
    for target in links {
        *checked += 1;
        if let ResolvedLink::Unresolved { suggestion } = ws.index.resolve_link(ctx, target) {
            issues.push(DocIssue {
                module: mod_path.to_owned(),
                item: owner.to_owned(),
                kind: DocIssueKind::UnresolvedLink,
                message: format!("unresolved doc cross-link `[{target}]`"),
                suggestion,
            });
        }
    }
}

fn validate_item_links_and_sections(
    ws: &DocWorkspace,
    m: &DocModule,
    item: &DocItem,
    checked: &mut usize,
    issues: &mut Vec<DocIssue>,
) {
    let ctx = LinkContext {
        module: m,
        item: Some(item),
    };
    validate_links_slice(
        ws,
        &ctx,
        &m.mod_path,
        &item.qualified_name,
        &item.doc.cross_links,
        checked,
        issues,
    );
    for law in &item.laws {
        let law_owner = format!("{}.{}", item.qualified_name, law.name);
        validate_links_slice(
            ws,
            &ctx,
            &m.mod_path,
            &law_owner,
            &law.doc.cross_links,
            checked,
            issues,
        );
    }
    validate_named_section(
        &m.mod_path,
        &item.qualified_name,
        "Params",
        &item.doc.sections.params,
        &item.params,
        DocIssueKind::UnknownParam,
        issues,
    );
    validate_named_section(
        &m.mod_path,
        &item.qualified_name,
        "Type Params",
        &item.doc.sections.type_params,
        &item.type_params,
        DocIssueKind::UnknownTypeParam,
        issues,
    );
    let field_names: Vec<String> = item.fields.iter().map(|f| f.name.clone()).collect();
    validate_named_section(
        &m.mod_path,
        &item.qualified_name,
        "Fields",
        &item.doc.sections.fields,
        &field_names,
        DocIssueKind::UnknownField,
        issues,
    );
}

fn validate_named_section(
    mod_path: &str,
    item_name: &str,
    sec_label: &str,
    entries: &[DocEntry],
    declared: &[String],
    kind: DocIssueKind,
    issues: &mut Vec<DocIssue>,
) {
    for e in entries {
        if !declared.iter().any(|d| d == &e.name) {
            let suggestion = closest_in_slice(&e.name, declared);
            issues.push(DocIssue {
                module: mod_path.to_owned(),
                item: item_name.to_owned(),
                kind,
                message: format!(
                    "`## {sec_label}` documents unknown entry `{}` on `{item_name}`",
                    e.name
                ),
                suggestion,
            });
        }
    }
}

fn closest_in_slice(target: &str, candidates: &[String]) -> Option<String> {
    let mut best: Option<(usize, String)> = None;
    for c in candidates {
        if let Some(d) = bounded_levenshtein(target, c, 3) {
            let take = match &best {
                None => true,
                Some((bd, bc)) => d < *bd || (d == *bd && c.as_str() < bc.as_str()),
            };
            if take {
                best = Some((d, c.clone()));
            }
        }
    }
    best.map(|(_, s)| s)
}
