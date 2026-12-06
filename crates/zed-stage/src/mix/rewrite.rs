//! Structural `$A..$Z` metavariable AST rewrite-by-example engine supporting
//! `zedc rewrite <pattern> --to <template> <file> --verify-equiv`
//! (`R7-01/mix-eval`, `design/06-01`).
//!
//! Strictly iterative (explicit stacks, zero recursion) with canonical
//! minimal-parentheses reformatting via `zed_syntax::format_module`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId};
use zed_syntax::{format_module, parse_expr, parse_module};

use crate::ast_walk::{push_expr_children, unwrap_decl_id};
use crate::mix::rewrite_match::match_expr_pattern;

const METAVAR_PREFIX: &str = "__zed_mv_";

/// Result of applying a structural AST rewrite-by-example to Zed source code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewritePlan {
    /// Canonically formatted rewritten Zed source code.
    pub rewritten_source: String,
    /// Number of non-overlapping AST expression occurrences rewritten.
    pub match_count: usize,
    /// Source spans of every matched expression in ascending byte-offset order.
    pub matched_spans: Vec<Span>,
}

/// Applies structural AST rewrite `pattern -> template` (with `$A..$Z` / `$ident`
/// metavariables) across `source` (optionally scoped to `scope_decl`), returning
/// canonically formatted Zed source code.
pub fn apply_structural_rewrite(
    source: &str,
    pattern: &str,
    template: &str,
    scope_decl: Option<&str>,
    interner: &mut Interner,
) -> Result<RewritePlan, String> {
    let (prep_pat, pat_vars) = preprocess_metavars(pattern);
    let (prep_tpl, tpl_vars) = preprocess_metavars(template);

    let (pat_arena, pat_root, pat_errs) = parse_expr(FileId(1), &prep_pat, interner);
    if !pat_errs.is_empty() {
        return Err(format!("invalid rewrite pattern `{pattern}`"));
    }
    let (tpl_arena, tpl_root, tpl_errs) = parse_expr(FileId(2), &prep_tpl, interner);
    if !tpl_errs.is_empty() {
        return Err(format!("invalid rewrite template `{template}`"));
    }
    let tpl_needs_outer_parens = needs_parens(tpl_arena.expr(tpl_root));

    let mut metavar_syms: FastHashMap<SymId, String> = FastHashMap::default();
    let mut pat_var_names: FastHashSet<String> = FastHashSet::default();
    for (synth, raw) in &pat_vars {
        metavar_syms.insert(interner.intern(synth), raw.clone());
        pat_var_names.insert(raw.clone());
    }
    for (_, raw) in &tpl_vars {
        if !pat_var_names.contains(raw) {
            return Err(format!(
                "rewrite template references unbound metavariable `{raw}`"
            ));
        }
    }

    let mod_parsed = parse_module(FileId(0), source, interner);
    if !mod_parsed.errors.is_empty() {
        return Err(format!(
            "target source failed to parse ({} error(s))",
            mod_parsed.errors.len()
        ));
    }

    let roots = collect_scope_expr_roots(
        &mod_parsed.arena,
        &mod_parsed.top_decls,
        scope_decl,
        interner,
    )?;
    let non_overlapping = find_non_overlapping_edits(
        source,
        template,
        tpl_needs_outer_parens,
        &mod_parsed.arena,
        roots,
        &pat_arena,
        pat_root,
        &metavar_syms,
        interner,
    );

    let match_count = non_overlapping.len();
    let matched_spans: Vec<Span> = non_overlapping.iter().map(|e| e.3).collect();
    let mut spliced = source.to_owned();
    for (lo, hi, rep, _) in non_overlapping.into_iter().rev() {
        spliced.replace_range(lo..hi, &rep);
    }

    let reparsed = parse_module(FileId(3), &spliced, interner);
    if !reparsed.errors.is_empty() {
        return Err("rewritten source failed to re-parse cleanly".to_owned());
    }
    let formatted = format_module(&reparsed.arena, interner, &reparsed.top_decls);
    Ok(RewritePlan {
        rewritten_source: formatted,
        match_count,
        matched_spans,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative edit collector threads source, template, target arena, roots, pattern arena, root, metavars, and interner"
)]
fn find_non_overlapping_edits(
    source: &str,
    template: &str,
    tpl_needs_outer_parens: bool,
    target_arena: &AstArena,
    roots: Vec<ExprId>,
    pat_arena: &AstArena,
    pat_root: ExprId,
    metavar_syms: &FastHashMap<SymId, String>,
    interner: &Interner,
) -> Vec<(usize, usize, String, Span)> {
    let mut edits: Vec<(usize, usize, String, Span)> = Vec::new();
    let mut work: Vec<ExprId> = roots.into_iter().rev().collect();
    while let Some(eid) = work.pop() {
        if let Some(bindings) = match_expr_pattern(
            target_arena,
            eid,
            pat_arena,
            pat_root,
            metavar_syms,
            interner,
        ) && let Some(sp) = target_arena.expr_span(eid)
        {
            let lo = sp.start.0 as usize;
            let hi = sp.end.0 as usize;
            if lo <= hi && hi <= source.len() {
                let rep = render_template(
                    template,
                    tpl_needs_outer_parens,
                    !matches!(target_arena.expr(eid), Some(Expr::Block { .. })),
                    &bindings,
                    source,
                    target_arena,
                );
                edits.push((lo, hi, rep, sp));
                continue;
            }
        }
        let mut children = Vec::new();
        push_expr_children(target_arena, eid, &mut children);
        for c in children.into_iter().rev() {
            work.push(c);
        }
    }
    edits.sort_by_key(|(lo, hi, _, _)| (*lo, *hi));
    let mut non_overlapping = Vec::new();
    let mut last_end = 0usize;
    for e in edits {
        if e.0 >= last_end {
            last_end = e.1;
            non_overlapping.push(e);
        }
    }
    non_overlapping
}

fn preprocess_metavars(src: &str) -> (String, Vec<(String, String)>) {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len() + 32);
    let mut found = Vec::new();
    let mut i = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            i = advance_str_char(src, i, &mut out, &mut in_str);
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'$' && i + 1 < bytes.len() && is_ident_start(bytes[i + 1]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_ident_cont(bytes[i]) {
                i += 1;
            }
            let raw = &src[start..i];
            let name = &src[start + 1..i];
            let synth = format!("{METAVAR_PREFIX}{name}");
            out.push_str(&synth);
            found.push((synth, raw.to_owned()));
            continue;
        }
        let ch = src[i..].chars().next().unwrap_or('\0');
        out.push(ch);
        i += ch.len_utf8();
    }
    (out, found)
}

const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

const fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn advance_str_char(src: &str, mut i: usize, out: &mut String, in_str: &mut bool) -> usize {
    let ch = src[i..].chars().next().unwrap_or('\0');
    out.push(ch);
    i += ch.len_utf8();
    if ch == '\\' && i < src.len() {
        let esc = src[i..].chars().next().unwrap_or('\0');
        out.push(esc);
        i += esc.len_utf8();
    } else if ch == '"' {
        *in_str = false;
    }
    i
}

fn collect_scope_expr_roots(
    arena: &AstArena,
    top_decls: &[DeclId],
    scope_decl: Option<&str>,
    interner: &Interner,
) -> Result<Vec<ExprId>, String> {
    let mut roots = Vec::new();
    let mut matched_scope = scope_decl.is_none();
    for &raw in top_decls {
        let did = unwrap_decl_id(arena, raw);
        let Some(decl) = arena.decl(did) else {
            continue;
        };
        let (name_opt, body_opt) = match decl {
            Decl::Function { name, body, .. } | Decl::Method { name, body, .. } => {
                (Some(*name), Some(*body))
            }
            Decl::Bind { value, .. } => (None, Some(*value)),
            _ => (None, None),
        };
        if let Some(target) = scope_decl {
            let matches = name_opt
                .and_then(|s| interner.resolve(s))
                .is_some_and(|n| n == target);
            if !matches {
                continue;
            }
            matched_scope = true;
        }
        if let Some(body) = body_opt {
            roots.push(body);
        }
    }
    if !matched_scope {
        return Err(format!(
            "scope declaration `{}` not found",
            scope_decl.unwrap_or("")
        ));
    }
    Ok(roots)
}

fn render_template(
    template: &str,
    tpl_needs_outer_parens: bool,
    allow_outer_parens: bool,
    bindings: &FastHashMap<String, ExprId>,
    source: &str,
    arena: &AstArena,
) -> String {
    let trimmed = template.trim();
    if let Some(&eid) = bindings.get(trimmed)
        && let Some(sp) = arena.expr_span(eid)
    {
        let slice = &source[sp.start.0 as usize..sp.end.0 as usize];
        return if allow_outer_parens && needs_parens(arena.expr(eid)) {
            format!("({slice})")
        } else {
            slice.to_owned()
        };
    }
    let bytes = template.as_bytes();
    let mut out = String::with_capacity(template.len() + 32);
    let mut i = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            i = advance_str_char(template, i, &mut out, &mut in_str);
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'$' && i + 1 < bytes.len() && is_ident_start(bytes[i + 1]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_ident_cont(bytes[i]) {
                i += 1;
            }
            let raw = &template[start..i];
            if let Some(&eid) = bindings.get(raw)
                && let Some(sp) = arena.expr_span(eid)
            {
                let slice = &source[sp.start.0 as usize..sp.end.0 as usize];
                if needs_parens(arena.expr(eid)) {
                    out.push('(');
                    out.push_str(slice);
                    out.push(')');
                } else {
                    out.push_str(slice);
                }
                continue;
            }
            out.push_str(raw);
            continue;
        }
        let ch = template[i..].chars().next().unwrap_or('\0');
        out.push(ch);
        i += ch.len_utf8();
    }
    if allow_outer_parens && tpl_needs_outer_parens {
        format!("({out})")
    } else {
        out
    }
}

const fn needs_parens(expr: Option<&Expr>) -> bool {
    matches!(
        expr,
        Some(
            Expr::Binary { .. }
                | Expr::Unary { .. }
                | Expr::If { .. }
                | Expr::Else { .. }
                | Expr::Range { .. }
                | Expr::Is { .. }
                | Expr::Lambda { .. }
        )
    )
}
