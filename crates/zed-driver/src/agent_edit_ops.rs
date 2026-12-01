//! Span-planning helpers for [`crate::agent_edit`] (`replace-decl`, `rename`,
//! and `add-param` with resolved call-site updates).

use std::collections::BTreeSet;

use zed_check::TypedUnit;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit, is_valid_zed_name};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, Expr, Param};

use crate::DriverError;
use crate::agent_ast_walk::collect_decl_exprs_iter;
use crate::agent_handles::{DeclEntry, resolve_handle, unwrap_annotated};
use crate::agent_query::{find_defs_by_name, resolution_matches_defs};
use crate::workspace_fs::{find_ident_offset, push_valid_edit};

pub(crate) struct EditPlanCtx<'a> {
    pub(crate) source: &'a str,
    pub(crate) arena: &'a AstArena,
    pub(crate) decls: &'a [DeclEntry],
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) interner: &'a Interner,
}

pub(crate) fn plan_replace_decl(
    decls: &[DeclEntry],
    selector: &str,
    body: &str,
    source_len: usize,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    let target = select_decl_for_edit(decls, selector)?;
    if target.span.is_synthetic() || (target.span.end.0 as usize) > source_len {
        return Err(DriverError::Runtime(format!("invalid span `{selector}`")));
    }
    let trimmed = body.trim();
    if trimmed.is_empty() {
        return Err(DriverError::Runtime(
            "replacement declaration body cannot be empty".to_owned(),
        ));
    }
    Ok(vec![(
        target.span.start.0 as usize,
        target.span.end.0 as usize,
        trimmed.to_owned(),
    )])
}

pub(crate) fn plan_rename(
    ctx: &EditPlanCtx<'_>,
    old: &str,
    new: &str,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    if !is_valid_zed_name(old) {
        return Err(DriverError::Runtime(format!("invalid source name `{old}`")));
    }
    if !is_valid_zed_name(new) {
        return Err(DriverError::Runtime(format!("invalid target name `{new}`")));
    }
    if old == new {
        return Err(DriverError::Runtime(format!(
            "rename target `{new}` matches existing name"
        )));
    }
    let targets = find_defs_by_name(ctx.resolved, ctx.interner, old, ctx.source.len());
    if targets.is_empty() {
        return Err(DriverError::Runtime(format!(
            "symbol `{old}` not found in unit"
        )));
    }
    let mut edits = Vec::new();
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();

    for info in targets
        .iter()
        .filter_map(|&def_id| ctx.resolved.def(def_id))
    {
        push_ident_edit(ctx.source, info.span, old, new, &mut edits, &mut seen);
    }
    for (eid, res) in ctx.resolved.expr_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, &targets) {
            let span = ctx.arena.expr_span(eid).unwrap_or_else(Span::synthetic);
            push_ident_edit(ctx.source, span, old, new, &mut edits, &mut seen);
        }
    }
    for (tid, res) in ctx.resolved.type_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, &targets) {
            let span = ctx.arena.type_span(tid).unwrap_or_else(Span::synthetic);
            push_ident_edit(ctx.source, span, old, new, &mut edits, &mut seen);
        }
    }
    for (pid, res) in ctx.resolved.pat_resolutions() {
        if resolution_matches_defs(res, ctx.resolved, &targets) {
            let span = ctx.arena.pat_span(pid).unwrap_or_else(Span::synthetic);
            push_ident_edit(ctx.source, span, old, new, &mut edits, &mut seen);
        }
    }
    if edits.is_empty() {
        return Err(DriverError::Runtime(format!("no occurrences of `{old}`")));
    }
    Ok(edits)
}

pub(crate) fn plan_add_param(
    ctx: &EditPlanCtx<'_>,
    func: &str,
    param_name: &str,
    param_type: &str,
    default_expr: &str,
) -> Result<Vec<(usize, usize, String)>, DriverError> {
    if !is_valid_zed_name(param_name) {
        return Err(DriverError::Runtime(format!(
            "invalid parameter name `{param_name}`"
        )));
    }
    if default_expr.trim().is_empty() {
        return Err(DriverError::Runtime(
            "default expression cannot be empty".to_owned(),
        ));
    }
    let target_decl = select_decl_for_edit(ctx.decls, func)?;
    let inner = unwrap_annotated(ctx.arena, target_decl.decl_id);
    let Some(Decl::Function { name, params, .. }) = ctx.arena.decl(inner) else {
        return Err(DriverError::Runtime(format!(
            "`{}` is not a function declaration",
            target_decl.name
        )));
    };
    if params
        .iter()
        .any(|p| ctx.interner.resolve_or_empty(p.name) == param_name)
    {
        return Err(DriverError::Runtime(format!(
            "function `{}` already has parameter `{param_name}`",
            target_decl.name
        )));
    }
    let Some(fn_def) = ctx.resolved.decl_def(inner) else {
        return Err(DriverError::Runtime(format!("unresolved `{func}`")));
    };
    let fn_name_str = ctx.interner.resolve_or_empty(*name);
    let inner_span = ctx.arena.decl_span(inner).unwrap_or(target_decl.span);
    let param_close = find_param_list_close(ctx.source, inner_span, fn_name_str, params)?;
    let param_insert = if params.is_empty() {
        format!("{param_name}: {param_type}")
    } else {
        format!(", {param_name}: {param_type}")
    };

    let mut edits = Vec::new();
    push_valid_edit(
        ctx.source,
        param_close,
        param_close,
        param_insert,
        &mut edits,
    );
    append_call_site_defaults(ctx, fn_def, default_expr, &mut edits);
    Ok(edits)
}

fn append_call_site_defaults(
    ctx: &EditPlanCtx<'_>,
    fn_def: DefId,
    default_expr: &str,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for d in ctx.decls {
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(ctx.arena, d.decl_id, &mut exprs);
        for eid in exprs {
            let Some(Expr::Call { callee, args }) = ctx.arena.expr(eid) else {
                continue;
            };
            let matches_call = ctx.typed.selected_call(eid) == Some(fn_def)
                || ctx
                    .resolved
                    .expr_resolution(*callee)
                    .is_some_and(|r| matches!(r, Resolution::Single(id) if *id == fn_def));
            if !matches_call {
                continue;
            }
            let Some(close_pos) = ctx
                .arena
                .expr_span(eid)
                .and_then(|s| find_closing_paren(ctx.source, s))
            else {
                continue;
            };
            let arg_insert = if args.is_empty() {
                default_expr.trim().to_owned()
            } else {
                format!(", {}", default_expr.trim())
            };
            push_valid_edit(ctx.source, close_pos, close_pos, arg_insert, edits);
        }
    }
}

fn select_decl_for_edit<'a>(
    decls: &'a [DeclEntry],
    selector: &str,
) -> Result<&'a DeclEntry, DriverError> {
    let trimmed = selector.trim();
    if trimmed.starts_with('#') {
        return resolve_handle(decls, trimmed);
    }
    let matches: Vec<&DeclEntry> = decls.iter().filter(|d| d.name == trimmed).collect();
    match matches.as_slice() {
        [only] => Ok(only),
        [] => Err(DriverError::Runtime(format!(
            "declaration `{trimmed}` not found"
        ))),
        many => {
            let handles: Vec<&str> = many.iter().map(|d| d.short_handle.as_str()).collect();
            Err(DriverError::Runtime(format!(
                "declaration `{trimmed}` is overloaded; specify handle: {}",
                handles.join(", ")
            )))
        }
    }
}

fn push_ident_edit(
    source: &str,
    span: Span,
    old: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    seen: &mut BTreeSet<(usize, usize)>,
) {
    let s = span.start.0 as usize;
    let e = span.end.0 as usize;
    if span.is_synthetic()
        || e > source.len()
        || s >= e
        || !source.is_char_boundary(s)
        || !source.is_char_boundary(e)
    {
        return;
    }
    let slice = &source[s..e];
    if let Some(rel) = find_ident_offset(slice, old) {
        let start = s + rel;
        let end = start + old.len();
        if seen.insert((start, end)) {
            push_valid_edit(source, start, end, new.to_owned(), edits);
        }
    }
}

fn find_param_list_close(
    source: &str,
    decl_span: Span,
    fn_name: &str,
    params: &[Param],
) -> Result<usize, DriverError> {
    let start = decl_span.start.0 as usize;
    let end = (decl_span.end.0 as usize).min(source.len());
    let Some(slice) = source.get(start..end) else {
        return Err(DriverError::Runtime(format!(
            "invalid span for `{fn_name}`"
        )));
    };
    let search_from = if let Some(last) = params.last() {
        (last.span.end.0 as usize).saturating_sub(start)
    } else {
        find_ident_offset(slice, fn_name).map_or(0, |rel| rel + fn_name.len())
    };
    let Some(tail) = slice.get(search_from..) else {
        return Err(DriverError::Runtime(format!(
            "invalid span for `{fn_name}`"
        )));
    };
    match tail.find(')') {
        Some(rel_close) => Ok(start + search_from + rel_close),
        None => Err(DriverError::Runtime(format!("missing `)` in `{fn_name}`"))),
    }
}

fn find_closing_paren(source: &str, span: Span) -> Option<usize> {
    let s = span.start.0 as usize;
    let e = (span.end.0 as usize).min(source.len());
    let slice = source.get(s..e)?;
    let rel = slice.rfind(')')?;
    Some(s + rel)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::{BytePos, FileId};
    use zed_syntax::ast::DeclId;

    #[test]
    fn edit_ops_defensive_span_guards() {
        let synthetic = DeclEntry {
            decl_id: DeclId(0),
            kind: "function",
            name: "ghost".to_owned(),
            local: false,
            span: Span::synthetic(),
            line_start: 1,
            line_end: 1,
            signature: "ghost()".to_owned(),
            doc_first_line: None,
            full_hash: String::new(),
            short_handle: "#0000".to_owned(),
            interface_fingerprint: String::new(),
        };
        assert!(plan_replace_decl(&[synthetic], "ghost", "ghost() -> int = 1;", 10).is_err());

        let mut edits = Vec::new();
        let mut seen = BTreeSet::new();
        let oob = Span::new(FileId(0), BytePos(0), BytePos(999));
        let ok = Span::new(FileId(0), BytePos(0), BytePos(5));
        push_ident_edit(
            "hello",
            Span::synthetic(),
            "hello",
            "world",
            &mut edits,
            &mut seen,
        );
        push_ident_edit("hello", oob, "hello", "world", &mut edits, &mut seen);
        push_ident_edit("hello", ok, "other", "world", &mut edits, &mut seen);
        assert!(edits.is_empty());

        let no_paren = Span::new(FileId(0), BytePos(0), BytePos(8));
        let inverted = Span::new(FileId(0), BytePos(5), BytePos(2));
        let mid_utf8 = Span::new(FileId(0), BytePos(1), BytePos(4));
        assert!(find_param_list_close("fn broken", no_paren, "broken", &[]).is_err());
        assert!(find_param_list_close("hi", Span::synthetic(), "hi", &[]).is_err());
        assert!(find_param_list_close("hi", inverted, "hi", &[]).is_err());
        assert!(find_param_list_close("é()", mid_utf8, "e", &[]).is_err());
        let bad_param = Param {
            name: zed_intern::SymId(0),
            ty: None,
            default: None,
            positional: true,
            span: Span::new(FileId(0), BytePos(0), BytePos(999)),
        };
        assert!(
            find_param_list_close(
                "f()",
                Span::new(FileId(0), BytePos(0), BytePos(3)),
                "f",
                &[bad_param]
            )
            .is_err()
        );
        assert!(find_closing_paren("fn broken", no_paren).is_none());
        assert!(find_closing_paren("hi", inverted).is_none());
    }
}
