//! Span-planning helpers for `--add-param` on functions and methods, updating
//! direct calls, UFCS method calls, and zero-argument UFCS field calls.

use zed_resolve::{DefId, Resolution, is_valid_zed_name};
use zed_span::{BytePos, Span};
use zed_syntax::ast::{Decl, Expr, Param};

use crate::DriverError;
use crate::agent_ast_walk::collect_decl_exprs_iter;
use crate::agent_edit_ops::{
    EditPlanCtx, SelectedCallState, find_method_def_ident_span, select_decl_for_edit,
};
use crate::agent_handles::unwrap_annotated;
use crate::workspace_fs::{find_ident_offset, push_valid_edit};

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
    let (fn_name_sym, params, is_method) = match ctx.arena.decl(inner) {
        Some(Decl::Function { name, params, .. }) => (*name, params.as_slice(), false),
        Some(Decl::Method { name, params, .. }) => (*name, params.as_slice(), true),
        _ => {
            return Err(DriverError::Runtime(format!(
                "`{}` is not a function or method declaration",
                target_decl.name
            )));
        }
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
    let fn_name_str = ctx.interner.resolve_or_empty(fn_name_sym);
    let inner_span = ctx.arena.decl_span(inner).unwrap_or(target_decl.span);
    let (insert_pos, param_insert) = plan_param_insert(
        ctx.source,
        inner_span,
        fn_name_str,
        params,
        is_method,
        param_name,
        param_type,
    )?;

    let mut edits = Vec::new();
    push_valid_edit(ctx.source, insert_pos, insert_pos, param_insert, &mut edits);
    append_call_site_defaults(ctx, fn_def, default_expr, &mut edits)?;
    Ok(edits)
}

fn plan_param_insert(
    source: &str,
    decl_span: Span,
    fn_name: &str,
    params: &[Param],
    is_method: bool,
    param_name: &str,
    param_type: &str,
) -> Result<(usize, String), DriverError> {
    if is_method
        && params.is_empty()
        && let Some((name_s, name_e)) = find_method_def_ident_span(source, decl_span, fn_name)
    {
        let after = source
            .get(name_e..decl_span.end.as_usize().min(source.len()))
            .unwrap_or("");
        if !after.trim_start().starts_with('(') {
            return Ok((name_e, format!("({param_name}: {param_type})")));
        }
        let close = find_param_list_close(
            source,
            Span::new(decl_span.file, BytePos(name_s as u32), decl_span.end),
            fn_name,
            params,
        )?;
        return Ok((close, format!("{param_name}: {param_type}")));
    }
    let close = find_param_list_close(source, decl_span, fn_name, params)?;
    let insert = if params.is_empty() {
        format!("{param_name}: {param_type}")
    } else {
        format!(", {param_name}: {param_type}")
    };
    Ok((close, insert))
}

fn append_call_site_defaults(
    ctx: &EditPlanCtx<'_>,
    fn_def: DefId,
    default_expr: &str,
    edits: &mut Vec<(usize, usize, String)>,
) -> Result<(), DriverError> {
    let trimmed_def = default_expr.trim();
    for d in ctx.decls {
        let mut exprs = Vec::new();
        collect_decl_exprs_iter(ctx.arena, d.decl_id, &mut exprs);
        for eid in exprs {
            match ctx.arena.expr(eid) {
                Some(Expr::Call { callee, args }) => {
                    let matches_call = match ctx.selected_call_state(eid) {
                        SelectedCallState::Local(id) => id == fn_def,
                        SelectedCallState::External => false,
                        SelectedCallState::Unresolved => ctx
                            .resolved
                            .expr_resolution(*callee)
                            .is_some_and(|r| matches!(r, Resolution::Single(id) if *id == fn_def)),
                    };
                    if matches_call
                        && let Some(close) = ctx
                            .arena
                            .expr_span(eid)
                            .and_then(|s| find_closing_paren(ctx.source, s))
                    {
                        let arg = format_appended_arg(args.is_empty(), trimmed_def);
                        push_valid_edit(ctx.source, close, close, arg, edits);
                    }
                }
                Some(Expr::MethodCall { args, .. }) => {
                    if ctx.selected_call_state(eid) == SelectedCallState::Local(fn_def)
                        && let Some(close) = ctx
                            .arena
                            .expr_span(eid)
                            .and_then(|s| find_closing_paren(ctx.source, s))
                    {
                        let arg = format_appended_arg(args.is_empty(), trimmed_def);
                        push_valid_edit(ctx.source, close, close, arg, edits);
                    }
                }
                Some(Expr::Field { .. }) => {
                    if ctx.selected_call_state(eid) == SelectedCallState::Local(fn_def)
                        && let Some(sp) = ctx.arena.expr_span(eid)
                    {
                        let end = sp.end.as_usize();
                        push_valid_edit(ctx.source, end, end, format!("({trimmed_def})"), edits);
                    }
                }
                Some(Expr::InfixCall { .. })
                    if ctx.selected_call_state(eid) == SelectedCallState::Local(fn_def) =>
                {
                    return Err(DriverError::Runtime(
                        "cannot add a parameter to a function invoked with infix `~op~` syntax"
                            .to_owned(),
                    ));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn format_appended_arg(is_empty: bool, default_expr: &str) -> String {
    if is_empty {
        default_expr.to_owned()
    } else {
        format!(", {default_expr}")
    }
}

pub(crate) fn find_param_list_close(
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

pub(crate) fn find_closing_paren(source: &str, span: Span) -> Option<usize> {
    let s = span.start.0 as usize;
    let e = (span.end.0 as usize).min(source.len());
    let slice = source.get(s..e)?;
    let rel = slice.rfind(')')?;
    Some(s + rel)
}
