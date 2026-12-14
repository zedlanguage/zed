//! Expression, member-projection, punned-argument, script-line, and token-pinpointing
//! helpers for [`super::inspect`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_check::member_res::MemberResolution;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::TokenKind;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt};

use crate::inspect::{
    BuildCtx, InspectSymbol, build_def_symbol, finish_symbol, finish_symbol_at_line,
};
use crate::inspect_ast::unwrap_annot;
use crate::json::format_surface;

pub(crate) fn collect_expr_symbols(ctx: &BuildCtx<'_>, out: &mut Vec<(u32, u32, InspectSymbol)>) {
    let ast = &ctx.meta.staged.parsed.arena;
    let mut call_selected: FastHashMap<ExprId, DefId> = FastHashMap::default();
    for idx in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(Expr::Call { callee, .. }) = ast.expr(eid)
            && let Some(sel) = ctx.meta.staged.typed.selected_call(eid)
        {
            call_selected.insert(*callee, sel);
        }
    }
    for idx in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(u32::MAX));
        let Some(raw_sp) = ast.expr_span(eid) else {
            continue;
        };
        let Some(expr_sp) = ctx.mapper.map_symbol_span(raw_sp, ctx.user_file) else {
            continue;
        };
        match ast.expr(eid) {
            Some(Expr::Name(sym)) => {
                collect_name_expr(ctx, eid, *sym, expr_sp, &call_selected, out);
            }
            Some(Expr::Field { receiver, field } | Expr::SafeField { receiver, field }) => {
                collect_field_expr(ctx, eid, *receiver, *field, expr_sp, out);
            }
            Some(
                Expr::MethodCall {
                    receiver, method, ..
                }
                | Expr::MutMethodCall {
                    receiver, method, ..
                },
            ) => {
                collect_method_expr(ctx, eid, *receiver, *method, expr_sp, out);
            }
            Some(Expr::Call { args, .. }) => collect_pun_call_args(ctx, eid, args, out),
            Some(Expr::Record(fields)) => collect_pun_record_fields(ctx, eid, fields, out),
            _ => {}
        }
    }
}

fn collect_name_expr(
    ctx: &BuildCtx<'_>,
    eid: ExprId,
    sym: SymId,
    expr_sp: Span,
    call_selected: &FastHashMap<ExprId, DefId>,
    out: &mut Vec<(u32, u32, InspectSymbol)>,
) {
    let name = ctx.meta.interner.resolve_or_empty(sym);
    if name.is_empty() || name.starts_with("__zed_") {
        return;
    }
    let def_id = call_selected
        .get(&eid)
        .copied()
        .or_else(|| ctx.meta.staged.typed.selected_call(eid))
        .or_else(|| resolve_single_or_first(ctx, ctx.meta.staged.resolved.expr_resolution(eid)));
    let def_kind = def_id.map_or("ref", |d| ctx.meta.def_kind_str(d));
    let kind = if def_kind == "fn" { "fn" } else { "ref" };
    let ty = ctx.meta.format_expr_or_def_type(eid, def_id);
    if ty == "_" {
        return;
    }
    let (value, stage_pair) = def_id
        .map(|d| ctx.meta.runtime_value_and_stages(d, def_kind))
        .unwrap_or((None, None));
    let (stages, total_stages) = match stage_pair {
        Some((rows, total)) => (Some(rows), Some(total)),
        None => (None, None),
    };
    let annotations = def_id.map_or_else(Vec::new, |d| ctx.meta.def_annotations(d));
    out.push((
        expr_sp.start.0,
        expr_sp.end.0,
        finish_symbol(
            ctx,
            expr_sp,
            name.to_owned(),
            kind,
            ty,
            ctx.meta.expr_or_def_units(eid, def_id),
            ctx.meta.expr_or_def_taints(eid, def_id),
            ctx.meta.expr_or_def_traits(eid, def_id),
            ctx.meta.expr_effects(eid, def_id),
            annotations,
            value,
            stages,
            total_stages,
        ),
    ));
}

fn collect_field_expr(
    ctx: &BuildCtx<'_>,
    eid: ExprId,
    receiver: ExprId,
    field: SymId,
    expr_sp: Span,
    out: &mut Vec<(u32, u32, InspectSymbol)>,
) {
    let name = ctx.meta.interner.resolve_or_empty(field);
    let Some(tok_sp) = pinpoint_member_token(ctx, receiver, name, expr_sp) else {
        return;
    };
    let field_def = match ctx.meta.staged.typed.member_resolution(eid) {
        Some(MemberResolution::StructField { field_def, .. }) => *field_def,
        Some(MemberResolution::Method { method_def, .. }) => Some(*method_def),
        _ => None,
    };
    let ty = ctx.meta.format_expr_or_def_type(eid, field_def);
    if ty == "_" {
        return;
    }
    let value = lookup_receiver_field_value(ctx, receiver, field);
    out.push((
        tok_sp.start.0,
        tok_sp.end.0,
        finish_symbol(
            ctx,
            tok_sp,
            name.to_owned(),
            "field",
            ty,
            ctx.meta.expr_or_def_units(eid, field_def),
            ctx.meta.expr_or_def_taints(eid, field_def),
            ctx.meta.expr_or_def_traits(eid, field_def),
            ctx.meta.expr_effects(eid, field_def),
            Vec::new(),
            value,
            None,
            None,
        ),
    ));
}

fn lookup_receiver_field_value(
    ctx: &BuildCtx<'_>,
    receiver: ExprId,
    field: SymId,
) -> Option<String> {
    let recv_def =
        resolve_single_or_first(ctx, ctx.meta.staged.resolved.expr_resolution(receiver))?;
    let vt = ctx.meta.runtime_defs.get(&recv_def)?;
    if let Some(Value::Record(rec)) = &vt.last_value
        && let Some(fv) = rec.get(&field)
    {
        return Some(format_surface(fv, ctx.meta.interner));
    }
    None
}

fn collect_method_expr(
    ctx: &BuildCtx<'_>,
    eid: ExprId,
    receiver: ExprId,
    method: SymId,
    expr_sp: Span,
    out: &mut Vec<(u32, u32, InspectSymbol)>,
) {
    let name = ctx.meta.interner.resolve_or_empty(method);
    let Some(tok_sp) = pinpoint_member_token(ctx, receiver, name, expr_sp) else {
        return;
    };
    let method_def = match ctx.meta.staged.typed.member_resolution(eid) {
        Some(MemberResolution::Method { method_def, .. }) => Some(*method_def),
        _ => ctx.meta.staged.typed.selected_call(eid),
    };
    let ty = method_def.map_or_else(
        || ctx.meta.format_expr_or_def_type(eid, None),
        |d| ctx.meta.format_def_type(d),
    );
    if ty == "_" {
        return;
    }
    let annotations = method_def.map_or_else(Vec::new, |d| ctx.meta.def_annotations(d));
    out.push((
        tok_sp.start.0,
        tok_sp.end.0,
        finish_symbol(
            ctx,
            tok_sp,
            name.to_owned(),
            "fn",
            ty,
            ctx.meta.expr_or_def_units(eid, method_def),
            ctx.meta.expr_or_def_taints(eid, method_def),
            ctx.meta.expr_or_def_traits(eid, method_def),
            ctx.meta.expr_effects(eid, method_def),
            annotations,
            None,
            None,
            None,
        ),
    ));
}

fn collect_pun_call_args(
    ctx: &BuildCtx<'_>,
    call_eid: ExprId,
    args: &[zed_syntax::ast::CallArg],
    out: &mut Vec<(u32, u32, InspectSymbol)>,
) {
    for (idx, arg) in args.iter().enumerate() {
        if arg.value.is_none()
            && let Some(sym) = arg.label
        {
            let res = ctx
                .meta
                .staged
                .resolved
                .call_arg_pun_resolution(call_eid, idx);
            emit_pun_ref(ctx, sym, arg.span, res, out);
        }
    }
}

fn collect_pun_record_fields(
    ctx: &BuildCtx<'_>,
    rec_eid: ExprId,
    fields: &[zed_syntax::ast::RecordField],
    out: &mut Vec<(u32, u32, InspectSymbol)>,
) {
    for (idx, f) in fields.iter().enumerate() {
        if f.value.is_none() {
            let res = ctx
                .meta
                .staged
                .resolved
                .record_field_pun_resolution(rec_eid, idx);
            emit_pun_ref(ctx, f.name, f.span, res, out);
        }
    }
}

fn emit_pun_ref(
    ctx: &BuildCtx<'_>,
    sym: SymId,
    raw_sp: Span,
    res: Option<&Resolution>,
    out: &mut Vec<(u32, u32, InspectSymbol)>,
) {
    let Some(def_id) = resolve_single_or_first(ctx, res) else {
        return;
    };
    let Some(mapped) = ctx.mapper.map_symbol_span(raw_sp, ctx.user_file) else {
        return;
    };
    let name = ctx.meta.interner.resolve_or_empty(sym);
    let Some(tok_sp) = find_ident_token(ctx, mapped.start.0, mapped.end.0, name, false) else {
        return;
    };
    if let Some(mut built) = build_def_symbol(ctx, def_id, name, tok_sp) {
        built.kind = "ref";
        out.push((tok_sp.start.0, tok_sp.end.0, built));
    }
}

pub(crate) fn append_script_stmt_and_tail_lines(
    ctx: &BuildCtx<'_>,
    line_buckets: &mut BTreeMap<u32, Vec<InspectSymbol>>,
) {
    let ast = &ctx.meta.staged.parsed.arena;
    let Some(main_body) = find_main_body(ast, &ctx.meta.staged.parsed.top_decls, ctx.meta.interner)
    else {
        return;
    };
    let tail_eid = match ast.expr(main_body) {
        Some(Expr::Block { stmts, tail }) => {
            collect_push_stmt_lines(ctx, ast, stmts, line_buckets);
            tail.or_else(|| {
                stmts.last().and_then(|&sid| match ast.stmt(sid) {
                    Some(Stmt::Return(es)) => es.first().copied(),
                    _ => None,
                })
            })
        }
        Some(_) => Some(main_body),
        None => None,
    };
    let Some(t_eid) = tail_eid else {
        return;
    };
    let Some(raw_sp) = ast.expr_span(t_eid) else {
        return;
    };
    let Some(user_sp) = ctx.mapper.map_symbol_span(raw_sp, ctx.user_file) else {
        return;
    };
    let end_line = ctx
        .user_sources
        .line_col(ctx.user_file, user_sp.end)
        .map_or(1, |lc| lc.line);
    let val = ctx
        .main_result
        .map(|v| format_surface(v, ctx.meta.interner));
    let sym = finish_symbol_at_line(
        ctx,
        user_sp,
        end_line,
        "result".to_owned(),
        "expr",
        ctx.meta.format_expr_or_def_type(t_eid, None),
        ctx.meta.expr_or_def_units(t_eid, None),
        ctx.meta.expr_or_def_taints(t_eid, None),
        ctx.meta.expr_or_def_traits(t_eid, None),
        ctx.meta.expr_effects(t_eid, None),
        val,
    );
    line_buckets.entry(end_line).or_default().push(sym);
}

fn collect_push_stmt_lines(
    ctx: &BuildCtx<'_>,
    ast: &AstArena,
    stmts: &[zed_syntax::StmtId],
    line_buckets: &mut BTreeMap<u32, Vec<InspectSymbol>>,
) {
    for &sid in stmts {
        let Some(Stmt::Push { target, value }) = ast.stmt(sid) else {
            continue;
        };
        let Some(user_sp) = ast
            .stmt_span(sid)
            .and_then(|sp| ctx.mapper.map_symbol_span(sp, ctx.user_file))
        else {
            continue;
        };
        let line = ctx
            .user_sources
            .line_col(ctx.user_file, user_sp.start)
            .map_or(1, |lc| lc.line);
        let path: Vec<&str> = target
            .path
            .iter()
            .map(|s| ctx.meta.interner.resolve_or_empty(*s))
            .collect();
        let port_fx = path.last().copied().unwrap_or("out");
        let sym = finish_symbol_at_line(
            ctx,
            user_sp,
            line,
            path.join("."),
            "expr",
            ctx.meta.format_expr_or_def_type(*value, None),
            ctx.meta.expr_or_def_units(*value, None),
            ctx.meta.expr_or_def_taints(*value, None),
            ctx.meta.expr_or_def_traits(*value, None),
            vec!["writesExternal".to_owned(), format!("port({port_fx})")],
            None,
        );
        line_buckets.entry(line).or_default().push(sym);
    }
}

fn find_main_body(
    ast: &AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &Interner,
) -> Option<ExprId> {
    for &raw in top_decls {
        if let Some(Decl::Function { name, body, .. }) = ast.decl(unwrap_annot(ast, raw))
            && interner.resolve_or_empty(*name) == "main"
        {
            return Some(*body);
        }
    }
    None
}

fn pinpoint_member_token(
    ctx: &BuildCtx<'_>,
    receiver: ExprId,
    name: &str,
    expr_sp: Span,
) -> Option<Span> {
    let recv_end = ctx
        .meta
        .staged
        .parsed
        .arena
        .expr_span(receiver)
        .and_then(|rsp| ctx.mapper.map_byte_offset(rsp.end.0))
        .unwrap_or(expr_sp.start.0);
    find_ident_token(ctx, recv_end, expr_sp.end.0, name, false)
}

pub(crate) fn find_ident_token(
    ctx: &BuildCtx<'_>,
    start_byte: u32,
    end_byte: u32,
    name: &str,
    require_prev_dot: bool,
) -> Option<Span> {
    let mut idx = ctx.tokens.partition_point(|t| t.span.end.0 <= start_byte);
    while let Some(tok) = ctx.tokens.get(idx) {
        if tok.span.start.0 >= end_byte {
            break;
        }
        if tok.span.start.0 >= start_byte
            && tok.span.end.0 <= end_byte
            && matches!(tok.kind, TokenKind::Ident(_))
            && (!require_prev_dot || (idx > 0 && ctx.tokens[idx - 1].kind == TokenKind::Dot))
            && ctx
                .user_source
                .get(tok.span.start.as_usize()..tok.span.end.as_usize())
                == Some(name)
        {
            return Some(tok.span);
        }
        idx += 1;
    }
    None
}

pub(crate) fn resolve_single_or_first(
    ctx: &BuildCtx<'_>,
    res: Option<&Resolution>,
) -> Option<DefId> {
    match res {
        Some(Resolution::Single(d)) => Some(*d),
        Some(Resolution::Overload(ov) | Resolution::Ufcs { candidates: ov, .. }) => ctx
            .meta
            .staged
            .resolved
            .overload_candidates(*ov)
            .iter()
            .next()
            .copied(),
        _ => None,
    }
}
