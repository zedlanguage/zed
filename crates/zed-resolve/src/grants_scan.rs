//! Iterative AST capability and call-edge scanner backing [`crate::grants`].

use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, RecordField, Stmt, StmtId,
    StructField,
};

use crate::grants::DirectCapabilityUse;
use crate::grants_caps::{
    are_all_user_defs, builtin_call_capability, check_push_target_cap, collect_annot_caps,
    decl_display_name, facet_port_capability, is_shadowed_by_user, port_member_capability,
    receiver_is_ambient_port, record_resolution_callees, record_with_facet_cap, unwrap_decl_annots,
};
use crate::lookup::{ResolvedWorkspace, UnitResolution};
use crate::model::DefId;

enum ScanWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
}

struct ScanCtx<'a> {
    arena: &'a AstArena,
    interner: &'a StringInterner,
    unit_res: Option<&'a UnitResolution>,
    workspace: Option<&'a ResolvedWorkspace>,
}

/// Scans a single unit's AST iteratively and returns all direct capability demands
/// keyed by top-level declaration name.
#[must_use]
pub fn scan_unit_direct_capabilities(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> Vec<(String, DirectCapabilityUse)> {
    let mut out = Vec::new();
    for &raw_id in top_decls {
        let mut annots = Vec::new();
        let inner = unwrap_decl_annots(arena, raw_id, &mut annots);
        let decl_name = decl_display_name(arena, inner, interner);
        let mut caps = Vec::new();
        for annot in &annots {
            collect_annot_caps(annot, arena, interner, &mut caps);
        }
        collect_decl_subtree(
            arena,
            inner,
            interner,
            None,
            None,
            &mut caps,
            &mut Vec::new(),
        );
        for c in caps {
            out.push((decl_name.clone(), c));
        }
    }
    out
}

pub(crate) fn collect_decl_subtree(
    arena: &AstArena,
    root: DeclId,
    interner: &StringInterner,
    unit_res: Option<&UnitResolution>,
    workspace: Option<&ResolvedWorkspace>,
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
) {
    let ctx = ScanCtx {
        arena,
        interner,
        unit_res,
        workspace,
    };
    let mut work = vec![ScanWork::Decl(root)];
    while let Some(item) = work.pop() {
        match item {
            ScanWork::Decl(id) => step_scan_decl(&ctx, id, caps, callees, &mut work),
            ScanWork::Stmt(id) => step_scan_stmt(&ctx, id, caps, &mut work),
            ScanWork::Expr(id) => step_scan_expr(&ctx, id, caps, callees, &mut work),
        }
    }
}

fn step_scan_decl(
    ctx: &ScanCtx<'_>,
    id: DeclId,
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
    work: &mut Vec<ScanWork>,
) {
    let Some(decl) = ctx.arena.decl(id) else {
        return;
    };
    let span = ctx.arena.decl_span(id).unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Annotated { annots, decl } => {
            for a in annots {
                collect_annot_caps(a, ctx.arena, ctx.interner, caps);
            }
            work.push(ScanWork::Decl(*decl));
        }
        Decl::UnitAnnot(a) => collect_annot_caps(a, ctx.arena, ctx.interner, caps),
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            work.push(ScanWork::Expr(*body));
            for p in params {
                if let Some(d) = p.default {
                    work.push(ScanWork::Expr(d));
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => work.push(ScanWork::Expr(*value)),
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            work.push(ScanWork::Expr(*value));
            push_scan_keys(keys, work);
            for b in boundaries {
                work.push(ScanWork::Expr(b.value));
                push_scan_keys(&b.keys, work);
            }
        }
        Decl::Push { target, value } => {
            check_push_target_cap(&target.path, target.port, span, ctx.interner, caps);
            work.push(ScanWork::Expr(*value));
            work.extend(target.keys.iter().copied().map(ScanWork::Expr));
        }
        Decl::Struct { fields, .. } => {
            for (f_idx, field) in fields.iter().enumerate() {
                match field {
                    StructField::Typed {
                        default: Some(expr_id),
                        ..
                    } => work.push(ScanWork::Expr(*expr_id)),
                    StructField::Import { .. } => {
                        if let (Some(ures), Some(ws)) = (ctx.unit_res, ctx.workspace)
                            && let Some(res) = ures.struct_import_resolution(id, f_idx)
                        {
                            record_resolution_callees(res, ws, callees);
                        }
                    }
                    StructField::Typed { default: None, .. } => {}
                }
            }
        }
        Decl::TypeAlias { .. } | Decl::Import { .. } | Decl::Signature { .. } | Decl::Error => {}
    }
}

fn step_scan_stmt(
    ctx: &ScanCtx<'_>,
    id: StmtId,
    caps: &mut Vec<DirectCapabilityUse>,
    work: &mut Vec<ScanWork>,
) {
    let Some(stmt) = ctx.arena.stmt(id) else {
        return;
    };
    let span = ctx.arena.stmt_span(id).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind { value, .. } | Stmt::While(value) | Stmt::Until(value) | Stmt::Expr(value) => {
            work.push(ScanWork::Expr(*value))
        }
        Stmt::Initial { target, value, .. } => {
            work.push(ScanWork::Expr(*value));
            if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                target
            {
                push_scan_keys(keys, work);
            }
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            work.push(ScanWork::Expr(*value));
            push_scan_keys(keys, work);
            for b in boundaries {
                work.push(ScanWork::Expr(b.value));
                push_scan_keys(&b.keys, work);
            }
        }
        Stmt::Return(exprs) => work.extend(exprs.iter().copied().map(ScanWork::Expr)),
        Stmt::Push { target, value } => {
            check_push_target_cap(&target.path, target.port, span, ctx.interner, caps);
            work.push(ScanWork::Expr(*value));
            work.extend(target.keys.iter().copied().map(ScanWork::Expr));
        }
        Stmt::Decl(d) => work.push(ScanWork::Decl(*d)),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_scan_keys(keys: &[IndexKey], work: &mut Vec<ScanWork>) {
    for key in keys {
        match *key {
            IndexKey::Bound { iter, .. } => work.push(ScanWork::Expr(iter)),
            IndexKey::Expr { expr, .. } => work.push(ScanWork::Expr(expr)),
        }
    }
}

fn resolve_expr_shadowing(
    ctx: &ScanCtx<'_>,
    id: ExprId,
    expr: &Expr,
    callees: &mut Vec<DefId>,
) -> bool {
    let (Some(ures), Some(ws)) = (ctx.unit_res, ctx.workspace) else {
        return false;
    };
    let allow_method = matches!(expr, Expr::MethodCall { .. });
    if let Some(set_id) = ures.expr_ufcs_set(id)
        && let Some(set) = ws.overloads.get(set_id)
    {
        callees.extend(set.candidates.iter().copied());
        return are_all_user_defs(set.candidates, ws, allow_method);
    }
    if let Some(res) = ures.expr_resolution(id) {
        record_resolution_callees(res, ws, callees);
        return is_shadowed_by_user(res, ws, allow_method);
    }
    false
}

fn step_scan_expr(
    ctx: &ScanCtx<'_>,
    id: ExprId,
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
    work: &mut Vec<ScanWork>,
) {
    let Some(expr) = ctx.arena.expr(id) else {
        return;
    };
    let span = ctx.arena.expr_span(id).unwrap_or_else(Span::synthetic);
    let shadowed_by_user = resolve_expr_shadowing(ctx, id, expr, callees);
    match expr {
        Expr::Name(sym) => {
            maybe_record_builtin_cap(*sym, shadowed_by_user, span, ctx.interner, caps);
        }
        Expr::Call { callee: base, args } | Expr::WithFacet { base, args, .. } => {
            if let Expr::WithFacet { facet, .. } = expr {
                record_with_facet_cap(ctx.arena, *facet, args, span, ctx.interner, caps);
            }
            scan_call_args(ctx, id, args, caps, callees, work);
            work.push(ScanWork::Expr(*base));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            maybe_record_builtin_cap(*method, shadowed_by_user, span, ctx.interner, caps);
            scan_call_args(ctx, id, args, caps, callees, work);
            work.push(ScanWork::Expr(*receiver));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            maybe_record_builtin_cap(*op, shadowed_by_user, span, ctx.interner, caps);
            work.push(ScanWork::Expr(*rhs));
            work.push(ScanWork::Expr(*lhs));
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            scan_field_access(
                ctx,
                id,
                *receiver,
                *field,
                shadowed_by_user,
                span,
                caps,
                work,
            );
        }
        Expr::ReadFacet { receiver, facet } => {
            if let Some(cap) = facet_port_capability(ctx.interner.resolve_or_empty(*facet)) {
                caps.push(DirectCapabilityUse {
                    capability: cap,
                    span,
                });
            }
            work.push(ScanWork::Expr(*receiver));
        }
        Expr::Annotated { annots, expr } => {
            for a in annots {
                collect_annot_caps(a, ctx.arena, ctx.interner, caps);
                scan_call_args(ctx, id, &a.args, caps, callees, work);
            }
            work.push(ScanWork::Expr(*expr));
        }
        Expr::Record(fields) => scan_record_fields(ctx, id, fields, caps, callees, work),
        other => push_expr_children(other, work),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "field scanner records ambient-port and UFCS capability uses into shared worklist"
)]
fn scan_field_access(
    ctx: &ScanCtx<'_>,
    id: ExprId,
    receiver: ExprId,
    field: zed_intern::SymId,
    shadowed_by_user: bool,
    span: Span,
    caps: &mut Vec<DirectCapabilityUse>,
    work: &mut Vec<ScanWork>,
) {
    if receiver_is_ambient_port(
        ctx.arena,
        receiver,
        ctx.interner,
        ctx.unit_res,
        ctx.workspace,
    ) && let Some(cap) = port_member_capability(ctx.interner.resolve_or_empty(field))
    {
        caps.push(DirectCapabilityUse {
            capability: cap,
            span,
        });
    }
    if ctx
        .unit_res
        .is_some_and(|u| u.expr_ufcs_set(id).is_some() || u.expr_resolution(id).is_some())
    {
        maybe_record_builtin_cap(field, shadowed_by_user, span, ctx.interner, caps);
    }
    work.push(ScanWork::Expr(receiver));
}

fn scan_call_args(
    ctx: &ScanCtx<'_>,
    expr_id: ExprId,
    args: &[CallArg],
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
    work: &mut Vec<ScanWork>,
) {
    for (idx, arg) in args.iter().enumerate() {
        if let Some(v) = arg.value {
            work.push(ScanWork::Expr(v));
        } else if let Some(sym) = arg.label {
            let mut shadowed = false;
            if let (Some(ures), Some(ws)) = (ctx.unit_res, ctx.workspace)
                && let Some(res) = ures.call_arg_pun_resolution(expr_id, idx)
            {
                record_resolution_callees(res, ws, callees);
                shadowed = is_shadowed_by_user(res, ws, false);
            }
            maybe_record_builtin_cap(sym, shadowed, arg.span, ctx.interner, caps);
        }
    }
}

fn scan_record_fields(
    ctx: &ScanCtx<'_>,
    expr_id: ExprId,
    fields: &[RecordField],
    caps: &mut Vec<DirectCapabilityUse>,
    callees: &mut Vec<DefId>,
    work: &mut Vec<ScanWork>,
) {
    for (idx, field) in fields.iter().enumerate() {
        if let Some(v) = field.value {
            work.push(ScanWork::Expr(v));
        } else {
            let mut shadowed = false;
            if let (Some(ures), Some(ws)) = (ctx.unit_res, ctx.workspace)
                && let Some(res) = ures.record_field_pun_resolution(expr_id, idx)
            {
                record_resolution_callees(res, ws, callees);
                shadowed = is_shadowed_by_user(res, ws, false);
            }
            maybe_record_builtin_cap(field.name, shadowed, field.span, ctx.interner, caps);
        }
    }
}

fn maybe_record_builtin_cap(
    sym: SymId,
    shadowed_by_user: bool,
    span: Span,
    interner: &StringInterner,
    caps: &mut Vec<DirectCapabilityUse>,
) {
    if !shadowed_by_user && let Some(cap) = builtin_call_capability(interner.resolve_or_empty(sym))
    {
        caps.push(DirectCapabilityUse {
            capability: cap,
            span,
        });
    }
}

fn push_expr_children(expr: &Expr, work: &mut Vec<ScanWork>) {
    match expr {
        Expr::Unary { operand, .. } | Expr::Is { expr: operand, .. } => {
            work.push(ScanWork::Expr(*operand));
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            work.push(ScanWork::Expr(*rhs));
            work.push(ScanWork::Expr(*lhs));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                work.push(ScanWork::Expr(*e));
            }
            work.push(ScanWork::Expr(*start));
        }
        Expr::StringInterp { parts, .. } => {
            for part in parts {
                if let zed_syntax::ast::StringPart::Hole(hole) = part {
                    work.push(ScanWork::Expr(*hole));
                }
            }
        }
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        }
        | Expr::Display(zed_syntax::ast::DisplayExpr::Set(items)) => {
            work.extend(items.iter().copied().map(ScanWork::Expr));
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Map(entries)) => {
            for &(k, v) in entries {
                work.push(ScanWork::Expr(k));
                work.push(ScanWork::Expr(v));
            }
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => {}
        other => push_expr_ctrl_children(other, work),
    }
}

fn push_expr_ctrl_children(expr: &Expr, work: &mut Vec<ScanWork>) {
    match expr {
        Expr::Block { stmts, tail } => {
            work.extend(tail.map(ScanWork::Expr));
            work.extend(stmts.iter().copied().map(ScanWork::Stmt));
        }
        Expr::Lambda { params, body } => {
            work.push(ScanWork::Expr(*body));
            work.extend(params.iter().filter_map(|p| p.default).map(ScanWork::Expr));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.extend(else_branch.map(ScanWork::Expr));
            work.extend([ScanWork::Expr(*then_branch), ScanWork::Expr(*cond)]);
        }
        Expr::With { base, updates } => {
            work.extend(updates.iter().map(|u| ScanWork::Expr(u.value)));
            work.push(ScanWork::Expr(*base));
        }
        Expr::Else { expr, arms } => {
            work.extend(arms.iter().map(|a| ScanWork::Expr(a.body)));
            work.push(ScanWork::Expr(*expr));
        }
        Expr::Match { scrutinee, arms } => {
            for a in arms {
                work.push(ScanWork::Expr(a.body));
                work.extend(a.guard.map(ScanWork::Expr));
            }
            work.push(ScanWork::Expr(*scrutinee));
        }
        Expr::For { gens, guard, body } => {
            work.push(ScanWork::Expr(*body));
            work.extend(guard.map(ScanWork::Expr));
            work.extend(gens.iter().map(|g| ScanWork::Expr(g.iter)));
        }
        Expr::Loop { body, .. } => work.push(ScanWork::Expr(*body)),
        _ => {}
    }
}
