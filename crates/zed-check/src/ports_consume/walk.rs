//! Exhaustive iterative AST walking and pattern-binder helpers for
//! `check_unit_ports` and `collect_unit_must_consume_decls`
//! (`R5-03/ddg-static-gen-b`, `F-11`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, InitTarget, Pat, PatId,
    Stmt, StmtId, StringPart,
};

use super::unit_check::{PortStep, PushStmtStep};

pub(super) fn push_port_stmt(ast: &AstArena, sid: StmtId, work: &mut Vec<PortStep>) {
    let span = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            let names = bind_target_syms(targets);
            let is_facet = matches!(ast.expr(*value), Some(Expr::WithFacet { .. }));
            if !is_facet && !names.is_empty() {
                work.push(PortStep::ShadowNames(names.into_boxed_slice()));
            } else if is_facet && names.len() > 1 {
                work.push(PortStep::ShadowNames(
                    names[1..].to_vec().into_boxed_slice(),
                ));
            }
            work.push(PortStep::Expr {
                eid: *value,
                bound_sym: first_bind_sym(targets),
            });
        }
        Some(
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            },
        ) => work.push(PortStep::PushStmt(Box::new(PushStmtStep {
            target: target.clone(),
            value: *value,
            span,
        }))),
        Some(Stmt::Initial { target, value, .. }) => {
            let names: Vec<SymId> = match target {
                InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => vec![*name],
                InitTarget::Names(ns) => ns.clone(),
                InitTarget::FrameBoundary { .. } => Vec::new(),
            };
            if !names.is_empty() {
                work.push(PortStep::ShadowNames(names.into_boxed_slice()));
            }
            work.push(PortStep::Expr {
                eid: *value,
                bound_sym: None,
            });
        }
        Some(
            Stmt::Expr(e)
            | Stmt::Emit {
                target: None,
                value: e,
            }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::IndexedDef { value: e, .. },
        ) => {
            work.push(PortStep::Expr {
                eid: *e,
                bound_sym: None,
            });
        }
        Some(Stmt::Return(vs)) => {
            for &v in vs.iter().rev() {
                work.push(PortStep::Expr {
                    eid: v,
                    bound_sym: None,
                });
            }
        }
        Some(Stmt::Decl(did)) => work.push(PortStep::LocalDecl(*did)),
        Some(Stmt::Break | Stmt::Error) | None => {}
    }
}

pub(super) fn push_decl_root_exprs(
    ast: &AstArena,
    mut did: DeclId,
    out: &mut Vec<(ExprId, Option<SymId>)>,
) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            out.push((*body, None));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    out.push((d, None));
                }
            }
        }
        Some(
            Decl::Expr(body)
            | Decl::Push { value: body, .. }
            | Decl::IndexedDef { value: body, .. },
        ) => out.push((*body, None)),
        Some(Decl::Bind { targets, value, .. }) => out.push((*value, first_bind_sym(targets))),
        _ => {}
    }
}

pub(super) fn push_expr_subexprs(
    ast: &AstArena,
    eid: ExprId,
    out: &mut Vec<(ExprId, Option<SymId>)>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::Name(_)
        | Expr::This
        | Expr::Atom(_)
        | Expr::OpFunc(_)
        | Expr::Error => {}
        Expr::StringInterp { parts, .. } => {
            for part in parts.iter().rev() {
                if let StringPart::Hole(h) = part {
                    out.push((*h, None));
                }
            }
        }
        Expr::Unary { operand, .. }
        | Expr::Annotated { expr: operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Loop { body: operand, .. } => out.push((*operand, None)),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            out.push((*rhs, None));
            out.push((*lhs, None));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                out.push((*e, None));
            }
            out.push((*start, None));
        }
        Expr::Call { callee, args } => {
            push_call_arg_exprs(args, out);
            out.push((*callee, None));
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            push_call_arg_exprs(args, out);
            out.push((*receiver, None));
        }
        Expr::WithFacet { base, args, .. } => {
            push_call_arg_exprs(args, out);
            out.push((*base, None));
        }
        Expr::Without { base, args, .. } => {
            if let Some(a) = args {
                push_call_arg_exprs(a, out);
            }
            out.push((*base, None));
        }
        _ => push_compound_subexprs(ast, expr, out),
    }
}

fn push_compound_subexprs(ast: &AstArena, expr: &Expr, out: &mut Vec<(ExprId, Option<SymId>)>) {
    match expr {
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
            for &x in xs.iter().rev() {
                out.push((x, None));
            }
        }
        Expr::Record(fields) => {
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    out.push((v, None));
                }
            }
        }
        Expr::Display(DisplayExpr::Empty) => {}
        Expr::Display(DisplayExpr::Set(xs)) => {
            for &x in xs.iter().rev() {
                out.push((x, None));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs.iter().rev() {
                out.push((v, None));
                out.push((k, None));
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                out.push((u.value, None));
            }
            out.push((*base, None));
        }
        _ => push_ctrl_subexprs(ast, expr, out),
    }
}

fn push_ctrl_subexprs(ast: &AstArena, expr: &Expr, out: &mut Vec<(ExprId, Option<SymId>)>) {
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                out.push((*t, None));
            }
            for &sid in stmts.iter().rev() {
                push_stmt_subexprs(ast, sid, out);
            }
        }
        Expr::Lambda { params, body } => {
            out.push((*body, None));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    out.push((d, None));
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = else_branch {
                out.push((*eb, None));
            }
            out.push((*then_branch, None));
            out.push((*cond, None));
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms.iter().rev() {
                out.push((arm.body, None));
            }
            out.push((*base, None));
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                out.push((arm.body, None));
                if let Some(g) = arm.guard {
                    out.push((g, None));
                }
            }
            out.push((*scrutinee, None));
        }
        Expr::For { gens, guard, body } => {
            out.push((*body, None));
            if let Some(g) = guard {
                out.push((*g, None));
            }
            for g in gens.iter().rev() {
                out.push((g.iter, None));
            }
        }
        Expr::Remap(r) => r.for_each_child_expr_rev(|c| out.push((c, None))),
        _ => {}
    }
}

fn push_stmt_subexprs(ast: &AstArena, sid: StmtId, out: &mut Vec<(ExprId, Option<SymId>)>) {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => out.push((*value, first_bind_sym(targets))),
        Some(
            Stmt::Expr(e)
            | Stmt::Push { value: e, .. }
            | Stmt::Emit { value: e, .. }
            | Stmt::Initial { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::IndexedDef { value: e, .. },
        ) => out.push((*e, None)),
        Some(Stmt::Return(vs)) => {
            for &v in vs.iter().rev() {
                out.push((v, None));
            }
        }
        Some(Stmt::Decl(d)) => push_decl_root_exprs(ast, *d, out),
        Some(Stmt::Break | Stmt::Error) | None => {}
    }
}

fn push_call_arg_exprs(args: &[CallArg], out: &mut Vec<(ExprId, Option<SymId>)>) {
    for a in args.iter().rev() {
        if let Some(v) = a.value {
            out.push((v, None));
        }
    }
}

pub(super) fn push_punned_substeps(ast: &AstArena, eid: ExprId, work: &mut Vec<PortStep>) {
    match ast.expr(eid) {
        Some(Expr::Record(fields)) => {
            for f in fields.iter().rev() {
                if f.value.is_none() {
                    work.push(PortStep::ReadSym {
                        sym: f.name,
                        span: f.span,
                    });
                }
            }
        }
        Some(Expr::Call { args, .. } | Expr::MutMethodCall { args, .. }) => {
            for a in args.iter().rev() {
                if a.value.is_none()
                    && let Some(sym) = a.label
                {
                    work.push(PortStep::ReadSym { sym, span: a.span });
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_pat_atoms(ast: &AstArena, root: PatId, out: &mut Vec<SymId>) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Atom { name, .. }) => out.push(*name),
            Some(Pat::Or(ps)) => stack.extend(ps.iter().copied()),
            _ => {}
        }
    }
}

pub(crate) fn collect_pat_binders(ast: &AstArena, root: PatId, out: &mut Vec<SymId>) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Name(s)) => out.push(*s),
            Some(Pat::Is {
                binder: Some(s), ..
            }) => out.push(*s),
            Some(Pat::Tuple(ps) | Pat::Or(ps)) => stack.extend(ps.iter().copied()),
            Some(Pat::List { items, rest }) => {
                stack.extend(items.iter().copied());
                if let Some(r) = rest {
                    out.push(*r);
                }
            }
            Some(Pat::Record(fields) | Pat::Ctor { fields, .. }) => {
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        out.push(f.name);
                    }
                }
            }
            Some(Pat::Atom {
                fields, positional, ..
            }) => {
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        out.push(f.name);
                    }
                }
                stack.extend(positional.iter().copied());
            }
            _ => {}
        }
    }
}

pub(crate) fn unwrap_facet_chain(
    ast: &AstArena,
    mut cur: ExprId,
    args_out: &mut Vec<ExprId>,
) -> ExprId {
    while let Some(Expr::WithFacet { base, args, .. }) = ast.expr(cur) {
        for a in args.iter().rev() {
            if let Some(v) = a.value {
                args_out.push(v);
            }
        }
        cur = *base;
    }
    cur
}

/// Derives a collision-free per-site synthetic `mustConsume` resource tag from
/// the outer `Expr::WithFacet`'s [`ExprId`], avoiding tag collisions across
/// functions or bindings reusing the same local variable name (`F-11`).
pub(crate) const fn must_consume_site_tag(eid: ExprId) -> SymId {
    SymId(u32::MAX - eid.0)
}

pub(super) fn port_facet_name_tag(ast: &AstArena, eid: ExprId, bound_sym: Option<SymId>) -> SymId {
    bound_sym
        .or_else(|| facet_base_sym(ast, eid))
        .unwrap_or(SymId(0))
}

fn facet_base_sym(ast: &AstArena, mut cur: ExprId) -> Option<SymId> {
    while let Some(Expr::WithFacet { base, .. }) = ast.expr(cur) {
        cur = *base;
    }
    match ast.expr(cur) {
        Some(Expr::Name(s)) => Some(*s),
        _ => None,
    }
}

pub(super) fn first_bind_sym(targets: &[BindTarget]) -> Option<SymId> {
    targets.iter().find_map(|t| match t {
        BindTarget::Name(s) => Some(*s),
        BindTarget::Wild => None,
    })
}

pub(super) fn bind_target_syms(targets: &[BindTarget]) -> Vec<SymId> {
    targets
        .iter()
        .filter_map(|t| match t {
            BindTarget::Name(s) => Some(*s),
            BindTarget::Wild => None,
        })
        .collect()
}
