//! Iterative AST transitions for [`super::scan::UnitScan`].

#![forbid(unsafe_code)]

use zed_syntax::ast::{
    AstArena, BindTarget, BoundaryItem, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget,
    Param, Pat, PatId, Stmt, StmtId,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::super::call_loc_hash_ast::{has_annot, peel_annots};
use super::env::{is_hof_combinator_name, is_primed_loop_push, sym_str};
use super::scan::{FnOwner, LocalKind, OwnerFrame, UnitScan, param_defaults_push};

pub(super) enum ScanTask {
    Expr(ExprId),
    Stmt(StmtId),
    Pat(PatId),
    BindLocal(zed_intern::SymId, LocalKind),
    EnterScope,
    PopScope,
    PopFrame,
}

pub(super) fn push_fn_tasks(stack: &mut Vec<ScanTask>, params: &[Param], body: ExprId) {
    stack.push(ScanTask::PopScope);
    stack.push(ScanTask::Expr(body));
    for p in params {
        stack.push(ScanTask::BindLocal(p.name, LocalKind::UnknownCallable));
    }
    stack.push(ScanTask::EnterScope);
    param_defaults_push(stack, params);
}

fn local_kind_for_rhs(ast: &AstArena, value: ExprId) -> LocalKind {
    match ast.expr(value) {
        Some(Expr::Lambda { .. } | Expr::Name(_)) => LocalKind::KnownLocal,
        _ => LocalKind::UnknownCallable,
    }
}

pub(super) fn push_indexed_tasks(
    stack: &mut Vec<ScanTask>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
) {
    for b in boundaries {
        push_keys(stack, &b.keys);
        stack.push(ScanTask::Expr(b.value));
    }
    push_keys(stack, keys);
    stack.push(ScanTask::Expr(value));
}

fn push_keys(stack: &mut Vec<ScanTask>, keys: &[IndexKey]) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => stack.push(ScanTask::Expr(iter)),
            IndexKey::Expr { expr, .. } => stack.push(ScanTask::Expr(expr)),
        }
    }
}

pub(super) fn run_scan(sc: &mut UnitScan<'_>, stack: &mut Vec<ScanTask>, kids: &mut Vec<ExprId>) {
    while let Some(task) = stack.pop() {
        match task {
            ScanTask::EnterScope => sc.enter_scope(),
            ScanTask::PopScope => sc.pop_scope(),
            ScanTask::PopFrame => {
                sc.frames.pop();
            }
            ScanTask::BindLocal(sym, kind) => sc.bind_local(sym, kind),
            ScanTask::Pat(pid) => step_pat(sc.ast, pid, stack),
            ScanTask::Stmt(sid) => step_stmt(sc, sid, stack, kids),
            ScanTask::Expr(eid) => step_expr(sc, eid, stack, kids),
        }
    }
}

fn record_punned_args(sc: &mut UnitScan<'_>, args: &[CallArg]) {
    for a in args {
        if a.value.is_none()
            && let Some(lbl) = a.label
        {
            sc.record_sym_ref(lbl, true);
        }
    }
}

fn step_expr(
    sc: &mut UnitScan<'_>,
    eid: ExprId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = sc.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Name(s) => {
            sc.record_sym_ref(*s, true);
            return;
        }
        Expr::Call { callee, args } => {
            match sc.ast.expr(*callee) {
                Some(Expr::Name(s)) => {
                    if sc.is_top_struct(*s) {
                        sc.record_struct_ctor_call(*s, args);
                    } else if sc.is_local_unknown_callable(*s)
                        || (is_hof_combinator_name(sym_str(sc.interner, *s))
                            && args_have_unknown_callable(sc, args))
                    {
                        sc.mark_current_effectful();
                    }
                }
                Some(Expr::Lambda { .. }) => {}
                _ => sc.mark_current_effectful(),
            }
            record_punned_args(sc, args);
        }
        Expr::WithFacet { args, .. } => record_punned_args(sc, args),
        Expr::MethodCall { method, args, .. } => {
            if sc.is_local_unknown_callable(*method)
                || (is_hof_combinator_name(sym_str(sc.interner, *method))
                    && args_have_unknown_callable(sc, args))
            {
                sc.mark_current_effectful();
            }
            sc.record_sym_ref(*method, false);
            record_punned_args(sc, args);
        }
        Expr::InfixCall { op, .. } => {
            if sc.is_local_unknown_callable(*op) {
                sc.mark_current_effectful();
            }
            sc.record_sym_ref(*op, true);
        }
        Expr::MutMethodCall { args, .. } => {
            sc.mark_current_effectful();
            record_punned_args(sc, args);
        }
        Expr::Record(fields) => {
            for f in fields {
                if f.value.is_none() {
                    sc.record_sym_ref(f.name, true);
                }
            }
        }
        _ => {
            if step_expr_scoped(expr, stack) {
                return;
            }
        }
    }
    kids.clear();
    push_non_block_children(expr, kids);
    for &k in kids.iter() {
        stack.push(ScanTask::Expr(k));
    }
}

fn step_expr_scoped(expr: &Expr, stack: &mut Vec<ScanTask>) -> bool {
    match expr {
        Expr::Block { stmts, tail } => {
            stack.push(ScanTask::PopScope);
            if let Some(t) = tail {
                stack.push(ScanTask::Expr(*t));
            }
            for &s in stmts.iter().rev() {
                stack.push(ScanTask::Stmt(s));
            }
            stack.push(ScanTask::EnterScope);
        }
        Expr::Lambda { params, body } => push_fn_tasks(stack, params, *body),
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                stack.push(ScanTask::PopScope);
                stack.push(ScanTask::Expr(arm.body));
                if let Some(g) = arm.guard {
                    stack.push(ScanTask::Expr(g));
                }
                stack.push(ScanTask::Pat(arm.pat));
                stack.push(ScanTask::EnterScope);
            }
            stack.push(ScanTask::Expr(*scrutinee));
        }
        Expr::Else { expr: inner, arms } => {
            for arm in arms.iter().rev() {
                stack.push(ScanTask::PopScope);
                stack.push(ScanTask::Expr(arm.body));
                if let Some(p) = arm.pat {
                    stack.push(ScanTask::Pat(p));
                }
                stack.push(ScanTask::EnterScope);
            }
            stack.push(ScanTask::Expr(*inner));
        }
        Expr::For { gens, guard, body } => {
            stack.push(ScanTask::PopScope);
            stack.push(ScanTask::Expr(*body));
            if let Some(g) = guard {
                stack.push(ScanTask::Expr(*g));
            }
            for g in gens.iter().rev() {
                for b in &g.binders {
                    if let BindTarget::Name(sym) = b {
                        stack.push(ScanTask::BindLocal(*sym, LocalKind::UnknownCallable));
                    }
                }
                stack.push(ScanTask::Expr(g.iter));
            }
            stack.push(ScanTask::EnterScope);
        }
        Expr::Loop { step_var, body } => {
            stack.push(ScanTask::PopScope);
            stack.push(ScanTask::Expr(*body));
            if let Some(sv) = step_var {
                stack.push(ScanTask::BindLocal(*sv, LocalKind::KnownLocal));
            }
            stack.push(ScanTask::EnterScope);
        }
        _ => return false,
    }
    true
}

fn args_have_unknown_callable(sc: &UnitScan<'_>, args: &[CallArg]) -> bool {
    let last_idx = args.len().saturating_sub(1);
    for (i, a) in args.iter().enumerate() {
        let Some(v) = a.value else {
            if a.label.is_some_and(|s| sc.is_local_unknown_callable(s)) {
                return true;
            }
            continue;
        };
        let is_cb = super::effect::is_hof_cb_arg_pos(sc.interner, a, i, last_idx);
        if arg_expr_has_unknown_callback(sc, v, is_cb) {
            return true;
        }
    }
    false
}

fn arg_expr_has_unknown_callback(sc: &UnitScan<'_>, root: ExprId, is_cb_pos: bool) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match sc.ast.expr(eid) {
            Some(Expr::Name(s)) if sc.is_local_unknown_callable(*s) => return true,
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                stack.push(*then_branch);
                if let Some(el) = else_branch {
                    stack.push(*el);
                }
            }
            Some(Expr::Match { arms, .. }) => {
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            Some(Expr::Else { expr, arms }) => {
                stack.push(*expr);
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            Some(Expr::Block { stmts, tail }) => {
                if !stmts.is_empty() {
                    return true;
                }
                if let Some(t) = tail {
                    stack.push(*t);
                }
            }
            Some(Expr::Annotated { expr, .. } | Expr::WithFacet { base: expr, .. }) => {
                stack.push(*expr);
            }
            Some(
                Expr::Name(_)
                | Expr::Lambda { .. }
                | Expr::Int(_)
                | Expr::Rat(_)
                | Expr::Float(_)
                | Expr::String(_)
                | Expr::Bool(_)
                | Expr::Atom(_)
                | Expr::Range { .. }
                | Expr::StringInterp { .. }
                | Expr::Is { .. }
                | Expr::Unary { .. }
                | Expr::Binary { .. }
                | Expr::Array(_)
                | Expr::Tuple(_)
                | Expr::Record(_)
                | Expr::Display(_),
            ) => {}
            _ if is_cb_pos => return true,
            _ => {}
        }
    }
    false
}

fn step_stmt(
    sc: &mut UnitScan<'_>,
    sid: StmtId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    match sc.ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            let kind = local_kind_for_rhs(sc.ast, *value);
            for t in targets {
                if let BindTarget::Name(s) = t {
                    stack.push(ScanTask::BindLocal(*s, kind));
                }
            }
            stack.push(ScanTask::Expr(*value));
            return;
        }
        Some(Stmt::Initial { target, value, .. }) => {
            let kind = local_kind_for_rhs(sc.ast, *value);
            match target {
                InitTarget::Typed { name, .. } => stack.push(ScanTask::BindLocal(*name, kind)),
                InitTarget::Names(ns) => {
                    for &n in ns {
                        stack.push(ScanTask::BindLocal(n, kind));
                    }
                }
                InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                    push_keys(stack, keys);
                }
            }
            stack.push(ScanTask::Expr(*value));
            return;
        }
        Some(Stmt::Push { target, .. })
            if !is_primed_loop_push(target, sc.interner) && !sc.is_top_diag_port(target) =>
        {
            sc.mark_current_effectful();
        }
        Some(Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            stack.push(ScanTask::BindLocal(*name, LocalKind::KnownLocal));
            push_indexed_tasks(stack, keys, *value, boundaries);
            return;
        }
        Some(Stmt::Decl(did)) => {
            step_nested_decl(sc, *did, stack);
            return;
        }
        _ => {}
    }
    kids.clear();
    push_stmt_body_exprs(sc.ast, sid, kids);
    for &e in kids.iter() {
        stack.push(ScanTask::Expr(e));
    }
}

fn step_nested_decl(sc: &mut UnitScan<'_>, did: DeclId, stack: &mut Vec<ScanTask>) {
    let (annots, inner) = peel_annots(sc.ast, did);
    match sc.ast.decl(inner) {
        Some(Decl::Bind { targets, value, .. }) => {
            let kind = local_kind_for_rhs(sc.ast, *value);
            for t in targets {
                if let BindTarget::Name(s) = t {
                    stack.push(ScanTask::BindLocal(*s, kind));
                }
            }
            stack.push(ScanTask::Expr(*value));
        }
        Some(Decl::Expr(e)) => stack.push(ScanTask::Expr(*e)),
        Some(Decl::Push { target, value }) => {
            if !is_primed_loop_push(target, sc.interner) && !sc.is_top_diag_port(target) {
                sc.mark_current_effectful();
            }
            for &k in &target.keys {
                stack.push(ScanTask::Expr(k));
            }
            stack.push(ScanTask::Expr(*value));
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            stack.push(ScanTask::BindLocal(*name, LocalKind::KnownLocal));
            push_indexed_tasks(stack, keys, *value, boundaries);
        }
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) => {
            let can_obs = has_annot(&annots, sc.interner, "diagnostic")
                || has_annot(&annots, sc.interner, "log")
                || has_annot(&annots, sc.interner, "law");
            sc.bind_local(*name, LocalKind::NestedFn(inner));
            let next_depth = sc.scope_depth + 1;
            sc.frames.push(OwnerFrame {
                owner: FnOwner::Nested(inner),
                can_observe_loc: can_obs,
                bind_depth: next_depth,
            });
            stack.push(ScanTask::PopFrame);
            push_fn_tasks(stack, params, *body);
        }
        _ => {}
    }
}

fn step_pat(ast: &AstArena, pid: PatId, stack: &mut Vec<ScanTask>) {
    let Some(pat) = ast.pat(pid) else {
        return;
    };
    match pat {
        Pat::Name(sym)
        | Pat::Is {
            binder: Some(sym), ..
        } => stack.push(ScanTask::BindLocal(*sym, LocalKind::UnknownCallable)),
        Pat::Tuple(ps) | Pat::Or(ps) => {
            for &p in ps {
                stack.push(ScanTask::Pat(p));
            }
        }
        Pat::Ctor { fields, .. } | Pat::Record(fields) => {
            for f in fields {
                match f.pat {
                    Some(sub) => stack.push(ScanTask::Pat(sub)),
                    None => stack.push(ScanTask::BindLocal(f.name, LocalKind::UnknownCallable)),
                }
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            for f in fields {
                match f.pat {
                    Some(sub) => stack.push(ScanTask::Pat(sub)),
                    None => stack.push(ScanTask::BindLocal(f.name, LocalKind::UnknownCallable)),
                }
            }
            for &p in positional {
                stack.push(ScanTask::Pat(p));
            }
        }
        Pat::List { items, rest } => {
            for &p in items {
                stack.push(ScanTask::Pat(p));
            }
            if let Some(r) = rest {
                stack.push(ScanTask::BindLocal(*r, LocalKind::UnknownCallable));
            }
        }
        _ => {}
    }
}
