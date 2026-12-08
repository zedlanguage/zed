//! Iterative AST transitions for [`super::scan::UnitScan`].

#![forbid(unsafe_code)]

use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, Expr, ExprId, InitTarget, Param, PatId, Stmt, StmtId, TypeId,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::super::call_loc_hash_ast::{has_annot, peel_annots};
use super::super::call_loc_nested::is_scalar_type_id;
use super::defaults::{is_hof_combinator_name, sym_str};
use super::effect_scope::for_each_pat_binder;
use super::env::{is_primed_loop_push, is_pure_non_callable_expr};
use super::nested::{arg_expr_has_unknown_callback, is_hof_cb_arg_pos};
use super::scan::{FnOwner, LocalKind, OwnerFrame, UnitScan};
use super::scan_refs::{push_annot_arg_tasks, push_indexed_tasks, push_keys};

pub(super) enum ScanTask {
    Expr(ExprId),
    Stmt(StmtId),
    Pat(PatId),
    BindLocal(zed_intern::SymId, LocalKind),
    EnterScope,
    PopScope,
    PushOwner(FnOwner, bool),
    PopFrame,
}

fn param_local_kind(sc: &UnitScan<'_>, ty: Option<TypeId>) -> LocalKind {
    if ty.is_some_and(|tid| is_scalar_type_id(sc.ast, sc.interner, tid)) {
        LocalKind::KnownLocal
    } else {
        LocalKind::UnknownCallable
    }
}

pub(super) fn push_fn_tasks(
    sc: &mut UnitScan<'_>,
    stack: &mut Vec<ScanTask>,
    owner_info: Option<(DeclId, FnOwner, bool)>,
    params: &[Param],
    body: ExprId,
) {
    stack.push(ScanTask::PopScope);
    if let Some((_, body_owner, can_obs)) = owner_info {
        stack.push(ScanTask::PopFrame);
        stack.push(ScanTask::Expr(body));
        stack.push(ScanTask::PushOwner(body_owner, can_obs));
    } else {
        stack.push(ScanTask::Expr(body));
    }
    for p in params.iter().rev() {
        let kind = param_local_kind(sc, p.ty);
        stack.push(ScanTask::BindLocal(p.name, kind));
        if let Some(def) = p.default {
            if let Some((decl_id, body_owner, can_obs)) = owner_info {
                let pd = FnOwner::ParamDefault(decl_id, p.name);
                if can_obs {
                    sc.loc_callers_of.entry(pd).or_default().push(body_owner);
                }
                stack.extend([
                    ScanTask::PopFrame,
                    ScanTask::Expr(def),
                    ScanTask::PushOwner(pd, can_obs),
                ]);
            } else {
                stack.push(ScanTask::Expr(def));
            }
        }
    }
    stack.push(ScanTask::EnterScope);
}

pub(super) fn push_struct_default_tasks(
    sc: &UnitScan<'_>,
    stack: &mut Vec<ScanTask>,
    struct_decl: DeclId,
) {
    let Some(fields) = sc.struct_flat_fields(struct_decl) else {
        return;
    };
    if !fields.iter().any(|f| f.is_own && f.default.is_some()) {
        return;
    }
    stack.push(ScanTask::PopScope);
    for f in fields.iter().rev() {
        let kind = param_local_kind(sc, Some(f.ty));
        stack.push(ScanTask::BindLocal(f.name, kind));
        if f.is_own
            && let Some(def) = f.default
        {
            stack.extend([
                ScanTask::PopFrame,
                ScanTask::Expr(def),
                ScanTask::PushOwner(FnOwner::StructDefault(struct_decl, f.name), false),
            ]);
        }
    }
    stack.push(ScanTask::EnterScope);
}

fn local_kind_for_rhs(sc: &UnitScan<'_>, mut value: ExprId) -> LocalKind {
    loop {
        match sc.ast.expr(value) {
            Some(
                Expr::Annotated { expr, .. }
                | Expr::WithFacet { base: expr, .. }
                | Expr::Without { base: expr, .. },
            ) => {
                value = *expr;
            }
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => value = *t,
            Some(Expr::Name(s)) => {
                return if sc.is_local_unknown_callable(*s) {
                    LocalKind::UnknownCallable
                } else {
                    LocalKind::KnownLocal
                };
            }
            Some(Expr::Lambda { .. }) => return LocalKind::KnownLocal,
            Some(e) if is_pure_non_callable_expr(e) => return LocalKind::KnownLocal,
            _ => return LocalKind::UnknownCallable,
        }
    }
}

pub(super) fn run_scan(sc: &mut UnitScan<'_>, stack: &mut Vec<ScanTask>, kids: &mut Vec<ExprId>) {
    while let Some(task) = stack.pop() {
        match task {
            ScanTask::EnterScope => sc.enter_scope(),
            ScanTask::PopScope => sc.pop_scope(),
            ScanTask::PushOwner(owner, can_observe_loc) => {
                sc.frames.push(OwnerFrame {
                    owner,
                    can_observe_loc,
                    bind_depth: sc.scope_depth,
                });
            }
            ScanTask::PopFrame => {
                sc.frames.pop();
            }
            ScanTask::BindLocal(sym, kind) => sc.bind_local(sym, kind),
            ScanTask::Pat(pid) => {
                for_each_pat_binder(sc.ast, pid, |sym| {
                    stack.push(ScanTask::BindLocal(sym, LocalKind::UnknownCallable));
                });
            }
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

fn step_call_scan(
    sc: &mut UnitScan<'_>,
    callee: ExprId,
    args: &[CallArg],
    stack: &mut Vec<ScanTask>,
) -> bool {
    match sc.ast.expr(callee) {
        Some(Expr::Name(s)) => {
            let cname = sym_str(sc.interner, *s);
            if let Some(struct_decl) = sc.resolve_struct_ctor(*s) {
                sc.record_struct_ctor_call(struct_decl, args);
            } else {
                if sc.is_local_unknown_callable(*s)
                    || (is_hof_combinator_name(cname)
                        && args_have_unknown_callable(sc, cname, args))
                {
                    sc.mark_current_effectful();
                }
                sc.record_call_callee(*s, args, true, false);
            }
            record_punned_args(sc, args);
            for a in args {
                if let Some(v) = a.value {
                    stack.push(ScanTask::Expr(v));
                }
            }
            true
        }
        Some(Expr::Lambda { .. }) => {
            record_punned_args(sc, args);
            false
        }
        _ => {
            sc.mark_current_effectful();
            record_punned_args(sc, args);
            false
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
            if step_call_scan(sc, *callee, args, stack) {
                return;
            }
        }
        Expr::WithFacet { args, .. } => record_punned_args(sc, args),
        Expr::Without {
            args: Some(args), ..
        } => record_punned_args(sc, args),
        Expr::Annotated { annots, .. } => {
            for a in annots {
                record_punned_args(sc, &a.args);
                stack.extend(
                    a.args
                        .iter()
                        .filter_map(|arg| arg.value.map(ScanTask::Expr)),
                );
            }
        }
        Expr::MethodCall { method, args, .. } => {
            let mname = sym_str(sc.interner, *method);
            if sc.is_local_unknown_callable(*method)
                || (is_hof_combinator_name(mname) && args_have_unknown_callable(sc, mname, args))
            {
                sc.mark_current_effectful();
            }
            sc.record_call_callee(*method, args, false, true);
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
            for f in fields.iter().filter(|f| f.value.is_none()) {
                sc.record_sym_ref(f.name, true);
            }
        }
        _ if step_expr_scoped(sc, expr, stack) => return,
        _ => {}
    }
    kids.clear();
    push_non_block_children(expr, kids);
    stack.extend(kids.iter().copied().map(ScanTask::Expr));
}

fn step_expr_scoped(sc: &mut UnitScan<'_>, expr: &Expr, stack: &mut Vec<ScanTask>) -> bool {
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
        Expr::Lambda { params, body } => push_fn_tasks(sc, stack, None, params, *body),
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

fn args_have_unknown_callable(sc: &mut UnitScan<'_>, hof_name: &str, args: &[CallArg]) -> bool {
    let last_idx = args.len().saturating_sub(1);
    for (i, a) in args.iter().enumerate() {
        let Some(v) = a.value else {
            if a.label.is_some_and(|s| sc.is_local_unknown_callable(s)) {
                return true;
            }
            continue;
        };
        let is_cb = is_hof_cb_arg_pos(sc.interner, hof_name, a, i, last_idx);
        if arg_expr_has_unknown_callback(sc, v, is_cb) {
            return true;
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
            let kind = local_kind_for_rhs(sc, *value);
            for t in targets {
                if let BindTarget::Name(s) = t {
                    stack.push(ScanTask::BindLocal(*s, kind));
                }
            }
            stack.push(ScanTask::Expr(*value));
            return;
        }
        Some(Stmt::Initial { target, value, .. }) => {
            let kind = local_kind_for_rhs(sc, *value);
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
        Some(Stmt::Emit { .. }) => {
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
    for a in &annots {
        record_punned_args(sc, &a.args);
    }
    push_annot_arg_tasks(stack, &annots);
    match sc.ast.decl(inner) {
        Some(Decl::Bind { targets, value, .. }) => {
            let kind = local_kind_for_rhs(sc, *value);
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
        Some(Decl::Struct { name, fields, .. }) => {
            sc.ensure_struct_fields_registered(inner, fields);
            sc.bind_struct(*name, inner);
            push_struct_default_tasks(sc, stack, inner);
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
            let is_method = matches!(sc.ast.decl(inner), Some(Decl::Method { .. }));
            let can_obs = has_annot(&annots, sc.interner, "diagnostic")
                || has_annot(&annots, sc.interner, "log")
                || has_annot(&annots, sc.interner, "law");
            sc.register_nested_fn_defaults(inner, params, is_method);
            sc.bind_local(*name, LocalKind::NestedFn(inner));
            push_fn_tasks(
                sc,
                stack,
                Some((inner, FnOwner::Nested(inner), can_obs)),
                params,
                *body,
            );
        }
        _ => {}
    }
}
