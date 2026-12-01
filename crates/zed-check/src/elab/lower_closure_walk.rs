//! Compound expression, statement, block-local declaration, and pattern
//! traversal helpers for [`crate::elab::lower_closure`].

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Param, Pat, PatId, Stmt, StmtId,
};

use crate::elab::lower_closure::{CapWork, CaptureInputs, CaptureScratch};
use crate::elab::unwrap_annotated;

pub(crate) fn visit_compound_expr(eid: ExprId, expr: &Expr, scratch: &mut CaptureScratch) {
    match expr {
        Expr::Call { callee, args } => {
            push_call_args(args, scratch);
            scratch.push_work(CapWork::Expr(*callee));
        }
        Expr::MethodCall { receiver, args, .. } => {
            push_call_args(args, scratch);
            scratch.push_work(CapWork::Expr(*receiver));
        }
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::Display(zed_syntax::ast::DisplayExpr::Set(items)) => {
            for &it in items.iter().rev() {
                scratch.push_work(CapWork::Expr(it));
            }
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Map(entries)) => {
            for &(k, v) in entries.iter().rev() {
                scratch.push_work(CapWork::Expr(v));
                scratch.push_work(CapWork::Expr(k));
            }
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => {}
        Expr::Record(fields) => {
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    scratch.push_work(CapWork::Expr(v));
                } else {
                    scratch.push_work(CapWork::PunArg(f.name));
                }
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                scratch.push_work(CapWork::Expr(u.value));
            }
            scratch.push_work(CapWork::Expr(*base));
        }
        _ => visit_control_expr(eid, expr, scratch),
    }
}

fn visit_control_expr(eid: ExprId, expr: &Expr, scratch: &mut CaptureScratch) {
    match expr {
        Expr::Block { stmts, tail } => {
            scratch.push_work(CapWork::PopBoundScope);
            if let Some(t) = tail {
                scratch.push_work(CapWork::Expr(*t));
            }
            for &sid in stmts.iter().rev() {
                scratch.push_work(CapWork::Stmt(sid));
            }
            scratch.push_work(CapWork::PushBoundScope);
        }
        Expr::Lambda { params, body } => {
            scratch.push_work(CapWork::PopBoundScope);
            scratch.push_work(CapWork::Expr(*body));
            scratch.push_work(CapWork::BindLambdaParams(eid));
            scratch.push_work(CapWork::PushBoundScope);
            for p in params.iter().rev() {
                if let Some(def_e) = p.default {
                    scratch.push_work(CapWork::Expr(def_e));
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = else_branch {
                scratch.push_work(CapWork::Expr(*eb));
            }
            scratch.push_work(CapWork::Expr(*then_branch));
            scratch.push_work(CapWork::Expr(*cond));
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms.iter().rev() {
                scratch.push_work(CapWork::PopBoundScope);
                scratch.push_work(CapWork::Expr(arm.body));
                if let Some(pid) = arm.pat {
                    scratch.push_work(CapWork::Pat(pid));
                }
                scratch.push_work(CapWork::PushBoundScope);
            }
            scratch.push_work(CapWork::Expr(*base));
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                scratch.push_work(CapWork::PopBoundScope);
                scratch.push_work(CapWork::Expr(arm.body));
                if let Some(g) = arm.guard {
                    scratch.push_work(CapWork::Expr(g));
                }
                scratch.push_work(CapWork::Pat(arm.pat));
                scratch.push_work(CapWork::PushBoundScope);
            }
            scratch.push_work(CapWork::Expr(*scrutinee));
        }
        _ => {}
    }
}

fn push_call_args(args: &[CallArg], scratch: &mut CaptureScratch) {
    for arg in args.iter().rev() {
        if let Some(val) = arg.value {
            scratch.push_work(CapWork::Expr(val));
        } else if let Some(sym) = arg.label {
            scratch.push_work(CapWork::PunArg(sym));
        }
    }
}

pub(crate) fn bind_lambda_params(
    inputs: &CaptureInputs<'_>,
    eid: ExprId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    if let Some(Expr::Lambda { params, .. }) = inputs.ast.expr(eid) {
        bind_param_slice(inputs, params, bound_names, scratch);
    }
}

pub(crate) fn bind_decl_params(
    inputs: &CaptureInputs<'_>,
    did: DeclId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    if let Some(Decl::Function { params, .. } | Decl::Method { params, .. }) = inputs.ast.decl(did)
    {
        bind_param_slice(inputs, params, bound_names, scratch);
    }
}

fn bind_param_slice(
    inputs: &CaptureInputs<'_>,
    params: &[Param],
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    for p in params {
        bound_names.push(p.name);
        if let Some(&def_id) = inputs.binder_defs.get(&(p.name, p.span)) {
            scratch.mark_bound(def_id);
        }
    }
}

pub(crate) fn visit_stmt(
    inputs: &CaptureInputs<'_>,
    sid: StmtId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Bind { value, .. } => {
            scratch.push_work(CapWork::BindStmtTargets(sid));
            scratch.push_work(CapWork::Expr(*value));
        }
        Stmt::Return(exprs) => {
            for &e in exprs.iter().rev() {
                scratch.push_work(CapWork::Expr(e));
            }
        }
        Stmt::Expr(e) | Stmt::Push { value: e, .. } => scratch.push_work(CapWork::Expr(*e)),
        Stmt::Decl(raw_did) => visit_stmt_decl(inputs, *raw_did, bound_names, scratch),
        Stmt::Error => {}
    }
}

fn visit_stmt_decl(
    inputs: &CaptureInputs<'_>,
    raw_did: DeclId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    let did = unwrap_annotated(inputs.ast, raw_did);
    let Some(decl) = inputs.ast.decl(did) else {
        return;
    };
    match decl {
        Decl::Bind { value, .. } => {
            scratch.push_work(CapWork::BindDeclTargets(did));
            scratch.push_work(CapWork::Expr(*value));
        }
        Decl::Function {
            name, params, body, ..
        }
        | Decl::Method {
            name, params, body, ..
        } => {
            bound_names.push(*name);
            if let Some(def_id) = inputs.resolved.decl_def(did) {
                scratch.mark_bound(def_id);
            }
            scratch.push_work(CapWork::PopBoundScope);
            scratch.push_work(CapWork::Expr(*body));
            scratch.push_work(CapWork::BindDeclParams(did));
            scratch.push_work(CapWork::PushBoundScope);
            for p in params.iter().rev() {
                if let Some(def_e) = p.default {
                    scratch.push_work(CapWork::Expr(def_e));
                }
            }
        }
        Decl::Expr(e) | Decl::Push { value: e, .. } => scratch.push_work(CapWork::Expr(*e)),
        _ => {}
    }
}

pub(crate) fn bind_stmt_targets(
    inputs: &CaptureInputs<'_>,
    sid: StmtId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    if let Some(Stmt::Bind { targets, .. }) = inputs.ast.stmt(sid) {
        let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        bind_target_slice(inputs, targets, span, bound_names, scratch);
    }
}

pub(crate) fn bind_decl_targets(
    inputs: &CaptureInputs<'_>,
    did: DeclId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    if let Some(Decl::Bind { targets, .. }) = inputs.ast.decl(did) {
        let span = inputs.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        bind_target_slice(inputs, targets, span, bound_names, scratch);
    }
}

fn bind_target_slice(
    inputs: &CaptureInputs<'_>,
    targets: &[BindTarget],
    span: Span,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    for target in targets {
        if let BindTarget::Name(sym) = *target {
            bound_names.push(sym);
            if let Some(&def_id) = inputs.binder_defs.get(&(sym, span)) {
                scratch.mark_bound(def_id);
            }
        }
    }
}

pub(crate) fn visit_pat(
    inputs: &CaptureInputs<'_>,
    pid: PatId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    let Some(pat) = inputs.ast.pat(pid) else {
        return;
    };
    match pat {
        Pat::Name(sym)
        | Pat::Is {
            binder: Some(sym), ..
        } => {
            bound_names.push(*sym);
            if let Some(Resolution::Single(def_id)) = inputs.resolved.pat_resolution(pid) {
                scratch.mark_bound(*def_id);
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            visit_pat_fields(inputs, fields, bound_names, scratch);
            for &sub in positional.iter().rev() {
                scratch.push_work(CapWork::Pat(sub));
            }
        }
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            visit_pat_fields(inputs, fields, bound_names, scratch);
        }
        Pat::List { items, rest } => {
            if let Some(sym) = rest {
                bound_names.push(*sym);
                let span = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
                let rest_span = if items.is_empty() {
                    span
                } else {
                    Span::new(span.file, span.end, span.end)
                };
                if let Some(&def_id) = inputs.binder_defs.get(&(*sym, rest_span)) {
                    scratch.mark_bound(def_id);
                }
            }
            for &sub in items.iter().rev() {
                scratch.push_work(CapWork::Pat(sub));
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for &sub in items.iter().rev() {
                scratch.push_work(CapWork::Pat(sub));
            }
        }
        _ => {}
    }
}

fn visit_pat_fields(
    inputs: &CaptureInputs<'_>,
    fields: &[zed_syntax::ast::PatField],
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    for f in fields.iter().rev() {
        if let Some(sub) = f.pat {
            scratch.push_work(CapWork::Pat(sub));
        } else {
            bound_names.push(f.name);
            if let Some(&def_id) = inputs.binder_defs.get(&(f.name, f.span)) {
                scratch.mark_bound(def_id);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use crate::elab::build_binder_index;
    use crate::elab::lower_closure::compute_lambda_captures;
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn closure_walk_handles_missing_ids_error_stmt_and_list_pat_without_rest() {
        let mut interner = Interner::new();
        let src = "\
type Unused = int;
f(xs: [int], r: { a: int }) -> int = {
    g = () -> {
        ;
        local k = 1;
        h(z: int) -> int = k + z;
        _ = match r { { a } -> a };
        _ = match xs { [x, y] -> x + y, [hd, ...tl] -> hd + tl.len(), _ -> 0 };
        h(1)
    };
    g()
};
";
        let (p, r, _t) = check_module_source(FileId(0), src, &mut interner);
        let empty_binders = FastHashMap::default();
        let inputs = CaptureInputs {
            ast: &p.arena,
            resolved: &r,
            binder_defs: &empty_binders,
            outer_locals: &FastHashMap::default(),
            outer_scope_syms: &FastHashMap::default(),
            has_this: false,
        };
        let mut scratch = CaptureScratch::with_defs(r.defs.len());
        let mut bound = Vec::new();
        bind_lambda_params(&inputs, ExprId(999_999), &mut bound, &mut scratch);
        bind_decl_params(&inputs, DeclId(999_999), &mut bound, &mut scratch);
        bind_stmt_targets(&inputs, StmtId(999_999), &mut bound, &mut scratch);
        bind_decl_targets(&inputs, DeclId(999_999), &mut bound, &mut scratch);
        visit_stmt(&inputs, StmtId(999_999), &mut bound, &mut scratch);
        visit_stmt_decl(&inputs, DeclId(999_999), &mut bound, &mut scratch);
        visit_pat(&inputs, PatId(999_999), &mut bound, &mut scratch);
        assert!(bound.is_empty());
        for &did in &p.top_decls {
            if let Some(Decl::Function { body, .. }) = p.arena.decl(did) {
                let cap = compute_lambda_captures(&inputs, &[], *body, &mut scratch);
                assert!(!cap.captures_this);
            }
        }
        let binder_defs = build_binder_index(&r);
        let inputs_full = CaptureInputs {
            binder_defs: &binder_defs,
            ..inputs
        };
        for &did in &p.top_decls {
            if let Some(Decl::Function { body, .. }) = p.arena.decl(did) {
                let cap = compute_lambda_captures(&inputs_full, &[], *body, &mut scratch);
                assert!(!cap.captures_this);
            }
        }
    }
}
