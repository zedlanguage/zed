//! Compound expression, statement, block-local declaration, and pattern
//! traversal helpers for [`crate::elab::lower_closure`].

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, BoundaryItem, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Pat,
    PatId, PushTarget, Stmt, StmtId,
};

use crate::elab::lower_closure::{CapWork, CaptureInputs, CaptureScratch};
use crate::elab::unwrap_annotated;
use crate::infer_step::PunSite;

pub(crate) fn visit_compound_expr(
    eid: ExprId,
    span: Span,
    expr: &Expr,
    scratch: &mut CaptureScratch,
) {
    match expr {
        Expr::Call { callee: b, args }
        | Expr::MethodCall {
            receiver: b, args, ..
        }
        | Expr::MutMethodCall {
            receiver: b, args, ..
        }
        | Expr::WithFacet { base: b, args, .. } => {
            push_call_args(eid, args, scratch);
            scratch.push_work(CapWork::Expr(*b));
        }
        Expr::Without { base, args, .. } => {
            if let Some(a) = args {
                push_call_args(eid, a, scratch);
            }
            scratch.push_work(CapWork::Expr(*base));
        }
        Expr::Remap(r) => crate::elab::lower_expr_remap::visit_remap_captures(r, scratch),
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        }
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
            for (idx, f) in fields.iter().enumerate().rev() {
                if let Some(v) = f.value {
                    scratch.push_work(CapWork::Expr(v));
                } else {
                    let site = PunSite::RecordField(eid, u32::try_from(idx).unwrap_or(u32::MAX));
                    scratch.push_work(CapWork::PunArg(f.name, Some(site)));
                }
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                scratch.push_work(CapWork::Expr(u.value));
            }
            scratch.push_work(CapWork::Expr(*base));
        }
        _ => visit_control_expr(eid, span, expr, scratch),
    }
}

fn visit_control_expr(eid: ExprId, span: Span, expr: &Expr, scratch: &mut CaptureScratch) {
    match expr {
        Expr::Block { stmts, tail } => {
            scratch.push_work(CapWork::PopBoundScope);
            push_opt_expr(*tail, scratch);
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
                push_opt_expr(p.default, scratch);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            push_opt_expr(*else_branch, scratch);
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
        other => visit_match_or_gen_expr(span, other, scratch),
    }
}

fn visit_match_or_gen_expr(span: Span, expr: &Expr, scratch: &mut CaptureScratch) {
    match expr {
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                scratch.push_work(CapWork::PopBoundScope);
                scratch.push_work(CapWork::Expr(arm.body));
                push_opt_expr(arm.guard, scratch);
                scratch.push_work(CapWork::Pat(arm.pat));
                scratch.push_work(CapWork::PushBoundScope);
            }
            scratch.push_work(CapWork::Expr(*scrutinee));
        }
        Expr::For { gens, guard, body } => push_for_work(gens, *guard, *body, scratch),
        Expr::Loop { step_var, body } => {
            scratch.push_work(CapWork::PopBoundScope);
            scratch.push_work(CapWork::Expr(*body));
            if let Some(step) = *step_var {
                scratch.push_work(CapWork::BindName(step, span));
            }
            scratch.push_work(CapWork::PushBoundScope);
        }
        _ => {}
    }
}

fn push_for_work(
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    scratch: &mut CaptureScratch,
) {
    scratch.push_work(CapWork::PopBoundScope);
    scratch.push_work(CapWork::Expr(body));
    push_opt_expr(guard, scratch);
    for g in gens.iter().rev() {
        for b in g.binders.iter().rev() {
            if let BindTarget::Name(sym) = *b {
                scratch.push_work(CapWork::BindName(sym, g.span));
            }
        }
        scratch.push_work(CapWork::Expr(g.iter));
    }
    scratch.push_work(CapWork::PushBoundScope);
}

fn push_opt_expr(opt: Option<ExprId>, scratch: &mut CaptureScratch) {
    if let Some(e) = opt {
        scratch.push_work(CapWork::Expr(e));
    }
}

fn push_call_args(eid: ExprId, args: &[CallArg], scratch: &mut CaptureScratch) {
    for (idx, arg) in args.iter().enumerate().rev() {
        if let Some(val) = arg.value {
            scratch.push_work(CapWork::Expr(val));
        } else if let Some(sym) = arg.label {
            let site = PunSite::CallArg(eid, u32::try_from(idx).unwrap_or(u32::MAX));
            scratch.push_work(CapWork::PunArg(sym, Some(site)));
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
        crate::elab::corpus_helpers::bind_capture_param_slice(
            inputs,
            params,
            bound_names,
            scratch,
            Some(eid),
            None,
        );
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
        crate::elab::corpus_helpers::bind_capture_param_slice(
            inputs,
            params,
            bound_names,
            scratch,
            None,
            Some(did),
        );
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
        Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e) => scratch.push_work(CapWork::Expr(*e)),
        Stmt::Push { target, value } => push_push_work(target, *value, scratch),
        Stmt::Emit { target, value } => match target {
            Some(t) => push_push_work(t, *value, scratch),
            None => scratch.push_work(CapWork::Expr(*value)),
        },
        Stmt::Initial { target, value, .. } => {
            let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            push_initial_work(target, *value, span, scratch);
        }
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => {
            let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            push_indexed_def_work(*name, keys, *value, boundaries, span, scratch);
        }
        Stmt::Decl(raw_did) => visit_stmt_decl(inputs, *raw_did, bound_names, scratch),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_push_work(target: &PushTarget, value: ExprId, scratch: &mut CaptureScratch) {
    scratch.push_work(CapWork::Expr(value));
    for &key in target.keys.iter().rev() {
        scratch.push_work(CapWork::Expr(key));
    }
    if let Some(&first) = target.path.first() {
        scratch.push_work(CapWork::PunArg(first, None));
    }
}

fn push_initial_work(target: &InitTarget, value: ExprId, span: Span, scratch: &mut CaptureScratch) {
    match target {
        InitTarget::Typed { name, .. } => {
            scratch.push_work(CapWork::BindName(*name, span));
            scratch.push_work(CapWork::Expr(value));
        }
        InitTarget::Names(names) => {
            for &name in names.iter().rev() {
                scratch.push_work(CapWork::BindName(name, span));
            }
            scratch.push_work(CapWork::Expr(value));
        }
        InitTarget::FrameBoundary {
            loop_name, keys, ..
        } => {
            push_scoped_index_work(keys, value, scratch);
            scratch.push_work(CapWork::PunArg(*loop_name, None));
        }
        InitTarget::Indexed { name, keys } => {
            push_scoped_index_work(keys, value, scratch);
            scratch.push_work(CapWork::PunArg(*name, None));
        }
    }
}

fn push_indexed_def_work(
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    span: Span,
    scratch: &mut CaptureScratch,
) {
    for b in boundaries.iter().rev() {
        push_scoped_index_work(&b.keys, b.value, scratch);
    }
    push_scoped_index_work(keys, value, scratch);
    scratch.push_work(CapWork::BindName(name, span));
}

fn push_scoped_index_work(keys: &[IndexKey], value: ExprId, scratch: &mut CaptureScratch) {
    scratch.push_work(CapWork::PopBoundScope);
    scratch.push_work(CapWork::Expr(value));
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound {
                name,
                iter,
                span: kspan,
            } => {
                scratch.push_work(CapWork::BindName(name, kspan));
                scratch.push_work(CapWork::Expr(iter));
            }
            IndexKey::Expr { expr, .. } => scratch.push_work(CapWork::Expr(expr)),
        }
    }
    scratch.push_work(CapWork::PushBoundScope);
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
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            let span = inputs.ast.decl_span(did).unwrap_or_else(Span::synthetic);
            push_indexed_def_work(*name, keys, *value, boundaries, span, scratch);
        }
        Decl::Push { target, value } => push_push_work(target, *value, scratch),
        Decl::Expr(e) => scratch.push_work(CapWork::Expr(*e)),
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
            if let Some(Resolution::Single(d)) = inputs.resolved.pat_resolution(pid) {
                scratch.mark_bound(*d);
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            visit_pat_fields(inputs, fields, bound_names, scratch);
            positional
                .iter()
                .rev()
                .for_each(|&s| scratch.push_work(CapWork::Pat(s)));
        }
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            visit_pat_fields(inputs, fields, bound_names, scratch);
        }
        Pat::List { items, rest } => {
            if let Some(sym) = rest {
                bound_names.push(*sym);
                let sp = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
                let rsp = if items.is_empty() {
                    sp
                } else {
                    Span::new(sp.file, sp.end, sp.end)
                };
                if let Some(&d) = inputs.binder_defs.get(&(*sym, rsp)) {
                    scratch.mark_bound(d);
                }
            }
            items
                .iter()
                .rev()
                .for_each(|&s| scratch.push_work(CapWork::Pat(s)));
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            items
                .iter()
                .rev()
                .for_each(|&s| scratch.push_work(CapWork::Pat(s)));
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
            continue;
        }
        bound_names.push(f.name);
        if let Some(&d) = inputs.binder_defs.get(&(f.name, f.span)) {
            scratch.mark_bound(d);
        }
    }
}
