//! Receiver shape inference, overload-safe return-kind indexing, and
//! pattern-binder detection for the `@erased` ghost-field checker.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId, Pat, PatId, TypeId};

use super::model::SpecContext;
use super::nested_decls::pat_binds_any;
use super::recv_block::resolve_block_recv_kind;
use super::struct_coerce::check_struct_to_record_coercion;
use super::type_scope::resolve_type_kind_in;
use super::walk::{
    CallableOrigin, ErasedIndex, WalkState, WalkTask, check_field_read, type_contains_arrow,
};

/// Known receiver shape tracked through variables, struct fields, arrays, and calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RecvKind {
    Struct(DeclId),
    ArrayOf(DeclId),
    /// Proven non-struct anonymous record literal (`Expr::Record`, or `with` updates on one).
    LiteralRecord,
    /// Open structural record type (`Type::Record`) that may hold a struct via width subtyping.
    AnonRecord,
}

/// Combines an explicit type annotation's [`RecvKind`] with an inferred RHS
/// [`RecvKind`], preventing an open structural `Type::Record` annotation from
/// downgrading a `Struct` or a proven `LiteralRecord` (`R6-R9-U2`).
pub(super) fn merge_bind_recv_kind(
    explicit: Option<RecvKind>,
    inferred: Option<RecvKind>,
) -> Option<RecvKind> {
    match explicit {
        Some(RecvKind::AnonRecord) => inferred.or(Some(RecvKind::AnonRecord)),
        Some(other) => Some(other),
        None => inferred,
    }
}

#[derive(Clone, Copy)]
pub(super) enum RecvStep {
    Method(SymId),
    Field(SymId),
    Index,
}

enum StepResult {
    Continue,
    Leaf(RecvKind),
    Fail,
}

pub(super) fn resolve_recv_leaf(state: &WalkState<'_>, expr: &Expr) -> Option<RecvKind> {
    match expr {
        Expr::This => state.this_struct.map(RecvKind::Struct),
        Expr::Name(sym) => state.var_structs.get(sym).copied().flatten(),
        Expr::Record(_) => Some(RecvKind::LiteralRecord),
        Expr::Call { callee, .. } => match state.ast.expr(*callee) {
            Some(Expr::Name(sym)) if state.var_structs.contains_key(sym) => None,
            Some(Expr::Name(sym)) => state
                .struct_scope
                .get(*sym)
                .map(RecvKind::Struct)
                .or_else(|| state.index.fn_return_kinds.get(sym).copied().flatten()),
            _ => None,
        },
        _ => None,
    }
}

fn expand_recv_branches(
    ast: &AstArena,
    expr: &Expr,
    steps: Vec<RecvStep>,
    pending: &mut Vec<(ExprId, Vec<RecvStep>)>,
) -> Option<StepResult> {
    match expr {
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            if let Some(el) = else_branch {
                pending.push((*el, steps.clone()));
            }
            pending.push((*then_branch, steps));
            Some(StepResult::Continue)
        }
        Expr::Match { arms, .. } if !arms.is_empty() => {
            if arms.iter().any(|a| pat_binds_any(ast, a.pat)) {
                return Some(StepResult::Fail);
            }
            for arm in arms {
                pending.push((arm.body, steps.clone()));
            }
            Some(StepResult::Continue)
        }
        Expr::Else { expr, arms } => {
            if arms
                .iter()
                .any(|a| a.pat.is_some_and(|p| pat_binds_any(ast, p)))
            {
                return Some(StepResult::Fail);
            }
            for arm in arms {
                pending.push((arm.body, steps.clone()));
            }
            pending.push((*expr, steps));
            Some(StepResult::Continue)
        }
        _ => None,
    }
}

fn expand_recv_expr(
    state: &WalkState<'_>,
    expr_id: ExprId,
    mut steps: Vec<RecvStep>,
    pending: &mut Vec<(ExprId, Vec<RecvStep>)>,
) -> StepResult {
    let Some(expr) = state.ast.expr(expr_id) else {
        return StepResult::Fail;
    };
    match expr {
        Expr::MethodCall {
            receiver, method, ..
        } => {
            steps.push(RecvStep::Method(*method));
            pending.push((*receiver, steps));
            return StepResult::Continue;
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            steps.push(RecvStep::Field(*field));
            pending.push((*receiver, steps));
            return StepResult::Continue;
        }
        Expr::Index { receiver, .. } => {
            steps.push(RecvStep::Index);
            pending.push((*receiver, steps));
            return StepResult::Continue;
        }
        Expr::Block {
            stmts,
            tail: Some(t),
        } => {
            if stmts.is_empty() {
                pending.push((*t, steps));
                return StepResult::Continue;
            }
            let Some(mut kind) = resolve_block_recv_kind(state, stmts, *t) else {
                return StepResult::Fail;
            };
            while let Some(step) = steps.pop() {
                let Some(next) = apply_recv_step(state, kind, step) else {
                    return StepResult::Fail;
                };
                kind = next;
            }
            return StepResult::Leaf(kind);
        }
        Expr::With { base: t, .. }
        | Expr::WithFacet { base: t, .. }
        | Expr::Without { base: t, .. }
        | Expr::Annotated { expr: t, .. } => {
            pending.push((*t, steps));
            return StepResult::Continue;
        }
        _ => {
            if let Some(res) = expand_recv_branches(state.ast, expr, steps.clone(), pending) {
                return res;
            }
        }
    }
    let Some(mut kind) = resolve_recv_leaf(state, expr) else {
        return StepResult::Fail;
    };
    while let Some(step) = steps.pop() {
        let Some(next) = apply_recv_step(state, kind, step) else {
            return StepResult::Fail;
        };
        kind = next;
    }
    StepResult::Leaf(kind)
}

pub(super) fn infer_receiver_kind(state: &WalkState<'_>, root: ExprId) -> Option<RecvKind> {
    let mut pending: Vec<(ExprId, Vec<RecvStep>)> = vec![(root, Vec::new())];
    let mut resolved: Option<RecvKind> = None;
    while let Some((expr_id, steps)) = pending.pop() {
        match expand_recv_expr(state, expr_id, steps, &mut pending) {
            StepResult::Continue => {}
            StepResult::Fail => return None,
            StepResult::Leaf(kind) => match resolved {
                None => resolved = Some(kind),
                Some(prev) if prev != kind => return None,
                Some(_) => {}
            },
        }
    }
    resolved
}

pub(super) fn apply_recv_step(
    state: &WalkState<'_>,
    kind: RecvKind,
    step: RecvStep,
) -> Option<RecvKind> {
    match (kind, step) {
        (RecvKind::Struct(s), RecvStep::Method(m)) => {
            if state.var_structs.contains_key(&m) {
                return None;
            }
            state
                .index
                .method_return_kinds
                .get(&(s, m))
                .copied()
                .flatten()
        }
        (RecvKind::Struct(s), RecvStep::Field(f)) => state.index.field_kinds.get(&(s, f)).copied(),
        (RecvKind::ArrayOf(s), RecvStep::Index) => Some(RecvKind::Struct(s)),
        _ => None,
    }
}

pub(super) fn infer_receiver_struct(state: &WalkState<'_>, root: ExprId) -> Option<DeclId> {
    match infer_receiver_kind(state, root) {
        Some(RecvKind::Struct(d)) => Some(d),
        _ => None,
    }
}

pub(super) fn resolve_index_kinds(
    ast: &AstArena,
    index: &mut ErasedIndex,
    pending_struct_fields: &[(DeclId, DeclId, SymId, TypeId)],
    pending_fn_rets: &[(SymId, Option<TypeId>)],
    pending_method_rets: &[(SymId, SymId, Option<TypeId>, DeclId)],
) {
    for &(struct_decl, owner_decl, field_sym, ty_id) in pending_struct_fields {
        if let Some(kind) = resolve_type_kind_in(ast, index, None, Some(owner_decl), ty_id) {
            index.field_kinds.insert((struct_decl, field_sym), kind);
        }
    }
    for &(fn_name, rt) in pending_fn_rets {
        let kind = rt.and_then(|t| resolve_type_kind_in(ast, index, None, None, t));
        index
            .fn_return_kinds
            .entry(fn_name)
            .and_modify(|prev| {
                if *prev != kind {
                    *prev = None;
                }
            })
            .or_insert(kind);
    }
    for &(recv, method_name, rt, mdecl) in pending_method_rets {
        if let Some(&recv_decl) = index.top_structs.get(&recv) {
            let kind = rt.and_then(|t| resolve_type_kind_in(ast, index, None, None, t));
            index
                .method_return_kinds
                .entry((recv_decl, method_name))
                .and_modify(|prev| {
                    if *prev != kind {
                        *prev = None;
                    }
                })
                .or_insert(kind);
            index
                .top_method_decls
                .entry((recv_decl, method_name))
                .and_modify(|prev| *prev = None)
                .or_insert(Some(mdecl));
        }
    }
    for (&(_recv, method_name), slot) in &mut index.method_return_kinds {
        if let Some(&fn_kind) = index.fn_return_kinds.get(&method_name)
            && *slot != fn_kind
        {
            *slot = None;
        }
    }
}

pub(super) fn step_pat(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: PatId,
    ctx: SpecContext,
    scrut_kind: Option<RecvKind>,
    scrut_origin: CallableOrigin,
) {
    let Some(pat) = state.ast.pat(id) else {
        return;
    };
    let span = state.ast.pat_span(id).unwrap_or_else(Span::synthetic);
    let scrut_struct = match scrut_kind {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    };
    match pat {
        Pat::Name(sym) => stack.push(WalkTask::BindLocal(*sym, scrut_kind, false, scrut_origin)),
        Pat::Is {
            binder: Some(sym),
            ty,
        } => step_pat_is(state, stack, *sym, *ty, span, ctx, scrut_kind, scrut_origin),
        Pat::Ctor { path, fields } => {
            let ctor_decl = path
                .last()
                .and_then(|s| state.struct_scope.get(*s))
                .or(scrut_struct);
            step_pat_fields(
                state,
                stack,
                fields,
                ctx,
                ctor_decl.map(RecvKind::Struct),
                ctor_decl,
                true,
                scrut_origin,
            );
        }
        Pat::Record(fields) => {
            step_pat_fields(
                state,
                stack,
                fields,
                ctx,
                scrut_kind,
                scrut_struct,
                false,
                scrut_origin,
            );
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for &p in items {
                stack.push(WalkTask::Pat(p, ctx, None, scrut_origin));
            }
        }
        Pat::List { items, rest } => {
            let elem_kind = match scrut_kind {
                Some(RecvKind::ArrayOf(s)) => Some(RecvKind::Struct(s)),
                _ => None,
            };
            for &p in items {
                stack.push(WalkTask::Pat(p, ctx, elem_kind, scrut_origin));
            }
            if let Some(sym) = rest {
                stack.push(WalkTask::BindLocal(*sym, scrut_kind, false, scrut_origin));
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            for f in fields {
                push_pat_field_binder(stack, f.name, f.pat, ctx, None, scrut_origin);
            }
            for &p in positional {
                stack.push(WalkTask::Pat(p, ctx, None, scrut_origin));
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single Pat::Is transition checks record coercion and refines bound receiver/origin"
)]
fn step_pat_is(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    sym: SymId,
    ty: TypeId,
    span: Span,
    ctx: SpecContext,
    scrut_kind: Option<RecvKind>,
    scrut_origin: CallableOrigin,
) {
    check_struct_to_record_coercion(state, ty, true, None, scrut_kind, span, ctx);
    let k = resolve_type_kind_in(state.ast, state.index, Some(&state.type_scope), None, ty);
    let bound_k = merge_bind_recv_kind(k, scrut_kind);
    let orig = if type_contains_arrow(state.ast, state.index, Some(&state.type_scope), ty) {
        if scrut_origin == CallableOrigin::UnknownParam {
            CallableOrigin::UnknownFn
        } else {
            scrut_origin
        }
    } else {
        CallableOrigin::UnknownParam
    };
    stack.push(WalkTask::BindLocal(sym, bound_k, false, orig));
}

fn pat_field_origin(
    state: &WalkState<'_>,
    owner: Option<DeclId>,
    field: SymId,
    scrut_origin: CallableOrigin,
) -> CallableOrigin {
    if let Some(d) = owner
        && state.index.struct_declared_fields.contains(&(d, field))
        && !state.index.arrow_fields.contains(&(d, field))
    {
        CallableOrigin::UnknownParam
    } else {
        scrut_origin
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "pattern field walker tracks receiver kind separately from nominal struct owner"
)]
fn step_pat_fields(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    fields: &[zed_syntax::ast::PatField],
    ctx: SpecContext,
    recv: Option<RecvKind>,
    owner: Option<DeclId>,
    lookup_field_kind: bool,
    scrut_origin: CallableOrigin,
) {
    for f in fields {
        check_field_read(state, recv, f.name, f.span, ctx);
        let fk = if lookup_field_kind {
            owner.and_then(|d| state.index.field_kinds.get(&(d, f.name)).copied())
        } else {
            None
        };
        let fo = pat_field_origin(state, owner, f.name, scrut_origin);
        push_pat_field_binder(stack, f.name, f.pat, ctx, fk, fo);
    }
}

fn push_pat_field_binder(
    stack: &mut Vec<WalkTask>,
    name: SymId,
    pat: Option<PatId>,
    ctx: SpecContext,
    kind: Option<RecvKind>,
    origin: CallableOrigin,
) {
    match pat {
        Some(sub) => stack.push(WalkTask::Pat(sub, ctx, kind, origin)),
        None => stack.push(WalkTask::BindLocal(name, kind, false, origin)),
    }
}
