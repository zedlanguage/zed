//! Receiver shape inference, overload-safe return-kind indexing, and
//! pattern-binder detection for the `@erased` ghost-field checker.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, Type, TypeId};

use super::walk::{ErasedIndex, WalkState};

/// Known receiver shape tracked through variables, struct fields, arrays, and calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RecvKind {
    Struct(SymId),
    ArrayOf(SymId),
    AnonRecord,
}

#[derive(Clone, Copy)]
enum RecvStep {
    Method(SymId),
    Field(SymId),
    Index,
}

pub(super) fn pat_binds_any(ast: &AstArena, root: PatId) -> bool {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(_)
            | Pat::Is {
                binder: Some(_), ..
            }
            | Pat::List { rest: Some(_), .. } => {
                return true;
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    match f.pat {
                        Some(sub) => stack.push(sub),
                        None => return true,
                    }
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                for f in fields {
                    match f.pat {
                        Some(sub) => stack.push(sub),
                        None => return true,
                    }
                }
                stack.extend(positional.iter().copied());
            }
            Pat::Tuple(items) | Pat::Or(items) | Pat::List { items, rest: None } => {
                stack.extend(items.iter().copied());
            }
            _ => {}
        }
    }
    false
}

enum StepResult {
    Continue,
    Leaf(RecvKind),
    Fail,
}

fn resolve_recv_leaf(state: &WalkState<'_>, expr: &Expr) -> Option<RecvKind> {
    match expr {
        Expr::This => state.this_struct.map(RecvKind::Struct),
        Expr::Name(sym) => state.var_structs.get(sym).copied().flatten(),
        Expr::Record(_) => Some(RecvKind::AnonRecord),
        Expr::Call { callee, .. } => match state.ast.expr(*callee) {
            Some(Expr::Name(sym)) if state.var_structs.contains_key(sym) => None,
            Some(Expr::Name(sym)) if state.index.struct_names.contains(sym) => {
                Some(RecvKind::Struct(*sym))
            }
            Some(Expr::Name(sym)) => state.index.fn_return_kinds.get(sym).copied().flatten(),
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
        } if stmts.is_empty() => {
            pending.push((*t, steps));
            return StepResult::Continue;
        }
        Expr::With { base: t, .. }
        | Expr::WithFacet { base: t, .. }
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

fn apply_recv_step(state: &WalkState<'_>, kind: RecvKind, step: RecvStep) -> Option<RecvKind> {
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

pub(super) fn infer_receiver_struct(state: &WalkState<'_>, root: ExprId) -> Option<SymId> {
    match infer_receiver_kind(state, root) {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    }
}

fn named_type_sym(ast: &AstArena, ty_id: TypeId) -> Option<SymId> {
    match ast.ty(ty_id)? {
        Type::Name(path) | Type::Apply { path, .. } => path.last().copied(),
        _ => None,
    }
}

pub(super) fn resolve_type_kind(
    ast: &AstArena,
    index: &ErasedIndex,
    ty_id: TypeId,
) -> Option<RecvKind> {
    match ast.ty(ty_id)? {
        Type::Array(elem) => named_type_sym(ast, *elem)
            .filter(|s| index.struct_names.contains(s))
            .map(RecvKind::ArrayOf),
        Type::Record(_) => Some(RecvKind::AnonRecord),
        Type::Name(_) | Type::Apply { .. } => named_type_sym(ast, ty_id)
            .filter(|s| index.struct_names.contains(s))
            .map(RecvKind::Struct),
        _ => None,
    }
}

pub(super) fn resolve_index_kinds(
    ast: &AstArena,
    index: &mut ErasedIndex,
    pending_struct_fields: &[(SymId, SymId, TypeId)],
    pending_fn_rets: &[(SymId, Option<TypeId>)],
    pending_method_rets: &[(SymId, SymId, Option<TypeId>)],
) {
    for &(struct_sym, field_sym, ty_id) in pending_struct_fields {
        if let Some(kind) = resolve_type_kind(ast, index, ty_id) {
            index.field_kinds.insert((struct_sym, field_sym), kind);
        }
    }
    for &(fn_name, rt) in pending_fn_rets {
        let kind = rt.and_then(|t| resolve_type_kind(ast, index, t));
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
    for &(recv, method_name, rt) in pending_method_rets {
        if index.struct_names.contains(&recv) {
            let kind = rt.and_then(|t| resolve_type_kind(ast, index, t));
            index
                .method_return_kinds
                .entry((recv, method_name))
                .and_modify(|prev| {
                    if *prev != kind {
                        *prev = None;
                    }
                })
                .or_insert(kind);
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
