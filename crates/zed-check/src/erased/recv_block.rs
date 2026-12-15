//! Sequential block-expression receiver-shape resolution and flattened struct
//! default auditing with declaration-site capture snapshots for `@erased`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Stmt, StmtId, Type, TypeId,
};

use crate::struct_import::FlattenedStructField;

use super::model::SpecContext;
use super::recv::{
    RecvKind, RecvStep, apply_recv_step, infer_receiver_kind, merge_bind_recv_kind,
    resolve_recv_leaf,
};
use super::struct_coerce::{
    check_struct_to_record_coercion, restore_local_env, swap_out_local_env,
};
use super::type_scope::{TypeTarget, resolve_type_target};
use super::walk::{CallableOrigin, WalkState, walk_expr_with_target};

/// Sequentially resolves the receiver shape of a non-empty `Expr::Block`
/// (`stmts; tail`), honoring block-local `Decl::Struct`, `Decl::TypeAlias`, and
/// local bindings without mutating the outer [`WalkState`] (`R6-R9-U2`).
pub(super) fn resolve_block_recv_kind(
    state: &WalkState<'_>,
    stmts: &[StmtId],
    tail: ExprId,
) -> Option<RecvKind> {
    let mut b_types: FastHashMap<SymId, TypeTarget> = FastHashMap::default();
    let mut b_vars: FastHashMap<SymId, Option<RecvKind>> = FastHashMap::default();
    for &sid in stmts {
        match state.ast.stmt(sid)? {
            Stmt::Return(_) => return None,
            Stmt::Bind {
                targets, ty, value, ..
            } => record_block_bind(state, &b_types, &mut b_vars, targets, *ty, *value),
            Stmt::Initial { target, value, .. } => match target {
                InitTarget::Typed { name, ty } => {
                    let explicit = resolve_block_ty(state, &b_types, *ty);
                    let inferred = resolve_block_expr_kind(state, &b_types, &b_vars, *value);
                    b_vars.insert(*name, merge_bind_recv_kind(explicit, inferred));
                }
                InitTarget::Names(ns) => {
                    let k = if ns.len() == 1 {
                        resolve_block_expr_kind(state, &b_types, &b_vars, *value)
                    } else {
                        None
                    };
                    for &n in ns {
                        b_vars.insert(n, k);
                    }
                }
                _ => {}
            },
            Stmt::Decl(did) => {
                let mut cur = *did;
                while let Some(Decl::Annotated { decl, .. }) = state.ast.decl(cur) {
                    cur = *decl;
                }
                match state.ast.decl(cur) {
                    Some(Decl::Struct { name, .. }) => {
                        b_types.insert(*name, TypeTarget::Struct(cur));
                        b_vars.remove(name);
                    }
                    Some(Decl::TypeAlias { name, .. }) => {
                        b_types.insert(*name, TypeTarget::Alias(cur));
                    }
                    Some(Decl::Bind {
                        targets, ty, value, ..
                    }) => record_block_bind(state, &b_types, &mut b_vars, targets, *ty, *value),
                    _ => {}
                }
            }
            _ => {}
        }
    }
    resolve_block_expr_kind(state, &b_types, &b_vars, tail)
}

fn record_block_bind(
    state: &WalkState<'_>,
    b_types: &FastHashMap<SymId, TypeTarget>,
    b_vars: &mut FastHashMap<SymId, Option<RecvKind>>,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
) {
    let explicit = ty.and_then(|t| resolve_block_ty(state, b_types, t));
    let inferred = resolve_block_expr_kind(state, b_types, b_vars, value);
    let k = merge_bind_recv_kind(explicit, inferred);
    for t in targets {
        if let BindTarget::Name(s) = t {
            b_vars.insert(*s, if targets.len() == 1 { k } else { None });
        }
    }
}

fn lookup_block_type_target(
    state: &WalkState<'_>,
    b_types: &FastHashMap<SymId, TypeTarget>,
    cur_owner: Option<DeclId>,
    sym: SymId,
) -> Option<TypeTarget> {
    if cur_owner.is_none()
        && let Some(&t) = b_types.get(&sym)
    {
        return Some(t);
    }
    resolve_type_target(state.index, Some(&state.type_scope), cur_owner, sym)
}

fn resolve_block_ty(
    state: &WalkState<'_>,
    b_types: &FastHashMap<SymId, TypeTarget>,
    ty_id: TypeId,
) -> Option<RecvKind> {
    resolve_block_ty_in(state, b_types, None, ty_id)
}

fn resolve_block_ty_in(
    state: &WalkState<'_>,
    b_types: &FastHashMap<SymId, TypeTarget>,
    mut cur_owner: Option<DeclId>,
    mut cur_ty: TypeId,
) -> Option<RecvKind> {
    let mut visited: FastHashSet<DeclId> = FastHashSet::default();
    loop {
        match state.ast.ty(cur_ty)? {
            Type::Array(elem) => {
                return match resolve_block_ty_in(state, b_types, cur_owner, *elem) {
                    Some(RecvKind::Struct(d)) => Some(RecvKind::ArrayOf(d)),
                    _ => None,
                };
            }
            Type::Record(_) => return Some(RecvKind::AnonRecord),
            Type::Name(path) | Type::Apply { path, .. } => {
                let sym = *path.last()?;
                match lookup_block_type_target(state, b_types, cur_owner, sym)? {
                    TypeTarget::Struct(d) => return Some(RecvKind::Struct(d)),
                    TypeTarget::Alias(alias_did) => {
                        if !visited.insert(alias_did) {
                            return None;
                        }
                        cur_ty = *state.index.type_alias_rhs.get(&alias_did)?;
                        cur_owner = Some(alias_did);
                    }
                }
            }
            _ => return None,
        }
    }
}

fn resolve_block_expr_kind(
    state: &WalkState<'_>,
    b_types: &FastHashMap<SymId, TypeTarget>,
    b_vars: &FastHashMap<SymId, Option<RecvKind>>,
    mut cur: ExprId,
) -> Option<RecvKind> {
    let mut steps = Vec::new();
    let leaf = loop {
        match state.ast.expr(cur)? {
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                steps.push(RecvStep::Field(*field));
                cur = *receiver;
            }
            Expr::Index { receiver, .. } => {
                steps.push(RecvStep::Index);
                cur = *receiver;
            }
            Expr::With { base: t, .. }
            | Expr::WithFacet { base: t, .. }
            | Expr::Without { base: t, .. }
            | Expr::Annotated { expr: t, .. } => cur = *t,
            Expr::Block {
                stmts,
                tail: Some(t),
            } if stmts.is_empty() => cur = *t,
            Expr::Name(s) => {
                break b_vars
                    .get(s)
                    .copied()
                    .or_else(|| state.var_structs.get(s).copied())
                    .flatten()?;
            }
            Expr::Call { callee, .. } => match state.ast.expr(*callee) {
                Some(Expr::Name(s))
                    if b_vars.contains_key(s) || state.var_structs.contains_key(s) =>
                {
                    return None;
                }
                Some(Expr::Name(s)) => {
                    let b_struct = match b_types.get(s) {
                        Some(&TypeTarget::Struct(d)) => Some(d),
                        _ => None,
                    };
                    break b_struct
                        .or_else(|| state.struct_scope.get(*s))
                        .map(RecvKind::Struct)
                        .or_else(|| state.index.fn_return_kinds.get(s).copied().flatten())?;
                }
                _ => return None,
            },
            other => break resolve_recv_leaf(state, other)?,
        }
    };
    let mut kind = leaf;
    while let Some(step) = steps.pop() {
        kind = apply_recv_step(state, kind, step)?;
    }
    Some(kind)
}

fn bind_one_sibling(state: &mut WalkState<'_>, struct_decl: DeclId, ff: &FlattenedStructField) {
    let is_erased = state.index.erased_fields.contains(&(struct_decl, ff.name));
    let kind = state
        .index
        .field_kinds
        .get(&(struct_decl, ff.name))
        .copied();
    let origin = if state.index.arrow_fields.contains(&(struct_decl, ff.name)) {
        CallableOrigin::UnknownFn
    } else {
        CallableOrigin::UnknownParam
    };
    state.bind_local(ff.name, kind, is_erased, origin);
}

/// Audits flattened struct field default expressions (own and imported) with
/// earlier sibling fields bound left-to-right and inherited defaults audited in
/// their declaration-site capture snapshots (`R6-R9-U2`).
pub(super) fn audit_struct_defaults(state: &mut WalkState<'_>, struct_decl: DeclId) {
    let Some(flat_fields) = state.index.struct_flat_fields.get(&struct_decl) else {
        return;
    };
    let erased_on_this: Vec<SymId> = flat_fields
        .iter()
        .filter(|sib| state.index.erased_fields.contains(&(struct_decl, sib.name)))
        .map(|sib| sib.name)
        .collect();
    state.enter_scope();
    for ff in flat_fields {
        if let Some(def_expr) = ff.default {
            let fctx = if state.index.erased_fields.contains(&(struct_decl, ff.name)) {
                SpecContext::ErasedExpr
            } else {
                SpecContext::Runtime
            };
            let tgt = match state.index.field_kinds.get(&(struct_decl, ff.name)) {
                Some(RecvKind::Struct(d)) => Some(*d),
                _ => None,
            };
            if ff.from_import {
                let needs_audit = erased_on_this
                    .iter()
                    .any(|&s| !state.index.erased_fields.contains(&(ff.owner_decl, s)));
                if needs_audit {
                    audit_imported_default_isolated(
                        state,
                        struct_decl,
                        flat_fields,
                        ff,
                        def_expr,
                        fctx,
                        tgt,
                    );
                }
            } else {
                let dspan = state
                    .ast
                    .expr_span(def_expr)
                    .unwrap_or_else(Span::synthetic);
                let dkind = infer_receiver_kind(state, def_expr);
                check_struct_to_record_coercion(
                    state,
                    ff.ty,
                    false,
                    Some(ff.owner_decl),
                    dkind,
                    dspan,
                    fctx,
                );
                walk_expr_with_target(state, def_expr, fctx, tgt);
            }
        }
        bind_one_sibling(state, struct_decl, ff);
    }
    state.pop_scope();
}

fn audit_imported_default_isolated(
    state: &mut WalkState<'_>,
    struct_decl: DeclId,
    flat_fields: &[FlattenedStructField],
    ff: &FlattenedStructField,
    def_expr: ExprId,
    fctx: SpecContext,
    tgt: Option<DeclId>,
) {
    let captured = state
        .struct_default_captures
        .get(&(ff.owner_decl, ff.name))
        .cloned();
    let saved = swap_out_local_env(state);
    state.enter_scope();
    for sib in flat_fields {
        bind_one_sibling(state, struct_decl, sib);
    }
    if let Some(caps) = captured {
        for cap in caps {
            state.bind_local(cap.sym, cap.recv_kind, cap.is_erased, cap.origin);
        }
    }
    let dspan = state
        .ast
        .expr_span(def_expr)
        .unwrap_or_else(Span::synthetic);
    let dkind = infer_receiver_kind(state, def_expr);
    check_struct_to_record_coercion(state, ff.ty, false, Some(ff.owner_decl), dkind, dspan, fctx);
    walk_expr_with_target(state, def_expr, fctx, tgt);
    state.pop_scope();
    restore_local_env(state, saved);
}

/// Collects direct `Stmt::Return` value origins and child control-flow
/// expressions for [`OriginFrame::RetEval`], strictly stopping at inner
/// `Expr::Lambda` and `Decl::Function`/`Decl::Method` boundaries.
pub(super) fn step_ret_origin(
    state: &WalkState<'_>,
    expr: &Expr,
    val_kids: &mut Vec<ExprId>,
    ret_kids: &mut Vec<ExprId>,
) {
    match expr {
        Expr::Lambda { .. } => {}
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                step_ret_stmt(state, sid, val_kids, ret_kids);
            }
            if let Some(t) = tail {
                ret_kids.push(*t);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            ret_kids.push(*cond);
            ret_kids.push(*then_branch);
            if let Some(el) = else_branch {
                ret_kids.push(*el);
            }
        }
        Expr::Match { scrutinee, arms } => {
            ret_kids.push(*scrutinee);
            for arm in arms {
                if let Some(g) = arm.guard {
                    ret_kids.push(g);
                }
                ret_kids.push(arm.body);
            }
        }
        Expr::Else { expr: inner, arms } => {
            ret_kids.push(*inner);
            for arm in arms {
                ret_kids.push(arm.body);
            }
        }
        Expr::Loop { body, .. } => ret_kids.push(*body),
        Expr::For { gens, guard, body } => {
            for g in gens {
                ret_kids.push(g.iter);
            }
            if let Some(g) = guard {
                ret_kids.push(*g);
            }
            ret_kids.push(*body);
        }
        Expr::Remap(r) => r.for_each_child_expr(|c| ret_kids.push(c)),
        Expr::Annotated { expr: inner, .. }
        | Expr::WithFacet { base: inner, .. }
        | Expr::Without { base: inner, .. } => ret_kids.push(*inner),
        _ => {}
    }
}

fn step_ret_stmt(
    state: &WalkState<'_>,
    sid: StmtId,
    val_kids: &mut Vec<ExprId>,
    ret_kids: &mut Vec<ExprId>,
) {
    match state.ast.stmt(sid) {
        Some(Stmt::Return(vals)) => val_kids.extend(vals.iter().copied()),
        Some(
            Stmt::Expr(e)
            | Stmt::Bind { value: e, .. }
            | Stmt::Initial { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Push { value: e, .. }
            | Stmt::Emit { value: e, .. },
        ) => ret_kids.push(*e),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = state.ast.decl(cur) {
                cur = *decl;
            }
            if let Some(Decl::Expr(e) | Decl::Bind { value: e, .. } | Decl::Push { value: e, .. }) =
                state.ast.decl(cur)
            {
                ret_kids.push(*e);
            }
        }
        _ => {}
    }
}
