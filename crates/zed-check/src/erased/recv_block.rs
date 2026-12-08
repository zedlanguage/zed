//! Sequential block-expression receiver-shape resolution and flattened struct
//! default auditing helpers for `@erased`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{
    BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Stmt, StmtId, Type, TypeId,
};

use super::model::SpecContext;
use super::recv::{RecvKind, RecvStep, apply_recv_step, named_type_sym, resolve_recv_leaf};
use super::walk::{CallableOrigin, WalkState, walk_expr_with_target};

/// Sequentially resolves the receiver shape of a non-empty `Expr::Block`
/// (`stmts; tail`), honoring block-local `Decl::Struct` and local bindings
/// without mutating the outer [`WalkState`] (`R6-R8-U2`).
pub(super) fn resolve_block_recv_kind(
    state: &WalkState<'_>,
    stmts: &[StmtId],
    tail: ExprId,
) -> Option<RecvKind> {
    let mut b_structs: FastHashMap<SymId, DeclId> = FastHashMap::default();
    let mut b_vars: FastHashMap<SymId, Option<RecvKind>> = FastHashMap::default();
    for &sid in stmts {
        match state.ast.stmt(sid)? {
            Stmt::Return(_) => return None,
            Stmt::Bind {
                targets, ty, value, ..
            } => record_block_bind(state, &b_structs, &mut b_vars, targets, *ty, *value),
            Stmt::Initial { target, value, .. } => match target {
                InitTarget::Typed { name, ty } => {
                    let k = match resolve_block_ty(state, &b_structs, *ty) {
                        Some(found) => Some(found),
                        None => resolve_block_expr_kind(state, &b_structs, &b_vars, *value),
                    };
                    b_vars.insert(*name, k);
                }
                InitTarget::Names(ns) => {
                    let k = if ns.len() == 1 {
                        resolve_block_expr_kind(state, &b_structs, &b_vars, *value)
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
                        b_structs.insert(*name, cur);
                        b_vars.remove(name);
                    }
                    Some(Decl::Bind {
                        targets, ty, value, ..
                    }) => record_block_bind(state, &b_structs, &mut b_vars, targets, *ty, *value),
                    _ => {}
                }
            }
            _ => {}
        }
    }
    resolve_block_expr_kind(state, &b_structs, &b_vars, tail)
}

fn record_block_bind(
    state: &WalkState<'_>,
    b_structs: &FastHashMap<SymId, DeclId>,
    b_vars: &mut FastHashMap<SymId, Option<RecvKind>>,
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
) {
    let k = ty
        .and_then(|t| resolve_block_ty(state, b_structs, t))
        .or_else(|| resolve_block_expr_kind(state, b_structs, b_vars, value));
    for t in targets {
        if let BindTarget::Name(s) = t {
            b_vars.insert(*s, if targets.len() == 1 { k } else { None });
        }
    }
}

fn resolve_block_ty(
    state: &WalkState<'_>,
    b_structs: &FastHashMap<SymId, DeclId>,
    ty_id: TypeId,
) -> Option<RecvKind> {
    let lookup = |s: SymId| {
        b_structs
            .get(&s)
            .copied()
            .or_else(|| state.struct_scope.get(s))
    };
    match state.ast.ty(ty_id)? {
        Type::Array(elem) => named_type_sym(state.ast, *elem)
            .and_then(lookup)
            .map(RecvKind::ArrayOf),
        Type::Record(_) => Some(RecvKind::AnonRecord),
        Type::Name(_) | Type::Apply { .. } => named_type_sym(state.ast, ty_id)
            .and_then(lookup)
            .map(RecvKind::Struct),
        _ => None,
    }
}

fn resolve_block_expr_kind(
    state: &WalkState<'_>,
    b_structs: &FastHashMap<SymId, DeclId>,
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
                    break b_structs
                        .get(s)
                        .copied()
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

/// Audits flattened struct field default expressions (own and imported) with
/// all sibling fields lexically bound under `struct_decl`'s effective `@erased`
/// set (`R6-R8-U2`).
pub(super) fn audit_struct_defaults(state: &mut WalkState<'_>, struct_decl: DeclId) {
    let Some(flat_fields) = state.index.struct_flat_fields.get(&struct_decl) else {
        return;
    };
    let bind_siblings = |st: &mut WalkState<'_>| {
        for ff in flat_fields {
            let is_erased = st.index.erased_fields.contains(&(struct_decl, ff.name));
            let kind = st.index.field_kinds.get(&(struct_decl, ff.name)).copied();
            let origin = if st.index.arrow_fields.contains(&(struct_decl, ff.name)) {
                CallableOrigin::UnknownFn
            } else {
                CallableOrigin::UnknownParam
            };
            st.bind_local(ff.name, kind, is_erased, origin);
        }
    };
    state.enter_scope();
    bind_siblings(state);
    for ff in flat_fields {
        let Some(def_expr) = ff.default else {
            continue;
        };
        let needs_audit = !ff.from_import
            || flat_fields.iter().any(|sib| {
                state.index.erased_fields.contains(&(struct_decl, sib.name))
                    && !state
                        .index
                        .erased_fields
                        .contains(&(ff.owner_decl, sib.name))
            });
        if !needs_audit {
            continue;
        }
        let fctx = if state.index.erased_fields.contains(&(struct_decl, ff.name)) {
            SpecContext::ErasedExpr
        } else {
            SpecContext::Runtime
        };
        let tgt = match state.index.field_kinds.get(&(struct_decl, ff.name)) {
            Some(RecvKind::Struct(d)) => Some(*d),
            _ => None,
        };
        if ff.from_import && state.index.is_top_struct(ff.owner_decl) {
            let mut clean = WalkState::new(
                state.ast,
                state.interner,
                state.index,
                state.spec_reads_verified,
                state.refusals,
            );
            clean.this_struct = Some(struct_decl);
            clean.enter_scope();
            bind_siblings(&mut clean);
            walk_expr_with_target(&mut clean, def_expr, fctx, tgt);
            clean.pop_scope();
            state.spec_reads_verified = clean.spec_reads_verified;
        } else {
            walk_expr_with_target(state, def_expr, fctx, tgt);
        }
    }
    state.pop_scope();
}
