//! Lexically scoped iterative AST walk collecting all top-level and nested
//! `Decl::Struct` declarations for [`super::UnitStructTable`] (`R6-R7-U2`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{
    Annot, AstArena, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    StructField, Type, TypeArg, TypeId,
};

use crate::effects::push_non_block_children;

use super::{CollectTask, ScopedStructMap};

pub(super) fn peel_annots(ast: &AstArena, mut cur: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(cur) {
        annots.extend(a.iter().cloned());
        cur = *decl;
    }
    (annots, cur)
}

pub(super) fn step_collect_expr(
    ast: &AstArena,
    eid: ExprId,
    scope: &mut ScopedStructMap,
    stack: &mut Vec<CollectTask>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Block { stmts, tail } => {
            scope.push_scope();
            stack.push(CollectTask::PopScope);
            if let Some(t) = tail {
                stack.push(CollectTask::Expr(*t));
            }
            for &sid in stmts.iter().rev() {
                push_stmt_tasks(ast, sid, stack);
            }
        }
        Expr::Lambda { params, body } => {
            stack.push(CollectTask::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    stack.push(CollectTask::Expr(d));
                }
            }
        }
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            stack.extend(kids.iter().rev().copied().map(CollectTask::Expr));
        }
    }
}

pub(super) fn resolve_direct_imports(
    fields: &[StructField],
    scope: &ScopedStructMap,
) -> (Vec<Option<DeclId>>, Vec<DeclId>) {
    let mut slots = Vec::new();
    let mut direct = Vec::new();
    for f in fields {
        if let StructField::Import { path, .. } = f
            && path.len() == 1
        {
            let target = scope.get(path[0]);
            slots.push(target);
            if let Some(did) = target {
                direct.push(did);
            }
        }
    }
    (slots, direct)
}

/// Records the lexical `DeclId` resolution of every struct type name referenced
/// inside `owner_decl`'s direct typed field annotations (`O(|fields|)`).
pub(super) fn collect_field_type_structs(
    ast: &AstArena,
    owner_decl: DeclId,
    fields: &[StructField],
    scope: &ScopedStructMap,
    out: &mut FastHashMap<(DeclId, SymId), DeclId>,
) {
    let mut stack: Vec<TypeId> = Vec::new();
    for f in fields {
        if let StructField::Typed { ty, .. } = f {
            stack.push(*ty);
        }
    }
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Name(path) => {
                if let Some(&sym) = path.last()
                    && let Some(target) = scope.get(sym)
                {
                    out.insert((owner_decl, sym), target);
                }
            }
            Type::Apply { path, args } => {
                if let Some(&sym) = path.last()
                    && let Some(target) = scope.get(sym)
                {
                    out.insert((owner_decl, sym), target);
                }
                push_type_args(args, &mut stack);
            }
            Type::AtomApply { args, .. } => push_type_args(args, &mut stack),
            Type::Array(inner) | Type::Not(inner) | Type::Range { base: inner, .. } => {
                stack.push(*inner);
            }
            Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
                stack.extend(items.iter().copied());
            }
            Type::Record(rfields) => stack.extend(rfields.iter().map(|rf| rf.ty)),
            Type::Diff { base, without } => stack.extend([*base, *without]),
            Type::Arrow { params, ret, .. } => {
                stack.push(*ret);
                stack.extend(params.iter().map(|p| p.ty));
            }
            _ => {}
        }
    }
}

fn push_type_args(args: &[TypeArg], out: &mut Vec<TypeId>) {
    for a in args {
        out.push(a.ty);
    }
}

pub(super) fn push_decl_exprs(decl: &Decl, out: &mut Vec<CollectTask>) {
    match decl {
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            out.push(CollectTask::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    out.push(CollectTask::Expr(d));
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => out.push(CollectTask::Expr(*value)),
        Decl::Push { target, value } => {
            out.push(CollectTask::Expr(*value));
            out.extend(target.keys.iter().rev().copied().map(CollectTask::Expr));
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_tasks(keys, *value, boundaries, out),
        Decl::Struct { fields, .. } => {
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    out.push(CollectTask::Expr(*d));
                }
            }
        }
        _ => {}
    }
}

fn push_stmt_tasks(ast: &AstArena, sid: StmtId, out: &mut Vec<CollectTask>) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Decl(did) => out.push(CollectTask::Decl(*did)),
        Stmt::Expr(e)
        | Stmt::Bind { value: e, .. }
        | Stmt::While(e)
        | Stmt::Until(e)
        | Stmt::Emit {
            target: None,
            value: e,
        } => {
            out.push(CollectTask::Expr(*e));
        }
        Stmt::Initial { target, value, .. } => {
            out.push(CollectTask::Expr(*value));
            if let InitTarget::Indexed { keys, .. } | InitTarget::FrameBoundary { keys, .. } =
                target
            {
                push_index_keys(keys, out);
            }
        }
        Stmt::Return(vs) => out.extend(vs.iter().rev().copied().map(CollectTask::Expr)),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            out.push(CollectTask::Expr(*value));
            out.extend(target.keys.iter().rev().copied().map(CollectTask::Expr));
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_tasks(keys, *value, boundaries, out),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_indexed_tasks(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    out: &mut Vec<CollectTask>,
) {
    for b in boundaries.iter().rev() {
        out.push(CollectTask::Expr(b.value));
        push_index_keys(&b.keys, out);
    }
    out.push(CollectTask::Expr(value));
    push_index_keys(keys, out);
}

fn push_index_keys(keys: &[IndexKey], out: &mut Vec<CollectTask>) {
    for k in keys.iter().rev() {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(CollectTask::Expr(iter)),
            IndexKey::Expr { expr, .. } => out.push(CollectTask::Expr(expr)),
        }
    }
}
