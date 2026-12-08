//! Strictly iterative `O(|AST|)` discovery of nested `Decl::Struct` and
//! `Decl::TypeAlias` declarations inside function/method/block bodies for
//! `@erased` layout, field-index, and purity checking.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Pat, PatId, Stmt,
    StmtId, StructField, Type, TypeId,
};

use crate::effects::push_non_block_children;
use crate::struct_import::{FlattenedStructField, UnitStructTable};

use super::model::SpecContext;
use super::walk::origin::{push_type_args, type_contains_arrow};
use super::walk::{
    CallableOrigin, ErasedIndex, RecvKind, WalkState, WalkTask, audit_struct_defaults,
    body_spec_context, nested_decl_origin, push_annot_tasks, push_indexed_def_tasks,
    push_push_stmt_tasks, push_scoped_params, resolve_type_kind, step_bind_targets,
};

/// Collects every nested `Stmt::Decl(did)` inside `top_decls` whose peeled
/// declaration is `Decl::Struct` or `Decl::TypeAlias` in deterministic source order.
pub(crate) fn collect_nested_struct_and_type_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
) -> Vec<DeclId> {
    let mut decl_work: Vec<(DeclId, bool)> = top_decls.iter().rev().map(|&d| (d, true)).collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    let mut extra: Vec<DeclId> = Vec::new();

    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some((raw_did, is_top)) = decl_work.pop() {
            let mut inner = raw_did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(inner) {
                inner = *decl;
            }
            let Some(decl) = ast.decl(inner) else {
                continue;
            };
            if !is_top && matches!(decl, Decl::Struct { .. } | Decl::TypeAlias { .. }) {
                extra.push(raw_did);
            }
            push_decl_exprs(decl, &mut expr_work);
        }
        while let Some(eid) = expr_work.pop() {
            let Some(expr) = ast.expr(eid) else { continue };
            match expr {
                Expr::Block { stmts, tail } => {
                    expr_work.extend(tail.iter().copied());
                    for &sid in stmts.iter().rev() {
                        push_stmt_work(ast, sid, &mut decl_work, &mut expr_work);
                    }
                }
                Expr::Lambda { params, body } => {
                    expr_work.push(*body);
                    expr_work.extend(params.iter().rev().filter_map(|p| p.default));
                }
                _ => {
                    kids.clear();
                    push_non_block_children(expr, &mut kids);
                    expr_work.extend(kids.iter().rev().copied());
                }
            }
        }
    }
    extra
}

fn push_decl_exprs(decl: &Decl, out: &mut Vec<ExprId>) {
    match decl {
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            out.push(*body);
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    out.push(d);
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => out.push(*value),
        Decl::Push { target, value } => {
            out.push(*value);
            out.extend(target.keys.iter().rev().copied());
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_exprs(keys, *value, boundaries, out),
        Decl::Struct { fields, .. } => {
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    out.push(*d);
                }
            }
        }
        _ => {}
    }
}

fn push_stmt_work(
    ast: &AstArena,
    sid: StmtId,
    decl_work: &mut Vec<(DeclId, bool)>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Decl(did) => decl_work.push((*did, false)),
        Stmt::Expr(e) | Stmt::Bind { value: e, .. } | Stmt::While(e) | Stmt::Until(e) => {
            expr_work.push(*e);
        }
        Stmt::Initial { target, value, .. } => {
            expr_work.push(*value);
            if let InitTarget::Indexed { keys, .. } | InitTarget::FrameBoundary { keys, .. } =
                target
            {
                push_index_keys(keys, expr_work);
            }
        }
        Stmt::Return(vs) => expr_work.extend(vs.iter().rev().copied()),
        Stmt::Push { target, value } => {
            expr_work.push(*value);
            expr_work.extend(target.keys.iter().rev().copied());
        }
        Stmt::Emit { target, value } => {
            expr_work.push(*value);
            if let Some(t) = target {
                expr_work.extend(t.keys.iter().rev().copied());
            }
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_exprs(keys, *value, boundaries, expr_work),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_indexed_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    out: &mut Vec<ExprId>,
) {
    for b in boundaries.iter().rev() {
        out.push(b.value);
        push_index_keys(&b.keys, out);
    }
    out.push(value);
    push_index_keys(keys, out);
}

fn push_index_keys(keys: &[IndexKey], out: &mut Vec<ExprId>) {
    for k in keys.iter().rev() {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
}

pub(super) fn step_nested_decl(
    state: &mut WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: DeclId,
    ctx: SpecContext,
) {
    let Some(decl) = state.ast.decl(id) else {
        return;
    };
    let span = state.ast.decl_span(id).unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Annotated { annots, decl } => {
            let inner = body_spec_context(annots, state.interner).unwrap_or(ctx);
            push_annot_tasks(stack, annots, state.interner, ctx);
            stack.push(WalkTask::Decl(*decl, inner));
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            step_bind_targets(
                state,
                stack,
                targets,
                *ty,
                *value,
                ctx,
                ctx.allows_erased_read(),
            );
        }
        Decl::Expr(value) => stack.push(WalkTask::Expr(*value, ctx)),
        Decl::Push { target, value } => {
            push_push_stmt_tasks(state, stack, target, *value, span, ctx);
        }
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            stack.push(WalkTask::BindLocal(
                *name,
                None,
                ctx.allows_erased_read(),
                CallableOrigin::KnownPure,
            ));
            push_indexed_def_tasks(stack, keys, *value, boundaries, ctx);
        }
        Decl::Struct { fields, .. } => {
            let prev = state.this_struct;
            state.this_struct = Some(id);
            audit_struct_defaults(state, id, fields);
            state.this_struct = prev;
        }
        Decl::Function { .. } | Decl::Method { .. } => {
            step_nested_callable(state, stack, id, decl, ctx);
        }
        _ => {}
    }
}

fn step_nested_callable(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: DeclId,
    decl: &Decl,
    ctx: SpecContext,
) {
    let (Decl::Function {
        name,
        params,
        ret_ty,
        body,
        ..
    }
    | Decl::Method {
        name,
        params,
        ret_ty,
        body,
        ..
    }) = decl
    else {
        return;
    };
    let origin = nested_decl_origin(state, id);
    let ret_s = match ret_ty.and_then(|t| resolve_type_kind(state.ast, &state.struct_scope, t)) {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    };
    push_scoped_params(state, stack, params, *body, ctx, ret_s, false);
    stack.push(WalkTask::BindLocal(
        *name,
        None,
        ctx.allows_erased_read(),
        origin,
    ));
}

/// Propagates `@erased` field membership transitively across `StructField::Import`
/// chains in strictly `O(V + E)` worklist order, stopping wherever an importing
/// struct directly shadows the field (`ff.from_import == false`).
pub(super) fn propagate_transitive_erased(
    struct_table: &UnitStructTable<'_>,
    struct_order: &[(DeclId, SymId, Vec<FlattenedStructField>)],
    own_erased: &mut FastHashMap<DeclId, FastHashSet<SymId>>,
) {
    let mut importers_of: FastHashMap<DeclId, Vec<DeclId>> = FastHashMap::default();
    let mut imported_fields: FastHashMap<DeclId, FastHashSet<SymId>> = FastHashMap::default();
    for (decl_id, _, flat) in struct_order {
        for &src in struct_table.direct_imports(*decl_id) {
            importers_of.entry(src).or_default().push(*decl_id);
        }
        let imp_set: FastHashSet<SymId> = flat
            .iter()
            .filter(|ff| ff.from_import)
            .map(|ff| ff.name)
            .collect();
        if !imp_set.is_empty() {
            imported_fields.insert(*decl_id, imp_set);
        }
    }
    let mut work: Vec<(DeclId, SymId)> = Vec::new();
    for (&d, fields) in own_erased.iter() {
        for &f in fields {
            work.push((d, f));
        }
    }
    while let Some((src, fname)) = work.pop() {
        if let Some(importers) = importers_of.get(&src) {
            for &imp in importers {
                if imported_fields
                    .get(&imp)
                    .is_some_and(|fs| fs.contains(&fname))
                    && own_erased.entry(imp).or_default().insert(fname)
                {
                    work.push((imp, fname));
                }
            }
        }
    }
}

/// Resolves chained top-level function type aliases and arrow-bearing struct
/// types in `O(V + E)` via reverse-dependency worklist, regardless of
/// declaration order, and populates per-field arrow metadata keyed by `DeclId`.
pub(super) fn resolve_fn_type_aliases(
    ast: &AstArena,
    index: &mut ErasedIndex,
    aliases: &[(SymId, TypeId)],
    struct_fields: &[(DeclId, SymId, TypeId)],
) {
    let mut rev_deps: FastHashMap<SymId, Vec<SymId>> = FastHashMap::default();
    let mut struct_rev_deps: FastHashMap<SymId, Vec<DeclId>> = FastHashMap::default();
    let mut work: Vec<SymId> = Vec::new();
    let mut direct_refs: Vec<SymId> = Vec::new();
    for &(owner, ty_id) in aliases {
        direct_refs.clear();
        if collect_type_arrow_deps(ast, ty_id, &mut direct_refs) {
            if index.fn_type_aliases.insert(owner) {
                work.push(owner);
            }
        } else {
            for &dep in &direct_refs {
                rev_deps.entry(dep).or_default().push(owner);
            }
        }
    }
    for &(decl_id, field_name, field_ty) in struct_fields {
        index.struct_declared_fields.insert((decl_id, field_name));
        let sname = index.struct_decl_names.get(&decl_id).copied();
        direct_refs.clear();
        if collect_type_arrow_deps(ast, field_ty, &mut direct_refs) {
            index.arrow_struct_decls.insert(decl_id);
            if let Some(s) = sname
                && index.top_structs.get(&s) == Some(&decl_id)
                && index.fn_type_aliases.insert(s)
            {
                work.push(s);
            }
        } else {
            for &dep in &direct_refs {
                struct_rev_deps.entry(dep).or_default().push(decl_id);
                if let Some(s) = sname
                    && index.top_structs.get(&s) == Some(&decl_id)
                {
                    rev_deps.entry(dep).or_default().push(s);
                }
            }
        }
    }
    while let Some(sym) = work.pop() {
        if let Some(decls) = struct_rev_deps.get(&sym) {
            for &did in decls {
                index.arrow_struct_decls.insert(did);
            }
        }
        if let Some(dependents) = rev_deps.get(&sym) {
            for &dep in dependents {
                if index.fn_type_aliases.insert(dep) {
                    work.push(dep);
                }
            }
        }
    }
    for &(decl_id, field_name, field_ty) in struct_fields {
        if type_contains_arrow(ast, index, None, field_ty) {
            index.arrow_fields.insert((decl_id, field_name));
        }
    }
}

fn collect_type_arrow_deps(ast: &AstArena, root: TypeId, refs: &mut Vec<SymId>) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Arrow { .. } => return true,
            Type::Name(path) => refs.extend(path.last().copied()),
            Type::Apply { path, args } => {
                refs.extend(path.last().copied());
                push_type_args(args, &mut stack);
            }
            Type::AtomApply { args, .. } => push_type_args(args, &mut stack),
            Type::Array(inner) | Type::Not(inner) | Type::Range { base: inner, .. } => {
                stack.push(*inner);
            }
            Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
                stack.extend(items.iter().copied());
            }
            Type::Record(fields) => {
                for f in fields {
                    stack.push(f.ty);
                }
            }
            Type::Diff { base, without } => {
                stack.push(*base);
                stack.push(*without);
            }
            _ => {}
        }
    }
    false
}

/// Collects pattern binders in `root` that may bind a callable value (skipping
/// non-arrow struct fields and non-arrow `Pat::Is` refinements).
pub(super) fn collect_callable_pat_binders(
    state: &WalkState<'_>,
    root: PatId,
    root_struct: Option<DeclId>,
    out: &mut Vec<SymId>,
) {
    let mut stack = vec![(root, root_struct)];
    while let Some((pid, cur_struct)) = stack.pop() {
        let Some(pat) = state.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym) => out.push(*sym),
            Pat::Is {
                binder: Some(sym),
                ty,
            } if type_contains_arrow(state.ast, state.index, Some(&state.struct_scope), *ty) => {
                out.push(*sym);
            }
            Pat::Ctor { path, fields } => {
                let owner = path
                    .last()
                    .and_then(|s| state.struct_scope.get(*s))
                    .or(cur_struct);
                push_callable_field_pats(state, fields, owner, &mut stack, out);
            }
            Pat::Record(fields) => {
                push_callable_field_pats(state, fields, cur_struct, &mut stack, out);
            }
            Pat::Tuple(items) | Pat::Or(items) => {
                stack.extend(items.iter().map(|&p| (p, None)));
            }
            Pat::List { items, rest } => {
                stack.extend(items.iter().map(|&p| (p, None)));
                if let Some(sym) = rest {
                    out.push(*sym);
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                push_callable_field_pats(state, fields, None, &mut stack, out);
                stack.extend(positional.iter().map(|&p| (p, None)));
            }
            _ => {}
        }
    }
}

fn push_callable_field_pats(
    state: &WalkState<'_>,
    fields: &[zed_syntax::ast::PatField],
    owner: Option<DeclId>,
    stack: &mut Vec<(PatId, Option<DeclId>)>,
    out: &mut Vec<SymId>,
) {
    for f in fields {
        if let Some(d) = owner
            && state.index.struct_declared_fields.contains(&(d, f.name))
            && !state.index.arrow_fields.contains(&(d, f.name))
        {
            continue;
        }
        let sub_struct = owner
            .and_then(|d| state.index.field_kinds.get(&(d, f.name)).copied())
            .and_then(|k| match k {
                RecvKind::Struct(nd) => Some(nd),
                _ => None,
            });
        match f.pat {
            Some(sub) => stack.push((sub, sub_struct)),
            None => out.push(f.name),
        }
    }
}
