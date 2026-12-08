//! Nested declaration stepping, transitive `@erased` import propagation,
//! pattern-binder analysis, and nested-decl expression helpers for `@erased`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, Pat, PatId, Stmt, StructField,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::struct_import::{FlattenedStructField, UnitStructTable};

use super::arrow::type_contains_arrow;
use super::model::SpecContext;
use super::type_scope::resolve_type_kind_in;
use super::walk::{
    CallableOrigin, RecvKind, WalkState, WalkTask, audit_struct_defaults, body_spec_context,
    nested_decl_origin, push_annot_tasks, push_indexed_def_tasks, push_push_stmt_tasks,
    push_scoped_params, step_bind_targets,
};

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
        Decl::Struct { name, .. } => {
            state.bind_struct(*name, id);
            state.snapshot_struct_captures(id);
            let prev = state.this_struct;
            state.this_struct = Some(id);
            audit_struct_defaults(state, id);
            state.this_struct = prev;
        }
        Decl::TypeAlias { name, .. } => {
            state.bind_type_alias(*name, id);
        }
        Decl::Function {
            name,
            params,
            ret_ty,
            body,
            ..
        } => step_nested_callable(state, stack, id, true, *name, params, *ret_ty, *body, ctx),
        Decl::Method {
            name,
            params,
            ret_ty,
            body,
            ..
        } => step_nested_callable(state, stack, id, false, *name, params, *ret_ty, *body, ctx),
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single nested function/method transition pushes scoped params and local binding"
)]
fn step_nested_callable(
    state: &WalkState<'_>,
    stack: &mut Vec<WalkTask>,
    id: DeclId,
    is_fn: bool,
    name: SymId,
    params: &[zed_syntax::ast::Param],
    ret_ty: Option<zed_syntax::ast::TypeId>,
    body: ExprId,
    ctx: SpecContext,
) {
    let origin = nested_decl_origin(state, id);
    let ret_s = match ret_ty.and_then(|t| {
        resolve_type_kind_in(state.ast, state.index, Some(&state.type_scope), None, t)
    }) {
        Some(RecvKind::Struct(s)) => Some(s),
        _ => None,
    };
    push_scoped_params(state, stack, params, body, ctx, ret_s, ret_ty, false);
    if is_fn {
        stack.push(WalkTask::BindLocalFn(
            name,
            id,
            ctx.allows_erased_read(),
            origin,
        ));
    } else {
        stack.push(WalkTask::BindLocal(
            name,
            None,
            ctx.allows_erased_read(),
            origin,
        ));
    }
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

/// Returns `true` iff pattern `root` binds at least one identifier.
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

/// Collects pattern binders in `root` that may bind a callable value (skipping
/// non-arrow struct fields and non-arrow `Pat::Is` refinements).
pub(super) fn collect_callable_pat_binders(
    state: &WalkState<'_>,
    root: PatId,
    root_struct: Option<DeclId>,
    out: &mut FastHashSet<SymId>,
) {
    let mut stack = vec![(root, root_struct)];
    while let Some((pid, cur_struct)) = stack.pop() {
        let Some(pat) = state.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym) => {
                out.insert(*sym);
            }
            Pat::Is {
                binder: Some(sym),
                ty,
            } if type_contains_arrow(state.ast, state.index, Some(&state.type_scope), *ty) => {
                out.insert(*sym);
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
                    out.insert(*sym);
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
    out: &mut FastHashSet<SymId>,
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
            None => {
                out.insert(f.name);
            }
        }
    }
}

pub(super) fn push_nested_decl_exprs(ast: &AstArena, mut cur: DeclId, out: &mut Vec<ExprId>) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
        cur = *decl;
    }
    match ast.decl(cur) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            out.push(*body);
            out.extend(params.iter().filter_map(|p| p.default));
        }
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    out.push(*d);
                }
            }
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value)) => out.push(*value),
        Some(Decl::Push { target, value }) => {
            out.push(*value);
            out.extend(target.keys.iter().copied());
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            out.push(*value);
            for k in keys {
                match *k {
                    IndexKey::Bound { iter, .. } => out.push(iter),
                    IndexKey::Expr { expr, .. } => out.push(expr),
                }
            }
            for b in boundaries {
                out.push(b.value);
                for k in &b.keys {
                    match *k {
                        IndexKey::Bound { iter, .. } => out.push(iter),
                        IndexKey::Expr { expr, .. } => out.push(expr),
                    }
                }
            }
        }
        _ => {}
    }
}

fn has_punned_arg_in(args: &[CallArg], syms: &FastHashSet<SymId>) -> bool {
    args.iter()
        .any(|a| a.value.is_none() && a.label.is_some_and(|l| syms.contains(&l)))
}

/// Complete iterative visited-guarded AST walk checking whether `root`
/// references any symbol in `syms` (zero arbitrary node-count cutoffs).
pub(super) fn expr_references_any_sym(
    ast: &AstArena,
    root: ExprId,
    syms: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![root];
    let mut visited: FastHashSet<ExprId> = FastHashSet::default();
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        if !visited.insert(eid) {
            continue;
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Name(s) if syms.contains(s) => return true,
            Expr::Call { args, .. }
            | Expr::MethodCall { args, .. }
            | Expr::MutMethodCall { args, .. }
            | Expr::WithFacet { args, .. }
                if has_punned_arg_in(args, syms) =>
            {
                return true;
            }
            Expr::Without {
                args: Some(args), ..
            } if has_punned_arg_in(args, syms) => {
                return true;
            }
            Expr::Record(fs)
                if fs
                    .iter()
                    .any(|f| f.value.is_none() && syms.contains(&f.name)) =>
            {
                return true;
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                        push_nested_decl_exprs(ast, *did, &mut stack);
                    } else {
                        push_stmt_body_exprs(ast, sid, &mut stack);
                    }
                }
                continue;
            }
            Expr::Lambda { params, body } => {
                stack.push(*body);
                stack.extend(params.iter().filter_map(|p| p.default));
                continue;
            }
            _ => {}
        }
        kids.clear();
        push_non_block_children(expr, &mut kids);
        stack.extend(kids.iter().copied());
    }
    false
}
