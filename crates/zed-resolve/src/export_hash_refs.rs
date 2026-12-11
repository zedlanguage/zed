//! Scope-aware iterative AST symbol reference collector for local-helper SCCs.

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Param, Pat, PatField,
    PatId, Stmt, StmtId, StringPart, StructField, Type, TypeId,
};

use crate::export_hash_gen::{
    push_ref_for, push_ref_indexed_def, push_ref_initial, push_ref_loop, push_ref_push,
    push_ref_type_side_tables,
};
use crate::export_hash_ty::AlphaScope;

/// Read-only unit context used to distinguish unshadowed unit qualifiers from
/// shadowed local/parameter/top-level receivers during reference collection.
pub(crate) struct RefCollectEnv<'a> {
    pub(crate) unit_aliases: &'a BTreeMap<SymId, Vec<SymId>>,
    pub(crate) top_non_local: &'a FastHashSet<SymId>,
    pub(crate) local_syms: &'a FastHashMap<SymId, usize>,
    pub(crate) utf8_string_sym: Option<SymId>,
}

pub(crate) enum RefWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
    Type(TypeId),
    Pat(PatId),
    Bind(SymId),
    PushScope,
    PopScope,
}

/// Iteratively collects all unshadowed value, method, field-UFCS, and
/// single-segment type symbols referenced inside `root` in source order.
pub(crate) fn collect_decl_referenced_syms(
    arena: &AstArena,
    root: DeclId,
    env: &RefCollectEnv<'_>,
    out: &mut Vec<SymId>,
) {
    let mut alpha = AlphaScope::new();
    let mut work = vec![RefWork::Decl(root)];
    let mut is_root = true;

    while let Some(item) = work.pop() {
        match item {
            RefWork::PushScope => alpha.push_scope(),
            RefWork::PopScope => alpha.pop_scope(),
            RefWork::Bind(sym) => _ = alpha.bind(sym),
            RefWork::Decl(id) => {
                let is_annot = matches!(arena.decl(id), Some(Decl::Annotated { .. }));
                let bind_nested = !is_root;
                if !is_annot {
                    is_root = false;
                }
                step_ref_decl(arena, id, bind_nested, &mut alpha, out, &mut work);
            }
            RefWork::Stmt(id) => step_ref_stmt(arena, id, &alpha, out, &mut work),
            RefWork::Expr(id) => {
                if let Some(e) = arena.expr(id) {
                    push_ref_expr(arena, e, &alpha, env, out, &mut work);
                }
            }
            RefWork::Type(id) => {
                if let Some(t) = arena.ty(id) {
                    push_ref_type_side_tables(arena, id, &alpha, out, &mut work);
                    push_ref_type(t, out, &mut work);
                }
            }
            RefWork::Pat(id) => {
                if let Some(p) = arena.pat(id) {
                    push_ref_pat(p, &mut alpha, out, &mut work);
                }
            }
        }
    }
}

fn is_unit_alias_receiver(
    arena: &AstArena,
    receiver: ExprId,
    alpha: &AlphaScope,
    env: &RefCollectEnv<'_>,
) -> bool {
    let Some(Expr::Name(sym)) = arena.expr(receiver) else {
        return false;
    };
    if alpha.lookup(*sym).is_some()
        || env.local_syms.contains_key(sym)
        || env.top_non_local.contains(sym)
    {
        return false;
    }
    env.unit_aliases.contains_key(sym)
}

pub(crate) fn push_unshadowed(sym: SymId, alpha: &AlphaScope, out: &mut Vec<SymId>) {
    if alpha.lookup(sym).is_none() {
        out.push(sym);
    }
}

fn step_ref_decl(
    arena: &AstArena,
    id: DeclId,
    bind_nested: bool,
    alpha: &mut AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    match arena.decl(id) {
        Some(Decl::Annotated { annots, decl }) => {
            work.push(RefWork::Decl(*decl));
            for annot in annots.iter().rev() {
                push_call_arg_refs(&annot.args, alpha, out, work);
            }
        }
        Some(Decl::Function {
            name,
            params,
            ret_ty,
            body,
            ..
        }) => {
            if bind_nested {
                let _ = alpha.bind(*name);
            }
            push_callable_refs(params, *ret_ty, *body, arena.decl_proofs(id), work);
        }
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            body,
            ..
        }) => {
            out.push(*receiver);
            push_callable_refs(params, *ret_ty, *body, arena.decl_proofs(id), work);
        }
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => {
            if bind_nested {
                push_bind_targets(targets, work);
            }
            work.push(RefWork::Expr(*value));
            work.extend(ty.map(RefWork::Type));
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => push_ref_indexed_def(*name, keys, *value, boundaries, bind_nested, work),
        Some(Decl::Push { target, value }) => push_ref_push(target, *value, alpha, out, work),
        Some(Decl::Expr(value)) => work.push(RefWork::Expr(*value)),
        Some(Decl::TypeAlias { ty, .. } | Decl::Signature { ty, .. }) => {
            work.push(RefWork::Type(*ty));
        }
        Some(Decl::Struct { fields, .. }) => {
            crate::walk_spec::push_ref_struct_laws(arena.struct_laws(id), work);
            for f in fields.iter().rev() {
                match f {
                    StructField::Typed { ty, default, .. } => {
                        work.extend(default.map(RefWork::Expr));
                        work.push(RefWork::Type(*ty));
                    }
                    StructField::Import { path, args, .. } => {
                        push_single_path(path, out);
                        work.extend(args.iter().rev().map(|a| RefWork::Type(a.ty)));
                    }
                }
            }
        }
        Some(d @ (Decl::Interface { .. } | Decl::Law { .. } | Decl::Proof { .. })) => {
            crate::walk_spec::push_ref_spec_decl(d, out, work);
        }
        _ => {}
    }
}

fn push_bind_targets(targets: &[BindTarget], work: &mut Vec<RefWork>) {
    for target in targets.iter().rev() {
        if let BindTarget::Name(sym) = target {
            work.push(RefWork::Bind(*sym));
        }
    }
}

fn push_callable_refs(
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    proofs: &[ExprId],
    work: &mut Vec<RefWork>,
) {
    work.push(RefWork::PopScope);
    work.extend(proofs.iter().rev().copied().map(RefWork::Expr));
    work.push(RefWork::Expr(body));
    work.extend(ret_ty.map(RefWork::Type));
    for p in params.iter().rev() {
        work.push(RefWork::Bind(p.name));
        work.extend(p.default.map(RefWork::Expr));
        work.extend(p.ty.map(RefWork::Type));
    }
    work.push(RefWork::PushScope);
}

fn step_ref_stmt(
    arena: &AstArena,
    id: StmtId,
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    match arena.stmt(id) {
        Some(Stmt::Decl(d)) => work.push(RefWork::Decl(*d)),
        Some(Stmt::Bind {
            targets, ty, value, ..
        }) => {
            push_bind_targets(targets, work);
            work.push(RefWork::Expr(*value));
            work.extend(ty.map(RefWork::Type));
        }
        Some(Stmt::Initial { target, value, .. }) => {
            push_ref_initial(target, *value, alpha, out, work);
        }
        Some(Stmt::While(value) | Stmt::Until(value) | Stmt::Expr(value)) => {
            work.push(RefWork::Expr(*value));
        }
        Some(Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        }) => {
            push_ref_indexed_def(*name, keys, *value, boundaries, true, work);
        }
        Some(Stmt::Push { target, value }) => push_ref_push(target, *value, alpha, out, work),
        Some(Stmt::Emit { target, value }) => {
            crate::walk_spec::push_ref_emit(target.as_ref(), *value, alpha, out, work);
        }
        Some(Stmt::Return(es)) => work.extend(es.iter().rev().copied().map(RefWork::Expr)),
        _ => {}
    }
}

fn push_ref_expr(
    arena: &AstArena,
    expr: &Expr,
    alpha: &AlphaScope,
    env: &RefCollectEnv<'_>,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    match expr {
        Expr::Name(s) => push_unshadowed(*s, alpha, out),
        Expr::StringInterp { parts, .. } => {
            if let Some(utf8_sym) = env.utf8_string_sym {
                push_unshadowed(utf8_sym, alpha, out);
            }
            for part in parts.iter().rev() {
                if let StringPart::Hole(e) = part {
                    work.push(RefWork::Expr(*e));
                }
            }
        }
        Expr::InfixCall { op, lhs, rhs } => {
            push_unshadowed(*op, alpha, out);
            work.push(RefWork::Expr(*rhs));
            work.push(RefWork::Expr(*lhs));
        }
        Expr::Call { callee: base, args } | Expr::WithFacet { base, args, .. } => {
            push_call_arg_refs(args, alpha, out, work);
            work.push(RefWork::Expr(*base));
        }
        Expr::Without { base, args, .. } => {
            crate::walk_spec::push_ref_without(*base, args.as_deref(), alpha, out, work);
        }
        Expr::Remap(r) => crate::walk_remap::push_ref_remap(r, work),
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            if !is_unit_alias_receiver(arena, *receiver, alpha, env) {
                out.push(*method);
            }
            push_call_arg_refs(args, alpha, out, work);
            work.push(RefWork::Expr(*receiver));
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            if !is_unit_alias_receiver(arena, *receiver, alpha, env) {
                out.push(*field);
            }
            work.push(RefWork::Expr(*receiver));
        }
        Expr::Record(fields) => {
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    work.push(RefWork::Expr(v));
                } else {
                    push_unshadowed(f.name, alpha, out);
                }
            }
        }
        Expr::Annotated { annots, expr } => {
            work.push(RefWork::Expr(*expr));
            for annot in annots.iter().rev() {
                push_call_arg_refs(&annot.args, alpha, out, work);
            }
        }
        Expr::Block { stmts, tail } => {
            work.push(RefWork::PopScope);
            work.extend(tail.map(RefWork::Expr));
            work.extend(stmts.iter().rev().copied().map(RefWork::Stmt));
            work.push(RefWork::PushScope);
        }
        other => push_ref_expr_ctrl(other, work),
    }
}

pub(crate) fn push_call_arg_refs(
    args: &[CallArg],
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    for a in args.iter().rev() {
        if let Some(v) = a.value {
            work.push(RefWork::Expr(v));
        } else if let Some(lbl) = a.label {
            push_unshadowed(lbl, alpha, out);
        }
    }
}

fn push_ref_expr_ctrl(expr: &Expr, work: &mut Vec<RefWork>) {
    match expr {
        Expr::Is {
            expr: operand, ty, ..
        } => {
            work.push(RefWork::Type(*ty));
            work.push(RefWork::Expr(*operand));
        }
        Expr::Unary { operand, .. }
        | Expr::ReadFacet {
            receiver: operand, ..
        } => work.push(RefWork::Expr(*operand)),
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            work.extend([RefWork::Expr(*rhs), RefWork::Expr(*lhs)]);
        }
        Expr::Range { start, end, .. } => {
            work.extend(end.map(RefWork::Expr));
            work.push(RefWork::Expr(*start));
        }
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        }
        | Expr::Display(DisplayExpr::Set(items)) => {
            work.extend(items.iter().rev().copied().map(RefWork::Expr));
        }
        Expr::Display(DisplayExpr::Map(entries)) => {
            for &(k, v) in entries.iter().rev() {
                work.push(RefWork::Expr(v));
                work.push(RefWork::Expr(k));
            }
        }
        Expr::Lambda { params, body } => push_callable_refs(params, None, *body, &[], work),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.extend(else_branch.map(RefWork::Expr));
            work.extend([RefWork::Expr(*then_branch), RefWork::Expr(*cond)]);
        }
        Expr::Else { expr, arms } => {
            for a in arms.iter().rev() {
                work.extend([RefWork::PopScope, RefWork::Expr(a.body)]);
                work.extend(a.pat.map(RefWork::Pat));
                work.push(RefWork::PushScope);
            }
            work.push(RefWork::Expr(*expr));
        }
        Expr::Match { scrutinee, arms } => {
            for a in arms.iter().rev() {
                work.extend([RefWork::PopScope, RefWork::Expr(a.body)]);
                work.extend(a.guard.map(RefWork::Expr));
                work.extend([RefWork::Pat(a.pat), RefWork::PushScope]);
            }
            work.push(RefWork::Expr(*scrutinee));
        }
        Expr::With { base, updates } => {
            work.extend(updates.iter().rev().map(|u| RefWork::Expr(u.value)));
            work.push(RefWork::Expr(*base));
        }
        Expr::For { gens, guard, body } => push_ref_for(gens, *guard, *body, work),
        Expr::Loop { step_var, body } => push_ref_loop(*step_var, *body, work),
        _ => {}
    }
}

fn push_single_path(path: &[SymId], out: &mut Vec<SymId>) {
    if let [sym] = path {
        out.push(*sym);
    }
}

fn push_ref_type(ty: &Type, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match ty {
        Type::Name(path) => push_single_path(path, out),
        Type::Apply { path, args } => {
            push_single_path(path, out);
            work.extend(args.iter().rev().map(|a| RefWork::Type(a.ty)));
        }
        Type::AtomApply { args, .. } => work.extend(args.iter().rev().map(|a| RefWork::Type(a.ty))),
        Type::Range {
            base, low, high, ..
        } => {
            work.extend(high.map(RefWork::Expr));
            work.extend(low.map(RefWork::Expr));
            work.push(RefWork::Type(*base));
        }
        Type::Array(inner) | Type::Not(inner) => work.push(RefWork::Type(*inner)),
        Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
            work.extend(items.iter().rev().copied().map(RefWork::Type));
        }
        Type::Record(fields) => work.extend(fields.iter().rev().map(|f| RefWork::Type(f.ty))),
        Type::Diff { base, without } => {
            work.extend([RefWork::Type(*without), RefWork::Type(*base)]);
        }
        Type::Arrow { params, ret, .. } => {
            work.push(RefWork::Type(*ret));
            work.extend(params.iter().rev().map(|p| RefWork::Type(p.ty)));
        }
        _ => {}
    }
}

fn push_pat_field_refs(fields: &[PatField], work: &mut Vec<RefWork>) {
    for f in fields.iter().rev() {
        work.push(f.pat.map_or(RefWork::Bind(f.name), RefWork::Pat));
    }
}

fn push_ref_pat(pat: &Pat, alpha: &mut AlphaScope, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match pat {
        Pat::Name(sym) => _ = alpha.bind(*sym),
        Pat::Ctor { path, fields } => {
            push_single_path(path, out);
            push_pat_field_refs(fields, work);
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            push_pat_field_refs(fields, work);
            work.extend(positional.iter().rev().copied().map(RefWork::Pat));
        }
        Pat::Record(fields) => push_pat_field_refs(fields, work),
        Pat::Tuple(items) | Pat::Or(items) => {
            work.extend(items.iter().rev().copied().map(RefWork::Pat));
        }
        Pat::List { items, rest } => {
            work.extend(rest.map(RefWork::Bind));
            work.extend(items.iter().rev().copied().map(RefWork::Pat));
        }
        Pat::Is { binder, ty } => {
            work.extend(binder.map(RefWork::Bind));
            work.push(RefWork::Type(*ty));
        }
        Pat::Range { low, high, .. } => {
            work.extend(high.map(RefWork::Pat));
            work.push(RefWork::Pat(*low));
        }
        _ => {}
    }
}
