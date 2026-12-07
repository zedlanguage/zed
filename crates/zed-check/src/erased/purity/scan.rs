//! Iterative AST expression, statement, nested-declaration, and pattern
//! transitions for [`super::PurityScanner`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, BindTarget, BoundaryItem, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget,
    Param, Pat, PatId, Stmt, StmtId, TypeId,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::struct_import::UnitStructTable;

use super::{ActiveFrame, OwnerRef, PurityScanner, ScanTask, is_primed_loop_push};

pub(super) struct TopMeta {
    pub(super) free_names: FastHashSet<SymId>,
    pub(super) all_names: FastHashSet<SymId>,
    pub(super) struct_field_order: FastHashMap<SymId, Vec<SymId>>,
    pub(super) struct_default_fields: FastHashMap<SymId, Vec<SymId>>,
    pub(super) imported_default_edges: Vec<((SymId, SymId), (SymId, SymId))>,
    pub(super) type_aliases: FastHashMap<SymId, TypeId>,
}

pub(super) fn collect_top_meta(
    ast: &AstArena,
    top_decls: &[DeclId],
    nested_types: &[DeclId],
) -> TopMeta {
    let all_decls: Vec<DeclId> = top_decls
        .iter()
        .chain(nested_types.iter())
        .copied()
        .collect();
    let struct_table = UnitStructTable::from_top_decls(ast, &all_decls);
    let mut free_names = FastHashSet::default();
    let mut all_names = FastHashSet::default();
    let mut struct_field_order: FastHashMap<SymId, Vec<SymId>> = FastHashMap::default();
    let mut struct_default_fields: FastHashMap<SymId, Vec<SymId>> = FastHashMap::default();
    let mut imported_default_edges: Vec<((SymId, SymId), (SymId, SymId))> = Vec::new();
    let mut type_aliases: FastHashMap<SymId, TypeId> = FastHashMap::default();
    for &raw_id in &all_decls {
        let mut cur = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
            cur = *decl;
        }
        match ast.decl(cur) {
            Some(Decl::Struct { name, .. }) => {
                free_names.insert(*name);
                all_names.insert(*name);
                let flat = struct_table.expand_fields(*name);
                let mut order = Vec::with_capacity(flat.len());
                let mut defaults = Vec::new();
                for ff in flat {
                    order.push(ff.name);
                    if ff.default.is_some() {
                        defaults.push(ff.name);
                        if ff.owner_struct != *name {
                            imported_default_edges
                                .push(((ff.owner_struct, ff.name), (*name, ff.name)));
                        }
                    }
                }
                struct_field_order.insert(*name, order);
                if !defaults.is_empty() {
                    struct_default_fields.insert(*name, defaults);
                }
            }
            Some(Decl::Function { name, .. } | Decl::IndexedDef { name, .. }) => {
                free_names.insert(*name);
                all_names.insert(*name);
            }
            Some(Decl::Method { name, .. }) => {
                all_names.insert(*name);
            }
            Some(Decl::Bind { targets, .. }) => {
                for t in targets {
                    if let BindTarget::Name(sym) = t {
                        free_names.insert(*sym);
                        all_names.insert(*sym);
                    }
                }
            }
            Some(Decl::TypeAlias { name, ty, .. }) => {
                type_aliases.insert(*name, *ty);
            }
            _ => {}
        }
    }
    TopMeta {
        free_names,
        all_names,
        struct_field_order,
        struct_default_fields,
        imported_default_edges,
        type_aliases,
    }
}

pub(super) fn push_fn_scan_tasks(
    stack: &mut Vec<ScanTask>,
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
) {
    stack.push(ScanTask::PopScope);
    if let Some(rt) = ret_ty {
        stack.push(ScanTask::CheckStructLit(rt, body));
    }
    stack.push(ScanTask::Expr(body));
    for p in params {
        stack.push(ScanTask::BindLocal(p.name));
    }
    stack.push(ScanTask::EnterScope);
    for p in params {
        if let Some(def) = p.default {
            if let Some(t) = p.ty {
                stack.push(ScanTask::CheckStructLit(t, def));
            }
            stack.push(ScanTask::Expr(def));
        }
    }
}

pub(super) fn push_index_key_tasks(stack: &mut Vec<ScanTask>, keys: &[IndexKey]) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => stack.push(ScanTask::Expr(iter)),
            IndexKey::Expr { expr, .. } => stack.push(ScanTask::Expr(expr)),
        }
    }
}

pub(super) fn push_indexed_def_tasks(
    stack: &mut Vec<ScanTask>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
) {
    for b in boundaries {
        push_index_key_tasks(stack, &b.keys);
        stack.push(ScanTask::Expr(b.value));
    }
    push_index_key_tasks(stack, keys);
    stack.push(ScanTask::Expr(value));
}

pub(super) fn step_scan_pat(scanner: &PurityScanner<'_>, pid: PatId, stack: &mut Vec<ScanTask>) {
    let Some(pat) = scanner.ast.pat(pid) else {
        return;
    };
    match pat {
        Pat::Name(sym)
        | Pat::Is {
            binder: Some(sym), ..
        } => stack.push(ScanTask::BindLocal(*sym)),
        Pat::Ctor { fields, .. } | Pat::Record(fields) => {
            for f in fields {
                match f.pat {
                    Some(sub) => stack.push(ScanTask::Pat(sub)),
                    None => stack.push(ScanTask::BindLocal(f.name)),
                }
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            for f in fields {
                match f.pat {
                    Some(sub) => stack.push(ScanTask::Pat(sub)),
                    None => stack.push(ScanTask::BindLocal(f.name)),
                }
            }
            for &p in positional {
                stack.push(ScanTask::Pat(p));
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for &p in items {
                stack.push(ScanTask::Pat(p));
            }
        }
        Pat::List { items, rest } => {
            for &p in items {
                stack.push(ScanTask::Pat(p));
            }
            if let Some(sym) = rest {
                stack.push(ScanTask::BindLocal(*sym));
            }
        }
        _ => {}
    }
}

pub(super) fn step_scan_stmt(
    scanner: &mut PurityScanner<'_>,
    sid: StmtId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    match scanner.ast.stmt(sid) {
        Some(Stmt::Bind {
            targets, ty, value, ..
        }) => {
            for t in targets {
                if let BindTarget::Name(s) = t {
                    stack.push(ScanTask::BindLocal(*s));
                }
            }
            if let Some(t) = *ty {
                stack.push(ScanTask::CheckStructLit(t, *value));
            }
            stack.push(ScanTask::Expr(*value));
            return;
        }
        Some(Stmt::Initial { target, value, .. }) => {
            match target {
                InitTarget::Typed { name, ty } => {
                    stack.push(ScanTask::BindLocal(*name));
                    stack.push(ScanTask::CheckStructLit(*ty, *value));
                }
                InitTarget::Names(ns) => {
                    for &n in ns {
                        stack.push(ScanTask::BindLocal(n));
                    }
                }
                InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                    push_index_key_tasks(stack, keys);
                }
            }
            stack.push(ScanTask::Expr(*value));
            return;
        }
        Some(Stmt::Push { target, .. }) if !is_primed_loop_push(target, scanner.interner) => {
            scanner.mark_active_impure();
        }
        Some(Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            stack.push(ScanTask::BindLocal(*name));
            push_indexed_def_tasks(stack, keys, *value, boundaries);
            return;
        }
        Some(Stmt::Return(vals)) => {
            if let Some(rt) = scanner.frames.last().and_then(|f| f.ret_ty)
                && vals.len() == 1
            {
                stack.push(ScanTask::CheckStructLit(rt, vals[0]));
            }
        }
        Some(Stmt::Decl(did)) => {
            step_scan_nested_decl(scanner, *did, stack);
            return;
        }
        _ => {}
    }
    kids.clear();
    push_stmt_body_exprs(scanner.ast, sid, kids);
    for &e in kids.iter() {
        stack.push(ScanTask::Expr(e));
    }
}

fn step_scan_nested_decl(
    scanner: &mut PurityScanner<'_>,
    mut cur: DeclId,
    stack: &mut Vec<ScanTask>,
) {
    while let Some(Decl::Annotated { decl, .. }) = scanner.ast.decl(cur) {
        cur = *decl;
    }
    match scanner.ast.decl(cur) {
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => {
            for t in targets {
                if let BindTarget::Name(s) = t {
                    stack.push(ScanTask::BindLocal(*s));
                }
            }
            if let Some(t) = *ty {
                stack.push(ScanTask::CheckStructLit(t, *value));
            }
            stack.push(ScanTask::Expr(*value));
        }
        Some(Decl::Expr(value)) => stack.push(ScanTask::Expr(*value)),
        Some(Decl::Push { target, value }) => {
            if !is_primed_loop_push(target, scanner.interner) {
                scanner.mark_active_impure();
            }
            for &k in &target.keys {
                stack.push(ScanTask::Expr(k));
            }
            stack.push(ScanTask::Expr(*value));
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            stack.push(ScanTask::BindLocal(*name));
            push_indexed_def_tasks(stack, keys, *value, boundaries);
        }
        Some(
            Decl::Function {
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
            },
        ) => {
            let next_depth = scanner.scope_depth + 1;
            scanner.bind_local(*name);
            scanner.frames.push(ActiveFrame {
                owners: vec![OwnerRef::NestedDecl(cur)],
                bind_depth: next_depth,
                ret_ty: *ret_ty,
            });
            stack.push(ScanTask::PopFrame);
            push_fn_scan_tasks(stack, params, *ret_ty, *body);
        }
        _ => {}
    }
}

fn record_punned_args(scanner: &mut PurityScanner<'_>, args: &[CallArg]) {
    for a in args {
        if a.value.is_none()
            && let Some(lbl) = a.label
        {
            scanner.record_symbol_ref(lbl, true);
        }
    }
}

pub(super) fn step_scan_expr(
    scanner: &mut PurityScanner<'_>,
    eid: ExprId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = scanner.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Name(sym) => {
            scanner.record_symbol_ref(*sym, true);
            return;
        }
        Expr::Call { callee, args } => {
            if let Some(Expr::Name(s)) = scanner.ast.expr(*callee) {
                scanner.record_struct_ctor_call(*s, args);
            }
            record_punned_args(scanner, args);
        }
        Expr::WithFacet { args, .. } => {
            record_punned_args(scanner, args);
        }
        Expr::MethodCall { method, args, .. } => {
            scanner.record_symbol_ref(*method, false);
            record_punned_args(scanner, args);
        }
        Expr::MutMethodCall { args, .. } => {
            scanner.mark_active_impure();
            record_punned_args(scanner, args);
        }
        Expr::InfixCall { op, .. } => scanner.record_symbol_ref(*op, true),
        Expr::Record(fields) => {
            for f in fields {
                if f.value.is_none() {
                    scanner.record_symbol_ref(f.name, true);
                }
            }
        }
        _ => {
            if step_scan_expr_scoped(scanner, eid, expr, stack) {
                return;
            }
        }
    }
    kids.clear();
    push_non_block_children(expr, kids);
    for &k in kids.iter() {
        stack.push(ScanTask::Expr(k));
    }
}

fn step_scan_expr_scoped(
    scanner: &mut PurityScanner<'_>,
    eid: ExprId,
    expr: &Expr,
    stack: &mut Vec<ScanTask>,
) -> bool {
    match expr {
        Expr::Lambda { params, body } => {
            let next_depth = scanner.scope_depth + 1;
            scanner.frames.push(ActiveFrame {
                owners: vec![OwnerRef::Lambda(eid)],
                bind_depth: next_depth,
                ret_ty: None,
            });
            stack.push(ScanTask::PopFrame);
            push_fn_scan_tasks(stack, params, None, *body);
        }
        Expr::Block { stmts, tail } => {
            stack.push(ScanTask::PopScope);
            if let Some(t) = tail {
                stack.push(ScanTask::Expr(*t));
            }
            for &s in stmts.iter().rev() {
                stack.push(ScanTask::Stmt(s));
            }
            stack.push(ScanTask::EnterScope);
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                stack.push(ScanTask::PopScope);
                stack.push(ScanTask::Expr(arm.body));
                if let Some(g) = arm.guard {
                    stack.push(ScanTask::Expr(g));
                }
                stack.push(ScanTask::Pat(arm.pat));
                stack.push(ScanTask::EnterScope);
            }
            stack.push(ScanTask::Expr(*scrutinee));
        }
        Expr::Else { expr, arms } => {
            for arm in arms.iter().rev() {
                stack.push(ScanTask::PopScope);
                stack.push(ScanTask::Expr(arm.body));
                if let Some(p) = arm.pat {
                    stack.push(ScanTask::Pat(p));
                }
                stack.push(ScanTask::EnterScope);
            }
            stack.push(ScanTask::Expr(*expr));
        }
        Expr::For { gens, guard, body } => {
            stack.push(ScanTask::PopScope);
            stack.push(ScanTask::Expr(*body));
            if let Some(g) = guard {
                stack.push(ScanTask::Expr(*g));
            }
            for g in gens.iter().rev() {
                for b in &g.binders {
                    if let BindTarget::Name(sym) = b {
                        stack.push(ScanTask::BindLocal(*sym));
                    }
                }
                stack.push(ScanTask::Expr(g.iter));
            }
            stack.push(ScanTask::EnterScope);
        }
        Expr::Loop { step_var, body } => {
            stack.push(ScanTask::PopScope);
            stack.push(ScanTask::Expr(*body));
            if let Some(sv) = step_var {
                stack.push(ScanTask::BindLocal(*sv));
            }
            stack.push(ScanTask::EnterScope);
        }
        _ => return false,
    }
    true
}
