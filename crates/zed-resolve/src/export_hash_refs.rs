//! Iterative AST symbol reference collector for local-helper SCC construction
//! backing [`crate::export_hash_local`].

use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, Pat, PatField, PatId, Stmt, StmtId, StructField,
    Type, TypeArg, TypeId,
};

enum RefWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
    Type(TypeId),
    Pat(PatId),
}

/// Iteratively collects all value, method, and single-segment type symbols
/// referenced inside `root` for local-helper dependency SCC construction.
pub(crate) fn collect_decl_referenced_syms(arena: &AstArena, root: DeclId, out: &mut Vec<SymId>) {
    let mut work = vec![RefWork::Decl(root)];
    while let Some(item) = work.pop() {
        match item {
            RefWork::Decl(id) => step_ref_decl(arena, id, out, &mut work),
            RefWork::Stmt(id) => step_ref_stmt(arena, id, out, &mut work),
            RefWork::Expr(id) => {
                if let Some(e) = arena.expr(id) {
                    push_ref_expr(e, out, &mut work);
                }
            }
            RefWork::Type(id) => {
                if let Some(t) = arena.ty(id) {
                    push_ref_type(t, out, &mut work);
                }
            }
            RefWork::Pat(id) => {
                if let Some(p) = arena.pat(id) {
                    push_ref_pat(p, out, &mut work);
                }
            }
        }
    }
}

fn step_ref_decl(arena: &AstArena, id: DeclId, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match arena.decl(id) {
        Some(Decl::Annotated { decl, .. }) => work.push(RefWork::Decl(*decl)),
        Some(Decl::Function {
            params,
            ret_ty,
            body,
            ..
        }) => {
            push_callable_refs(params, *ret_ty, *body, work);
        }
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            body,
            ..
        }) => {
            out.push(*receiver);
            push_callable_refs(params, *ret_ty, *body, work);
        }
        Some(Decl::Bind { ty, value, .. }) => {
            if let Some(t) = ty {
                work.push(RefWork::Type(*t));
            }
            work.push(RefWork::Expr(*value));
        }
        Some(Decl::Push { value, .. } | Decl::Expr(value)) => {
            work.push(RefWork::Expr(*value));
        }
        Some(Decl::TypeAlias { ty, .. } | Decl::Signature { ty, .. }) => {
            work.push(RefWork::Type(*ty));
        }
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                match f {
                    StructField::Typed { ty, default, .. } => {
                        work.push(RefWork::Type(*ty));
                        if let Some(d) = default {
                            work.push(RefWork::Expr(*d));
                        }
                    }
                    StructField::Import { path, args, .. } => {
                        if let [sym] = path.as_slice() {
                            out.push(*sym);
                        }
                        push_type_arg_refs(args, work);
                    }
                }
            }
        }
        _ => {}
    }
}

fn push_callable_refs(
    params: &[zed_syntax::ast::Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    work: &mut Vec<RefWork>,
) {
    work.push(RefWork::Expr(body));
    if let Some(rt) = ret_ty {
        work.push(RefWork::Type(rt));
    }
    for p in params {
        if let Some(t) = p.ty {
            work.push(RefWork::Type(t));
        }
        if let Some(d) = p.default {
            work.push(RefWork::Expr(d));
        }
    }
}

fn step_ref_stmt(arena: &AstArena, id: StmtId, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match arena.stmt(id) {
        Some(Stmt::Decl(d)) => work.push(RefWork::Decl(*d)),
        Some(Stmt::Bind { ty, value, .. }) => {
            if let Some(t) = ty {
                work.push(RefWork::Type(*t));
            }
            work.push(RefWork::Expr(*value));
        }
        Some(Stmt::Expr(value)) => work.push(RefWork::Expr(*value)),
        Some(Stmt::Push { target, value }) => {
            if let Some(&first) = target.path.first() {
                out.push(first);
            }
            work.push(RefWork::Expr(*value));
        }
        Some(Stmt::Return(es)) => {
            for &e in es {
                work.push(RefWork::Expr(e));
            }
        }
        _ => {}
    }
}

fn push_ref_expr(expr: &Expr, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match expr {
        Expr::Name(s) => out.push(*s),
        Expr::InfixCall { op, lhs, rhs } => {
            out.push(*op);
            work.push(RefWork::Expr(*lhs));
            work.push(RefWork::Expr(*rhs));
        }
        Expr::Call { callee, args } => {
            work.push(RefWork::Expr(*callee));
            push_call_arg_refs(args, out, work);
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            out.push(*method);
            work.push(RefWork::Expr(*receiver));
            push_call_arg_refs(args, out, work);
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    work.push(RefWork::Expr(v));
                } else {
                    out.push(f.name);
                }
            }
        }
        Expr::Block { stmts, tail } => {
            for &s in stmts {
                work.push(RefWork::Stmt(s));
            }
            if let Some(t) = tail {
                work.push(RefWork::Expr(*t));
            }
        }
        Expr::Is {
            expr: operand, ty, ..
        } => {
            work.push(RefWork::Expr(*operand));
            work.push(RefWork::Type(*ty));
        }
        Expr::Unary { operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        } => work.push(RefWork::Expr(*operand)),
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            work.push(RefWork::Expr(*lhs));
            work.push(RefWork::Expr(*rhs));
        }
        other => push_ref_expr_ctrl(other, work),
    }
}

fn push_call_arg_refs(args: &[CallArg], out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    for a in args {
        if let Some(v) = a.value {
            work.push(RefWork::Expr(v));
        } else if let Some(lbl) = a.label {
            out.push(lbl);
        }
    }
}

fn push_ref_expr_ctrl(expr: &Expr, work: &mut Vec<RefWork>) {
    match expr {
        Expr::Range { start, end, .. } => {
            work.push(RefWork::Expr(*start));
            if let Some(e) = end {
                work.push(RefWork::Expr(*e));
            }
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            work.extend(items.iter().copied().map(RefWork::Expr));
        }
        Expr::Lambda { params, body } => {
            push_callable_refs(params, None, *body, work);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(RefWork::Expr(*cond));
            work.push(RefWork::Expr(*then_branch));
            if let Some(eb) = else_branch {
                work.push(RefWork::Expr(*eb));
            }
        }
        Expr::Else { expr, arms } => {
            work.push(RefWork::Expr(*expr));
            for a in arms {
                if let Some(p) = a.pat {
                    work.push(RefWork::Pat(p));
                }
                work.push(RefWork::Expr(a.body));
            }
        }
        Expr::Match { scrutinee, arms } => {
            work.push(RefWork::Expr(*scrutinee));
            for a in arms {
                work.push(RefWork::Pat(a.pat));
                if let Some(g) = a.guard {
                    work.push(RefWork::Expr(g));
                }
                work.push(RefWork::Expr(a.body));
            }
        }
        Expr::With { base, updates } => {
            work.push(RefWork::Expr(*base));
            work.extend(updates.iter().map(|u| RefWork::Expr(u.value)));
        }
        Expr::For { gens, guard, body } => {
            work.push(RefWork::Expr(*body));
            if let Some(g) = guard {
                work.push(RefWork::Expr(*g));
            }
            work.extend(gens.iter().map(|g| RefWork::Expr(g.iter)));
        }
        _ => {}
    }
}

fn push_type_arg_refs(args: &[TypeArg], work: &mut Vec<RefWork>) {
    work.extend(args.iter().map(|a| RefWork::Type(a.ty)));
}

fn push_ref_type(ty: &Type, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match ty {
        Type::Name(path) => {
            if let [sym] = path.as_slice() {
                out.push(*sym);
            }
        }
        Type::Apply { path, args } => {
            if let [sym] = path.as_slice() {
                out.push(*sym);
            }
            push_type_arg_refs(args, work);
        }
        Type::AtomApply { args, .. } => push_type_arg_refs(args, work),
        Type::Range {
            base, low, high, ..
        } => {
            work.push(RefWork::Type(*base));
            if let Some(lo) = low {
                work.push(RefWork::Expr(*lo));
            }
            if let Some(hi) = high {
                work.push(RefWork::Expr(*hi));
            }
        }
        Type::Array(inner) | Type::Not(inner) => work.push(RefWork::Type(*inner)),
        Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
            work.extend(items.iter().copied().map(RefWork::Type));
        }
        Type::Record(fields) => {
            work.extend(fields.iter().map(|f| RefWork::Type(f.ty)));
        }
        Type::Diff { base, without } => {
            work.push(RefWork::Type(*base));
            work.push(RefWork::Type(*without));
        }
        Type::Arrow { params, ret, .. } => {
            work.push(RefWork::Type(*ret));
            work.extend(params.iter().map(|p| RefWork::Type(p.ty)));
        }
        _ => {}
    }
}

fn push_pat_field_refs(fields: &[PatField], work: &mut Vec<RefWork>) {
    for f in fields {
        if let Some(sub) = f.pat {
            work.push(RefWork::Pat(sub));
        }
    }
}

fn push_ref_pat(pat: &Pat, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match pat {
        Pat::Ctor { path, fields } => {
            if let [sym] = path.as_slice() {
                out.push(*sym);
            }
            push_pat_field_refs(fields, work);
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            push_pat_field_refs(fields, work);
            work.extend(positional.iter().copied().map(RefWork::Pat));
        }
        Pat::Record(fields) => push_pat_field_refs(fields, work),
        Pat::Tuple(items) | Pat::Or(items) | Pat::List { items, .. } => {
            work.extend(items.iter().copied().map(RefWork::Pat));
        }
        Pat::Is { ty, .. } => work.push(RefWork::Type(*ty)),
        Pat::Range { low, high, .. } => {
            work.push(RefWork::Pat(*low));
            if let Some(hi) = high {
                work.push(RefWork::Pat(*hi));
            }
        }
        _ => {}
    }
}
