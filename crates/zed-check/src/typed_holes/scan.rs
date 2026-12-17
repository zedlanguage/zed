//! Strictly iterative `O(V + E)` post-pass scanning remaining unrecorded
//! type-position `?` holes (e.g., parameter annotations, type aliases, `is ?`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, DisplayExpr, Expr, ExprId, InitTarget, Stmt, StringPart,
    StructField, Type as AstType, TypeId as AstTypeId,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::record_type_hole;

/// Resolves a callable's declared return type `(TypeId, Span)`, returning
/// `(Some(hole_tid), None)` when the return annotation is a `?` type hole.
pub(crate) fn resolve_callable_ret_ann(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ret_ty_ast: Option<AstTypeId>,
    sig_ret: Option<zed_types::TypeId>,
    decl_span: Span,
) -> (Option<AstTypeId>, Option<(zed_types::TypeId, Span)>) {
    if let Some(hole_tid) = super::ast_type_hole_id(inputs.ast, ret_ty_ast) {
        return (Some(hole_tid), None);
    }
    let declared = ret_ty_ast.map(|tid| {
        let t = match sig_ret {
            Some(t) => t,
            None => {
                crate::ty_lower::lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid)
            }
        };
        (t, inputs.ast.type_span(tid).unwrap_or(decl_span))
    });
    (None, declared)
}

/// Resolves a top-level binding annotation `(TypeId, Span)` plus first target
/// name, returning `(Some(hole_tid), None, name)` when annotated with `?`.
pub(crate) fn resolve_top_bind_ann(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ty_ast: Option<AstTypeId>,
    span: Span,
) -> (
    Option<AstTypeId>,
    Option<(zed_types::TypeId, Span)>,
    Option<SymId>,
) {
    let bind_name = targets.first().and_then(|t| match t {
        BindTarget::Name(s) => Some(*s),
        BindTarget::Wild => None,
    });
    if let Some(hole_tid) = super::ast_type_hole_id(inputs.ast, ty_ast) {
        return (Some(hole_tid), None, bind_name);
    }
    let ann = ty_ast.map(|tid| {
        let t = crate::ty_lower::lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid);
        (t, inputs.ast.type_span(tid).unwrap_or(span))
    });
    (None, ann, bind_name)
}

/// Records a staged callable's return-type `?` hole (`f(...) -> ? = body`),
/// if present on `decl_id`.
pub fn record_staged_ret_hole(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    def_id: Option<zed_resolve::DefId>,
    body_ty: zed_types::TypeId,
) {
    let ret_ty = match inputs.ast.decl(decl_id) {
        Some(Decl::Function { ret_ty, .. } | Decl::Method { ret_ty, .. }) => *ret_ty,
        _ => None,
    };
    if let Some(tid) = super::ast_type_hole_id(inputs.ast, ret_ty) {
        let nm = def_id.and_then(|d| env.def_names.get(d).copied());
        record_type_hole(env, inputs, tid, body_ty, nm);
    }
}

/// Records a top-level binding's `?` type hole (`x: ? = rhs`) using the first
/// named target as its enclosing name.
pub fn record_bind_hole_targets(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    hole_tid: AstTypeId,
    val_ty: zed_types::TypeId,
    targets: &[BindTarget],
) {
    let bind_name = targets.first().and_then(|t| match t {
        BindTarget::Name(s) => Some(*s),
        BindTarget::Wild => None,
    });
    record_type_hole(env, inputs, hole_tid, val_ty, bind_name);
}

/// Scans `top_decls` iteratively for any remaining `AstType::Hole` nodes not
/// already recorded by direct return/binding inference and records them cleanly.
pub fn finalize_unrecorded_type_holes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let mut recorded: FastHashSet<Span> = env.holes.records.iter().map(|h| h.span).collect();
    let prel_start = env.intrinsic_config.trusted_prelude_start;
    let mut ty_stack: Vec<(AstTypeId, Option<SymId>)> = Vec::new();
    collect_decl_type_roots(inputs.ast, top_decls, prel_start, &mut ty_stack);
    while let Some((tid, owner)) = ty_stack.pop() {
        if let Some(ty) = inputs.ast.ty(tid) {
            let span = inputs.ast.type_span(tid).unwrap_or_else(Span::synthetic);
            if prel_start.is_some_and(|off| !span.is_synthetic() && span.start.0 >= off) {
                continue;
            }
            step_type_hole_node(
                env,
                inputs,
                tid,
                ty,
                span,
                owner,
                &mut recorded,
                &mut ty_stack,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative type-hole node visitor threads env, inputs, node info, dedup set, and stack"
)]
fn step_type_hole_node(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    tid: AstTypeId,
    ty: &AstType,
    span: Span,
    owner: Option<SymId>,
    recorded: &mut FastHashSet<Span>,
    ty_stack: &mut Vec<(AstTypeId, Option<SymId>)>,
) {
    match ty {
        AstType::Hole => {
            if recorded.insert(span) {
                record_type_hole(env, inputs, tid, env.arena.any, owner);
            }
        }
        AstType::Apply { args, .. } | AstType::AtomApply { args, .. } => {
            for a in args.iter().rev() {
                ty_stack.push((a.ty, owner));
            }
        }
        AstType::Range { base, .. } | AstType::Array(base) | AstType::Not(base) => {
            ty_stack.push((*base, owner));
        }
        AstType::Tuple(xs) | AstType::And(xs) | AstType::Or(xs) => {
            for &x in xs.iter().rev() {
                ty_stack.push((x, owner));
            }
        }
        AstType::Record(fs) => {
            for f in fs.iter().rev() {
                ty_stack.push((f.ty, owner));
            }
        }
        AstType::Diff { base, without }
        | AstType::BiMap {
            key: base,
            val: without,
        } => {
            ty_stack.push((*without, owner));
            ty_stack.push((*base, owner));
        }
        AstType::Arrow { params, ret, .. } => {
            ty_stack.push((*ret, owner));
            if let Some(upper) = inputs.ast.arrow_domain_upper(tid) {
                ty_stack.push((upper, owner));
            }
            for p in params.iter().rev() {
                ty_stack.push((p.ty, owner));
            }
        }
        AstType::Name(_)
        | AstType::Atom(_)
        | AstType::AnyAtom
        | AstType::Infer
        | AstType::LitInt { .. }
        | AstType::LitRat { .. }
        | AstType::LitFloat { .. }
        | AstType::LitBool(_)
        | AstType::LitString(_)
        | AstType::Error => {}
    }
}

fn collect_decl_type_roots(
    ast: &AstArena,
    top_decls: &[DeclId],
    prel_start: Option<u32>,
    out: &mut Vec<(AstTypeId, Option<SymId>)>,
) {
    let mut decl_stack: Vec<(DeclId, Option<SymId>)> =
        top_decls.iter().rev().map(|&d| (d, None)).collect();
    let mut expr_stack: Vec<(ExprId, Option<SymId>)> = Vec::new();
    while let Some((did, inherited)) = decl_stack.pop() {
        let span = ast.decl_span(did).unwrap_or_else(Span::synthetic);
        if prel_start.is_some_and(|off| !span.is_synthetic() && span.start.0 >= off) {
            continue;
        }
        if let Some(decl) = ast.decl(did) {
            push_decl_type_roots(decl, inherited, &mut decl_stack, &mut expr_stack, out);
            drain_expr_type_roots(ast, &mut expr_stack, &mut decl_stack, out);
        }
    }
}

fn push_decl_type_roots(
    decl: &Decl,
    inherited: Option<SymId>,
    decl_stack: &mut Vec<(DeclId, Option<SymId>)>,
    expr_stack: &mut Vec<(ExprId, Option<SymId>)>,
    out: &mut Vec<(AstTypeId, Option<SymId>)>,
) {
    match decl {
        Decl::Annotated { decl: inner, .. } => decl_stack.push((*inner, inherited)),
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
        } => {
            let owner = Some(*name);
            if let Some(rt) = ret_ty {
                out.push((*rt, owner));
            }
            for p in params.iter().rev() {
                if let Some(pt) = p.ty {
                    out.push((pt, owner));
                }
            }
            expr_stack.push((*body, owner));
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            let owner = targets.first().and_then(|t| match t {
                BindTarget::Name(s) => Some(*s),
                BindTarget::Wild => inherited,
            });
            if let Some(t) = ty {
                out.push((*t, owner));
            }
            expr_stack.push((*value, owner));
        }
        Decl::TypeAlias { name, ty, .. } | Decl::Signature { name, ty, .. } => {
            out.push((*ty, Some(*name)));
        }
        Decl::Struct { name, fields, .. } => {
            for f in fields.iter().rev() {
                if let StructField::Typed { ty, default, .. } = f {
                    out.push((*ty, Some(*name)));
                    if let Some(d) = default {
                        expr_stack.push((*d, Some(*name)));
                    }
                }
            }
        }
        Decl::Expr(e) | Decl::Push { value: e, .. } => expr_stack.push((*e, inherited)),
        _ => {}
    }
}

fn drain_expr_type_roots(
    ast: &AstArena,
    expr_stack: &mut Vec<(ExprId, Option<SymId>)>,
    decl_stack: &mut Vec<(DeclId, Option<SymId>)>,
    out: &mut Vec<(AstTypeId, Option<SymId>)>,
) {
    while let Some((eid, owner)) = expr_stack.pop() {
        if let Some(expr) = ast.expr(eid) {
            match expr {
                Expr::Is { expr: sub, ty, .. } => {
                    out.push((*ty, owner));
                    expr_stack.push((*sub, owner));
                }
                Expr::Block { stmts, tail } => {
                    if let Some(t) = tail {
                        expr_stack.push((*t, owner));
                    }
                    for &sid in stmts.iter().rev() {
                        push_stmt_type_roots(ast, sid, owner, decl_stack, expr_stack, out);
                    }
                }
                Expr::Lambda { params, body } => {
                    for p in params.iter().rev() {
                        if let Some(pt) = p.ty {
                            out.push((pt, owner));
                        }
                        if let Some(def) = p.default {
                            expr_stack.push((def, owner));
                        }
                    }
                    expr_stack.push((*body, owner));
                }
                Expr::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    if let Some(eb) = else_branch {
                        expr_stack.push((*eb, owner));
                    }
                    expr_stack.push((*then_branch, owner));
                    expr_stack.push((*cond, owner));
                }
                Expr::Match { scrutinee, arms } => {
                    for a in arms.iter().rev() {
                        expr_stack.push((a.body, owner));
                        if let Some(g) = a.guard {
                            expr_stack.push((g, owner));
                        }
                    }
                    expr_stack.push((*scrutinee, owner));
                }
                Expr::For { gens, guard, body } => {
                    expr_stack.push((*body, owner));
                    if let Some(g) = guard {
                        expr_stack.push((*g, owner));
                    }
                    for g in gens.iter().rev() {
                        expr_stack.push((g.iter, owner));
                    }
                }
                Expr::Loop { body, .. }
                | Expr::Unary { operand: body, .. }
                | Expr::Annotated { expr: body, .. }
                | Expr::Field { receiver: body, .. }
                | Expr::SafeField { receiver: body, .. }
                | Expr::ReadFacet { receiver: body, .. } => expr_stack.push((*body, owner)),
                Expr::Binary { lhs, rhs, .. }
                | Expr::InfixCall { lhs, rhs, .. }
                | Expr::Index {
                    receiver: lhs,
                    index: rhs,
                } => {
                    expr_stack.push((*rhs, owner));
                    expr_stack.push((*lhs, owner));
                }
                Expr::Range { start, end, .. } => {
                    if let Some(e) = end {
                        expr_stack.push((*e, owner));
                    }
                    expr_stack.push((*start, owner));
                }
                Expr::Call { callee: base, args }
                | Expr::MethodCall {
                    receiver: base,
                    args,
                    ..
                }
                | Expr::MutMethodCall {
                    receiver: base,
                    args,
                    ..
                }
                | Expr::WithFacet { base, args, .. } => {
                    for a in args.iter().rev() {
                        if let Some(v) = a.value {
                            expr_stack.push((v, owner));
                        }
                    }
                    expr_stack.push((*base, owner));
                }
                Expr::Without { base, args, .. } => {
                    if let Some(alist) = args {
                        for a in alist.iter().rev() {
                            if let Some(v) = a.value {
                                expr_stack.push((v, owner));
                            }
                        }
                    }
                    expr_stack.push((*base, owner));
                }
                Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
                    for &x in xs.iter().rev() {
                        expr_stack.push((x, owner));
                    }
                }
                Expr::Record(fs) => {
                    for f in fs.iter().rev() {
                        if let Some(v) = f.value {
                            expr_stack.push((v, owner));
                        }
                    }
                }
                Expr::Display(DisplayExpr::Set(xs)) => {
                    for &x in xs.iter().rev() {
                        expr_stack.push((x, owner));
                    }
                }
                Expr::Display(DisplayExpr::Map(ps)) => {
                    for &(k, v) in ps.iter().rev() {
                        expr_stack.push((v, owner));
                        expr_stack.push((k, owner));
                    }
                }
                Expr::With { base, updates } => {
                    for u in updates.iter().rev() {
                        expr_stack.push((u.value, owner));
                    }
                    expr_stack.push((*base, owner));
                }
                Expr::StringInterp { parts, .. } => {
                    for p in parts.iter().rev() {
                        if let StringPart::Hole(h) = p {
                            expr_stack.push((*h, owner));
                        }
                    }
                }
                Expr::Remap(r) => {
                    if let Some(red) = r.reducer {
                        expr_stack.push((red, owner));
                    }
                    expr_stack.push((r.out_val, owner));
                    for k in r.out_keys.iter().rev() {
                        expr_stack.push((k.expr, owner));
                    }
                    expr_stack.push((r.source, owner));
                }
                Expr::Else { expr: base, arms } => {
                    for a in arms.iter().rev() {
                        expr_stack.push((a.body, owner));
                    }
                    expr_stack.push((*base, owner));
                }
                _ => {}
            }
        }
    }
}

fn push_stmt_type_roots(
    ast: &AstArena,
    sid: zed_syntax::ast::StmtId,
    owner: Option<SymId>,
    decl_stack: &mut Vec<(DeclId, Option<SymId>)>,
    expr_stack: &mut Vec<(ExprId, Option<SymId>)>,
    out: &mut Vec<(AstTypeId, Option<SymId>)>,
) {
    if let Some(stmt) = ast.stmt(sid) {
        match stmt {
            Stmt::Bind { ty, value, .. } => {
                if let Some(t) = ty {
                    out.push((*t, owner));
                }
                expr_stack.push((*value, owner));
            }
            Stmt::Initial { target, value, .. } => {
                if let InitTarget::Typed { ty, .. } = target {
                    out.push((*ty, owner));
                }
                expr_stack.push((*value, owner));
            }
            Stmt::Decl(d) => decl_stack.push((*d, owner)),
            Stmt::Expr(e)
            | Stmt::Push { value: e, .. }
            | Stmt::Emit { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e) => expr_stack.push((*e, owner)),
            Stmt::Return(xs) => {
                for &x in xs.iter().rev() {
                    expr_stack.push((x, owner));
                }
            }
            _ => {}
        }
    }
}
