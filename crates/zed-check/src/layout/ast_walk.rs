//! Exhaustive iterative AST worklist push helpers for [`super::ast_bridge`]
//! ensuring zero runtime `::layout` read escapes across declarations, types,
//! bounds, shapes, annotations, indexed definitions, initializers, pushes,
//! statements, and expressions (`R6-02a/layout-facet`).

#![forbid(unsafe_code)]

use zed_syntax::ast::{
    Annot, AstArena, BoundaryItem, CallArg, Decl, DeclId, DisplayExpr, ElseArm, Expr, ExprId,
    FieldUpdate, ForGen, IndexKey, InitTarget, MatchArm, Param, RecordField, Stmt, StmtId,
    StringPart, StructField, Type, TypeId as AstTypeId,
};

pub(super) struct WalkQueues {
    pub decl_work: Vec<DeclId>,
    pub type_work: Vec<AstTypeId>,
    pub expr_work: Vec<ExprId>,
}

pub(super) fn push_decl_children(decl: &Decl, q: &mut WalkQueues) {
    match decl {
        Decl::Annotated { annots, decl } => {
            q.decl_work.push(*decl);
            for a in annots.iter().rev() {
                push_annot_args(a, &mut q.expr_work);
            }
        }
        Decl::UnitAnnot(a) => push_annot_args(a, &mut q.expr_work),
        Decl::Function {
            params,
            ret_ty,
            body,
            tests,
            ..
        }
        | Decl::Method {
            params,
            ret_ty,
            body,
            tests,
            ..
        } => {
            push_params(params, q);
            q.type_work.extend(*ret_ty);
            q.expr_work.push(*body);
            for tc in tests.iter().rev() {
                q.expr_work.push(tc.expected);
                q.expr_work.push(tc.input);
            }
        }
        Decl::Struct { fields, .. } => push_struct_fields(fields, q),
        Decl::TypeAlias { ty, .. } | Decl::Signature { ty, .. } => q.type_work.push(*ty),
        Decl::Bind { ty, value, .. } => {
            q.type_work.extend(*ty);
            q.expr_work.push(*value);
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_def(keys, *value, boundaries, &mut q.expr_work),
        Decl::Push { target, value } => {
            q.expr_work.push(*value);
            q.expr_work.extend(target.keys.iter().rev().copied());
        }
        Decl::Expr(e) => q.expr_work.push(*e),
        Decl::Interface { .. }
        | Decl::Law { .. }
        | Decl::Proof { .. }
        | Decl::Import { .. }
        | Decl::Error => {}
    }
}

pub(super) fn push_type_children(ast: &AstArena, tid: AstTypeId, q: &mut WalkQueues) {
    if let Some(dims) = ast.array_type_dims(tid) {
        for dim in dims.iter().rev() {
            q.expr_work.extend(dim.extent);
        }
    }
    if let Some(bounds) = ast.type_bounds(tid) {
        for b in bounds.iter().rev() {
            q.type_work.push(b.bound);
        }
    }
    if let Some(upper) = ast.arrow_domain_upper(tid) {
        q.type_work.push(upper);
    }
    if let Some(ty) = ast.ty(tid) {
        push_type_node(ty, q);
    }
}

fn push_type_node(ty: &Type, q: &mut WalkQueues) {
    match ty {
        Type::Apply { args, .. } | Type::AtomApply { args, .. } => {
            for a in args.iter().rev() {
                q.type_work.push(a.ty);
            }
        }
        Type::Arrow { params, ret, .. } => {
            q.type_work.push(*ret);
            for p in params.iter().rev() {
                q.type_work.push(p.ty);
            }
        }
        Type::BiMap { key, val } => {
            q.type_work.push(*val);
            q.type_work.push(*key);
        }
        Type::Range {
            base, low, high, ..
        } => {
            q.expr_work.extend(*high);
            q.expr_work.extend(*low);
            q.type_work.push(*base);
        }
        Type::Array(inner) | Type::Not(inner) => q.type_work.push(*inner),
        Type::Tuple(xs) | Type::And(xs) | Type::Or(xs) => {
            q.type_work.extend(xs.iter().rev().copied());
        }
        Type::Record(fields) => {
            for f in fields.iter().rev() {
                q.type_work.push(f.ty);
            }
        }
        Type::Diff { base, without } => {
            q.type_work.push(*without);
            q.type_work.push(*base);
        }
        Type::Name(_)
        | Type::Atom(_)
        | Type::AnyAtom
        | Type::Infer
        | Type::LitInt { .. }
        | Type::LitRat { .. }
        | Type::LitFloat { .. }
        | Type::LitBool(_)
        | Type::LitString(_)
        | Type::Hole
        | Type::Error => {}
    }
}

pub(super) fn push_block_children(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    q: &mut WalkQueues,
) {
    q.expr_work.extend(tail);
    for &sid in stmts.iter().rev() {
        let Some(st) = ast.stmt(sid) else {
            continue;
        };
        match st {
            Stmt::Bind { ty, value, .. } => {
                q.type_work.extend(*ty);
                q.expr_work.push(*value);
            }
            Stmt::Initial { target, value, .. } => {
                match target {
                    InitTarget::Typed { ty, .. } => q.type_work.push(*ty),
                    InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                        push_index_keys(keys, &mut q.expr_work);
                    }
                    InitTarget::Names(_) => {}
                }
                q.expr_work.push(*value);
            }
            Stmt::Decl(did) => q.decl_work.push(*did),
            Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            } => push_indexed_def(keys, *value, boundaries, &mut q.expr_work),
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            } => {
                q.expr_work.push(*value);
                q.expr_work.extend(target.keys.iter().rev().copied());
            }
            Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Expr(e)
            | Stmt::Emit {
                target: None,
                value: e,
            } => q.expr_work.push(*e),
            Stmt::Return(es) => q.expr_work.extend(es.iter().rev().copied()),
            Stmt::Break | Stmt::Error => {}
        }
    }
}

pub(super) fn push_expr_children(ast: &AstArena, expr: &Expr, q: &mut WalkQueues) {
    match expr {
        Expr::Block { stmts, tail } => push_block_children(ast, stmts, *tail, q),
        Expr::Unary { operand: e, .. }
        | Expr::Field { receiver: e, .. }
        | Expr::SafeField { receiver: e, .. }
        | Expr::Loop { body: e, .. } => q.expr_work.push(*e),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => q.expr_work.extend([*rhs, *lhs]),
        Expr::Is { expr, ty, .. } => {
            q.type_work.push(*ty);
            q.expr_work.push(*expr);
        }
        Expr::Range { start, end, .. } => {
            q.expr_work.extend(*end);
            q.expr_work.push(*start);
        }
        Expr::Call { callee: c, args }
        | Expr::MethodCall {
            receiver: c, args, ..
        }
        | Expr::MutMethodCall {
            receiver: c, args, ..
        } => push_call(*c, args, &mut q.expr_work),
        _ => push_expr_compound(expr, q),
    }
}

fn push_expr_compound(expr: &Expr, q: &mut WalkQueues) {
    match expr {
        Expr::Tuple(xs) | Expr::Array(xs) => q.expr_work.extend(xs.iter().rev().copied()),
        Expr::Record(fields) => push_rec(fields, &mut q.expr_work),
        Expr::Display(disp) => push_display(disp, &mut q.expr_work),
        Expr::StringInterp { parts, .. } => push_interp(parts, &mut q.expr_work),
        Expr::Lambda { params, body } => {
            push_params(params, q);
            q.expr_work.push(*body);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            q.expr_work.extend(*else_branch);
            q.expr_work.extend([*then_branch, *cond]);
        }
        Expr::Else { expr, arms } => push_else(*expr, arms, &mut q.expr_work),
        Expr::Match { scrutinee, arms } => push_match(*scrutinee, arms, &mut q.expr_work),
        Expr::With { base, updates } => push_with(*base, updates, &mut q.expr_work),
        Expr::For { gens, guard, body } => push_for(gens, *guard, *body, &mut q.expr_work),
        _ => {}
    }
}

pub(super) fn push_call(c: ExprId, args: &[CallArg], work: &mut Vec<ExprId>) {
    for a in args.iter().rev() {
        work.extend(a.value);
    }
    work.push(c);
}

fn push_annot_args(annot: &Annot, work: &mut Vec<ExprId>) {
    for a in annot.args.iter().rev() {
        work.extend(a.value);
    }
}

fn push_params(params: &[Param], q: &mut WalkQueues) {
    for p in params.iter().rev() {
        q.type_work.extend(p.ty);
        q.expr_work.extend(p.default);
    }
}

fn push_struct_fields(fields: &[StructField], q: &mut WalkQueues) {
    for f in fields.iter().rev() {
        match f {
            StructField::Typed { ty, default, .. } => {
                q.type_work.push(*ty);
                q.expr_work.extend(*default);
            }
            StructField::Import { args, .. } => {
                for a in args.iter().rev() {
                    q.type_work.push(a.ty);
                }
            }
        }
    }
}

fn push_index_keys(keys: &[IndexKey], work: &mut Vec<ExprId>) {
    for k in keys.iter().rev() {
        match k {
            IndexKey::Bound { iter, .. } => work.push(*iter),
            IndexKey::Expr { expr, .. } => work.push(*expr),
        }
    }
}

fn push_indexed_def(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    work: &mut Vec<ExprId>,
) {
    for b in boundaries.iter().rev() {
        work.push(b.value);
        push_index_keys(&b.keys, work);
    }
    work.push(value);
    push_index_keys(keys, work);
}

fn push_rec(fields: &[RecordField], work: &mut Vec<ExprId>) {
    for f in fields.iter().rev() {
        work.extend(f.value);
    }
}

fn push_interp(parts: &[StringPart], work: &mut Vec<ExprId>) {
    for p in parts.iter().rev() {
        if let StringPart::Hole(e) = p {
            work.push(*e);
        }
    }
}

fn push_else(expr: ExprId, arms: &[ElseArm], work: &mut Vec<ExprId>) {
    for arm in arms.iter().rev() {
        work.push(arm.body);
    }
    work.push(expr);
}

fn push_match(scrutinee: ExprId, arms: &[MatchArm], work: &mut Vec<ExprId>) {
    for arm in arms.iter().rev() {
        work.push(arm.body);
        work.extend(arm.guard);
    }
    work.push(scrutinee);
}

fn push_with(base: ExprId, updates: &[FieldUpdate], work: &mut Vec<ExprId>) {
    for u in updates.iter().rev() {
        work.push(u.value);
    }
    work.push(base);
}

fn push_for(gens: &[ForGen], guard: Option<ExprId>, body: ExprId, work: &mut Vec<ExprId>) {
    work.push(body);
    work.extend(guard);
    for g in gens.iter().rev() {
        work.push(g.iter);
    }
}

fn push_display(disp: &DisplayExpr, work: &mut Vec<ExprId>) {
    match disp {
        DisplayExpr::Empty => {}
        DisplayExpr::Set(xs) => work.extend(xs.iter().rev().copied()),
        DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
            for &(k, v) in pairs.iter().rev() {
                work.push(v);
                work.push(k);
            }
        }
    }
}
