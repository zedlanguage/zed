//! Exhaustive iterative AST child-queue push helpers for [`super::ast_bridge`].
//! Every composite `Decl`, `Type`, `Stmt`, and `Expr` variant is matched explicitly
//! with zero catch-all wildcards so unit annotations cannot hide in nested forms.

#![forbid(unsafe_code)]

use zed_syntax::ast::{
    AstArena, BoundaryItem, CallArg, Decl, DeclId, DisplayExpr, ElseArm, Expr, ExprId, FieldUpdate,
    ForGen, IndexKey, InitTarget, MatchArm, Param, RecordField, Stmt, StmtId, StringPart,
    StructField, Type, TypeId as AstTypeId,
};

use super::model::AssumedUnitPosition;

/// Iterative queues drained by the surface AST unit-facet bridge.
pub(super) struct AstWorkQueues {
    pub(super) decls: Vec<DeclId>,
    pub(super) types: Vec<(AstTypeId, AssumedUnitPosition)>,
    pub(super) exprs: Vec<ExprId>,
}

impl AstWorkQueues {
    pub(super) fn is_empty(&self) -> bool {
        self.decls.is_empty() && self.types.is_empty() && self.exprs.is_empty()
    }
}

pub(super) fn push_decl_children(decl: &Decl, q: &mut AstWorkQueues) {
    match decl {
        Decl::Annotated { decl: inner, .. } => q.decls.push(*inner),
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
        } => push_fn_or_method(params, *ret_ty, *body, tests, q),
        Decl::Struct { fields, .. } => push_struct_fields(fields, q),
        Decl::TypeAlias { ty, .. } => q.types.push((*ty, AssumedUnitPosition::TypeAlias)),
        Decl::Bind { ty, value, .. } => push_typed_expr(*ty, *value, q),
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_def(keys, *value, boundaries, &mut q.exprs),
        Decl::Push { target, value } => {
            q.exprs.extend(target.keys.iter().rev().copied());
            q.exprs.push(*value);
        }
        Decl::Signature { ty, .. } => q.types.push((*ty, AssumedUnitPosition::LocalBinding)),
        Decl::Interface { members, .. } => {
            for m in members.iter().rev() {
                match m {
                    zed_syntax::ast::InterfaceMember::Field { ty, .. } => {
                        q.types.push((*ty, AssumedUnitPosition::ParamOrStructField));
                    }
                    zed_syntax::ast::InterfaceMember::Import { args, .. } => {
                        for a in args.iter().rev() {
                            q.types.push((a.ty, AssumedUnitPosition::CompoundTypeArg));
                        }
                    }
                    zed_syntax::ast::InterfaceMember::Law { params, body, .. } => {
                        push_params(params, q);
                        q.exprs.push(*body);
                    }
                }
            }
        }
        Decl::Law {
            params,
            body,
            proof,
            ..
        } => {
            push_params(params, q);
            q.exprs.extend(*proof);
            q.exprs.push(*body);
        }
        Decl::Proof { params, body, .. } => {
            push_params(params, q);
            q.exprs.push(*body);
        }
        Decl::Expr(e) => q.exprs.push(*e),
        Decl::Import { .. } | Decl::UnitAnnot(_) | Decl::Error => {}
    }
}

pub(super) fn push_type_children(ty: &Type, q: &mut AstWorkQueues) {
    match ty {
        Type::Apply { args, .. } | Type::AtomApply { args, .. } => {
            for a in args.iter().rev() {
                q.types.push((a.ty, AssumedUnitPosition::CompoundTypeArg));
            }
        }
        Type::Arrow { params, ret, .. } => {
            q.types.push((*ret, AssumedUnitPosition::ResultType));
            for p in params.iter().rev() {
                q.types
                    .push((p.ty, AssumedUnitPosition::ParenthesizedMorphismKey));
            }
        }
        Type::BiMap { key, val } => {
            q.types.push((*val, AssumedUnitPosition::ResultType));
            q.types
                .push((*key, AssumedUnitPosition::ParenthesizedMorphismKey));
        }
        Type::Range {
            base, low, high, ..
        } => {
            q.types.push((*base, AssumedUnitPosition::CompoundTypeArg));
            q.exprs.extend(*high);
            q.exprs.extend(*low);
        }
        Type::Array(inner) | Type::Not(inner) => {
            q.types.push((*inner, AssumedUnitPosition::CompoundTypeArg));
        }
        Type::Tuple(xs) | Type::And(xs) | Type::Or(xs) => {
            for &x in xs.iter().rev() {
                q.types.push((x, AssumedUnitPosition::CompoundTypeArg));
            }
        }
        Type::Record(fields) => {
            for f in fields.iter().rev() {
                q.types
                    .push((f.ty, AssumedUnitPosition::ParamOrStructField));
            }
        }
        Type::Diff { base, without } => {
            q.types
                .push((*without, AssumedUnitPosition::CompoundTypeArg));
            q.types.push((*base, AssumedUnitPosition::CompoundTypeArg));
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

pub(super) fn push_expr_children(expr: &Expr, ast: &AstArena, q: &mut AstWorkQueues) {
    match expr {
        Expr::WithFacet { base, args, .. } => push_callee_and_args(*base, args, &mut q.exprs),
        Expr::Without { base, args, .. } => {
            push_callee_and_args(*base, args.as_deref().unwrap_or(&[]), &mut q.exprs);
        }
        Expr::Block { stmts, tail } => push_block(stmts, *tail, ast, q),
        Expr::Unary { operand: e, .. }
        | Expr::Annotated { expr: e, .. }
        | Expr::Field { receiver: e, .. }
        | Expr::SafeField { receiver: e, .. }
        | Expr::ReadFacet { receiver: e, .. }
        | Expr::Loop { body: e, .. } => q.exprs.push(*e),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            q.exprs.push(*rhs);
            q.exprs.push(*lhs);
        }
        Expr::Is { expr, ty, .. } => {
            q.types.push((*ty, AssumedUnitPosition::CompoundTypeArg));
            q.exprs.push(*expr);
        }
        Expr::Range { start, end, .. } => {
            q.exprs.extend(*end);
            q.exprs.push(*start);
        }
        Expr::Call { callee: c, args }
        | Expr::MethodCall {
            receiver: c, args, ..
        }
        | Expr::MutMethodCall {
            receiver: c, args, ..
        } => push_callee_and_args(*c, args, &mut q.exprs),
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
            q.exprs.extend(xs.iter().rev().copied());
        }
        Expr::Record(fields) => push_record_fields(fields, &mut q.exprs),
        Expr::Display(disp) => push_display_expr(disp, &mut q.exprs),
        Expr::StringInterp { parts, .. } => push_string_parts(parts, &mut q.exprs),
        Expr::Lambda { params, body } => {
            push_params(params, q);
            q.exprs.push(*body);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            q.exprs.extend(*else_branch);
            q.exprs.push(*then_branch);
            q.exprs.push(*cond);
        }
        Expr::Else { expr, arms } => push_else_arms(*expr, arms, &mut q.exprs),
        Expr::Match { scrutinee, arms } => push_match_arms(*scrutinee, arms, &mut q.exprs),
        Expr::With { base, updates } => push_field_updates(*base, updates, &mut q.exprs),
        Expr::For { gens, guard, body } => push_for_expr(gens, *guard, *body, &mut q.exprs),
        Expr::Remap(r) => r.for_each_child_expr_rev(|c| q.exprs.push(c)),
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::Name(_)
        | Expr::This
        | Expr::Atom(_)
        | Expr::OpFunc(_)
        | Expr::Hole
        | Expr::Error => {}
    }
}

fn push_fn_or_method(
    params: &[Param],
    ret_ty: Option<AstTypeId>,
    body: ExprId,
    tests: &[zed_syntax::ast::TestCase],
    q: &mut AstWorkQueues,
) {
    push_params(params, q);
    if let Some(rt) = ret_ty {
        q.types.push((rt, AssumedUnitPosition::ResultType));
    }
    q.exprs.push(body);
    for tc in tests.iter().rev() {
        q.exprs.push(tc.expected);
        q.exprs.push(tc.input);
    }
}

fn push_struct_fields(fields: &[StructField], q: &mut AstWorkQueues) {
    for f in fields.iter().rev() {
        match f {
            StructField::Typed { ty, default, .. } => {
                q.types.push((*ty, AssumedUnitPosition::ParamOrStructField));
                q.exprs.extend(*default);
            }
            StructField::Import { args, .. } => {
                for a in args.iter().rev() {
                    q.types.push((a.ty, AssumedUnitPosition::CompoundTypeArg));
                }
            }
        }
    }
}

fn push_typed_expr(ty: Option<AstTypeId>, value: ExprId, q: &mut AstWorkQueues) {
    if let Some(tid) = ty {
        q.types.push((tid, AssumedUnitPosition::LocalBinding));
    }
    q.exprs.push(value);
}

fn push_block(stmts: &[StmtId], tail: Option<ExprId>, ast: &AstArena, q: &mut AstWorkQueues) {
    q.exprs.extend(tail);
    for &sid in stmts.iter().rev() {
        if let Some(st) = ast.stmt(sid) {
            push_stmt_children(st, q);
        }
    }
}

fn push_stmt_children(stmt: &Stmt, q: &mut AstWorkQueues) {
    match stmt {
        Stmt::Bind { ty, value, .. } => push_typed_expr(*ty, *value, q),
        Stmt::Initial { target, value, .. } => {
            push_init_target(target, q);
            q.exprs.push(*value);
        }
        Stmt::While(e)
        | Stmt::Until(e)
        | Stmt::Expr(e)
        | Stmt::Emit {
            target: None,
            value: e,
        } => q.exprs.push(*e),
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_def(keys, *value, boundaries, &mut q.exprs),
        Stmt::Return(es) => q.exprs.extend(es.iter().rev().copied()),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            q.exprs.extend(target.keys.iter().rev().copied());
            q.exprs.push(*value);
        }
        Stmt::Decl(did) => q.decls.push(*did),
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_params(params: &[Param], q: &mut AstWorkQueues) {
    for p in params.iter().rev() {
        if let Some(tid) = p.ty {
            q.types.push((tid, AssumedUnitPosition::ParamOrStructField));
        }
        q.exprs.extend(p.default);
    }
}

fn push_callee_and_args(callee: ExprId, args: &[CallArg], exprs: &mut Vec<ExprId>) {
    for a in args.iter().rev() {
        exprs.extend(a.value);
    }
    exprs.push(callee);
}

fn push_record_fields(fields: &[RecordField], exprs: &mut Vec<ExprId>) {
    for f in fields.iter().rev() {
        exprs.extend(f.value);
    }
}

fn push_string_parts(parts: &[StringPart], exprs: &mut Vec<ExprId>) {
    for p in parts.iter().rev() {
        if let StringPart::Hole(e) = p {
            exprs.push(*e);
        }
    }
}

fn push_else_arms(expr: ExprId, arms: &[ElseArm], exprs: &mut Vec<ExprId>) {
    for arm in arms.iter().rev() {
        exprs.push(arm.body);
    }
    exprs.push(expr);
}

fn push_match_arms(scrutinee: ExprId, arms: &[MatchArm], exprs: &mut Vec<ExprId>) {
    for arm in arms.iter().rev() {
        exprs.push(arm.body);
        exprs.extend(arm.guard);
    }
    exprs.push(scrutinee);
}

fn push_field_updates(base: ExprId, updates: &[FieldUpdate], exprs: &mut Vec<ExprId>) {
    for u in updates.iter().rev() {
        exprs.push(u.value);
    }
    exprs.push(base);
}

fn push_for_expr(gens: &[ForGen], guard: Option<ExprId>, body: ExprId, exprs: &mut Vec<ExprId>) {
    exprs.push(body);
    exprs.extend(guard);
    for g in gens.iter().rev() {
        exprs.push(g.iter);
    }
}

fn push_display_expr(disp: &DisplayExpr, exprs: &mut Vec<ExprId>) {
    match disp {
        DisplayExpr::Empty => {}
        DisplayExpr::Set(xs) => exprs.extend(xs.iter().rev().copied()),
        DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
            for &(k, v) in pairs.iter().rev() {
                exprs.push(v);
                exprs.push(k);
            }
        }
    }
}

fn push_init_target(target: &InitTarget, q: &mut AstWorkQueues) {
    match target {
        InitTarget::Typed { ty, .. } => q.types.push((*ty, AssumedUnitPosition::LocalBinding)),
        InitTarget::Names(_) => {}
        InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
            push_index_keys(keys, &mut q.exprs);
        }
    }
}

fn push_indexed_def(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    exprs: &mut Vec<ExprId>,
) {
    push_index_keys(keys, exprs);
    exprs.push(value);
    for b in boundaries.iter().rev() {
        push_index_keys(&b.keys, exprs);
        exprs.push(b.value);
    }
}

fn push_index_keys(keys: &[IndexKey], exprs: &mut Vec<ExprId>) {
    for k in keys.iter().rev() {
        match *k {
            IndexKey::Bound { iter: e, .. } | IndexKey::Expr { expr: e, .. } => exprs.push(e),
        }
    }
}
