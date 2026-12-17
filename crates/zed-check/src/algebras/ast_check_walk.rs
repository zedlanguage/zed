//! Exhaustive iterative compound-expression, statement, and block-local
//! declaration traversal backing [`super::ast_check_expr`] (zero native recursion).

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Param, Stmt, StmtId, StringPart,
};

use crate::unit_check::UnitCheckEnv;

use super::ast_check::{
    AstAlgebraCheckReport, AstBindingType, check_binding_annotation, lower_ast_algebra_type,
};
use super::ast_check_calls::is_recognized_algebra_fn;
use super::ast_check_expr::{EvalStep, ExprEvalCtx};
use super::model::{AlgebraType, DivisionAlgebraKind, ScalarCarrier};

impl ExprEvalCtx<'_> {
    pub(super) fn enter_block(&mut self, stmts: &[StmtId], tail: Option<ExprId>) {
        let undo_len = self.scope_undo.len();
        self.work.push(EvalStep::FinishBlock {
            has_tail: tail.is_some(),
            undo_len,
        });
        if let Some(t) = tail {
            self.work.push(EvalStep::Enter(t));
        }
        for &sid in stmts.iter().rev() {
            self.enter_stmt(sid);
        }
    }

    fn enter_stmt(&mut self, sid: StmtId) {
        let span = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match self.ast.stmt(sid) {
            Some(Stmt::Bind {
                targets, ty, value, ..
            }) => self.push_bind(targets, *ty, *value, span),
            Some(
                Stmt::Expr(e)
                | Stmt::Initial { value: e, .. }
                | Stmt::While(e)
                | Stmt::Until(e)
                | Stmt::Push { value: e, .. },
            ) => {
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(*e));
            }
            Some(Stmt::Return(exprs)) => {
                for &e in exprs.iter().rev() {
                    self.work.push(EvalStep::DropValue);
                    self.work.push(EvalStep::Enter(e));
                }
            }
            Some(Stmt::IndexedDef {
                value, boundaries, ..
            }) => {
                for b in boundaries.iter().rev() {
                    self.work.push(EvalStep::DropValue);
                    self.work.push(EvalStep::Enter(b.value));
                }
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(*value));
            }
            Some(Stmt::Decl(did)) => self.work.push(EvalStep::EnterLocalDecl(*did)),
            _ => {}
        }
    }

    fn push_bind(
        &mut self,
        targets: &[BindTarget],
        ty: Option<zed_syntax::ast::TypeId>,
        value: ExprId,
        span: Span,
    ) {
        let ann = ty.and_then(|tid| {
            lower_ast_algebra_type(self.env, self.ast, tid, self.interner, self.report)
        });
        if targets.is_empty() {
            self.work.push(EvalStep::DropValue);
        } else {
            self.work.push(EvalStep::BindTargets {
                targets: targets.to_vec(),
                ann,
                span,
            });
        }
        self.work.push(EvalStep::Enter(value));
    }

    pub(super) fn enter_local_decl(&mut self, raw_id: DeclId) {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(id) {
            id = *decl;
        }
        let span = self.ast.decl_span(id).unwrap_or_else(Span::synthetic);
        match self.ast.decl(id) {
            Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                let undo_len = self.scope_undo.len();
                for p in params {
                    if let Some(tid) = p.ty
                        && let Some(bty) = lower_ast_algebra_type(
                            self.env,
                            self.ast,
                            tid,
                            self.interner,
                            self.report,
                        )
                    {
                        self.bind_scoped(p.name, bty);
                    }
                }
                self.work.push(EvalStep::FinishLocalFn { undo_len });
                self.work.push(EvalStep::Enter(*body));
            }
            Some(Decl::Bind {
                targets, ty, value, ..
            }) => self.push_bind(targets, *ty, *value, span),
            Some(Decl::Expr(e)) => {
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(*e));
            }
            _ => {}
        }
    }

    pub(super) fn enter_compound_expr(&mut self, eid: ExprId, expr: &Expr, span: Span) {
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.work.push(EvalStep::FinishIf {
                    eid,
                    has_else: else_branch.is_some(),
                });
                if let Some(eb) = else_branch {
                    self.work.push(EvalStep::Enter(*eb));
                }
                self.work.push(EvalStep::Enter(*then_branch));
                self.work.push(EvalStep::Enter(*cond));
            }
            Expr::Else { expr: inner, arms } => {
                self.work.push(EvalStep::FinishElse {
                    eid,
                    arm_count: arms.len(),
                });
                for arm in arms.iter().rev() {
                    self.work.push(EvalStep::Enter(arm.body));
                }
                self.work.push(EvalStep::Enter(*inner));
            }
            Expr::Lambda { params, body } => self.enter_lambda(params, *body),
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => self.enter_method_call(eid, *receiver, *method, args, span),
            Expr::MutMethodCall { receiver, args, .. } => {
                self.enter_mut_method_call(*receiver, args);
            }
            Expr::InfixCall { op, lhs, rhs } => self.enter_infix_call(eid, *op, *lhs, *rhs, span),
            Expr::Is {
                expr: inner, ty, ..
            } => {
                let _ = lower_ast_algebra_type(self.env, self.ast, *ty, self.interner, self.report);
                self.work.push(EvalStep::DropCount { count: 1 });
                self.work.push(EvalStep::Enter(*inner));
            }
            Expr::Tuple(items) => {
                self.work.push(EvalStep::FinishTuple {
                    eid,
                    count: items.len(),
                });
                for &item in items.iter().rev() {
                    self.work.push(EvalStep::Enter(item));
                }
            }
            Expr::Field { receiver, field } => {
                self.work.push(EvalStep::FinishField { eid, field: *field });
                self.work.push(EvalStep::Enter(*receiver));
            }
            _ => self.enter_container(expr),
        }
    }

    fn enter_lambda(&mut self, params: &[Param], body: ExprId) {
        let undo_len = self.scope_undo.len();
        for p in params {
            if let Some(tid) = p.ty
                && let Some(bty) =
                    lower_ast_algebra_type(self.env, self.ast, tid, self.interner, self.report)
            {
                self.bind_scoped(p.name, bty);
            }
        }
        self.work.push(EvalStep::FinishLambda { undo_len });
        self.work.push(EvalStep::Enter(body));
    }

    fn enter_method_call(
        &mut self,
        eid: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        span: Span,
    ) {
        let name = self.interner.resolve(method).unwrap_or("").to_owned();
        let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
        let total = 1 + arg_exprs.len();
        if is_recognized_algebra_fn(&name) {
            self.work.push(EvalStep::FinishCall {
                eid,
                callee_sym: Some(method),
                callee_name: name,
                arg_count: total,
                span,
            });
        } else {
            self.work.push(EvalStep::DropCount { count: total });
        }
        for a in arg_exprs.into_iter().rev() {
            self.work.push(EvalStep::Enter(a));
        }
        self.work.push(EvalStep::Enter(receiver));
    }

    fn enter_mut_method_call(&mut self, receiver: ExprId, args: &[CallArg]) {
        let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
        self.work.push(EvalStep::DropCount {
            count: 1 + arg_exprs.len(),
        });
        for a in arg_exprs.into_iter().rev() {
            self.work.push(EvalStep::Enter(a));
        }
        self.work.push(EvalStep::Enter(receiver));
    }

    fn enter_infix_call(&mut self, eid: ExprId, op: SymId, lhs: ExprId, rhs: ExprId, span: Span) {
        let name = self.interner.resolve(op).unwrap_or("").to_owned();
        if is_recognized_algebra_fn(&name) {
            self.work.push(EvalStep::FinishCall {
                eid,
                callee_sym: Some(op),
                callee_name: name,
                arg_count: 2,
                span,
            });
        } else {
            self.work.push(EvalStep::DropCount { count: 2 });
        }
        self.work.push(EvalStep::Enter(rhs));
        self.work.push(EvalStep::Enter(lhs));
    }

    fn enter_container(&mut self, expr: &Expr) {
        let children = collect_container_children(expr);
        if children.is_empty() {
            self.vals.push(None);
        } else {
            self.work.push(EvalStep::DropCount {
                count: children.len(),
            });
            for ch in children.into_iter().rev() {
                self.work.push(EvalStep::Enter(ch));
            }
        }
    }

    pub(super) fn finish_bind_targets(
        &mut self,
        targets: &[BindTarget],
        ann: Option<AstBindingType>,
        span: Span,
    ) {
        let val = self.vals.pop().flatten();
        let locals = &mut self.locals;
        let undo = &mut self.scope_undo;
        bind_destructure_targets(
            (self.env, self.interner),
            targets,
            (ann, val),
            span,
            self.report,
            |sym, bty| {
                let prev = locals.insert(sym, bty);
                undo.push((sym, prev));
            },
        );
    }

    pub(super) fn finish_tuple(&mut self, eid: ExprId, count: usize) {
        let start = self.vals.len().saturating_sub(count);
        let elems: Vec<Option<AstBindingType>> = self.vals.drain(start..).collect();
        if elems.iter().any(Option::is_some) {
            self.push_resolved(eid, AstBindingType::Tuple(elems));
        } else {
            self.vals.push(None);
        }
    }

    pub(super) fn finish_field(&mut self, eid: ExprId, field: SymId) {
        let recv = self.vals.pop().flatten();
        let fname = self.interner.resolve(field).unwrap_or("");
        if let Some(AstBindingType::Algebra { ty, .. }) = recv
            && let Some(projected) = project_algebra_field(&ty, fname)
        {
            self.push_resolved(eid, projected);
        } else {
            self.vals.push(None);
        }
    }
}

/// Checks optional binding annotation compatibility and binds single or
/// tuple-destructured targets (`a = e;`, `(a, b) = e;`, `(_, b) = e;`).
pub(super) fn bind_destructure_targets<F>(
    (env, interner): (&UnitCheckEnv, &Interner),
    targets: &[BindTarget],
    (ann, val): (Option<AstBindingType>, Option<AstBindingType>),
    span: Span,
    report: &mut AstAlgebraCheckReport,
    mut bind: F,
) where
    F: FnMut(SymId, AstBindingType),
{
    if targets.len() <= 1 {
        check_binding_annotation(env, interner, ann.as_ref(), val.as_ref(), span, report);
        if let Some(BindTarget::Name(sym)) = targets.first()
            && let Some(chosen) = ann.or(val)
        {
            bind(*sym, chosen);
        }
        return;
    }
    let ann_elems = match ann {
        Some(AstBindingType::Tuple(xs)) => Some(xs),
        _ => None,
    };
    let val_elems = match val {
        Some(AstBindingType::Tuple(xs)) => Some(xs),
        _ => None,
    };
    for (idx, target) in targets.iter().enumerate() {
        let a_i = ann_elems
            .as_ref()
            .and_then(|xs| xs.get(idx).and_then(Clone::clone));
        let v_i = val_elems
            .as_ref()
            .and_then(|xs| xs.get(idx).and_then(Clone::clone));
        check_binding_annotation(env, interner, a_i.as_ref(), v_i.as_ref(), span, report);
        if let BindTarget::Name(sym) = *target
            && let Some(chosen) = a_i.or(v_i)
        {
            bind(sym, chosen);
        }
    }
}

fn project_algebra_field(ty: &AlgebraType, field: &str) -> Option<AstBindingType> {
    let out_kind = match (ty.kind, field) {
        (DivisionAlgebraKind::Complex, "c_re" | "c_im") => DivisionAlgebraKind::Real,
        (DivisionAlgebraKind::Quat, "q_lo" | "q_hi") => DivisionAlgebraKind::Complex,
        (DivisionAlgebraKind::Oct, "o_lo" | "o_hi") => DivisionAlgebraKind::Quat,
        _ => return None,
    };
    let interval = (out_kind == DivisionAlgebraKind::Real && ty.carrier == ScalarCarrier::Int)
        .then_some(Interval::top());
    Some(AstBindingType::Algebra {
        ty: AlgebraType {
            kind: out_kind,
            carrier: ty.carrier,
            unit: ty.unit.clone(),
        },
        interval,
    })
}

fn collect_container_children(expr: &Expr) -> Vec<ExprId> {
    let mut out = Vec::new();
    match expr {
        Expr::Display(DisplayExpr::Set(items)) => out.extend_from_slice(items),
        Expr::Display(DisplayExpr::Map(entries) | DisplayExpr::BiMap(entries)) => {
            for &(k, v) in entries {
                out.push(k);
                out.push(v);
            }
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    out.push(v);
                }
            }
        }
        Expr::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            for a in arms {
                if let Some(g) = a.guard {
                    out.push(g);
                }
                out.push(a.body);
            }
        }
        Expr::For { gens, guard, body } => {
            for g in gens {
                out.push(g.iter);
            }
            if let Some(g) = guard {
                out.push(*g);
            }
            out.push(*body);
        }
        Expr::Loop { body, .. }
        | Expr::SafeField { receiver: body, .. }
        | Expr::ReadFacet { receiver: body, .. } => out.push(*body),
        Expr::Index { receiver, index } => {
            out.push(*receiver);
            out.push(*index);
        }
        Expr::With { base, updates } => {
            out.push(*base);
            for u in updates {
                out.push(u.value);
            }
        }
        Expr::Range { start, end, .. } => {
            out.push(*start);
            if let Some(e) = end {
                out.push(*e);
            }
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(e) = p {
                    out.push(*e);
                }
            }
        }
        _ => {}
    }
    out
}
