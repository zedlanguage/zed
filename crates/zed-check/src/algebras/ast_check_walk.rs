//! Exhaustive iterative compound-expression, statement, and block-local
//! declaration traversal backing [`super::ast_check_expr`] (zero native recursion).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Param, Stmt, StmtId, StringPart,
};

use super::ast_check::lower_ast_algebra_type;
use super::ast_check_calls::is_recognized_algebra_fn;
use super::ast_check_expr::{EvalStep, ExprEvalCtx};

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
        if let Some(BindTarget::Name(sym)) = targets.first() {
            self.work.push(EvalStep::BindLocal {
                sym: *sym,
                ann,
                span,
            });
        } else {
            self.work.push(EvalStep::DropValue);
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
}

fn collect_container_children(expr: &Expr) -> Vec<ExprId> {
    let mut out = Vec::new();
    match expr {
        Expr::Tuple(items) | Expr::Display(DisplayExpr::Set(items)) => out.extend_from_slice(items),
        Expr::Display(DisplayExpr::Map(entries)) => {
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
        | Expr::Field { receiver: body, .. }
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
