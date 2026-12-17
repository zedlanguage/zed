//! Exhaustive iterative AST entry & statement worklist dispatch for
//! [`super::ast_eval`] (every `Expr` and `Stmt` variant handled with zero
//! native call-stack recursion, every function `<= 80` LOC).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, CallArg, Decl, DeclId, DisplayExpr, ElseArm, Expr, ExprId, FieldUpdate, ForGen,
    InitTarget, MatchArm, Param, RecordField, Stmt, StmtId, StringPart, TypeId as AstTypeId,
};

use crate::tensor::ops::TensorCarrier;

use super::ast_check::lower_ast_linalg_type;
use super::ast_eval::{EvalStep, LinalgEvalCtx};

impl LinalgEvalCtx<'_> {
    pub(super) fn enter_expr(&mut self, eid: ExprId) {
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let Some(expr) = self.ast.expr(eid) else {
            self.vals.push(None);
            return;
        };
        match expr {
            Expr::Name(sym) => self.enter_name(eid, *sym),
            Expr::Float(_) => self.push_scalar(TensorCarrier::F64),
            Expr::Int(_) => self.push_scalar(TensorCarrier::Int),
            Expr::Block { stmts, tail } => self.enter_block(stmts, *tail),
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.enter_if(eid, *cond, *then_branch, *else_branch),
            Expr::Else { expr, arms } => self.enter_else(eid, *expr, arms),
            Expr::Match { scrutinee, arms } => self.enter_match(eid, *scrutinee, arms),
            Expr::Unary { op, operand } => {
                self.work.push(EvalStep::FinishUnary { eid, op: *op, span });
                self.work.push(EvalStep::Enter(*operand));
            }
            Expr::Binary { op, lhs, rhs } => {
                self.work
                    .push(EvalStep::FinishBinary { eid, op: *op, span });
                self.work.push(EvalStep::Enter(*rhs));
                self.work.push(EvalStep::Enter(*lhs));
            }
            Expr::Array(elems) => self.enter_array(eid, elems, span),
            Expr::Call { callee, args } => self.enter_call(eid, *callee, args, span),
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => self.enter_method_call(eid, *receiver, *method, args, span),
            Expr::Lambda { params, body } => self.enter_lambda(params, *body),
            Expr::Field { receiver: e, .. }
            | Expr::SafeField { receiver: e, .. }
            | Expr::ReadFacet { receiver: e, .. }
            | Expr::Loop { body: e, .. }
            | Expr::Annotated { expr: e, .. }
            | Expr::Is { expr: e, .. } => self.enter_discard(&[*e]),
            Expr::InfixCall { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => self.enter_discard(&[*lhs, *rhs]),
            Expr::Range { start, end, .. } => self.enter_range(*start, *end),
            Expr::MutMethodCall {
                receiver: base,
                args,
                ..
            }
            | Expr::WithFacet { base, args, .. } => self.enter_base_args(*base, args),
            Expr::Without { base, args, .. } => {
                self.enter_base_args(*base, args.as_deref().unwrap_or(&[]))
            }
            Expr::Tuple(xs) | Expr::ParBool { operands: xs, .. } => self.enter_discard(xs),
            Expr::Record(fs) => self.enter_record(fs),
            Expr::Display(disp) => self.enter_display(disp),
            Expr::StringInterp { parts, .. } => self.enter_interp(parts),
            Expr::With { base, updates } => self.enter_with(*base, updates),
            Expr::For { gens, guard, body } => self.enter_for(gens, *guard, *body),
            Expr::Remap(r) => {
                let mut kids = Vec::with_capacity(r.out_keys.len() + 3);
                r.for_each_child_expr(|c| kids.push(c));
                self.enter_discard(&kids);
            }
            Expr::Rat(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::This
            | Expr::Atom(_)
            | Expr::OpFunc(_)
            | Expr::Hole
            | Expr::Error => self.vals.push(None),
        }
    }

    fn enter_name(&mut self, eid: ExprId, sym: SymId) {
        let found = self.locals.get(&sym).cloned();
        if let Some(ref f) = found {
            self.report.expr_types.insert(eid, f.clone());
        }
        self.vals.push(found);
    }

    fn enter_discard(&mut self, kids: &[ExprId]) {
        self.work.push(EvalStep::FinishDiscard {
            drop_count: kids.len(),
            undo_len: None,
        });
        for &e in kids.iter().rev() {
            self.work.push(EvalStep::Enter(e));
        }
    }

    fn enter_range(&mut self, start: ExprId, end: Option<ExprId>) {
        let mut kids = vec![start];
        kids.extend(end);
        self.enter_discard(&kids);
    }

    fn enter_base_args(&mut self, base: ExprId, args: &[CallArg]) {
        let mut kids = Vec::with_capacity(args.len() + 1);
        kids.push(base);
        kids.extend(args.iter().filter_map(|a| a.value));
        self.enter_discard(&kids);
    }

    fn enter_record(&mut self, fields: &[RecordField]) {
        let kids: Vec<ExprId> = fields.iter().filter_map(|f| f.value).collect();
        self.enter_discard(&kids);
    }

    fn enter_interp(&mut self, parts: &[StringPart]) {
        let kids: Vec<ExprId> = parts
            .iter()
            .filter_map(|p| match p {
                StringPart::Hole(e) => Some(*e),
                StringPart::Literal(_) => None,
            })
            .collect();
        self.enter_discard(&kids);
    }

    fn enter_with(&mut self, base: ExprId, updates: &[FieldUpdate]) {
        let mut kids = Vec::with_capacity(updates.len() + 1);
        kids.push(base);
        kids.extend(updates.iter().map(|u| u.value));
        self.enter_discard(&kids);
    }

    fn enter_for(&mut self, gens: &[ForGen], guard: Option<ExprId>, body: ExprId) {
        let mut kids = Vec::with_capacity(gens.len() + 2);
        kids.extend(gens.iter().map(|g| g.iter));
        kids.extend(guard);
        kids.push(body);
        self.enter_discard(&kids);
    }

    fn enter_display(&mut self, disp: &DisplayExpr) {
        match disp {
            DisplayExpr::Empty => self.vals.push(None),
            DisplayExpr::Set(xs) => self.enter_discard(xs),
            DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
                let mut kids = Vec::with_capacity(pairs.len() * 2);
                for &(k, v) in pairs {
                    kids.extend([k, v]);
                }
                self.enter_discard(&kids);
            }
        }
    }

    fn enter_block(&mut self, stmts: &[StmtId], tail: Option<ExprId>) {
        let undo_len = self.scope_undo.len();
        self.work.push(EvalStep::FinishBlock {
            has_tail: tail.is_some(),
            undo_len,
        });
        if let Some(t) = tail {
            self.work.push(EvalStep::Enter(t));
        }
        for &stmt_id in stmts.iter().rev() {
            if let Some(stmt) = self.ast.stmt(stmt_id) {
                self.push_stmt(stmt);
            }
        }
    }

    fn enter_if(&mut self, eid: ExprId, cond: ExprId, then_b: ExprId, else_b: Option<ExprId>) {
        self.work.push(EvalStep::FinishIf {
            eid,
            has_else: else_b.is_some(),
        });
        if let Some(eb) = else_b {
            self.work.push(EvalStep::Enter(eb));
        }
        self.work.push(EvalStep::Enter(then_b));
        self.work.push(EvalStep::Enter(cond));
    }

    fn enter_else(&mut self, eid: ExprId, expr: ExprId, arms: &[ElseArm]) {
        self.work.push(EvalStep::FinishBranchMerge {
            eid,
            count: arms.len() + 1,
        });
        for arm in arms.iter().rev() {
            self.work.push(EvalStep::Enter(arm.body));
        }
        self.work.push(EvalStep::Enter(expr));
    }

    fn enter_match(&mut self, eid: ExprId, scrutinee: ExprId, arms: &[MatchArm]) {
        self.work.push(EvalStep::FinishBranchMerge {
            eid,
            count: arms.len(),
        });
        for arm in arms.iter().rev() {
            self.work.push(EvalStep::Enter(arm.body));
            if let Some(g) = arm.guard {
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(g));
            }
        }
        self.work.push(EvalStep::DropValue);
        self.work.push(EvalStep::Enter(scrutinee));
    }

    fn enter_array(&mut self, eid: ExprId, elems: &[ExprId], span: Span) {
        self.work.push(EvalStep::FinishArray {
            eid,
            count: elems.len(),
            span,
        });
        for &e in elems.iter().rev() {
            self.work.push(EvalStep::Enter(e));
        }
    }

    fn bind_params_and_push_defaults(&mut self, params: &[Param]) {
        for p in params {
            if let Some(tid) = p.ty
                && let Some(lty) = lower_ast_linalg_type(
                    self.env,
                    self.ast,
                    tid,
                    self.interner,
                    self.unifier,
                    self.scope,
                    self.report,
                )
            {
                self.bind_scoped(p.name, lty);
            }
            if let Some(def) = p.default {
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(def));
            }
        }
    }

    fn enter_lambda(&mut self, params: &[Param], body: ExprId) {
        let undo_len = self.scope_undo.len();
        self.work.push(EvalStep::FinishDiscard {
            drop_count: 1,
            undo_len: Some(undo_len),
        });
        self.work.push(EvalStep::Enter(body));
        self.bind_params_and_push_defaults(params);
    }

    pub(super) fn enter_decl(&mut self, raw_id: DeclId) {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(id) {
            id = *decl;
        }
        match self.ast.decl(id) {
            Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                let undo_len = self.scope_undo.len();
                self.work.push(EvalStep::RestoreScope { undo_len });
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(*body));
                self.bind_params_and_push_defaults(params);
            }
            Some(Decl::Bind {
                targets, ty, value, ..
            }) => self.push_bind(targets, *ty, *value),
            Some(Decl::Expr(e)) => {
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(*e));
            }
            _ => {}
        }
    }

    fn push_bind(&mut self, targets: &[BindTarget], ty: Option<AstTypeId>, value: ExprId) {
        let ann = ty.and_then(|tid| {
            lower_ast_linalg_type(
                self.env,
                self.ast,
                tid,
                self.interner,
                self.unifier,
                self.scope,
                self.report,
            )
        });
        if let Some(BindTarget::Name(sym)) = targets.first() {
            self.work.push(EvalStep::BindLocal { sym: *sym, ann });
        } else {
            self.work.push(EvalStep::DropValue);
        }
        self.work.push(EvalStep::Enter(value));
    }

    fn push_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Bind {
                targets, ty, value, ..
            } => self.push_bind(targets, *ty, *value),
            Stmt::Initial { target, value, .. } => match target {
                InitTarget::Typed { name, ty } => {
                    let ann = lower_ast_linalg_type(
                        self.env,
                        self.ast,
                        *ty,
                        self.interner,
                        self.unifier,
                        self.scope,
                        self.report,
                    );
                    self.work.push(EvalStep::BindLocal { sym: *name, ann });
                    self.work.push(EvalStep::Enter(*value));
                }
                InitTarget::Names(names) if names.len() == 1 => {
                    self.work.push(EvalStep::BindLocal {
                        sym: names[0],
                        ann: None,
                    });
                    self.work.push(EvalStep::Enter(*value));
                }
                _ => {
                    self.work.push(EvalStep::DropValue);
                    self.work.push(EvalStep::Enter(*value));
                }
            },
            Stmt::Decl(did) => self.work.push(EvalStep::EnterDecl(*did)),
            Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Expr(e)
            | Stmt::Push { value: e, .. }
            | Stmt::Emit { value: e, .. }
            | Stmt::IndexedDef { value: e, .. } => {
                self.work.push(EvalStep::DropValue);
                self.work.push(EvalStep::Enter(*e));
            }
            Stmt::Return(es) => {
                for &e in es.iter().rev() {
                    self.work.push(EvalStep::DropValue);
                    self.work.push(EvalStep::Enter(e));
                }
            }
            Stmt::Break | Stmt::Error => {}
        }
    }

    fn enter_call(&mut self, eid: ExprId, callee: ExprId, args: &[CallArg], span: Span) {
        let (callee_name, walk_callee) = match self.ast.expr(callee) {
            Some(Expr::Name(sym)) => (self.interner.resolve(*sym).unwrap_or("").to_owned(), false),
            _ => (String::new(), true),
        };
        let mut arg_exprs = Vec::with_capacity(args.len());
        let mut arg_names = Vec::with_capacity(args.len());
        for a in args {
            if let Some(v) = a.value {
                arg_exprs.push(v);
                arg_names.push(
                    a.label
                        .and_then(|s| self.interner.resolve(s).map(str::to_owned)),
                );
            }
        }
        let push_order = arg_exprs.clone();
        self.work.push(EvalStep::FinishCall {
            eid,
            callee_name,
            arg_exprs,
            arg_names,
            span,
        });
        for v in push_order.into_iter().rev() {
            self.work.push(EvalStep::Enter(v));
        }
        if walk_callee {
            self.work.push(EvalStep::DropValue);
            self.work.push(EvalStep::Enter(callee));
        }
    }

    fn enter_method_call(
        &mut self,
        eid: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        span: Span,
    ) {
        let callee_name = self.interner.resolve(method).unwrap_or("").to_owned();
        let mut arg_exprs = Vec::with_capacity(args.len() + 1);
        let mut arg_names = Vec::with_capacity(args.len() + 1);
        arg_exprs.push(receiver);
        arg_names.push(None);
        for a in args {
            if let Some(v) = a.value {
                arg_exprs.push(v);
                arg_names.push(
                    a.label
                        .and_then(|s| self.interner.resolve(s).map(str::to_owned)),
                );
            }
        }
        let push_order = arg_exprs.clone();
        self.work.push(EvalStep::FinishCall {
            eid,
            callee_name,
            arg_exprs,
            arg_names,
            span,
        });
        for v in push_order.into_iter().rev() {
            self.work.push(EvalStep::Enter(v));
        }
    }
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use crate::linalg::check_ast_linalg;
    use crate::unit_check::UnitCheckEnv;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    #[test]
    fn ast_enter_walks_facet_remap_and_stmt_expr() {
        let src = r#"
            @pure
            f(xs: [int]) -> int = {
                xs#len;
                local ys = xs.where(x -> x > 0);
                ys#len
            };
        "#;
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
        let _ = check_ast_linalg(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
    }
}
