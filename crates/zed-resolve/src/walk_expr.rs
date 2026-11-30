//! Iterative statement and expression resolution steps for [`WalkCtx`].

use zed_span::Span;
use zed_syntax::ast::{
    Annot, BindTarget, CallArg, ElseArm, Expr, ExprId, FieldUpdate, ForGen, MatchArm, Param,
    RecordField, Stmt, StmtId, TypeId,
};

use crate::model::{Resolution, ResolveError, ScopeKind};
use crate::walk::{WalkCtx, Work};

impl WalkCtx<'_> {
    pub(crate) fn step_stmt(&mut self, id: StmtId, work: &mut Vec<Work>) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        let span = self.arena.stmt_span(id).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind { targets, ty, value } => {
                for target in targets.iter().rev() {
                    work.push(Work::BindLocal {
                        target: *target,
                        span,
                    });
                }
                work.push(Work::Expr(*value));
                if let Some(ty_id) = ty {
                    work.push(Work::Type(*ty_id));
                }
            }
            Stmt::Return(exprs) => push_exprs_rev(exprs, work),
            Stmt::Push { target, value } => {
                work.push(Work::Expr(*value));
                self.check_push_target_root(&target.path, span);
            }
            Stmt::Expr(expr) => work.push(Work::Expr(*expr)),
            Stmt::Decl(decl) => work.push(Work::Decl {
                id: *decl,
                is_top: false,
            }),
            Stmt::Error => {}
        }
    }

    pub(crate) fn step_expr(&mut self, id: ExprId, work: &mut Vec<Work>) {
        let Some(expr) = self.arena.expr(id) else {
            return;
        };
        let span = self.arena.expr_span(id).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Int(_)
            | Expr::Rat(_)
            | Expr::Float(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Atom(_)
            | Expr::OpFunc(_)
            | Expr::Error => {}
            Expr::Name(sym) => {
                let res = self.resolve_value_ref(*sym, span);
                let _ = self.expr_res.insert(id.0, res);
            }
            Expr::This => self.step_this(id, span),
            Expr::Unary { operand, .. }
            | Expr::ReadFacet {
                receiver: operand, ..
            } => {
                work.push(Work::Expr(*operand));
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => push_pair(*lhs, *rhs, work),
            Expr::Is { expr, ty, .. } => {
                work.push(Work::Type(*ty));
                work.push(Work::Expr(*expr));
            }
            Expr::Range { start, end, .. } => push_opt_pair(*start, *end, work),
            Expr::Call { callee, args } => push_call(id, *callee, args, work),
            Expr::InfixCall { op, lhs, rhs } => {
                let res = self.resolve_value_ref(*op, span);
                let _ = self.expr_res.insert(id.0, res);
                push_pair(*lhs, *rhs, work);
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => self.step_method_call(id, *receiver, *method, args, span, work),
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                self.step_field_access(id, *receiver, *field, span, work);
            }
            Expr::Tuple(items) | Expr::Array(items) => push_exprs_rev(items, work),
            Expr::Record(fields) => push_record_fields(fields, work),
            Expr::Block { stmts, tail } => push_block(stmts, *tail, span, work),
            Expr::Lambda { params, body } => push_lambda(params, *body, span, work),
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => push_if(*cond, *then_branch, *else_branch, work),
            Expr::With { base, updates } => push_with(*base, updates, work),
            Expr::Else { expr, arms } => push_else(*expr, arms, work),
            Expr::Match { scrutinee, arms } => push_match(*scrutinee, arms, work),
            Expr::For { gens, guard, body } => push_for(gens, *guard, *body, span, work),
        }
    }

    fn step_this(&mut self, id: ExprId, span: Span) {
        if !self.env.in_method() {
            self.errors.push(ResolveError::InvalidThis { span });
            let _ = self.expr_res.insert(id.0, Resolution::Error);
        }
    }
}

fn push_pair(lhs: ExprId, rhs: ExprId, work: &mut Vec<Work>) {
    work.push(Work::Expr(rhs));
    work.push(Work::Expr(lhs));
}

fn push_opt_pair(first: ExprId, second: Option<ExprId>, work: &mut Vec<Work>) {
    if let Some(e) = second {
        work.push(Work::Expr(e));
    }
    work.push(Work::Expr(first));
}

fn push_call(call_id: ExprId, callee: ExprId, args: &[CallArg], work: &mut Vec<Work>) {
    work.push(Work::PropagateCall { call_id, callee });
    push_call_args(args, work);
    work.push(Work::Expr(callee));
}

pub(crate) fn push_call_args(args: &[CallArg], work: &mut Vec<Work>) {
    for arg in args.iter().rev() {
        if let Some(val) = arg.value {
            work.push(Work::Expr(val));
        } else if let Some(label) = arg.label {
            work.push(Work::ResolvePun {
                name: label,
                span: arg.span,
            });
        }
    }
}

pub(crate) fn push_bind_decl(
    targets: &[BindTarget],
    ty: Option<TypeId>,
    value: ExprId,
    is_top: bool,
    span: Span,
    work: &mut Vec<Work>,
) {
    if !is_top {
        for target in targets.iter().rev() {
            work.push(Work::BindLocal {
                target: *target,
                span,
            });
        }
    }
    work.push(Work::Expr(value));
    if let Some(ty_id) = ty {
        work.push(Work::Type(ty_id));
    }
}

pub(crate) fn push_annot_args(annot: &Annot, work: &mut Vec<Work>) {
    push_call_args(&annot.args, work);
}

fn push_exprs_rev(items: &[ExprId], work: &mut Vec<Work>) {
    for &item in items.iter().rev() {
        work.push(Work::Expr(item));
    }
}

fn push_record_fields(fields: &[RecordField], work: &mut Vec<Work>) {
    for field in fields.iter().rev() {
        if let Some(val) = field.value {
            work.push(Work::Expr(val));
        } else {
            work.push(Work::ResolvePun {
                name: field.name,
                span: field.span,
            });
        }
    }
}

fn push_block(stmts: &[StmtId], tail: Option<ExprId>, span: Span, work: &mut Vec<Work>) {
    work.push(Work::ExitScope);
    if let Some(t) = tail {
        work.push(Work::Expr(t));
    }
    for &stmt in stmts.iter().rev() {
        work.push(Work::Stmt(stmt));
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::Block,
        span,
    });
}

fn push_lambda(params: &[Param], body: ExprId, span: Span, work: &mut Vec<Work>) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(body));
    for p in params.iter().rev() {
        work.push(Work::BindParam(*p));
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::Lambda,
        span,
    });
}

fn push_if(cond: ExprId, then_branch: ExprId, else_branch: Option<ExprId>, work: &mut Vec<Work>) {
    if let Some(eb) = else_branch {
        work.push(Work::Expr(eb));
    }
    work.push(Work::Expr(then_branch));
    work.push(Work::Expr(cond));
}

fn push_with(base: ExprId, updates: &[FieldUpdate], work: &mut Vec<Work>) {
    for upd in updates.iter().rev() {
        work.push(Work::Expr(upd.value));
    }
    work.push(Work::Expr(base));
}

fn push_else(expr: ExprId, arms: &[ElseArm], work: &mut Vec<Work>) {
    for arm in arms.iter().rev() {
        work.push(Work::ExitScope);
        work.push(Work::Expr(arm.body));
        if let Some(pat) = arm.pat {
            work.push(Work::Pat {
                id: pat,
                allow_or_rebind: false,
            });
        }
        work.push(Work::EnterScope {
            kind: ScopeKind::MatchArm,
            span: arm.span,
        });
    }
    work.push(Work::Expr(expr));
}

fn push_match(scrutinee: ExprId, arms: &[MatchArm], work: &mut Vec<Work>) {
    for arm in arms.iter().rev() {
        work.push(Work::ExitScope);
        work.push(Work::Expr(arm.body));
        if let Some(guard) = arm.guard {
            work.push(Work::Expr(guard));
        }
        work.push(Work::Pat {
            id: arm.pat,
            allow_or_rebind: false,
        });
        work.push(Work::EnterScope {
            kind: ScopeKind::MatchArm,
            span: arm.span,
        });
    }
    work.push(Work::Expr(scrutinee));
}

fn push_for(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    span: Span,
    work: &mut Vec<Work>,
) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(body));
    if let Some(g) = guard {
        work.push(Work::Expr(g));
    }
    for clause in gens.iter().rev() {
        for b in clause.binders.iter().rev() {
            work.push(Work::BindLocal {
                target: *b,
                span: clause.span,
            });
        }
        work.push(Work::Expr(clause.iter));
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::ForLoop,
        span,
    });
}

impl crate::walk::WalkCtx<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "function declaration walker forwards parsed declaration fields to callable scheduler"
    )]
    pub(crate) fn step_fn_decl(
        &mut self,
        id: zed_syntax::ast::DeclId,
        local: bool,
        name: zed_intern::SymId,
        params: &[zed_syntax::ast::Param],
        ret_ty: Option<zed_syntax::ast::TypeId>,
        body: ExprId,
        tests: &[zed_syntax::ast::TestCase],
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if !is_top {
            self.bind_nested_value(name, crate::model::DefKind::Func, local, span, true, id);
        }
        self.schedule_callable(
            ScopeKind::Function,
            params,
            ret_ty,
            body,
            tests,
            &[],
            span,
            work,
        );
    }
}
