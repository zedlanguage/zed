//! Iterative statement and expression resolution steps for [`WalkCtx`].

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, BindTarget, CallArg, Expr, ExprId, FieldUpdate, RecordField, Stmt, StmtId, TypeId,
};

use crate::model::{Resolution, ResolveError, ScopeKind, UnitId};
use crate::walk::{PunSite, WalkCtx, Work};
use crate::walk_gen::{push_display_expr, push_else, push_for, push_match};

impl WalkCtx<'_> {
    pub(crate) fn step_stmt(&mut self, id: StmtId, work: &mut Vec<Work>) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        let span = self.arena.stmt_span(id).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind {
                local,
                targets,
                ty,
                value,
            } => {
                let (lf, tv, to, ve) = (*local, targets.clone(), *ty, *value);
                let meta = self.arena.stmt_dot_meta(id);
                self.push_scoped_bind(lf, &tv, to, ve, true, meta, span, work);
            }
            Stmt::Initial { target, value, .. } => {
                self.push_stmt_initial(id, target, *value, span, work);
            }
            Stmt::While(cond) | Stmt::Until(cond) => work.push(Work::Expr(*cond)),
            Stmt::Break | Stmt::Error => {}
            Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
            } => {
                let meta = self.arena.stmt_dot_meta(id);
                self.step_indexed_def_with_meta(
                    *name, keys, *value, boundaries, false, meta, span, work,
                );
            }
            Stmt::Return(exprs) => push_exprs_rev(exprs, work),
            Stmt::Push { target, value } => {
                self.push_ack_binding(self.arena.stmt_ack_target(id), span, work);
                work.push(Work::Expr(*value));
                push_exprs_rev(&target.keys, work);
                self.check_push_target_root(&target.path, span);
            }
            Stmt::Emit { target, value } => {
                work.push(Work::Expr(*value));
                if let Some(t) = target {
                    push_exprs_rev(&t.keys, work);
                    self.check_push_target_root(&t.path, span);
                }
            }
            Stmt::Expr(expr) => work.push(Work::Expr(*expr)),
            Stmt::Decl(decl) => {
                if let Some(zed_syntax::ast::Decl::Bind {
                    local,
                    targets,
                    ty,
                    value,
                }) = self.arena.decl(*decl)
                {
                    let dspan = self.arena.decl_span(*decl).unwrap_or(span);
                    let (lf, tv, to, ve) = (*local, targets.clone(), *ty, *value);
                    let meta = self.arena.decl_dot_meta(*decl);
                    self.push_scoped_bind(lf, &tv, to, ve, true, meta, dspan, work);
                } else {
                    work.push(Work::Decl {
                        id: *decl,
                        is_top: false,
                    });
                }
            }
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
            | Expr::Hole
            | Expr::Error => {}
            Expr::StringInterp { parts, .. } => self.step_string_interp(id, parts, work),
            Expr::Name(sym) => {
                let res = self.resolve_value_ref(*sym, span);
                let _ = self.expr_res.insert(id.0, res);
            }
            Expr::This => self.step_this(id, span),
            Expr::Unary { operand, .. } => {
                work.push(Work::Expr(*operand));
            }
            Expr::ReadFacet { receiver, facet } => {
                let is_target_query = matches!(
                    self.interner.resolve(*facet),
                    Some("has_intrinsic" | "intrinsics")
                ) && matches!(
                    self.arena.expr(*receiver),
                    Some(Expr::Name(sym))
                        if self.interner.resolve(*sym) == Some("target")
                            && self.env.lookup_value(*sym).is_none()
                );
                if !is_target_query {
                    work.push(Work::Expr(*receiver));
                }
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
            }
            | Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => self.step_method_call(id, *receiver, *method, args, span, work),
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                self.step_field_access(id, *receiver, *field, span, work);
            }
            _ => self.step_expr_compound(id, expr, span, work),
        }
    }

    fn step_expr_compound(&mut self, id: ExprId, expr: &Expr, span: Span, work: &mut Vec<Work>) {
        match expr {
            Expr::Tuple(items)
            | Expr::Array(items)
            | Expr::ParBool {
                operands: items, ..
            } => {
                push_exprs_rev(items, work);
            }
            Expr::Annotated { annots, expr } => {
                work.push(Work::Expr(*expr));
                for annot in annots.iter().rev() {
                    push_annot_args(annot, work);
                }
            }
            Expr::Record(fields) => push_record_fields(id, fields, work),
            Expr::Display(display) => push_display_expr(display, work),
            Expr::Block { stmts, tail } => {
                push_block(stmts, *tail, work);
                self.enter_block_with_local_fns(stmts, span);
            }
            Expr::Lambda { params, body } => {
                self.push_lambda_with_pats(id, params, *body, span, work)
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                push_if(*cond, *then_branch, *else_branch, work);
            }
            Expr::With { base, updates } => push_with(*base, updates, work),
            Expr::WithFacet { base, facet, args } => {
                if !crate::walk_r7::is_store_descriptor_facet(self.interner, *facet) {
                    push_call_args(Some(id), args, work);
                }
                work.push(Work::Expr(*base));
            }
            Expr::Without { base, args, .. } => {
                if let Some(a) = args {
                    push_call_args(Some(id), a, work);
                }
                work.push(Work::Expr(*base));
            }
            Expr::Remap(r) => crate::walk_remap::push_remap(r, span, work),
            Expr::Else { expr, arms } => push_else(*expr, arms, work),
            Expr::Match { scrutinee, arms } => push_match(*scrutinee, arms, work),
            Expr::For { gens, guard, body } => push_for(gens, *guard, *body, span, work),
            Expr::Loop { step_var, body } => self.step_loop_expr(*step_var, *body, span, work),
            _ => {}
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
    push_call_args(Some(call_id), args, work);
    work.push(Work::Expr(callee));
}

pub(crate) fn push_call_args(call_id: Option<ExprId>, args: &[CallArg], work: &mut Vec<Work>) {
    for (idx, arg) in args.iter().enumerate().rev() {
        if let Some(val) = arg.value {
            work.push(Work::Expr(val));
        } else if let Some(label) = arg.label {
            let site = match call_id {
                Some(expr) => PunSite::CallArg {
                    expr,
                    idx: u32::try_from(idx).unwrap_or(u32::MAX),
                },
                None => PunSite::Annot,
            };
            work.push(Work::ResolvePun {
                site,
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
                must_read: true,
            });
        }
    }
    work.push(Work::Expr(value));
    if let Some(ty_id) = ty {
        work.push(Work::Type(ty_id));
    }
}

pub(crate) fn push_annot_args(annot: &Annot, work: &mut Vec<Work>) {
    push_call_args(None, &annot.args, work);
}

fn push_exprs_rev(items: &[ExprId], work: &mut Vec<Work>) {
    for &item in items.iter().rev() {
        work.push(Work::Expr(item));
    }
}

fn push_record_fields(expr_id: ExprId, fields: &[RecordField], work: &mut Vec<Work>) {
    for (idx, field) in fields.iter().enumerate().rev() {
        if let Some(val) = field.value {
            work.push(Work::Expr(val));
        } else {
            work.push(Work::ResolvePun {
                site: PunSite::RecordField {
                    expr: expr_id,
                    idx: u32::try_from(idx).unwrap_or(u32::MAX),
                },
                name: field.name,
                span: field.span,
            });
        }
    }
}

fn push_block(stmts: &[StmtId], tail: Option<ExprId>, work: &mut Vec<Work>) {
    work.push(Work::ExitScope);
    if let Some(t) = tail {
        work.push(Work::Expr(t));
    }
    for &stmt in stmts.iter().rev() {
        work.push(Work::Stmt(stmt));
    }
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
        annot_decls: &[zed_syntax::ast::DeclId],
        is_top: bool,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        let owner = if is_top {
            local.then(|| self.decl_defs.get(id.0).copied()).flatten()
        } else if let Some(&existing) = self.decl_defs.get(id.0) {
            Some(existing)
        } else {
            self.bind_nested_value(name, crate::model::DefKind::Func, local, span, true, id)
        };
        self.schedule_callable(
            id,
            ScopeKind::Function,
            params,
            ret_ty,
            body,
            tests,
            annot_decls,
            owner,
            span,
            work,
        );
    }

    pub(crate) fn bind_nested_value(
        &mut self,
        name: zed_intern::SymId,
        kind: crate::model::DefKind,
        local: bool,
        span: Span,
        overloadable: bool,
        decl_id: zed_syntax::ast::DeclId,
    ) -> Option<crate::model::DefId> {
        let is_local = local || self.is_dot_assign();
        let vis = if is_local {
            crate::model::Visibility::Local
        } else {
            crate::model::Visibility::Public
        };
        match self
            .env
            .define_value(name, kind, vis, span, false, overloadable)
        {
            Ok(def_id) => {
                self.record_decl_def(decl_id, def_id);
                if is_local {
                    self.record_must_read(def_id, name);
                }
                Some(def_id)
            }
            Err(err) => {
                self.errors.push(err);
                None
            }
        }
    }

    pub(crate) fn step_method_call(
        &mut self,
        call_id: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if let Some(target_unit) = self.unit_qualifier_receiver(receiver) {
            let _ = self
                .expr_res
                .insert(receiver.0, Resolution::UnitQual(target_unit));
            let res = self.resolve_unit_value_member(target_unit, method, span);
            let _ = self.expr_res.insert(call_id.0, res);
            push_call_args(Some(call_id), args, work);
            return;
        }
        // C3-10: Do not emit UnresolvedName when UFCS candidates are empty so
        // callable record/struct fields (`h.on_click(42)`) reach typechecking.
        self.record_ufcs_resolution(call_id, method);
        push_call_args(Some(call_id), args, work);
        if !self.try_resolve_grammar_type_receiver(receiver, method) {
            work.push(Work::Expr(receiver));
        }
    }

    pub(crate) fn step_field_access(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        field: SymId,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        if let Some(target_unit) = self.unit_qualifier_receiver(receiver) {
            let _ = self
                .expr_res
                .insert(receiver.0, Resolution::UnitQual(target_unit));
            let res = self.resolve_unit_value_member(target_unit, field, span);
            let _ = self.expr_res.insert(expr_id.0, res);
            return;
        }
        self.record_ufcs_resolution(expr_id, field);
        work.push(Work::Expr(receiver));
    }

    fn record_ufcs_resolution(&mut self, expr_id: ExprId, method_name: SymId) {
        if let Some(set_id) = self.env.lookup_ufcs_set(method_name) {
            let _ = self.expr_res.insert(
                expr_id.0,
                Resolution::Ufcs {
                    method_name,
                    candidates: set_id,
                },
            );
            self.mark_overload_set_read(set_id);
        }
    }

    fn unit_qualifier_receiver(&self, receiver: ExprId) -> Option<UnitId> {
        let Some(Expr::Name(sym)) = self.arena.expr(receiver) else {
            return None;
        };
        if self.env.has_non_prelude_value(*sym) {
            return None;
        }
        self.env.lookup_unit_alias(*sym)
    }

    pub(crate) fn bind_nested_type(
        &mut self,
        name: zed_intern::SymId,
        kind: crate::model::DefKind,
        local: bool,
        span: Span,
        decl_id: zed_syntax::ast::DeclId,
    ) -> Option<crate::model::DefId> {
        let is_local = local || self.is_dot_assign();
        let vis = if is_local {
            crate::model::Visibility::Local
        } else {
            crate::model::Visibility::Public
        };
        match self.env.define_type(name, kind, vis, span, false) {
            Ok(def_id) => {
                self.record_decl_def(decl_id, def_id);
                if is_local {
                    self.record_must_read(def_id, name);
                }
                Some(def_id)
            }
            Err(err) => {
                self.errors.push(err);
                None
            }
        }
    }
}
