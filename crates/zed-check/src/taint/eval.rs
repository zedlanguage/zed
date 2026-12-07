//! Strictly iterative bottom-up expression taint evaluation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, BoundaryItem, Decl, DisplayExpr, Expr, ExprId, IndexKey, PatId, Stmt, StmtId,
    StringPart,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::hof_carry::push_indexed_extra_exprs;
use super::param_flow::ParamPathBind;
use super::sinks::TaintViolation;
use super::transfer::{
    TaintVal, apply_read_facet_taint, apply_with_facet_taint, collect_pat_binders,
    direct_external_source_taint, extract_secret_subset,
};

enum EvalWork {
    Enter(ExprId),
    Finish(ExprId),
    BindStmt(StmtId),
    BindMatchArm {
        pat: PatId,
        src: ExprId,
    },
    BindForGen {
        binders: Vec<BindTarget>,
        iter: ExprId,
        span: Span,
    },
}

impl<'a> TaintBuilder<'a> {
    pub(super) fn eval_expr_tree(
        &mut self,
        root: ExprId,
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &mut FastHashMap<DefId, TaintVal>,
        expr_vals: &mut DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut stack = vec![EvalWork::Enter(root)];
        let mut kids = Vec::new();
        let mut param_paths: FastHashMap<DefId, ParamPathBind> = FastHashMap::default();
        let mut local_by_name: FastHashMap<&'a str, Vec<DefId>> = FastHashMap::default();
        for &d in locals.keys() {
            if let Some(name) = self
                .resolved
                .def(d)
                .and_then(|info| self.interner.resolve(info.name))
            {
                local_by_name.entry(name).or_default().push(d);
            }
        }
        while let Some(item) = stack.pop() {
            match item {
                EvalWork::BindStmt(sid) => {
                    self.bind_stmt_locals(
                        sid,
                        expr_vals,
                        locals,
                        &mut local_by_name,
                        &mut param_paths,
                    );
                }
                EvalWork::BindMatchArm { pat, src } => {
                    let tv = expr_vals.get(src.0).copied().unwrap_or(TaintVal::CLEAN);
                    let mut binders = Vec::new();
                    collect_pat_binders(self.ast, pat, &mut binders);
                    for (sym, sp) in binders {
                        if let Some(&d) = self.binder_defs.get(&(sym, sp)) {
                            self.insert_local_taint(d, tv, false, locals, &mut local_by_name);
                            self.record_local_capture_flow(d, tv);
                        }
                    }
                    self.bind_match_param_paths(pat, src, &mut param_paths, expr_vals);
                }
                EvalWork::BindForGen {
                    binders,
                    iter,
                    span,
                } => {
                    let tv = expr_vals.get(iter.0).copied().unwrap_or(TaintVal::CLEAN);
                    for b in binders {
                        if let BindTarget::Name(sym) = b
                            && let Some(&d) = self.binder_defs.get(&(sym, span))
                        {
                            self.insert_local_taint(d, tv, false, locals, &mut local_by_name);
                            self.record_local_capture_flow(d, tv);
                        }
                    }
                }
                EvalWork::Enter(eid) => {
                    self.push_enter_children(eid, &mut stack, &mut kids, expr_vals);
                }
                EvalWork::Finish(eid) => {
                    let tv = self.finish_expr(
                        eid,
                        in_cs,
                        summaries,
                        locals,
                        &param_paths,
                        expr_vals,
                        violations.as_deref_mut(),
                    );
                    let _ = expr_vals.insert(eid.0, tv);
                }
            }
        }
        expr_vals.get(root.0).copied().unwrap_or(TaintVal::CLEAN)
    }

    fn push_enter_children(
        &self,
        eid: ExprId,
        stack: &mut Vec<EvalWork>,
        kids: &mut Vec<ExprId>,
        expr_vals: &mut DenseMap<u32, TaintVal>,
    ) {
        if self.effects.is_branch_dead(eid) {
            let _ = expr_vals.insert(eid.0, TaintVal::CLEAN);
            return;
        }
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            let _ = expr_vals.insert(eid.0, TaintVal::CLEAN);
            return;
        }
        stack.push(EvalWork::Finish(eid));
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(EvalWork::Enter(*t));
                }
                for &sid in stmts.iter().rev() {
                    stack.push(EvalWork::BindStmt(sid));
                    kids.clear();
                    push_stmt_body_exprs(self.ast, sid, kids);
                    self.push_stmt_indexed_extras(sid, kids);
                    for &k in kids.iter().rev() {
                        stack.push(EvalWork::Enter(k));
                    }
                }
            }
            Expr::Match { .. } | Expr::Else { .. } | Expr::For { .. } => {
                self.push_binder_expr_children(expr, stack);
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, kids);
                for &k in kids.iter().rev() {
                    if !self.effects.is_branch_dead(k) {
                        stack.push(EvalWork::Enter(k));
                    }
                }
            }
        }
    }

    fn push_binder_expr_children(&self, expr: &Expr, stack: &mut Vec<EvalWork>) {
        match expr {
            Expr::Match { scrutinee, arms } => {
                for arm in arms.iter().rev() {
                    if !self.effects.is_branch_dead(arm.body) {
                        stack.push(EvalWork::Enter(arm.body));
                    }
                    if let Some(g) = arm.guard
                        && !self.effects.is_branch_dead(g)
                    {
                        stack.push(EvalWork::Enter(g));
                    }
                    stack.push(EvalWork::BindMatchArm {
                        pat: arm.pat,
                        src: *scrutinee,
                    });
                }
                stack.push(EvalWork::Enter(*scrutinee));
            }
            Expr::Else { expr: base, arms } => {
                for arm in arms.iter().rev() {
                    if !self.effects.is_branch_dead(arm.body) {
                        stack.push(EvalWork::Enter(arm.body));
                        if let Some(pat) = arm.pat {
                            stack.push(EvalWork::BindMatchArm { pat, src: *base });
                        }
                    }
                }
                stack.push(EvalWork::Enter(*base));
            }
            Expr::For { gens, guard, body } => {
                stack.push(EvalWork::Enter(*body));
                if let Some(g) = guard {
                    stack.push(EvalWork::Enter(*g));
                }
                for g in gens.iter().rev() {
                    stack.push(EvalWork::BindForGen {
                        binders: g.binders.clone(),
                        iter: g.iter,
                        span: g.span,
                    });
                    stack.push(EvalWork::Enter(g.iter));
                }
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "expression finish evaluates calls, methods, facets, and non-call forms with local state"
    )]
    fn finish_expr(
        &mut self,
        eid: ExprId,
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &FastHashMap<DefId, TaintVal>,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let Some(expr) = self.ast.expr(eid) else {
            return TaintVal::CLEAN;
        };
        let src_t = direct_external_source_taint(
            self.ast,
            self.resolved,
            self.effects,
            &self.port_defs,
            eid,
            self.interner,
        );
        let base_val = TaintVal::from_set(src_t, extract_secret_subset(src_t, &self.lattice));
        let computed = match expr {
            Expr::Call { callee, args } => self.eval_call_taint(
                eid,
                *callee,
                args,
                in_cs,
                summaries,
                locals,
                param_paths,
                expr_vals,
                violations,
            ),
            Expr::MethodCall {
                receiver,
                method,
                args,
            }
            | Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => self.eval_method_taint(
                eid,
                *receiver,
                *method,
                args,
                in_cs,
                summaries,
                locals,
                param_paths,
                expr_vals,
                violations,
            ),
            Expr::InfixCall { op, lhs, rhs } => self.eval_infix_taint(
                eid,
                *op,
                *lhs,
                *rhs,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                violations,
            ),
            Expr::WithFacet { base, facet, args } => {
                let tv = self.live_val(*base, expr_vals);
                apply_with_facet_taint(self.ast, tv, *facet, args, self.interner, &mut self.lattice)
            }
            _ => self.eval_non_call_expr(eid, locals, expr_vals),
        };
        base_val.join(computed)
    }

    fn eval_non_call_expr(
        &mut self,
        eid: ExprId,
        locals: &FastHashMap<DefId, TaintVal>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let Some(expr) = self.ast.expr(eid) else {
            return TaintVal::CLEAN;
        };
        match expr {
            Expr::Name(_) => {
                let res = self.resolved.expr_resolution(eid).copied();
                self.lookup_resolution_taint(res.as_ref(), locals)
            }
            Expr::This => TaintVal::CLEAN.with_param_bit(0),
            Expr::Unary { operand, .. }
            | Expr::Annotated { expr: operand, .. }
            | Expr::Is { expr: operand, .. }
            | Expr::Field {
                receiver: operand, ..
            }
            | Expr::SafeField {
                receiver: operand, ..
            }
            | Expr::Loop { body: operand, .. } => self.live_val(*operand, expr_vals),
            Expr::ReadFacet { receiver, facet } => {
                apply_read_facet_taint(self.live_val(*receiver, expr_vals), *facet, self.interner)
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => self
                .live_val(*lhs, expr_vals)
                .join(self.live_val(*rhs, expr_vals)),
            Expr::Range { start, end, .. } => {
                if let Some(e) = end {
                    self.live_val(*start, expr_vals)
                        .join(self.live_val(*e, expr_vals))
                } else {
                    self.live_val(*start, expr_vals)
                }
            }
            Expr::Tuple(xs) | Expr::Array(xs) | Expr::ParBool { operands: xs, .. } => {
                xs.iter().fold(TaintVal::CLEAN, |acc, &x| {
                    acc.join(self.live_val(x, expr_vals))
                })
            }
            Expr::Record(fs) => {
                let fields = fs.clone();
                self.eval_record_taint(eid, &fields, locals, expr_vals)
            }
            Expr::Display(DisplayExpr::Set(xs)) => xs.iter().fold(TaintVal::CLEAN, |acc, &x| {
                acc.join(self.live_val(x, expr_vals))
            }),
            Expr::Display(DisplayExpr::Map(es)) => {
                es.iter().fold(TaintVal::CLEAN, |acc, &(k, v)| {
                    acc.join(self.live_val(k, expr_vals))
                        .join(self.live_val(v, expr_vals))
                })
            }
            Expr::StringInterp { parts, .. } => {
                parts.iter().fold(TaintVal::CLEAN, |acc, part| match part {
                    StringPart::Literal(_) => acc,
                    StringPart::Hole(h) => acc.join(self.live_val(*h, expr_vals)),
                })
            }
            Expr::With { base, updates } => updates
                .iter()
                .fold(self.live_val(*base, expr_vals), |acc, u| {
                    acc.join(self.live_val(u.value, expr_vals))
                }),
            Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Else { .. }
            | Expr::For { .. }
            | Expr::Block { .. } => self.eval_control_taint(expr, expr_vals),
            _ => TaintVal::CLEAN,
        }
    }

    pub(super) fn live_val(&self, id: ExprId, expr_vals: &DenseMap<u32, TaintVal>) -> TaintVal {
        if self.effects.is_branch_dead(id) {
            TaintVal::CLEAN
        } else {
            expr_vals.get(id.0).copied().unwrap_or(TaintVal::CLEAN)
        }
    }

    pub(super) fn push_stmt_indexed_extras(&self, sid: StmtId, kids: &mut Vec<ExprId>) {
        match self.ast.stmt(sid) {
            Some(Stmt::IndexedDef {
                keys, boundaries, ..
            }) => push_indexed_extra_exprs(keys, boundaries, kids),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                if let Some(Decl::IndexedDef {
                    keys, boundaries, ..
                }) = self.ast.decl(did)
                {
                    push_indexed_extra_exprs(keys, boundaries, kids);
                }
            }
            _ => {}
        }
    }

    pub(super) fn eval_indexed_local_val(
        &self,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let mut tv = self.live_val(value, expr_vals);
        let mut extras = Vec::new();
        push_indexed_extra_exprs(keys, boundaries, &mut extras);
        for ex in extras {
            tv = tv.join(self.live_val(ex, expr_vals));
        }
        tv
    }
}
