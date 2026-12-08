//! Control-flow dead-branch pruning (`if`, `&&`/`||`, `match`, `else`) and
//! statement stepping helpers for [`super::eval::BodyWalker`].

#![forbid(unsafe_code)]

use zed_check::effects::DeadBranchReason;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    BinOp, BindTarget, BoundaryItem, Decl, ElseArm, Expr, ExprId, IndexKey, MatchArm, Pat, PatId,
    PushTarget, Stmt, StmtId,
};
use zed_zir::ConstVal;

use crate::ast_walk::unwrap_decl_id;
use crate::spec::eval::{BodyWalker, WalkStep};
use crate::spec::eval_call::type_may_contain_fn;
use crate::spec::eval_facts::{
    PatMatch, collect_expr_callable_summary, insert_sorted, is_primed_loop_push, match_pat_const,
    push_target_grant,
};

impl BodyWalker<'_, '_> {
    pub(super) fn step_if(
        &mut self,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        if !self.is_secret_guard(in_cs, cond)
            && let Some(ConstVal::Bool(b)) = self.eval_const(cond)
        {
            if b {
                if let Some(eb) = else_branch {
                    self.out.dead_branches.mark_dead_subtree(
                        self.env.ast,
                        eb,
                        DeadBranchReason::IfConditionPruned,
                        Some(cond),
                    );
                }
                stack.push(WalkStep::Expr {
                    eid: then_branch,
                    in_cs,
                });
            } else {
                self.out.dead_branches.mark_dead_subtree(
                    self.env.ast,
                    then_branch,
                    DeadBranchReason::IfConditionPruned,
                    Some(cond),
                );
                if let Some(eb) = else_branch {
                    stack.push(WalkStep::Expr { eid: eb, in_cs });
                }
            }
            stack.push(WalkStep::Expr { eid: cond, in_cs });
            return;
        }
        if let Some(eb) = else_branch {
            stack.push(WalkStep::Expr { eid: eb, in_cs });
        }
        stack.push(WalkStep::Expr {
            eid: then_branch,
            in_cs,
        });
        stack.push(WalkStep::Expr { eid: cond, in_cs });
    }

    pub(super) fn step_short_circuit(
        &mut self,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        let pruned = !self.is_secret_guard(in_cs, lhs)
            && matches!(
                (op, self.eval_const(lhs)),
                (BinOp::And, Some(ConstVal::Bool(false))) | (BinOp::Or, Some(ConstVal::Bool(true)))
            );
        if pruned {
            self.out.dead_branches.mark_dead_subtree(
                self.env.ast,
                rhs,
                DeadBranchReason::ShortCircuitPruned,
                Some(lhs),
            );
        } else {
            stack.push(WalkStep::Expr { eid: rhs, in_cs });
        }
        stack.push(WalkStep::Expr { eid: lhs, in_cs });
    }

    fn mark_dead_arm(&mut self, guard: Option<ExprId>, body: ExprId, scr: ExprId) {
        if let Some(g) = guard {
            self.out.dead_branches.mark_dead_subtree(
                self.env.ast,
                g,
                DeadBranchReason::MatchArmUnreachable,
                Some(scr),
            );
        }
        self.out.dead_branches.mark_dead_subtree(
            self.env.ast,
            body,
            DeadBranchReason::MatchArmUnreachable,
            Some(scr),
        );
    }

    fn match_arm_binder(&self, pat: PatId, val: Option<&ConstVal>) -> Option<(DefId, ConstVal)> {
        let v = val?;
        let is_binder = matches!(
            self.env.ast.pat(pat),
            Some(
                Pat::Name(_)
                    | Pat::Is {
                        binder: Some(_),
                        ..
                    }
            )
        );
        if !is_binder {
            return None;
        }
        match self.env.resolved.pat_resolution(pat)? {
            Resolution::Single(d) if !self.env.crypto.secret_defs.contains(d) => {
                Some((*d, v.clone()))
            }
            _ => None,
        }
    }

    pub(super) fn step_match(
        &mut self,
        scrutinee: ExprId,
        arms: &[MatchArm],
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        let secret = self.is_secret_guard(in_cs, scrutinee);
        let sval = (!secret).then(|| self.eval_const(scrutinee)).flatten();
        let mut live_steps = Vec::new();
        let mut covered = false;
        for arm in arms {
            if !secret && covered {
                self.mark_dead_arm(arm.guard, arm.body, scrutinee);
                continue;
            }
            let pat_hit = if secret {
                PatMatch::Unknown
            } else {
                match_pat_const(self.env.ast, self.env.interner, arm.pat, sval.as_ref())
            };
            if matches!(pat_hit, PatMatch::NoMatch) {
                self.mark_dead_arm(arm.guard, arm.body, scrutinee);
                continue;
            }
            let pat_binder = self.match_arm_binder(arm.pat, sval.as_ref());
            let mark = self.const_undo.len();
            if let Some((d, ref v)) = pat_binder {
                self.set_const(d, Some(v.clone()));
            }
            let guard_val = arm.guard.and_then(|g| {
                if let Some((d, ref v)) = pat_binder {
                    live_steps.push(WalkStep::BindConst(d, v.clone()));
                    live_steps.push(WalkStep::Expr { eid: g, in_cs });
                    live_steps.push(WalkStep::PopOneConst);
                } else {
                    live_steps.push(WalkStep::Expr { eid: g, in_cs });
                }
                (!self.is_secret_guard(in_cs, g))
                    .then(|| self.eval_const(g))
                    .flatten()
            });
            self.rollback_consts(mark);
            if matches!(guard_val, Some(ConstVal::Bool(false))) {
                self.out.dead_branches.mark_dead_subtree(
                    self.env.ast,
                    arm.body,
                    DeadBranchReason::MatchArmUnreachable,
                    arm.guard,
                );
                continue;
            }
            if let Some((d, v)) = pat_binder {
                live_steps.push(WalkStep::BindConst(d, v));
                live_steps.push(WalkStep::Expr {
                    eid: arm.body,
                    in_cs,
                });
                live_steps.push(WalkStep::PopOneConst);
            } else {
                live_steps.push(WalkStep::Expr {
                    eid: arm.body,
                    in_cs,
                });
            }
            if matches!(pat_hit, PatMatch::Match)
                && (arm.guard.is_none() || matches!(guard_val, Some(ConstVal::Bool(true))))
            {
                covered = true;
            }
        }
        for s in live_steps.into_iter().rev() {
            stack.push(s);
        }
        stack.push(WalkStep::Expr {
            eid: scrutinee,
            in_cs,
        });
    }

    pub(super) fn step_else(
        &mut self,
        base: ExprId,
        arms: &[ElseArm],
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        let secret = self.is_secret_guard(in_cs, base);
        let bval = (!secret).then(|| self.eval_const(base)).flatten();
        let mut live_bodies = Vec::new();
        let mut handled = false;
        for arm in arms {
            let arm_match = if secret {
                PatMatch::Unknown
            } else {
                arm.pat.map_or(PatMatch::Match, |p| {
                    match_pat_const(self.env.ast, self.env.interner, p, bval.as_ref())
                })
            };
            let dead = !secret
                && (handled
                    || match &bval {
                        Some(ConstVal::Atom(_)) => matches!(arm_match, PatMatch::NoMatch),
                        Some(_) => true,
                        None => false,
                    });
            if dead {
                self.out.dead_branches.mark_dead_subtree(
                    self.env.ast,
                    arm.body,
                    DeadBranchReason::ElseHandlerDisjoint,
                    Some(base),
                );
            } else {
                live_bodies.push(arm.body);
                if !secret
                    && matches!(bval, Some(ConstVal::Atom(_)))
                    && matches!(arm_match, PatMatch::Match)
                {
                    handled = true;
                }
            }
        }
        for b in live_bodies.into_iter().rev() {
            stack.push(WalkStep::Expr { eid: b, in_cs });
        }
        stack.push(WalkStep::Expr { eid: base, in_cs });
    }

    fn record_push_stmt(
        &mut self,
        target: &PushTarget,
        value: ExprId,
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        if !is_primed_loop_push(target, self.env.interner) {
            self.out.direct_effects.writes_external = true;
            self.out.direct_facts.effects.writes_external = true;
            if let Some(grant) = push_target_grant(target) {
                insert_sorted(&mut self.out.direct_facts.capability_grants, grant);
            }
        }
        for &k in target.keys.iter().rev() {
            stack.push(WalkStep::Expr { eid: k, in_cs });
        }
        stack.push(WalkStep::Expr { eid: value, in_cs });
    }

    fn push_index_keys(keys: &[IndexKey], in_cs: bool, stack: &mut Vec<WalkStep>) {
        for k in keys.iter().rev() {
            let eid = match *k {
                IndexKey::Bound { iter, .. } => iter,
                IndexKey::Expr { expr, .. } => expr,
            };
            stack.push(WalkStep::Expr { eid, in_cs });
        }
    }

    fn push_indexed_def_steps(
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        for b in boundaries.iter().rev() {
            stack.push(WalkStep::Expr {
                eid: b.value,
                in_cs,
            });
            Self::push_index_keys(&b.keys, in_cs, stack);
        }
        stack.push(WalkStep::Expr { eid: value, in_cs });
        Self::push_index_keys(keys, in_cs, stack);
    }

    pub(super) fn step_stmt(&mut self, sid: StmtId, in_cs: bool, stack: &mut Vec<WalkStep>) {
        let Some(stmt) = self.env.ast.stmt(sid) else {
            return;
        };
        let sp = self.env.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind { targets, value, .. } => {
                self.bind_local_targets(targets, sp, *value);
                stack.push(WalkStep::Expr { eid: *value, in_cs });
            }
            Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e) | Stmt::Initial { value: e, .. } => {
                stack.push(WalkStep::Expr { eid: *e, in_cs });
            }
            Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            } => Self::push_indexed_def_steps(keys, *value, boundaries, in_cs, stack),
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            } => self.record_push_stmt(target, *value, in_cs, stack),
            Stmt::Emit {
                target: None,
                value,
            } => stack.push(WalkStep::Expr { eid: *value, in_cs }),
            Stmt::Return(es) => {
                for &e in es.iter().rev() {
                    stack.push(WalkStep::Expr { eid: e, in_cs });
                }
            }
            Stmt::Decl(did) => {
                let inner = unwrap_decl_id(self.env.ast, *did);
                match self.env.ast.decl(inner) {
                    Some(Decl::Bind { value, .. } | Decl::Expr(value)) => {
                        stack.push(WalkStep::Expr { eid: *value, in_cs });
                    }
                    Some(Decl::IndexedDef {
                        keys,
                        value,
                        boundaries,
                        ..
                    }) => Self::push_indexed_def_steps(keys, *value, boundaries, in_cs, stack),
                    Some(Decl::Push { target, value }) => {
                        self.record_push_stmt(target, *value, in_cs, stack);
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    fn bind_local_targets(&mut self, targets: &[BindTarget], span: Span, value: ExprId) {
        if targets.len() == 1 {
            if let BindTarget::Name(sym) = targets[0]
                && let Some(&def) = self.env.binders.get(&(sym, span))
            {
                let c = (!self.env.crypto.secret_defs.contains(&def))
                    .then(|| self.eval_const(value))
                    .flatten();
                let cl = self.resolve_callable_arg(value);
                self.set_const(def, c);
                self.set_closure(def, cl);
                self.bind_local_cb_summary(def, Some(value), cl.is_some());
            }
            return;
        }
        let tuple_elems = match self.env.ast.expr(value) {
            Some(Expr::Tuple(xs)) => Some(xs.as_slice()),
            _ => None,
        };
        for (idx, t) in targets.iter().enumerate() {
            let BindTarget::Name(sym) = *t else {
                continue;
            };
            let Some(&def) = self.env.binders.get(&(sym, span)) else {
                continue;
            };
            let elem_expr = tuple_elems.and_then(|xs| xs.get(idx).copied());
            let elem_const = (!self.env.crypto.secret_defs.contains(&def))
                .then(|| elem_expr.and_then(|e| self.eval_const(e)))
                .flatten();
            let elem_clos = elem_expr.and_then(|e| self.resolve_callable_arg(e));
            self.set_const(def, elem_const);
            self.set_closure(def, elem_clos);
            self.bind_local_cb_summary(def, elem_expr, elem_clos.is_some());
        }
    }

    fn bind_local_cb_summary(&mut self, def: DefId, rhs: Option<ExprId>, has_closure: bool) {
        let Some(e) = rhs else {
            self.set_cb_effects(def, None);
            return;
        };
        let is_cb = !has_closure
            && (matches!(self.env.ast.expr(e), Some(Expr::Lambda { .. }))
                || self
                    .env
                    .typed
                    .expr_type(e)
                    .is_some_and(|tid| type_may_contain_fn(&self.env.typed.arena, tid)));
        if !is_cb {
            self.set_cb_effects(def, None);
            return;
        }
        let mut eff = zed_check::effects::ExternalEffects::PURE;
        let mut facts = zed_check::effects::FactSummary::empty();
        collect_expr_callable_summary(self.env, e, &self.env_cb_effects, &mut eff, &mut facts);
        let summary = (!eff.is_pure() || !facts.is_empty()).then_some((eff, facts));
        self.set_cb_effects(def, summary);
    }
}
