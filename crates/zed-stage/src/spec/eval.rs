//! Iterative specialized body walker: prunes dead branches under bound
//! static arguments (respecting `@cryptosafe`), extracts ONLY live calls with
//! their `SpecArg` summaries, and accumulates direct live effects & facts.

#![forbid(unsafe_code)]

use zed_check::TypedUnit;
use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, DeclId, Expr, ExprId};
use zed_zir::ConstVal;

use crate::ast_walk::{collect_expr_def_refs, push_expr_children};
use crate::eval_r1::PureFnTable;
use crate::spec::const_eval::{ConstEvalCtx, SpecBudget, SpecEval, eval_spec_expr};
use crate::spec::crypto::CryptoInfo;
use crate::spec::eval_facts::{
    record_direct_expr_fallback, record_typed_expr_facts, record_with_facet, seed_decl_direct_facts,
};
use crate::spec::mask::FnParamInfo;
use crate::spec::{SpecArg, SpecDeadBranches, SpecFallbackReason};

/// A single live (non-pruned) call site discovered inside a specialized body.
#[derive(Clone, Debug)]
pub(crate) struct LiveCallSite {
    pub(crate) call_expr: ExprId,
    pub(crate) callee_def: DefId,
    pub(crate) args: Vec<SpecArg>,
    pub(crate) unpruned: bool,
    pub(crate) has_param_arg: bool,
    pub(crate) has_opaque_cb_arg: bool,
    pub(crate) live_cb_effects: ExternalEffects,
    pub(crate) live_cb_facts: FactSummary,
}

/// Output of evaluating one specialized (or base) body along strictly live paths.
#[derive(Clone, Debug)]
pub(crate) struct EvalBodyOut {
    pub(crate) dead_branches: SpecDeadBranches,
    pub(crate) live_calls: Vec<LiveCallSite>,
    pub(crate) direct_effects: ExternalEffects,
    pub(crate) direct_facts: FactSummary,
    pub(crate) is_sanitizer: bool,
    pub(crate) has_opaque_lambda: bool,
    pub(crate) has_dynamic_indirect_call: bool,
    pub(crate) escaped_unit_fns: Vec<DefId>,
    pub(crate) limit_hit: Option<SpecFallbackReason>,
}

pub(crate) struct EvalEnv<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) pure_fns: &'a PureFnTable,
    pub(crate) interner: &'a Interner,
    pub(crate) binders: &'a FastHashMap<(SymId, Span), DefId>,
    pub(crate) fns: &'a [FnParamInfo],
    pub(crate) fn_by_def: &'a FastHashMap<DefId, usize>,
    pub(crate) crypto: &'a CryptoInfo,
}

pub(super) enum WalkStep {
    Expr {
        eid: ExprId,
        in_cs: bool,
    },
    Stmt {
        sid: zed_syntax::ast::StmtId,
        in_cs: bool,
    },
    FinishDirectExpr {
        eid: ExprId,
        dead_before: usize,
        calls_before: usize,
    },
    FinishUnitCall {
        call_idx: usize,
        dead_before: usize,
        calls_before: usize,
    },
    BindConst(DefId, ConstVal),
    PopOneConst,
    UndoConsts(usize),
    UndoClosures(usize, usize),
}

pub(super) type CbSummary = (ExternalEffects, FactSummary);

pub(super) struct BodyWalker<'a, 'b> {
    pub(super) env: &'a EvalEnv<'a>,
    pub(super) env_consts: &'b mut FastHashMap<DefId, ConstVal>,
    pub(super) env_closures: &'b mut FastHashMap<DefId, DefId>,
    pub(super) env_cb_effects: FastHashMap<DefId, CbSummary>,
    pub(super) const_undo: Vec<(DefId, Option<ConstVal>)>,
    pub(super) closure_undo: Vec<(DefId, Option<DefId>)>,
    pub(super) cb_undo: Vec<(DefId, Option<CbSummary>)>,
    pub(super) budget: &'b mut SpecBudget,
    pub(super) out: EvalBodyOut,
}

fn set_scoped<V>(
    map: &mut FastHashMap<DefId, V>,
    undo: &mut Vec<(DefId, Option<V>)>,
    def: DefId,
    val: Option<V>,
) {
    let prev = match val {
        Some(v) => map.insert(def, v),
        None => map.remove(&def),
    };
    undo.push((def, prev));
}

fn rollback_scoped<V>(
    map: &mut FastHashMap<DefId, V>,
    undo: &mut Vec<(DefId, Option<V>)>,
    mark: usize,
) {
    while undo.len() > mark {
        if let Some((d, prev)) = undo.pop() {
            match prev {
                Some(v) => {
                    map.insert(d, v);
                }
                None => {
                    map.remove(&d);
                }
            }
        }
    }
}

impl BodyWalker<'_, '_> {
    pub(super) fn set_const(&mut self, def: DefId, val: Option<ConstVal>) {
        set_scoped(self.env_consts, &mut self.const_undo, def, val);
    }

    pub(super) fn set_closure(&mut self, def: DefId, target: Option<DefId>) {
        set_scoped(self.env_closures, &mut self.closure_undo, def, target);
    }

    pub(super) fn set_cb_effects(&mut self, def: DefId, val: Option<CbSummary>) {
        set_scoped(&mut self.env_cb_effects, &mut self.cb_undo, def, val);
    }

    pub(super) fn rollback_consts(&mut self, mark: usize) {
        rollback_scoped(self.env_consts, &mut self.const_undo, mark);
    }

    pub(super) fn rollback_closures(&mut self, mark: usize, cb_mark: usize) {
        rollback_scoped(self.env_closures, &mut self.closure_undo, mark);
        rollback_scoped(&mut self.env_cb_effects, &mut self.cb_undo, cb_mark);
    }

    pub(super) fn is_secret_guard(&self, in_cs: bool, guard: ExprId) -> bool {
        in_cs
            && self.env.crypto.expr_is_secret(
                self.env.ast,
                self.env.resolved,
                self.env.interner,
                guard,
            )
    }

    pub(super) fn eval_const(&mut self, eid: ExprId) -> Option<ConstVal> {
        let ctx = ConstEvalCtx {
            ast: self.env.ast,
            resolved: self.env.resolved,
            interner: self.env.interner,
            pure_fns: self.env.pure_fns,
            fns: self.env.fns,
            fn_by_def: self.env.fn_by_def,
        };
        match eval_spec_expr(&ctx, self.env_consts, self.budget, eid) {
            SpecEval::Const(v) => Some(v),
            SpecEval::Dynamic => None,
            SpecEval::LimitExceeded(r) => {
                if self.out.limit_hit.is_none() {
                    self.out.limit_hit = Some(r);
                }
                None
            }
        }
    }

    pub(super) fn eval_spec_arg(&mut self, eid: ExprId) -> SpecArg {
        if self
            .env
            .crypto
            .expr_is_secret(self.env.ast, self.env.resolved, self.env.interner, eid)
        {
            return SpecArg::Dynamic;
        }
        if let Some(v) = self.eval_const(eid) {
            return SpecArg::Const(v);
        }
        if let Some(g) = self.resolve_callable_arg(eid) {
            return SpecArg::Closure(g);
        }
        SpecArg::Dynamic
    }

    pub(super) fn resolve_callable_arg(&self, eid: ExprId) -> Option<DefId> {
        let Resolution::Single(d) = self.env.resolved.expr_resolution(eid)? else {
            return None;
        };
        if let Some(&g) = self.env_closures.get(d) {
            return Some(g);
        }
        self.env.fn_by_def.contains_key(d).then_some(*d)
    }
}

/// Evaluates `root_expr` along strictly live paths given optional bound
/// parameters `fn_info` + `projected_args`.
#[expect(
    clippy::too_many_arguments,
    reason = "body specialization threads environment, optional fn decl/info/args, root expr, mutable const/closure maps, and budget"
)]
pub(crate) fn eval_specialized_body(
    env: &EvalEnv<'_>,
    raw_decl: Option<DeclId>,
    fn_info: Option<&FnParamInfo>,
    projected_args: &[SpecArg],
    root_expr: ExprId,
    env_consts: &mut FastHashMap<DefId, ConstVal>,
    env_closures: &mut FastHashMap<DefId, DefId>,
    budget: &mut SpecBudget,
) -> EvalBodyOut {
    let mut out = EvalBodyOut {
        dead_branches: SpecDeadBranches::new(),
        live_calls: Vec::new(),
        direct_effects: ExternalEffects::PURE,
        direct_facts: FactSummary::empty(),
        is_sanitizer: false,
        has_opaque_lambda: false,
        has_dynamic_indirect_call: false,
        escaped_unit_fns: Vec::new(),
        limit_hit: None,
    };
    if let Some(rd) = raw_decl {
        seed_decl_direct_facts(env, rd, &mut out);
    }
    let in_cs = fn_info.is_some_and(|fi| env.crypto.cryptosafe_defs.contains(&fi.def));
    let mut walker = BodyWalker {
        env,
        env_consts,
        env_closures,
        env_cb_effects: FastHashMap::default(),
        const_undo: Vec::new(),
        closure_undo: Vec::new(),
        cb_undo: Vec::new(),
        budget,
        out,
    };
    let c_mark = walker.const_undo.len();
    let cl_mark = walker.closure_undo.len();
    if let Some(info) = fn_info {
        walker.bind_projected_params(info, projected_args);
    }
    walker.run_loop(root_expr, in_cs);
    walker.rollback_consts(c_mark);
    walker.rollback_closures(cl_mark, 0);
    if walker.out.is_sanitizer {
        walker.out.direct_facts.taints.clear();
    }
    walker.out
}

impl BodyWalker<'_, '_> {
    fn run_loop(&mut self, root_expr: ExprId, in_cs: bool) {
        let mut stack = vec![WalkStep::Expr {
            eid: root_expr,
            in_cs,
        }];
        while let Some(step) = stack.pop() {
            if self.out.limit_hit.is_some() {
                break;
            }
            if let Err(r) = self.budget.tick(1) {
                self.out.limit_hit = Some(r);
                break;
            }
            match step {
                WalkStep::BindConst(d, v) => self.set_const(d, Some(v)),
                WalkStep::PopOneConst => {
                    let target = self.const_undo.len().saturating_sub(1);
                    self.rollback_consts(target);
                }
                WalkStep::UndoConsts(m) => self.rollback_consts(m),
                WalkStep::UndoClosures(m, cm) => self.rollback_closures(m, cm),
                WalkStep::Stmt { sid, in_cs } => self.step_stmt(sid, in_cs, &mut stack),
                WalkStep::Expr { eid, in_cs } => self.step_expr(eid, in_cs, &mut stack),
                WalkStep::FinishDirectExpr {
                    eid,
                    dead_before,
                    calls_before,
                } => {
                    let unpruned = self.out.dead_branches.len() == dead_before
                        && self.out.live_calls.len() == calls_before;
                    if unpruned {
                        record_typed_expr_facts(self.env, eid, &mut self.out);
                    } else {
                        record_direct_expr_fallback(
                            self.env,
                            eid,
                            &self.env_cb_effects,
                            &mut self.out,
                        );
                    }
                }
                WalkStep::FinishUnitCall {
                    call_idx,
                    dead_before,
                    calls_before,
                } => {
                    let unpruned = self.out.dead_branches.len() == dead_before
                        && self.out.live_calls.len() == calls_before;
                    if let Some(call) = self.out.live_calls.get_mut(call_idx) {
                        call.unpruned = unpruned;
                    }
                }
            }
        }
    }
    fn bind_projected_params(&mut self, info: &FnParamInfo, projected_args: &[SpecArg]) {
        for (idx, pdef) in info.param_defs.iter().enumerate() {
            let Some(d) = *pdef else {
                continue;
            };
            if self.env.crypto.secret_defs.contains(&d) {
                self.set_const(d, None);
                self.set_closure(d, None);
                continue;
            }
            match projected_args.get(idx) {
                Some(SpecArg::Const(v)) => self.set_const(d, Some(v.clone())),
                Some(SpecArg::Closure(g)) => self.set_closure(d, Some(*g)),
                _ => {
                    self.set_const(d, None);
                    self.set_closure(d, None);
                }
            }
        }
    }

    fn step_expr(&mut self, eid: ExprId, in_cs: bool, stack: &mut Vec<WalkStep>) {
        if self.out.dead_branches.is_branch_dead(eid) {
            return;
        }
        let Some(expr) = self.env.ast.expr(eid) else {
            return;
        };
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.step_if(*cond, *then_branch, *else_branch, in_cs, stack),
            Expr::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
            } => self.step_short_circuit(*op, *lhs, *rhs, in_cs, stack),
            Expr::Match { scrutinee, arms } => self.step_match(*scrutinee, arms, in_cs, stack),
            Expr::Else { expr: base, arms } => self.step_else(*base, arms, in_cs, stack),
            Expr::Block { stmts, tail } => {
                stack.push(WalkStep::UndoConsts(self.const_undo.len()));
                stack.push(WalkStep::UndoClosures(
                    self.closure_undo.len(),
                    self.cb_undo.len(),
                ));
                if let Some(t) = tail {
                    stack.push(WalkStep::Expr { eid: *t, in_cs });
                }
                for &sid in stmts.iter().rev() {
                    stack.push(WalkStep::Stmt { sid, in_cs });
                }
            }
            Expr::Call { callee, args } => self.step_call(eid, *callee, args, in_cs, stack),
            Expr::MethodCall {
                receiver,
                method,
                args,
            }
            | Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => self.step_method_call(eid, *receiver, *method, args, in_cs, stack),
            Expr::InfixCall { lhs, rhs, .. } => self.step_infix_call(eid, *lhs, *rhs, in_cs, stack),
            _ => self.step_expr_tail(eid, expr, in_cs, stack),
        }
    }

    fn step_expr_tail(&mut self, eid: ExprId, expr: &Expr, in_cs: bool, stack: &mut Vec<WalkStep>) {
        match expr {
            Expr::Annotated { annots, expr } => {
                let next_cs = in_cs
                    || annots
                        .iter()
                        .any(|a| self.env.interner.resolve(a.name) == Some("cryptosafe"));
                stack.push(WalkStep::Expr {
                    eid: *expr,
                    in_cs: next_cs,
                });
            }
            Expr::WithFacet { base, facet, args } => {
                record_with_facet(self.env, *facet, args, &mut self.out);
                let next_cs = in_cs || self.env.interner.resolve(*facet) == Some("cryptosafe");
                for a in args.iter().rev() {
                    if let Some(v) = a.value {
                        stack.push(WalkStep::Expr {
                            eid: v,
                            in_cs: next_cs,
                        });
                    }
                }
                stack.push(WalkStep::Expr {
                    eid: *base,
                    in_cs: next_cs,
                });
            }
            Expr::Without { base, args, .. } => {
                if let Some(call_args) = args {
                    for a in call_args.iter().rev() {
                        if let Some(v) = a.value {
                            stack.push(WalkStep::Expr { eid: v, in_cs });
                        }
                    }
                }
                stack.push(WalkStep::Expr { eid: *base, in_cs });
            }
            Expr::Name(_) => {
                record_typed_expr_facts(self.env, eid, &mut self.out);
                if let Some(Resolution::Single(d)) = self.env.resolved.expr_resolution(eid)
                    && self.env.fn_by_def.contains_key(d)
                {
                    self.out.escaped_unit_fns.push(*d);
                }
            }
            Expr::Field { .. }
            | Expr::SafeField { .. }
            | Expr::ReadFacet { .. }
            | Expr::Index { .. } => {
                stack.push(WalkStep::FinishDirectExpr {
                    eid,
                    dead_before: self.out.dead_branches.len(),
                    calls_before: self.out.live_calls.len(),
                });
                let mut kids = Vec::new();
                push_expr_children(self.env.ast, eid, &mut kids);
                for k in kids.into_iter().rev() {
                    stack.push(WalkStep::Expr { eid: k, in_cs });
                }
            }
            Expr::Lambda { body, .. } => {
                self.out.has_opaque_lambda = true;
                let mut lrefs = Vec::new();
                collect_expr_def_refs(self.env.ast, self.env.resolved, *body, &mut lrefs);
                for d in lrefs {
                    if self.env.fn_by_def.contains_key(&d) {
                        self.out.escaped_unit_fns.push(d);
                    }
                }
            }
            _ => {
                let mut kids = Vec::new();
                push_expr_children(self.env.ast, eid, &mut kids);
                for k in kids.into_iter().rev() {
                    stack.push(WalkStep::Expr { eid: k, in_cs });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scoped_undo_restores_shadowed_values() {
        let mut map = FastHashMap::default();
        let mut undo = Vec::new();
        map.insert(DefId(1), 10u32);
        set_scoped(&mut map, &mut undo, DefId(1), Some(20));
        set_scoped(&mut map, &mut undo, DefId(2), Some(30));
        assert_eq!(map.get(&DefId(1)), Some(&20));
        assert_eq!(map.get(&DefId(2)), Some(&30));
        rollback_scoped(&mut map, &mut undo, 0);
        assert_eq!(map.get(&DefId(1)), Some(&10));
        assert!(!map.contains_key(&DefId(2)));
    }
}
