//! Calls in the body walker: the built-in `.to("unit")` conversion and calls
//! to unit-annotated functions and methods (`design/04-04 §4.7`, `§4.9`).

#![forbid(unsafe_code)]

use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::sigs::{TupleElemUnit, UnitCallee};
use super::walk::{Node, Site, V, Walker};
use crate::ad::wire::AdInvokeMode;
use crate::elab::lower_unit_rw::is_builtin_to;
use crate::elab::{ArgSource, match_call_args};
use crate::unit_check::{QuantityType, UnitExpr, UnitExprId, extract_single_str_arg};

/// A call to a unit callee, planned when the call is entered.
pub(super) struct CallPlan {
    sym: zed_intern::SymId,
    kids: usize,
    /// Per checked signature parameter: the AST argument and its child index
    /// (`None` = an omitted or punned argument, taken at its declared unit).
    args: Vec<Option<(ExprId, usize)>>,
    params: Vec<QuantityType>,
    ret_units: bool,
}

impl Walker<'_, '_> {
    /// Enters a call with a unit rule; `false` leaves it to the opaque rule.
    pub(super) fn enter_call(&mut self, e: ExprId) -> bool {
        let ast = self.sh.ast;
        match ast.expr(e) {
            Some(Expr::MethodCall { receiver, args, .. })
                if is_builtin_to(ast, self.sh.interner, self.sh.typed, e)
                    && self.numeric(*receiver).is_some() =>
            {
                let Some(text) = extract_single_str_arg(ast, args, self.sh.interner) else {
                    return false;
                };
                self.build_children(e, Node::To(text), &[*receiver]);
                true
            }
            Some(Expr::MethodCall { receiver, args, .. }) => {
                let def = self.callee_def(e, e);
                self.enter_unit_call(e, def, Some(*receiver), args)
            }
            Some(Expr::Call { callee, args }) => {
                if let Some(plan) = self.sh.typed.linalg_ad.ad_calls.get(&e)
                    && matches!(plan.mode, AdInvokeMode::Applied | AdInvokeMode::VjpPullback)
                    && let Some(c) = self.sh.ad_expr_callees.get(&e).cloned()
                {
                    return self.enter_positional_callee(
                        e,
                        &c,
                        &plan.arg_exprs,
                        &[plan.target_expr],
                    );
                }
                if let Some(c) = self.sh.ad_expr_callees.get(callee).cloned() {
                    let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
                    return self.enter_positional_callee(e, &c, &arg_exprs, &[*callee]);
                }
                let def = self.callee_def(e, *callee);
                self.enter_unit_call(e, def, None, args)
            }
            _ => false,
        }
    }

    fn callee_def(&self, call: ExprId, callee: ExprId) -> Option<DefId> {
        self.sh.typed.selected_call(call).or_else(|| {
            match self.sh.resolved.expr_resolution(callee) {
                Some(Resolution::Single(d)) => Some(*d),
                _ => None,
            }
        })
    }

    fn enter_unit_call(
        &mut self,
        e: ExprId,
        def: Option<DefId>,
        receiver: Option<ExprId>,
        args: &[CallArg],
    ) -> bool {
        let Some(c) = def.and_then(|d| self.sh.callees.get(&d)).cloned() else {
            return false;
        };
        if c.params.is_empty() && !c.is_method && !c.slot_sig.is_empty() {
            let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
            return self.enter_positional_callee(e, &c, &arg_exprs, &[]);
        }
        let slots = match_call_args(&c.params, c.is_method, receiver, args);
        if slots.len() != c.slot_sig.len() {
            return false;
        }
        let mut kids = Vec::new();
        let mut plan_args = vec![None; c.param_q.len()];
        for (src, sig) in slots.iter().zip(&c.slot_sig) {
            let ArgSource::Expr(x) = src else {
                continue;
            };
            if let Some(k) = *sig {
                plan_args[k] = Some((*x, kids.len()));
            }
            kids.push(*x);
        }
        let plan = CallPlan {
            sym: c.sym,
            kids: kids.len(),
            args: plan_args,
            params: c.param_q,
            ret_units: c.ret.is_some(),
        };
        self.build_children(e, Node::Call(plan), &kids);
        true
    }

    fn enter_positional_callee(
        &mut self,
        e: ExprId,
        c: &UnitCallee,
        arg_exprs: &[ExprId],
        extra_kids: &[ExprId],
    ) -> bool {
        if arg_exprs.len() != c.slot_sig.len() {
            return false;
        }
        let mut kids = Vec::with_capacity(arg_exprs.len() + extra_kids.len());
        let mut plan_args = vec![None; c.param_q.len()];
        for (&x, sig) in arg_exprs.iter().zip(&c.slot_sig) {
            if let Some(k) = *sig {
                plan_args[k] = Some((x, kids.len()));
            }
            kids.push(x);
        }
        kids.extend_from_slice(extra_kids);
        let plan = CallPlan {
            sym: c.sym,
            kids: kids.len(),
            args: plan_args,
            params: c.param_q.clone(),
            ret_units: c.ret.is_some(),
        };
        self.build_children(e, Node::Call(plan), &kids);
        true
    }

    /// Resolves known per-element tuple units produced by an expression (such as
    /// `gradient(f, x, y)`, `jvp(f, x, dx)`, `vjp(f, x, u)`, `hvp(f, x, v)`, or a
    /// local variable bound to one), peeling nested tuple projections iteratively.
    pub(super) fn expr_tuple_units(&self, e: ExprId) -> Option<Vec<Option<TupleElemUnit>>> {
        let mut cur = e;
        let mut proj_indices = Vec::new();
        while !self.sh.typed.linalg_ad.ad_calls.contains_key(&cur)
            && let Some((base, k)) = self.tuple_proj_target(cur)
        {
            proj_indices.push(k);
            cur = base;
        }
        let mut cur_tuple = self.base_expr_tuple_units(cur)?;
        for k in proj_indices.into_iter().rev() {
            match cur_tuple.get(k).cloned().flatten() {
                Some(TupleElemUnit::Nested(inner)) => cur_tuple = inner,
                _ => return None,
            }
        }
        Some(cur_tuple)
    }

    fn base_expr_tuple_units(&self, e: ExprId) -> Option<Vec<Option<TupleElemUnit>>> {
        if let Some(plan) = self.sh.typed.linalg_ad.ad_calls.get(&e)
            && matches!(plan.mode, AdInvokeMode::Applied | AdInvokeMode::VjpPullback)
            && let Some(c) = self.sh.ad_expr_callees.get(&e)
        {
            let seed = c.is_vjp.then(|| call_last_arg(self.sh.ast, e)).flatten();
            return attach_vjp_seed(c.tuple_ret.clone(), seed);
        }
        match self.sh.ast.expr(e) {
            Some(Expr::Call { callee, args }) => {
                let c = if let Some(c) = self.sh.ad_expr_callees.get(callee) {
                    c
                } else {
                    let def = self.callee_def(e, *callee)?;
                    self.sh.callees.get(&def)?
                };
                let seed = c
                    .is_vjp
                    .then(|| args.last().and_then(|a| a.value))
                    .flatten();
                attach_vjp_seed(c.tuple_ret.clone(), seed)
            }
            Some(Expr::Name(_)) => {
                let Some(Resolution::Single(d)) = self.sh.resolved.expr_resolution(e) else {
                    return None;
                };
                self.tuple_defs.get(d).cloned()
            }
            _ => None,
        }
    }

    fn tuple_proj_target(&self, e: ExprId) -> Option<(ExprId, usize)> {
        let Some(Expr::Index { receiver, index }) = self.sh.ast.expr(e) else {
            return None;
        };
        let Some(Expr::Int(s)) = self.sh.ast.expr(*index) else {
            return None;
        };
        let k = self.sh.interner.resolve_or_empty(*s).parse().ok()?;
        Some((*receiver, k))
    }

    /// Enters a tuple index projection `base[0]` when `base` has known
    /// per-element tuple units.
    pub(super) fn enter_tuple_proj(&mut self, e: ExprId) -> bool {
        let Some((base, k)) = self.tuple_proj_target(e) else {
            return false;
        };
        let Some(elem) = self
            .expr_tuple_units(base)
            .and_then(|ts| ts.get(k).cloned().flatten())
        else {
            return false;
        };
        match elem {
            TupleElemUnit::Scalar(q)
            | TupleElemUnit::CotangentScaled {
                base: q,
                seed: None,
            } => {
                self.build_children(e, Node::TupleProj(q), &[base]);
                true
            }
            TupleElemUnit::CotangentScaled {
                base: q,
                seed: Some(u_eid),
            } => {
                self.build_children(e, Node::TupleProjCotangent(q), &[base, u_eid]);
                true
            }
            TupleElemUnit::Nested(_) => false,
        }
    }

    /// Builds `CallConcrete` over the checked arguments. Unknown arguments are
    /// taken at the declared parameter quantity; the other arguments are
    /// still checked, in a discarded `Let` around the call.
    pub(super) fn build_call(&mut self, e: ExprId, plan: CallPlan) {
        let kids = self.pop_n(plan.kids);
        let span = self.span(e);
        let mut used = vec![false; kids.len()];
        let mut args = Vec::with_capacity(plan.args.len());
        let mut site = Vec::with_capacity(plan.args.len());
        for (slot, q) in plan.args.iter().zip(plan.params) {
            let kid = slot.and_then(|(x, i)| kids.get(i).map(|v| (x, i, *v)));
            if let Some((_, i, _)) = kid {
                used[i] = true;
            }
            match kid {
                Some((x, _, v)) if !v.unknown => {
                    args.push(v.id);
                    site.push(Some(x));
                }
                _ => {
                    let parts = kid.map(|(_, _, v)| v.id).into_iter().collect();
                    let o = UnitExpr::Opaque { result: q, parts };
                    args.push(self.arena.alloc(o, span));
                    site.push(None);
                }
            }
        }
        let callee = plan.sym;
        let call = self
            .arena
            .alloc(UnitExpr::CallConcrete { callee, args }, span);
        self.sites.insert(call.0, Site::Call(site));
        let rest: Vec<UnitExprId> = kids
            .iter()
            .zip(&used)
            .filter(|(_, u)| !**u)
            .map(|(v, _)| v.id)
            .collect();
        let top = if rest.is_empty() {
            call
        } else {
            let result = QuantityType::unitless(zed_domains::units_affine::NumericKind::Int);
            let init = self.arena.alloc(
                UnitExpr::Opaque {
                    result,
                    parts: rest,
                },
                span,
            );
            let node = UnitExpr::Let {
                name: self.sh.hole_sym,
                declared_units: None,
                declared_assumed: None,
                init,
                body: call,
            };
            self.arena.alloc(node, span)
        };
        let v = V {
            id: top,
            unknown: false,
        };
        if plan.ret_units {
            self.vals.push(v);
        } else {
            self.opaque(e, vec![v]);
        }
    }
}

fn call_last_arg(ast: &zed_syntax::ast::AstArena, e: ExprId) -> Option<ExprId> {
    match ast.expr(e)? {
        Expr::Call { args, .. } | Expr::MethodCall { args, .. } => {
            args.last().and_then(|a| a.value)
        }
        _ => None,
    }
}

fn attach_vjp_seed(
    elems: Option<Vec<Option<TupleElemUnit>>>,
    seed: Option<ExprId>,
) -> Option<Vec<Option<TupleElemUnit>>> {
    let elems = elems?;
    if seed.is_none() {
        return Some(elems);
    }
    Some(
        elems
            .into_iter()
            .map(|opt| {
                opt.map(|el| match el {
                    TupleElemUnit::CotangentScaled { base, .. } => {
                        TupleElemUnit::CotangentScaled { base, seed }
                    }
                    TupleElemUnit::Nested(inner) => TupleElemUnit::Nested(
                        attach_vjp_seed(Some(inner), seed).unwrap_or_default(),
                    ),
                    other => other,
                })
            })
            .collect(),
    )
}
