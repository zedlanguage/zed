//! Calls in the body walker: the built-in `.to("unit")` conversion and calls
//! to unit-annotated functions and methods (`design/04-04 §4.7`, `§4.9`).

#![forbid(unsafe_code)]

use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::walk::{Node, Site, V, Walker};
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
        let Some(c) = def.and_then(|d| self.sh.callees.get(&d)) else {
            return false;
        };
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
            params: c.param_q.clone(),
            ret_units: c.ret.is_some(),
        };
        self.build_children(e, Node::Call(plan), &kids);
        true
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
