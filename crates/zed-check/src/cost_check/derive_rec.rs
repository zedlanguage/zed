//! Sound direct self-recursion classification and Master-Theorem recurrence
//! solver (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId};

use crate::lit::eval_const_int;

use super::annot::SizeScope;
use super::derive_call::{BoundArg, bind_call_args_to_slots};
use super::derive_size::DerivedCost;
use super::expr::{CostExpr, CostTerm, SizeVar};
use super::scc::push_expr_children;

enum SelfCalls<'a> {
    None,
    Direct(Vec<&'a [CallArg]>),
    Unbounded,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RecKind {
    Dec,
    Halve,
}

fn res_contains_def(resolved: &ResolvedUnit, eid: ExprId, target: DefId) -> bool {
    match resolved.expr_resolution(eid) {
        Some(Resolution::Single(d)) => *d == target,
        Some(Resolution::Overload(s) | Resolution::Ufcs { candidates: s, .. }) => resolved
            .overload_candidates(*s)
            .into_iter()
            .any(|&d| d == target),
        _ => false,
    }
}

fn collect_self_calls<'a>(
    ast: &'a AstArena,
    body: ExprId,
    self_def: DefId,
    resolved: &ResolvedUnit,
) -> SelfCalls<'a> {
    let mut direct = Vec::new();
    let mut stack: Vec<(ExprId, bool)> = vec![(body, false)];
    let mut scratch: Vec<ExprId> = Vec::new();
    while let Some((eid, in_loop)) = stack.pop() {
        let Some(expr) = ast.expr(eid) else { continue };
        match expr {
            Expr::Call { callee, args } if res_contains_def(resolved, *callee, self_def) => {
                if in_loop
                    || !matches!(resolved.expr_resolution(*callee), Some(Resolution::Single(d)) if *d == self_def)
                {
                    return SelfCalls::Unbounded;
                }
                direct.push(args.as_slice());
                for a in args {
                    if let Some(v) = a.value {
                        stack.push((v, in_loop));
                    }
                }
            }
            Expr::MethodCall { receiver, args, .. }
            | Expr::MutMethodCall { receiver, args, .. } => {
                if res_contains_def(resolved, eid, self_def) {
                    return SelfCalls::Unbounded;
                }
                stack.push((*receiver, in_loop));
                for a in args {
                    if let Some(v) = a.value {
                        stack.push((v, true));
                    }
                }
            }
            Expr::InfixCall { lhs, rhs, .. } => {
                if res_contains_def(resolved, eid, self_def) {
                    return SelfCalls::Unbounded;
                }
                stack.push((*rhs, in_loop));
                stack.push((*lhs, in_loop));
            }
            Expr::Name(_) => {
                if res_contains_def(resolved, eid, self_def) {
                    return SelfCalls::Unbounded;
                }
            }
            Expr::For { gens, guard, body } => {
                stack.push((*body, true));
                if let Some(g) = guard {
                    stack.push((*g, true));
                }
                for g in gens {
                    stack.push((g.iter, in_loop));
                }
            }
            Expr::Loop { body, .. } | Expr::Lambda { body, .. } => stack.push((*body, true)),
            other => {
                scratch.clear();
                push_expr_children(ast, other, &mut scratch);
                for c in scratch.drain(..) {
                    stack.push((c, in_loop));
                }
            }
        }
    }
    if direct.is_empty() {
        SelfCalls::None
    } else {
        SelfCalls::Direct(direct)
    }
}

/// Classifies direct self-recursion patterns and lifts single-step body cost into closed form.
pub(super) fn lift_self_recursion(
    ast: &AstArena,
    interner: &Interner,
    body: ExprId,
    self_def: DefId,
    resolved: &ResolvedUnit,
    scope: &SizeScope,
    step: DerivedCost,
) -> DerivedCost {
    let self_calls = match collect_self_calls(ast, body, self_def, resolved) {
        SelfCalls::None => return step,
        SelfCalls::Unbounded => return DerivedCost::unbounded(),
        SelfCalls::Direct(calls) => calls,
    };
    let classified = classify_self_args(ast, interner, &self_calls, scope);
    let (work_ub, depth_ub) = solve_recurrence(self_calls.len(), classified, &step);
    if work_ub.is_unbounded() {
        return DerivedCost::unbounded();
    }
    DerivedCost {
        work_lb: CostExpr::constant(1),
        work_ub,
        depth_ub,
        alloc_bytes_ub: if step.alloc_bytes_ub.is_zero() {
            CostExpr::zero()
        } else {
            CostExpr::Unbounded
        },
        stack_bytes_ub: u64::MAX,
        fused: step.fused,
        is_lazy_stream: false,
        materialized: step.materialized,
        stream_size: None,
    }
}

fn classify_self_args(
    ast: &AstArena,
    interner: &Interner,
    self_calls: &[&[CallArg]],
    scope: &SizeScope,
) -> Option<(SizeVar, RecKind)> {
    let mut bound_calls: Vec<Vec<Option<BoundArg>>> = Vec::with_capacity(self_calls.len());
    for args in self_calls {
        bound_calls.push(bind_call_args_to_slots(None, args, &scope.param_names)?);
    }
    for (idx, &p_sym) in scope.param_names.iter().enumerate() {
        let u_idx = u16::try_from(idx).ok()?;
        if scope.param_is_coll.get(&u_idx).copied().unwrap_or(false) {
            continue;
        }
        if bound_calls.iter().all(|slots| {
            matches!(slots[idx], Some(BoundArg::Expr(e)) if is_param_dec(ast, interner, e, p_sym))
        }) {
            return Some((SizeVar::Param(u_idx), RecKind::Dec));
        }
        if bound_calls.iter().all(|slots| {
            matches!(slots[idx], Some(BoundArg::Expr(e)) if is_param_halve(ast, interner, e, p_sym))
        }) {
            return Some((SizeVar::Param(u_idx), RecKind::Halve));
        }
    }
    None
}

fn solve_recurrence(
    k: usize,
    classified: Option<(SizeVar, RecKind)>,
    step: &DerivedCost,
) -> (CostExpr, CostExpr) {
    if step.work_ub.is_unbounded() || step.depth_ub.is_unbounded() {
        return (CostExpr::Unbounded, CostExpr::Unbounded);
    }
    let one = CostExpr::constant(1);
    match (k, classified) {
        (1, Some((sv, RecKind::Dec))) => {
            let n = CostExpr::var(sv);
            (
                n.mul(&step.work_ub).add(&one),
                n.mul(&step.depth_ub).add(&one),
            )
        }
        (1, Some((sv, RecKind::Halve))) => {
            let lg1 = CostExpr::log_var(sv).add(&one);
            (
                lg1.mul(&step.work_ub).add(&one),
                lg1.mul(&step.depth_ub).add(&one),
            )
        }
        (2, Some((sv, RecKind::Halve))) => match &step.work_ub {
            CostExpr::Sum(ts) => solve_binary_halve_recurrence(sv, ts, &step.depth_ub),
            CostExpr::Unbounded => (CostExpr::Unbounded, CostExpr::Unbounded),
        },
        (m, Some((sv, RecKind::Dec))) if m >= 2 => {
            let exp = CostExpr::exp_var(sv, Int::from(m as u64), 1);
            let n = CostExpr::var(sv);
            (
                exp.mul(&step.work_ub).add(&one),
                n.mul(&step.depth_ub).add(&one),
            )
        }
        _ => (CostExpr::Unbounded, CostExpr::Unbounded),
    }
}

fn solve_binary_halve_recurrence(
    sv: SizeVar,
    ts: &[CostTerm],
    step_depth_ub: &CostExpr,
) -> (CostExpr, CostExpr) {
    let mut ge1_terms: Vec<CostTerm> = Vec::new();
    let mut sub_terms: Vec<CostTerm> = Vec::new();
    for t in ts {
        if t.monomial.poly.iter().any(|&(v, p)| v == sv && p >= 1) {
            ge1_terms.push(t.clone());
        } else {
            sub_terms.push(t.clone());
        }
    }
    let f_ge1 = CostExpr::from_terms(ge1_terms);
    let f_sub = CostExpr::from_terms(sub_terms);
    let one = CostExpr::constant(1);
    let lg1 = CostExpr::log_var(sv).add(&one);
    let two_n = CostExpr::constant(2).mul(&CostExpr::var(sv));
    let work_ub = lg1
        .mul(&f_ge1)
        .add(&two_n.mul(&f_sub))
        .add(&two_n)
        .add(&one);
    let depth_ub = lg1.mul(step_depth_ub).add(&one);
    (work_ub, depth_ub)
}

fn is_param_dec(ast: &AstArena, interner: &Interner, eid: ExprId, p_sym: SymId) -> bool {
    let Some(Expr::Binary {
        op: BinOp::Sub,
        lhs,
        rhs,
    }) = ast.expr(eid)
    else {
        return false;
    };
    matches!(ast.expr(*lhs), Some(Expr::Name(s)) if *s == p_sym)
        && eval_const_int(ast, interner, *rhs).is_some_and(|k| k >= Int::one())
}

fn is_param_halve(ast: &AstArena, interner: &Interner, eid: ExprId, p_sym: SymId) -> bool {
    match ast.expr(eid) {
        Some(Expr::Binary {
            op: BinOp::Div | BinOp::IntDiv,
            lhs,
            rhs,
        }) => {
            matches!(ast.expr(*lhs), Some(Expr::Name(s)) if *s == p_sym)
                && eval_const_int(ast, interner, *rhs).is_some_and(|k| k >= Int::from(2))
        }
        Some(Expr::Call { callee, args }) if args.len() == 2 => {
            let (Some(a0), Some(a1)) = (args[0].value, args[1].value) else {
                return false;
            };
            matches!(ast.expr(*callee), Some(Expr::Name(cn)) if interner.resolve(*cn) == Some("shr"))
                && matches!(ast.expr(a0), Some(Expr::Name(s)) if *s == p_sym)
                && eval_const_int(ast, interner, a1).is_some_and(|k| k >= Int::one())
        }
        _ => false,
    }
}
