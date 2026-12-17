//! Sound direct self-recursion classification and Master-Theorem recurrence
//! solver (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId};

use super::annot::SizeScope;
use super::derive_call::{BoundArg, bind_call_args_to_slots};
use super::derive_size::DerivedCost;
use super::expr::{CostExpr, CostTerm, SizeVar};
use super::scc::{body_has_non_recursive_base_case, push_expr_children};
use crate::lit::eval_const_int;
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
                    || !matches!(
                        resolved.expr_resolution(*callee),
                        Some(Resolution::Single(d)) if *d == self_def
                    )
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
            Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
                let uq = matches!(
                    resolved.expr_resolution(*receiver),
                    Some(Resolution::UnitQual(_))
                );
                if !uq && res_contains_def(resolved, eid, self_def) {
                    return SelfCalls::Unbounded;
                }
                stack.push((*receiver, in_loop));
            }
            Expr::Name(_) if res_contains_def(resolved, eid, self_def) => {
                return SelfCalls::Unbounded;
            }
            Expr::For { gens, guard, body } => {
                stack.push((*body, true));
                stack.extend(guard.iter().map(|&g| (g, true)));
                stack.extend(gens.iter().map(|g| (g.iter, in_loop)));
            }
            Expr::Loop { body, .. } | Expr::Lambda { body, .. } => stack.push((*body, true)),
            other => {
                scratch.clear();
                push_expr_children(ast, other, &mut scratch);
                stack.extend(scratch.drain(..).map(|c| (c, in_loop)));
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
    if !body_has_non_recursive_base_case(ast, body, self_def, resolved) {
        return DerivedCost::unbounded();
    }
    let classified = classify_self_args(ast, interner, resolved, &self_calls, scope, &step);
    let (work_ub, depth_ub) = match classified {
        Some((sv, kind, sub_map)) => {
            let (adj_work, adj_depth) = if sub_map.is_empty() {
                (step.work_ub.clone(), step.depth_ub.clone())
            } else {
                (
                    step.work_ub.substitute(&sub_map),
                    step.depth_ub.substitute(&sub_map),
                )
            };
            solve_recurrence(self_calls.len(), Some((sv, kind)), &adj_work, &adj_depth)
        }
        None => (CostExpr::Unbounded, CostExpr::Unbounded),
    };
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

const fn size_var_param(sv: SizeVar) -> u16 {
    match sv {
        SizeVar::Param(p)
        | SizeVar::Len(p)
        | SizeVar::Card(p)
        | SizeVar::ShapeDim(p, _)
        | SizeVar::FieldSize(p, _) => p,
    }
}
fn collect_cost_size_vars(expr: &CostExpr, out: &mut Vec<SizeVar>) {
    let CostExpr::Sum(terms) = expr else {
        return;
    };
    for t in terms {
        out.extend(t.monomial.poly.iter().map(|&(v, _)| v));
        out.extend(t.monomial.logs.iter().map(|&(v, _)| v));
        out.extend(t.monomial.exps.iter().map(|ef| ef.var));
    }
}

type SizeSubMap = Vec<(SizeVar, CostExpr)>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum NonIncArg {
    Direct,
    Const(u64),
    Growing,
}
fn classify_self_args(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    self_calls: &[&[CallArg]],
    scope: &SizeScope,
    step: &DerivedCost,
) -> Option<(SizeVar, RecKind, SizeSubMap)> {
    if step.work_ub.is_unbounded() || step.depth_ub.is_unbounded() {
        return None;
    }
    let mut bound_calls: Vec<Vec<Option<BoundArg>>> = Vec::with_capacity(self_calls.len());
    for args in self_calls {
        bound_calls.push(bind_call_args_to_slots(None, args, &scope.param_names)?);
    }
    let mut ref_vars = Vec::new();
    collect_cost_size_vars(&step.work_ub, &mut ref_vars);
    collect_cost_size_vars(&step.depth_ub, &mut ref_vars);
    ref_vars.sort_unstable();
    ref_vars.dedup();

    for (idx, &p_sym) in scope.param_names.iter().enumerate() {
        let u_idx = u16::try_from(idx).ok()?;
        if scope.param_is_coll.get(&u_idx).copied().unwrap_or(false) {
            continue;
        }
        let rec_kind = match bound_calls.first().and_then(|s| s[idx]) {
            Some(BoundArg::Expr(e)) => {
                let Some(rk) = classify_dec_arg(ast, interner, resolved, e, p_sym) else {
                    continue;
                };
                if bound_calls[1..].iter().all(|slots| {
                    if let Some(BoundArg::Expr(ei)) = slots[idx] {
                        classify_dec_arg(ast, interner, resolved, ei, p_sym).is_some()
                    } else {
                        false
                    }
                }) {
                    rk
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if let Some(sub_map) = check_other_referenced_params(
            ast,
            interner,
            resolved,
            &bound_calls,
            scope,
            u_idx,
            &ref_vars,
        ) {
            return Some((SizeVar::Param(u_idx), rec_kind, sub_map));
        }
    }
    None
}
fn check_other_referenced_params(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    bound_calls: &[Vec<Option<BoundArg>>],
    scope: &SizeScope,
    dec_idx: u16,
    ref_vars: &[SizeVar],
) -> Option<SizeSubMap> {
    let mut sub_map: SizeSubMap = Vec::with_capacity(ref_vars.len());
    let mut has_const_shift = false;
    for &sv in ref_vars {
        let j = size_var_param(sv);
        if j == dec_idx {
            if !matches!(sv, SizeVar::Param(_)) {
                return None;
            }
            sub_map.push((sv, CostExpr::var(sv)));
            continue;
        }
        let j_usize = usize::from(j);
        let &p_sym = scope.param_names.get(j_usize)?;
        let exact_only = !matches!(sv, SizeVar::Param(_))
            || scope.param_is_coll.get(&j).copied().unwrap_or(false);
        let mut max_const = 0u64;
        for slots in bound_calls {
            let Some(BoundArg::Expr(e)) = slots.get(j_usize).copied().flatten() else {
                return None;
            };
            if exact_only {
                if !is_param_ident(ast, resolved, e, p_sym) {
                    return None;
                }
            } else {
                match classify_non_increasing_arg(ast, interner, resolved, e, p_sym) {
                    NonIncArg::Direct => {}
                    NonIncArg::Const(c) => {
                        max_const = max_const.max(c);
                    }
                    NonIncArg::Growing => return None,
                }
            }
        }
        if max_const > 0 {
            has_const_shift = true;
            sub_map.push((sv, CostExpr::var(sv).add(&CostExpr::constant(max_const))));
        } else {
            sub_map.push((sv, CostExpr::var(sv)));
        }
    }
    if has_const_shift {
        Some(sub_map)
    } else {
        Some(Vec::new())
    }
}
fn solve_recurrence(
    k: usize,
    classified: Option<(SizeVar, RecKind)>,
    step_work_ub: &CostExpr,
    step_depth_ub: &CostExpr,
) -> (CostExpr, CostExpr) {
    if step_work_ub.is_unbounded() || step_depth_ub.is_unbounded() {
        return (CostExpr::Unbounded, CostExpr::Unbounded);
    }
    let one = CostExpr::constant(1);
    match (k, classified) {
        (1, Some((sv, RecKind::Dec))) => {
            let n = CostExpr::var(sv);
            (
                n.mul(step_work_ub).add(&one),
                n.mul(step_depth_ub).add(&one),
            )
        }
        (1, Some((sv, RecKind::Halve))) => {
            let lg1 = CostExpr::log_var(sv).add(&one);
            (
                lg1.mul(step_work_ub).add(&one),
                lg1.mul(step_depth_ub).add(&one),
            )
        }
        (2, Some((sv, RecKind::Halve))) => match step_work_ub {
            CostExpr::Sum(ts) => solve_binary_halve_recurrence(sv, ts, step_depth_ub),
            CostExpr::Unbounded => (CostExpr::Unbounded, CostExpr::Unbounded),
        },
        (m, Some((sv, RecKind::Dec))) if m >= 2 => {
            let exp = CostExpr::exp_var(sv, Int::from(m as u64), 1);
            let n = CostExpr::var(sv);
            (
                exp.mul(step_work_ub).add(&one),
                n.mul(step_depth_ub).add(&one),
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

fn is_param_ident(ast: &AstArena, resolved: &ResolvedUnit, eid: ExprId, p_sym: SymId) -> bool {
    let Some(Expr::Name(s)) = ast.expr(eid) else {
        return false;
    };
    if *s != p_sym {
        return false;
    }
    match resolved.expr_resolution(eid) {
        Some(Resolution::Single(d)) => resolved
            .def(*d)
            .is_some_and(|info| matches!(info.kind, DefKind::Param)),
        _ => false,
    }
}

fn classify_non_increasing_arg(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    eid: ExprId,
    p_sym: SymId,
) -> NonIncArg {
    if is_param_ident(ast, resolved, eid, p_sym) {
        return NonIncArg::Direct;
    }
    if let Some(k) = eval_const_int(ast, interner, eid) {
        if k == Int::zero() {
            return NonIncArg::Direct;
        }
        if !k.is_negative()
            && let Some(c) = k.to_u64()
        {
            return NonIncArg::Const(c);
        }
        return NonIncArg::Growing;
    }
    match ast.expr(eid) {
        Some(Expr::Binary { op, lhs, rhs }) if is_param_ident(ast, resolved, *lhs, p_sym) => {
            let ok = match op {
                BinOp::Sub => eval_const_int(ast, interner, *rhs).is_some_and(|k| !k.is_negative()),
                BinOp::Div | BinOp::IntDiv => {
                    eval_const_int(ast, interner, *rhs).is_some_and(|k| k >= Int::one())
                }
                _ => false,
            };
            if ok {
                NonIncArg::Direct
            } else {
                NonIncArg::Growing
            }
        }
        Some(Expr::Call { callee, args })
            if is_builtin_shr_shift(ast, interner, resolved, *callee, args, p_sym, 0) =>
        {
            NonIncArg::Direct
        }
        _ => NonIncArg::Growing,
    }
}

fn is_builtin_shr_shift(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    callee: ExprId,
    args: &[CallArg],
    p_sym: SymId,
    min_shift: i64,
) -> bool {
    let [a0, a1] = args else { return false };
    let (Some(e0), Some(e1)) = (a0.value, a1.value) else {
        return false;
    };
    if !matches!(ast.expr(callee), Some(Expr::Name(cn)) if interner.resolve(*cn) == Some("shr")) {
        return false;
    }
    let is_pre = |d: DefId| {
        matches!(
            resolved.def(d).map(|i| i.kind),
            Some(DefKind::Prelude { .. })
        )
    };
    let ok = match resolved.expr_resolution(callee) {
        None => true,
        Some(Resolution::Single(d)) => is_pre(*d),
        Some(Resolution::Overload(s) | Resolution::Ufcs { candidates: s, .. }) => resolved
            .overload_candidates(*s)
            .into_iter()
            .all(|&d| is_pre(d)),
        Some(_) => false,
    };
    ok && is_param_ident(ast, resolved, e0, p_sym)
        && eval_const_int(ast, interner, e1).is_some_and(|k| k >= Int::from(min_shift))
}

fn classify_dec_arg(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    eid: ExprId,
    p_sym: SymId,
) -> Option<RecKind> {
    match ast.expr(eid) {
        Some(Expr::Binary { op, lhs, rhs }) if is_param_ident(ast, resolved, *lhs, p_sym) => {
            let k = eval_const_int(ast, interner, *rhs)?;
            match op {
                BinOp::Sub if k >= Int::one() => Some(RecKind::Dec),
                BinOp::Div | BinOp::IntDiv if k >= Int::from(2) => Some(RecKind::Halve),
                _ => None,
            }
        }
        Some(Expr::Call { callee, args })
            if is_builtin_shr_shift(ast, interner, resolved, *callee, args, p_sym, 1) =>
        {
            Some(RecKind::Halve)
        }
        _ => None,
    }
}
