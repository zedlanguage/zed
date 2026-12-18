//! Rung 4 (structural, Park fixpoint, Hoare loop `@invariant`, and functional
//! induction) (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::expr_util::{RungOutcome, collect_vars, combine_premises_goal, subst_expr};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung1::run_rung1;
use crate::discharge::rung2::run_rung2;
use crate::discharge::rung3::run_rung3;
use crate::discharge::types::{
    BinderDomain, DischargeConfig, InductionHint, ObligationBinder, RewriteLawSpec,
};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, UnOp, expr_digest};

/// Executes Rung 4: fail-closed structural, Park fixpoint, Hoare loop
/// `@invariant`, or functional induction driven by `induction_hint`.
pub(super) fn run_rung4(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    hint: Option<&InductionHint>,
    rewrite_laws: &[RewriteLawSpec],
    config: &DischargeConfig,
) -> RungOutcome {
    let Some(hint) = hint else {
        return RungOutcome::Open;
    };
    let ctx = IndCtx {
        binders,
        premises,
        goal,
        config,
    };
    let Some(sub) = build_validated_induction_subgoals(&ctx, hint) else {
        return RungOutcome::Open;
    };

    match discharge_subgoal(
        &sub.base_binders,
        &sub.base_premises,
        &sub.base_goal,
        rewrite_laws,
        config,
    ) {
        RungOutcome::Proved { .. } => {}
        _ => return RungOutcome::Open,
    }

    match discharge_subgoal(
        &sub.step_binders,
        &sub.step_premises,
        &sub.step_goal,
        rewrite_laws,
        config,
    ) {
        RungOutcome::Proved { .. } => RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: rung_cert("rung4_induction", &sub.base_goal, &sub.step_goal),
            },
            witness: None,
        },
        _ => RungOutcome::Open,
    }
}

fn single_subst(var: SymId, expr: ProofExpr) -> FastHashMap<SymId, ProofExpr> {
    let mut map = FastHashMap::default();
    map.insert(var, expr);
    map
}

fn split_premises(premises: &[ProofExpr], ind_var: SymId) -> (Vec<ProofExpr>, Vec<ProofExpr>) {
    let mut global = Vec::new();
    let mut dependent = Vec::new();
    for p in premises {
        if collect_vars(p).contains(&ind_var) {
            dependent.push(p.clone());
        } else {
            global.push(p.clone());
        }
    }
    (global, dependent)
}

fn is_exact_successor(var: SymId, expr: &ProofExpr) -> bool {
    let ProofExpr::Binary {
        op: BinOp::Add,
        lhs,
        rhs,
    } = expr
    else {
        return false;
    };
    let v = ProofExpr::Var(var);
    let one = ProofExpr::Val(ProofVal::Int(Int::one()));
    (*lhs.as_ref() == v && *rhs.as_ref() == one) || (*rhs.as_ref() == v && *lhs.as_ref() == one)
}

pub(super) fn negate_cond(cond: &ProofExpr) -> ProofExpr {
    match cond {
        ProofExpr::Binary { op, lhs, rhs } => {
            let flipped = match op {
                BinOp::Le => Some(BinOp::Gt),
                BinOp::Lt => Some(BinOp::Ge),
                BinOp::Ge => Some(BinOp::Lt),
                BinOp::Gt => Some(BinOp::Le),
                BinOp::Eq => Some(BinOp::Ne),
                BinOp::Ne => Some(BinOp::Eq),
                _ => None,
            };
            if let Some(fop) = flipped {
                ProofExpr::binary(fop, (**lhs).clone(), (**rhs).clone())
            } else {
                ProofExpr::unary(UnOp::Not, cond.clone())
            }
        }
        ProofExpr::Unary { op: UnOp::Not, arg } => (**arg).clone(),
        other => ProofExpr::unary(UnOp::Not, other.clone()),
    }
}

fn proves_all(
    binders: &[ObligationBinder],
    assumptions: &[ProofExpr],
    targets: &[ProofExpr],
    config: &DischargeConfig,
) -> bool {
    targets.iter().all(|t| {
        matches!(
            run_rung2(binders, assumptions, t, config),
            RungOutcome::Proved { .. }
        )
    })
}

struct IndCtx<'a> {
    binders: &'a [ObligationBinder],
    premises: &'a [ProofExpr],
    goal: &'a ProofExpr,
    config: &'a DischargeConfig,
}

struct IndSubgoals {
    base_binders: Vec<ObligationBinder>,
    base_premises: Vec<ProofExpr>,
    base_goal: ProofExpr,
    step_binders: Vec<ObligationBinder>,
    step_premises: Vec<ProofExpr>,
    step_goal: ProofExpr,
}

fn widen_var_to_int(binders: &[ObligationBinder], var: SymId) -> Vec<ObligationBinder> {
    binders
        .iter()
        .map(|b| {
            if b.var == var && matches!(b.domain, BinderDomain::IntRange { .. }) {
                let mut widened = b.clone();
                widened.domain = BinderDomain::Int;
                return widened;
            }
            b.clone()
        })
        .collect()
}

fn widen_int_range_lo(
    binders: &[ObligationBinder],
    var: SymId,
    target_lo: &Int,
) -> Vec<ObligationBinder> {
    binders
        .iter()
        .map(|b| {
            if b.var == var
                && let BinderDomain::IntRange { lo, hi } = &b.domain
                && target_lo < lo
            {
                let mut widened = b.clone();
                widened.domain = BinderDomain::IntRange {
                    lo: target_lo.clone(),
                    hi: hi.clone(),
                };
                return widened;
            }
            b.clone()
        })
        .collect()
}

fn build_validated_induction_subgoals(
    ctx: &IndCtx<'_>,
    hint: &InductionHint,
) -> Option<IndSubgoals> {
    match hint {
        InductionHint::Structural {
            var,
            base_val,
            step_expr,
        } => build_structural_subgoals(ctx, *var, base_val, step_expr),
        InductionHint::ParkFixpoint {
            state_var,
            reach,
            bottom,
            step_expr,
        } => build_reach_subgoals(ctx, *state_var, *reach, bottom, step_expr, None),
        InductionHint::HoareLoop {
            state_var,
            reach,
            init,
            guard,
            step_expr,
            is_until,
        } => {
            // `while` is pre-tested (`(p && guard) => p(step)`); `until` is post-tested
            // (`design/03-04 §4.3`, `design/04-06 §2.3`), so the first step runs before
            // `guard` is checked and must preserve `p` unconditionally (`p => p(step)`).
            let step_guard = (!*is_until).then(|| guard.clone());
            build_reach_subgoals(ctx, *state_var, *reach, init, step_expr, step_guard)
        }
        InductionHint::Functional {
            var,
            base_cond,
            rec_arg,
        } => build_functional_subgoals(ctx, *var, base_cond, rec_arg),
    }
}

fn is_int_binder(binders: &[ObligationBinder], var: SymId) -> bool {
    binders.iter().any(|b| {
        b.var == var && matches!(b.domain, BinderDomain::Int | BinderDomain::IntRange { .. })
    })
}

fn build_structural_subgoals(
    ctx: &IndCtx<'_>,
    var: SymId,
    base_val: &ProofVal,
    step_expr: &ProofExpr,
) -> Option<IndSubgoals> {
    let ProofVal::Int(b0) = base_val else {
        return None;
    };
    if !is_int_binder(ctx.binders, var) || !is_exact_successor(var, step_expr) {
        return None;
    }
    let lower_expr = ProofExpr::binary(
        BinOp::Ge,
        ProofExpr::Var(var),
        ProofExpr::Val(ProofVal::Int(b0.clone())),
    );
    let domain_ok = ctx.binders.iter().any(|b| {
        b.var == var && matches!(&b.domain, BinderDomain::IntRange { lo, .. } if lo >= b0)
    }) || matches!(
        run_rung2(ctx.binders, ctx.premises, &lower_expr, ctx.config),
        RungOutcome::Proved { .. }
    );
    if !domain_ok {
        return None;
    }
    let step_binders = widen_int_range_lo(ctx.binders, var, b0);
    let (global, dep) = split_premises(ctx.premises, var);
    let sb = single_subst(var, ProofExpr::Val(base_val.clone()));
    let ss = single_subst(var, step_expr.clone());
    let mut sp = global;
    sp.push(lower_expr);
    for p in &dep {
        sp.push(subst_expr(p, &ss));
    }
    let ih = if dep.is_empty() || proves_all(&step_binders, &sp, &dep, ctx.config) {
        ctx.goal.clone()
    } else {
        combine_premises_goal(&dep, ctx.goal)
    };
    sp.push(ih);
    Some(IndSubgoals {
        base_binders: ctx.binders.to_vec(),
        base_premises: ctx.premises.iter().map(|p| subst_expr(p, &sb)).collect(),
        base_goal: subst_expr(ctx.goal, &sb),
        step_binders,
        step_premises: sp,
        step_goal: subst_expr(ctx.goal, &ss),
    })
}

fn build_reach_subgoals(
    ctx: &IndCtx<'_>,
    state_var: SymId,
    reach: SymId,
    init: &ProofExpr,
    step_expr: &ProofExpr,
    step_guard: Option<ProofExpr>,
) -> Option<IndSubgoals> {
    let reach_prem = ProofExpr::Call {
        func: reach,
        args: vec![ProofExpr::Var(state_var)],
    };
    if !ctx.premises.contains(&reach_prem) || collect_vars(init).contains(&state_var) {
        return None;
    }
    let (global, dep) = split_premises(ctx.premises, state_var);
    let other_dep: Vec<ProofExpr> = dep
        .into_iter()
        .filter_map(|p| (p != reach_prem).then_some(p))
        .collect();
    let sb = single_subst(state_var, init.clone());
    let ss = single_subst(state_var, step_expr.clone());
    let mut sp = global;
    sp.push(reach_prem);
    if let Some(g) = step_guard {
        sp.push(g);
    }
    for p in &other_dep {
        sp.push(subst_expr(p, &ss));
    }
    let step_binders = widen_var_to_int(ctx.binders, state_var);
    let ih = if other_dep.is_empty() || proves_all(&step_binders, &sp, &other_dep, ctx.config) {
        ctx.goal.clone()
    } else {
        combine_premises_goal(&other_dep, ctx.goal)
    };
    sp.push(ih);
    Some(IndSubgoals {
        base_binders: ctx.binders.to_vec(),
        base_premises: ctx.premises.iter().map(|p| subst_expr(p, &sb)).collect(),
        base_goal: subst_expr(ctx.goal, &sb),
        step_binders,
        step_premises: sp,
        step_goal: subst_expr(ctx.goal, &ss),
    })
}

fn build_functional_subgoals(
    ctx: &IndCtx<'_>,
    var: SymId,
    base_cond: &ProofExpr,
    rec_arg: &ProofExpr,
) -> Option<IndSubgoals> {
    if !is_int_binder(ctx.binders, var) || !collect_vars(base_cond).contains(&var) {
        return None;
    }
    let lb = extract_lower_bound_from_base(var, base_cond)?;
    let wf_binders = widen_var_to_int(ctx.binders, var);
    let not_base = negate_cond(base_cond);
    let strict_dec = ProofExpr::binary(BinOp::Lt, rec_arg.clone(), ProofExpr::Var(var));
    let mut wf_assump = ctx.premises.to_vec();
    wf_assump.push(not_base.clone());
    if !matches!(
        run_rung2(&wf_binders, &wf_assump, &strict_dec, ctx.config),
        RungOutcome::Proved { .. }
    ) {
        return None;
    }
    let ge_lb = ProofExpr::binary(
        BinOp::Ge,
        ProofExpr::Var(var),
        ProofExpr::Val(ProofVal::Int(lb)),
    );
    if !matches!(
        run_rung2(&wf_binders, &wf_assump, &ge_lb, ctx.config),
        RungOutcome::Proved { .. }
    ) {
        return None;
    }
    let (global, dep) = split_premises(ctx.premises, var);
    let mut bp = ctx.premises.to_vec();
    bp.push(base_cond.clone());
    let sr = single_subst(var, rec_arg.clone());
    let dep_rec: Vec<ProofExpr> = dep.iter().map(|p| subst_expr(p, &sr)).collect();
    let mut sp = global;
    sp.extend(dep.iter().cloned());
    sp.push(not_base);
    let ih = if dep_rec.is_empty() || proves_all(&wf_binders, &sp, &dep_rec, ctx.config) {
        subst_expr(ctx.goal, &sr)
    } else {
        subst_expr(&combine_premises_goal(&dep, ctx.goal), &sr)
    };
    sp.push(ih);
    Some(IndSubgoals {
        base_binders: wf_binders.clone(),
        base_premises: bp,
        base_goal: ctx.goal.clone(),
        step_binders: wf_binders,
        step_premises: sp,
        step_goal: ctx.goal.clone(),
    })
}

fn extract_lower_bound_from_base(var: SymId, base_cond: &ProofExpr) -> Option<Int> {
    let ProofExpr::Binary { op, lhs, rhs } = base_cond else {
        return None;
    };
    match (op, lhs.as_ref(), rhs.as_ref()) {
        (BinOp::Le | BinOp::Lt, ProofExpr::Var(v), ProofExpr::Val(ProofVal::Int(c)))
            if *v == var =>
        {
            Some(c.clone())
        }
        (BinOp::Ge | BinOp::Gt, ProofExpr::Val(ProofVal::Int(c)), ProofExpr::Var(v))
            if *v == var =>
        {
            Some(c.clone())
        }
        _ => None,
    }
}

pub(super) fn discharge_subgoal(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    rewrite_laws: &[RewriteLawSpec],
    config: &DischargeConfig,
) -> RungOutcome {
    let mut vars = collect_vars(goal);
    for p in premises {
        vars.extend(collect_vars(p));
    }
    let mut sub_binders = Vec::new();
    for b in binders {
        if vars.contains(&b.var) {
            sub_binders.push(b.clone());
        }
    }
    match run_rung1(&sub_binders, premises, goal, false, config) {
        RungOutcome::Open => {}
        done => return done,
    }
    match run_rung2(&sub_binders, premises, goal, config) {
        RungOutcome::Open => {}
        done => return done,
    }
    run_rung3(&sub_binders, premises, goal, rewrite_laws, config)
}

pub(super) fn rung_cert(tag: &str, a: &ProofExpr, b: &ProofExpr) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.");
    h.write_str(tag);
    h.write_digest(expr_digest(a));
    h.write_digest(expr_digest(b));
    h.finish()
}
