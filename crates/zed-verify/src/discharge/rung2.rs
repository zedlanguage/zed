//! Rung 2: Sequential equality & CRT residue premise substitution, falling-factorial
//! Stirling congruence test, sparse polynomial & bilinear premise layer, and
//! structural refusal at anti-blowup `W` / Hilbert's 10th boundaries (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::eval::eval_ground;
use crate::discharge::expr_util::{
    RungOutcome, default_domain_val, eval_implication, val_in_domain,
};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung2_norm::{
    ResidueInfo, apply_equality_premises, apply_residue_premises, is_factor_preserved_eq,
    predict_expansion_work, rung2_norm_cert, try_bool_anf, try_lattice_normal_form,
};
use crate::discharge::rung2_poly::{
    check_bilinear_discharge, cmp_to_nonneg, collect_nonneg_premises, is_const_nonneg,
    normalize_poly, poly_sub,
};
use crate::discharge::stirling::{StirlingCongruenceResult, decide_stirling_congruence};
use crate::discharge::types::{
    BinderDomain, CounterexampleWitness, DischargeConfig, ObligationBinder, RefusalClass, RungId,
    StructuralRefusal,
};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal};

struct Rung2Ctx<'a> {
    binders: &'a [ObligationBinder],
    orig_premises: &'a [ProofExpr],
    orig_goal: &'a ProofExpr,
    eff_premises: &'a [ProofExpr],
    eff_goal: &'a ProofExpr,
    eq_steps: &'a [(SymId, ProofExpr)],
    residues: &'a FastHashMap<SymId, ResidueInfo>,
    config: &'a DischargeConfig,
}

/// Executes Rung 2 deterministically under work ceiling `config.expansion_work_bound`.
pub(super) fn run_rung2(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    config: &DischargeConfig,
) -> RungOutcome {
    let (all_premises, inner_goal) = peel_goal_implications(premises, goal);
    if is_trivial_tautology(&all_premises, &inner_goal) {
        return proved_r2("tautology", &all_premises, &inner_goal);
    }
    if let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = &inner_goal
        && is_factor_preserved_eq(lhs, rhs, config.op_syms)
    {
        return proved_r2("factor_preserved", &all_premises, &inner_goal);
    }

    // Stage 1: sequential acyclic equality substitution BEFORE any residue reparameterization.
    let (eq_premises, eq_goal, eq_steps) = apply_equality_premises(&all_premises, &inner_goal);
    // Stage 2: CRT-combined residue substitution strictly after equalities are eliminated.
    let (eff_premises, eff_goal, residues, vacuous) =
        apply_residue_premises(binders, &eq_premises, &eq_goal);
    if vacuous {
        return proved_r2("vacuous_residue_premise", &all_premises, &inner_goal);
    }

    let predicted = predict_expansion_work(&eff_goal, config.op_syms);
    if predicted > config.expansion_work_bound {
        return RungOutcome::Refused(StructuralRefusal {
            rung: RungId::Rung2,
            class: RefusalClass::ExpansionWorkExceeded {
                predicted_work: predicted,
                limit: config.expansion_work_bound,
            },
            detail: format!(
                "predicted polynomial expansion work {predicted} exceeds deterministic bound W={}",
                config.expansion_work_bound
            ),
        });
    }

    let ctx = Rung2Ctx {
        binders,
        orig_premises: &all_premises,
        orig_goal: &inner_goal,
        eff_premises: &eff_premises,
        eff_goal: &eff_goal,
        eq_steps: &eq_steps,
        residues: &residues,
        config,
    };
    dispatch_rung2_deciders(&ctx)
}

fn dispatch_rung2_deciders(ctx: &Rung2Ctx<'_>) -> RungOutcome {
    if let Some(out) = try_stirling_congruence(ctx) {
        return out;
    }
    if let Some(out) = try_poly_and_bilinear(ctx) {
        return out;
    }
    if let Some(out) = try_bool_anf(ctx.binders, ctx.orig_premises, ctx.orig_goal) {
        return match out {
            RungOutcome::Refuted(ce) => {
                if let Some(valid) = validate_refutation(ctx, &ce.bindings, false) {
                    RungOutcome::Refuted(CounterexampleWitness {
                        bindings: valid,
                        ..ce
                    })
                } else {
                    RungOutcome::Open
                }
            }
            other => other,
        };
    }
    if let Some(out) = try_lattice_normal_form(ctx.eff_goal, ctx.config.op_syms) {
        return out;
    }
    if contains_nonlinear_poly(ctx.eff_goal) {
        if let Some(ce) = probe_sample_refutation(ctx) {
            return RungOutcome::Refuted(ce);
        }
        return RungOutcome::Refused(StructuralRefusal {
            rung: RungId::Rung2,
            class: RefusalClass::NonlinearDiophantine,
            detail: "nonlinear Diophantine goal exceeds tractable polynomial core".to_owned(),
        });
    }
    RungOutcome::Open
}

fn proved_r2(tag: &str, premises: &[ProofExpr], goal: &ProofExpr) -> RungOutcome {
    RungOutcome::Proved {
        grade: ObligationGrade::Proved {
            cert_digest: rung2_norm_cert(tag, premises, goal),
        },
        witness: None,
    }
}

fn peel_goal_implications(premises: &[ProofExpr], goal: &ProofExpr) -> (Vec<ProofExpr>, ProofExpr) {
    let mut raw = premises.to_vec();
    let mut cur = goal;
    while let ProofExpr::Binary {
        op: BinOp::Implies,
        lhs,
        rhs,
    } = cur
    {
        raw.push((**lhs).clone());
        cur = rhs;
    }
    let mut flat = Vec::with_capacity(raw.len());
    let mut stack: Vec<ProofExpr> = raw.into_iter().rev().collect();
    while let Some(p) = stack.pop() {
        match &p {
            ProofExpr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                stack.push((**rhs).clone());
                stack.push((**lhs).clone());
            }
            _ => flat.push(p),
        }
    }
    (flat, cur.clone())
}

fn is_trivial_tautology(premises: &[ProofExpr], goal: &ProofExpr) -> bool {
    if matches!(goal, ProofExpr::Val(ProofVal::Bool(true))) {
        return true;
    }
    if premises
        .iter()
        .any(|p| matches!(p, ProofExpr::Val(ProofVal::Bool(false))) || p == goal)
    {
        return true;
    }
    matches!(
        goal,
        ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } if lhs == rhs
    )
}

fn is_int_like(dom: &BinderDomain) -> bool {
    matches!(dom, BinderDomain::Int | BinderDomain::IntRange { .. })
}

fn try_stirling_congruence(ctx: &Rung2Ctx<'_>) -> Option<RungOutcome> {
    let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = ctx.eff_goal
    else {
        return None;
    };
    let ProofExpr::Binary {
        op: BinOp::ModEuclid,
        lhs: poly_expr,
        rhs: mod_expr,
    } = lhs.as_ref()
    else {
        return None;
    };
    let (ProofExpr::Val(ProofVal::Int(m)), ProofExpr::Val(ProofVal::Int(c))) =
        (mod_expr.as_ref(), rhs.as_ref())
    else {
        return None;
    };
    let bound = ctx.config.expansion_work_bound;
    let poly = normalize_poly(poly_expr, bound)?;
    let var_syms: Vec<SymId> = ctx
        .binders
        .iter()
        .filter_map(|b| is_int_like(&b.domain).then_some(b.var))
        .collect();
    match decide_stirling_congruence(&poly, m, c, &var_syms, bound) {
        StirlingCongruenceResult::Proved => {
            Some(proved_r2("stirling_congruence", &[], ctx.eff_goal))
        }
        StirlingCongruenceResult::Refuted { witness } => {
            let raw: Vec<(SymId, ProofVal)> = witness
                .into_iter()
                .map(|(sym, q)| (sym, ProofVal::Int(q)))
                .collect();
            let valid = validate_refutation(ctx, &raw, true)?;
            Some(RungOutcome::Refuted(CounterexampleWitness {
                rung: RungId::Rung2,
                bindings: valid,
                shrink_steps: 0,
                detail: "falling-factorial Stirling residue test found counterexample in 0..=kappa"
                    .to_owned(),
            }))
        }
        StirlingCongruenceResult::ExceedsBound => None,
    }
}

fn try_poly_and_bilinear(ctx: &Rung2Ctx<'_>) -> Option<RungOutcome> {
    let ProofExpr::Binary { op, lhs, rhs } = ctx.eff_goal else {
        return None;
    };
    let bound = ctx.config.expansion_work_bound;
    let pl = normalize_poly(lhs, bound)?;
    let pr = normalize_poly(rhs, bound)?;
    match op {
        BinOp::Eq => {
            let diff = poly_sub(&pl, &pr, bound)?;
            if diff.is_empty() {
                return Some(proved_r2("sparse_poly_eq", ctx.eff_premises, ctx.eff_goal));
            }
            if diff.len() == 1 && diff.contains_key(&Vec::new()) {
                let raw: Vec<(SymId, ProofVal)> = ctx
                    .binders
                    .iter()
                    .filter_map(|b| {
                        if is_int_like(&b.domain) {
                            Some((b.var, ProofVal::Int(Int::zero())))
                        } else {
                            None
                        }
                    })
                    .collect();
                let valid = validate_refutation(ctx, &raw, true)?;
                return Some(RungOutcome::Refuted(CounterexampleWitness {
                    rung: RungId::Rung2,
                    bindings: valid,
                    shrink_steps: 0,
                    detail: "polynomial equality reduces to nonzero constant".to_owned(),
                }));
            }
            None
        }
        BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt => {
            let goal_nonneg = cmp_to_nonneg(*op, &pl, &pr, bound)?;
            if is_const_nonneg(&goal_nonneg) {
                return Some(proved_r2("poly_const_ineq", ctx.eff_premises, ctx.eff_goal));
            }
            let nonneg_prems = match collect_nonneg_premises(ctx.eff_premises, bound) {
                Ok(p) => p,
                Err(predicted_work) => {
                    return Some(RungOutcome::Refused(StructuralRefusal {
                        rung: RungId::Rung2,
                        class: RefusalClass::ExpansionWorkExceeded {
                            predicted_work,
                            limit: bound,
                        },
                        detail: "pairwise premise sums exceed expansion work bound W".to_owned(),
                    }));
                }
            };
            if check_bilinear_discharge(&nonneg_prems, &goal_nonneg, bound) {
                return Some(proved_r2(
                    "bilinear_premise",
                    ctx.eff_premises,
                    ctx.eff_goal,
                ));
            }
            None
        }
        _ => None,
    }
}

fn validate_refutation(
    ctx: &Rung2Ctx<'_>,
    raw_bindings: &[(SymId, ProofVal)],
    from_substituted: bool,
) -> Option<Vec<(SymId, ProofVal)>> {
    let mut env: FastHashMap<SymId, ProofVal> = FastHashMap::default();
    for (sym, val) in raw_bindings {
        let mapped = if from_substituted
            && let (ProofVal::Int(q), Some((rm, rr))) = (val, ctx.residues.get(sym))
        {
            ProofVal::Int(rm.mul(q).add(rr))
        } else {
            val.clone()
        };
        env.insert(*sym, mapped);
    }
    let eq_vars: FastHashSet<SymId> = if from_substituted {
        ctx.eq_steps.iter().map(|(s, _)| *s).collect()
    } else {
        FastHashSet::default()
    };
    for b in ctx.binders {
        if !env.contains_key(&b.var) && !eq_vars.contains(&b.var) {
            env.insert(b.var, default_domain_val(&b.domain)?);
        }
    }
    if from_substituted {
        for (sym, rhs) in ctx.eq_steps.iter().rev() {
            let val = eval_ground(rhs, &env).ok()?;
            env.insert(*sym, val);
        }
    }
    let mut out = Vec::with_capacity(ctx.binders.len());
    for b in ctx.binders {
        let v = env.get(&b.var)?;
        if !val_in_domain(v, &b.domain) {
            return None;
        }
        out.push((b.var, v.clone()));
    }
    matches!(
        eval_implication(ctx.orig_premises, ctx.orig_goal, &env),
        Ok(false)
    )
    .then_some(out)
}

/// Strictly `O(|expr|)` single-pass post-order check for nonlinear products
/// (`lhs * rhs` where both subtrees reference free variables).
fn contains_nonlinear_poly(root: &ProofExpr) -> bool {
    enum Step<'a> {
        Enter(&'a ProofExpr, bool),
        Bind(SymId),
        Unbind(SymId),
        Combine(usize, bool),
    }
    let mut bound: FastHashMap<SymId, u32> = FastHashMap::default();
    let mut stack = vec![Step::Enter(root, true)];
    let mut has_var: Vec<bool> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Bind(sym) => *bound.entry(sym).or_insert(0) += 1,
            Step::Unbind(sym) => {
                if let Some(c) = bound.get_mut(&sym) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&sym);
                    }
                }
            }
            Step::Combine(n, check_mul) => {
                if check_mul && let (Some(r), Some(l)) = (has_var.pop(), has_var.pop()) {
                    if l && r {
                        return true;
                    }
                    has_var.push(l || r);
                } else {
                    let mut any = false;
                    for _ in 0..n {
                        any |= has_var.pop().unwrap_or(false);
                    }
                    has_var.push(any);
                }
            }
            Step::Enter(node, active) => match node {
                ProofExpr::Val(_) => has_var.push(false),
                ProofExpr::Var(s) => has_var.push(!bound.contains_key(s)),
                ProofExpr::Unary { arg, .. } => {
                    stack.push(Step::Combine(1, false));
                    stack.push(Step::Enter(arg, active));
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    stack.push(Step::Combine(2, active && *op == BinOp::Mul));
                    stack.push(Step::Enter(rhs, active));
                    stack.push(Step::Enter(lhs, active));
                }
                ProofExpr::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    stack.push(Step::Combine(3, false));
                    stack.push(Step::Enter(else_branch, active));
                    stack.push(Step::Enter(then_branch, active));
                    stack.push(Step::Enter(cond, active));
                }
                ProofExpr::Tuple(es) | ProofExpr::Call { args: es, .. } => {
                    stack.push(Step::Combine(es.len(), false));
                    for e in es.iter().rev() {
                        stack.push(Step::Enter(e, false));
                    }
                }
                ProofExpr::Let { name, value, body } => {
                    stack.push(Step::Combine(2, false));
                    stack.push(Step::Unbind(*name));
                    stack.push(Step::Enter(body, false));
                    stack.push(Step::Bind(*name));
                    stack.push(Step::Enter(value, false));
                }
            },
        }
    }
    false
}

fn probe_sample_refutation(ctx: &Rung2Ctx<'_>) -> Option<CounterexampleWitness> {
    if ctx.binders.is_empty()
        || !ctx
            .binders
            .iter()
            .all(|b| matches!(b.domain, BinderDomain::Int))
    {
        return None;
    }
    for sample in [0i64, 1, -1, 2, -2, 3, 5] {
        let raw: Vec<(SymId, ProofVal)> = ctx
            .binders
            .iter()
            .enumerate()
            .map(|(i, b)| (b.var, ProofVal::Int(Int::from(sample + (i as i64)))))
            .collect();
        if let Some(valid) = validate_refutation(ctx, &raw, false) {
            return Some(CounterexampleWitness {
                rung: RungId::Rung2,
                bindings: valid,
                shrink_steps: 0,
                detail: "deterministic sample point refuted nonlinear goal".to_owned(),
            });
        }
    }
    None
}
