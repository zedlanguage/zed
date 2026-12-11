//! Rung 1: Exhaustive finite-domain evaluation, parametric naturality index
//! instances, and mixed finite+infinite partial evaluation (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::{Domain, FastHashMap, Hasher};

use crate::discharge::expr_util::{
    RungOutcome, eval_implication, materialize_finite_domain, subst_expr,
};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung2::run_rung2;
use crate::discharge::types::{
    BinderDomain, CounterexampleWitness, DischargeConfig, ObligationBinder, RungId,
};
use crate::discharge::verdict::compute_obligation_digest;
use crate::proof_kernel::{EvalBinding, EvalDomain, ProofExpr, ProofTerm, ProofVal, expr_digest};

/// Executes Rung 1 in strict spec order:
/// 1. Ground evaluation when zero binders exist.
/// 2. Parametric naturality index-instance check (requires `parametric_naturality_safe`).
/// 3. Exhaustive finite listed domain enumeration up to `config.max_eval_points`.
/// 4. Mixed finite + infinite binder enumeration forwarding residuals to Rung 2.
pub(super) fn run_rung1(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    parametric_naturality_safe: bool,
    config: &DischargeConfig,
) -> RungOutcome {
    if binders.is_empty() {
        return eval_ground_only(premises, goal);
    }

    let has_parametric = binders.iter().any(|b| b.domain.contains_parametric());
    if has_parametric && !parametric_naturality_safe {
        return RungOutcome::Open;
    }

    if binders.iter().any(|b| b.domain.is_empty_domain()) {
        return RungOutcome::Proved {
            grade: ObligationGrade::CheckedExhaustive {
                domain_digest: compute_obligation_digest(binders, premises, goal),
                checked_points: 0,
            },
            witness: None,
        };
    }

    let mut finite_binders = Vec::new();
    let mut infinite_binders = Vec::new();
    for b in binders {
        if b.domain.is_unbounded() {
            infinite_binders.push(b.clone());
        } else {
            finite_binders.push(b.clone());
        }
    }
    if finite_binders.is_empty() {
        return RungOutcome::Open;
    }

    let mut total_points: u64 = 1;
    for b in &finite_binders {
        let Some(card) = b.domain.finite_cardinality() else {
            return RungOutcome::Open;
        };
        let Some(next) = total_points.checked_mul(card) else {
            return RungOutcome::Open;
        };
        total_points = next;
        if total_points > config.max_eval_points {
            return RungOutcome::Open;
        }
    }

    let mut next_param_idx = 0i64;
    let mut domains: Vec<Vec<ProofVal>> = Vec::with_capacity(finite_binders.len());
    for b in &finite_binders {
        let Some(vals) =
            materialize_finite_domain(&b.domain, config.max_eval_points, &mut next_param_idx)
        else {
            return RungOutcome::Open;
        };
        domains.push(vals);
    }

    if infinite_binders.is_empty() {
        enumerate_all_finite(&finite_binders, &domains, premises, goal)
    } else {
        enumerate_mixed_to_rung2(
            &finite_binders,
            &infinite_binders,
            &domains,
            premises,
            goal,
            config,
        )
    }
}

fn eval_ground_only(premises: &[ProofExpr], goal: &ProofExpr) -> RungOutcome {
    let empty = FastHashMap::default();
    match eval_implication(premises, goal, &empty) {
        Ok(true) => RungOutcome::Proved {
            grade: ObligationGrade::CheckedExhaustive {
                domain_digest: expr_digest(goal),
                checked_points: 1,
            },
            witness: Some(ProofTerm::Eval {
                domains: Vec::new(),
                max_points: 1,
            }),
        },
        Ok(false) => RungOutcome::Refuted(CounterexampleWitness {
            rung: RungId::Rung1,
            bindings: Vec::new(),
            shrink_steps: 0,
            detail: "ground proposition evaluated to false".to_owned(),
        }),
        Err(_) => RungOutcome::Open,
    }
}

fn enumerate_all_finite(
    binders: &[ObligationBinder],
    domains: &[Vec<ProofVal>],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> RungOutcome {
    let mut idx = vec![0usize; binders.len()];
    let mut env = FastHashMap::default();
    let mut checked = 0u64;

    loop {
        env.clear();
        for (i, b) in binders.iter().enumerate() {
            env.insert(b.var, domains[i][idx[i]].clone());
        }
        match eval_implication(premises, goal, &env) {
            Ok(true) => checked += 1,
            Ok(false) => {
                let bindings = binders
                    .iter()
                    .enumerate()
                    .map(|(i, b)| (b.var, domains[i][idx[i]].clone()))
                    .collect();
                return RungOutcome::Refuted(CounterexampleWitness {
                    rung: RungId::Rung1,
                    bindings,
                    shrink_steps: 0,
                    detail: "exhaustive evaluation falsified proposition".to_owned(),
                });
            }
            Err(_) => return RungOutcome::Open,
        }
        if !advance_odometer(&mut idx, domains) {
            break;
        }
    }

    let witness = build_eval_witness(binders, checked);
    let domain_digest = compute_obligation_digest(binders, premises, goal);
    RungOutcome::Proved {
        grade: ObligationGrade::CheckedExhaustive {
            domain_digest,
            checked_points: checked,
        },
        witness,
    }
}

fn enumerate_mixed_to_rung2(
    finite_binders: &[ObligationBinder],
    infinite_binders: &[ObligationBinder],
    domains: &[Vec<ProofVal>],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    config: &DischargeConfig,
) -> RungOutcome {
    let mut idx = vec![0usize; finite_binders.len()];
    let mut subst = FastHashMap::default();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.rung1_mixed.v1");

    loop {
        subst.clear();
        for (i, b) in finite_binders.iter().enumerate() {
            subst.insert(b.var, ProofExpr::Val(domains[i][idx[i]].clone()));
        }
        let sub_premises: Vec<ProofExpr> = premises.iter().map(|p| subst_expr(p, &subst)).collect();
        let sub_goal = subst_expr(goal, &subst);
        match run_rung2(infinite_binders, &sub_premises, &sub_goal, config) {
            RungOutcome::Proved { grade, .. } => h.write_str(grade.label()),
            RungOutcome::Refuted(mut ce) => {
                for (i, b) in finite_binders.iter().enumerate() {
                    ce.bindings.push((b.var, domains[i][idx[i]].clone()));
                }
                return RungOutcome::Refuted(ce);
            }
            other => return other,
        }
        if !advance_odometer(&mut idx, domains) {
            break;
        }
    }

    RungOutcome::Proved {
        grade: ObligationGrade::Proved {
            cert_digest: h.finish(),
        },
        witness: None,
    }
}

pub(super) fn advance_odometer(idx: &mut [usize], domains: &[Vec<ProofVal>]) -> bool {
    let mut pos = idx.len();
    while pos > 0 {
        pos -= 1;
        idx[pos] += 1;
        if idx[pos] < domains[pos].len() {
            return true;
        }
        idx[pos] = 0;
    }
    false
}

fn build_eval_witness(binders: &[ObligationBinder], checked: u64) -> Option<ProofTerm> {
    let mut domains = Vec::with_capacity(binders.len());
    for b in binders {
        let dom = match &b.domain {
            BinderDomain::Bool => EvalDomain::Bool,
            BinderDomain::IntRange { lo, hi } => EvalDomain::IntRange {
                lo: lo.clone(),
                hi: hi.clone(),
            },
            BinderDomain::FiniteVals(vs) => EvalDomain::FiniteVals(vs.clone()),
            BinderDomain::FiniteAtoms(atoms) => {
                EvalDomain::FiniteVals(atoms.iter().map(|&a| ProofVal::Atom(a)).collect())
            }
            _ => return None,
        };
        domains.push(EvalBinding {
            var: b.var,
            domain: dom,
        });
    }
    Some(ProofTerm::Eval {
        domains,
        max_points: u32::try_from(checked.max(1)).unwrap_or(u32::MAX),
    })
}
