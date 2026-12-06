//! Rung 6 (explicit-bound bounded model checking), Rung 7 (BLAKE3-seeded
//! deterministic property testing with domain-constrained halving shrinker),
//! Rung 8 (mandatory `ProofKernel` validation), and Rung 9 (orthogonal waivers)
//! (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_num::Int;

use crate::Grade;
use crate::discharge::expr_util::{
    RungOutcome, combine_premises_goal, eval_implication, materialize_finite_domain,
};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung1::advance_odometer;
use crate::discharge::rung7_shrink::shrink_assignment;
pub use crate::discharge::rung7_shrink::{shrink_collection_halving, shrink_int_halving};
use crate::discharge::types::{
    BinderDomain, CounterexampleWitness, DischargeConfig, ObligationBinder, RungId,
};
use crate::proof_kernel::{LawContext, ProofExpr, ProofKernel, ProofTerm, ProofVal};

/// Executes Rung 6: runs ONLY when every unbounded binder carries an explicit
/// source-written finite bound (`explicit_bmc_bound: Some((lo, hi))`).
pub(super) fn run_rung6(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    parametric_naturality_safe: bool,
    config: &DischargeConfig,
) -> RungOutcome {
    if !parametric_naturality_safe && binders.iter().any(|b| b.domain.contains_parametric()) {
        return RungOutcome::Open;
    }
    let Some(built) = build_bmc_domains(binders, config) else {
        return RungOutcome::Open;
    };

    let mut idx = vec![0usize; binders.len()];
    let mut env = FastHashMap::default();
    let mut checked = 0u64;
    loop {
        env.clear();
        for (i, b) in binders.iter().enumerate() {
            env.insert(b.var, built.domains[i][idx[i]].clone());
        }
        match eval_implication(premises, goal, &env) {
            Ok(true) => checked += 1,
            Ok(false) => {
                let bindings = binders
                    .iter()
                    .enumerate()
                    .map(|(i, b)| (b.var, built.domains[i][idx[i]].clone()))
                    .collect();
                return RungOutcome::Refuted(CounterexampleWitness {
                    rung: RungId::Rung6,
                    bindings,
                    shrink_steps: 0,
                    detail: "explicit-bound BMC discovered counterexample trace".to_owned(),
                });
            }
            Err(_) => return RungOutcome::Open,
        }
        if !advance_odometer(&mut idx, &built.domains) {
            break;
        }
    }

    RungOutcome::Proved {
        grade: ObligationGrade::Bounded {
            bound_digest: built.digest,
            checked_points: checked,
        },
        witness: None,
    }
}

struct BmcDomains {
    domains: Vec<Vec<ProofVal>>,
    digest: Digest,
}

fn build_bmc_domains(binders: &[ObligationBinder], config: &DischargeConfig) -> Option<BmcDomains> {
    if binders.is_empty() || !binders.iter().any(|b| b.explicit_bmc_bound.is_some()) {
        return None;
    }
    let mut domains: Vec<Vec<ProofVal>> = Vec::with_capacity(binders.len());
    let mut total_points: u64 = 1;
    let mut next_idx = 0i64;
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.rung6.bmc.v1");

    for b in binders {
        let eff_dom = if let Some((lo, hi)) = &b.explicit_bmc_bound {
            h.write_u32(b.var.raw());
            h.write_str(&lo.to_string());
            h.write_str(&hi.to_string());
            match &b.domain {
                BinderDomain::Int => BinderDomain::IntRange {
                    lo: lo.clone(),
                    hi: hi.clone(),
                },
                BinderDomain::IntRange { lo: d_lo, hi: d_hi } => {
                    let eff_lo = if lo > d_lo { lo.clone() } else { d_lo.clone() };
                    let eff_hi = if hi < d_hi { hi.clone() } else { d_hi.clone() };
                    BinderDomain::IntRange {
                        lo: eff_lo,
                        hi: eff_hi,
                    }
                }
                _ => return None,
            }
        } else if b.domain.is_unbounded() {
            return None;
        } else {
            b.domain.clone()
        };
        let card = eff_dom.finite_cardinality()?;
        total_points = total_points.checked_mul(card)?;
        if total_points > config.max_eval_points {
            return None;
        }
        let vals = materialize_finite_domain(&eff_dom, config.max_eval_points, &mut next_idx)?;
        if vals.is_empty() {
            return None;
        }
        domains.push(vals);
    }
    Some(BmcDomains {
        domains,
        digest: h.finish(),
    })
}

/// Executes Rung 7: deterministic BLAKE3-seeded property testing with
/// domain-constrained $O(n \log n)$ halving shrinking on any failing assignment.
pub(super) fn run_rung7(
    obligation_digest: Digest,
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    parametric_naturality_safe: bool,
    config: &DischargeConfig,
) -> RungOutcome {
    if binders.is_empty() || config.prop_test_cases == 0 {
        return RungOutcome::Open;
    }
    if !parametric_naturality_safe && binders.iter().any(|b| b.domain.contains_parametric()) {
        return RungOutcome::Open;
    }
    if binders.iter().any(|b| b.domain.is_empty_domain()) {
        return RungOutcome::Proved {
            grade: ObligationGrade::CheckedExhaustive {
                domain_digest: obligation_digest,
                checked_points: 0,
            },
            witness: None,
        };
    }

    let mut passed = 0u32;
    let mut env = FastHashMap::default();
    for case_idx in 0..config.prop_test_cases {
        env.clear();
        let mut assignment = Vec::with_capacity(binders.len());
        for (slot, b) in binders.iter().enumerate() {
            let Some(val) =
                sample_deterministic_val(obligation_digest, case_idx, slot as u32, &b.domain)
            else {
                return RungOutcome::Open;
            };
            env.insert(b.var, val.clone());
            assignment.push((b.var, val));
        }
        match eval_implication(premises, goal, &env) {
            Ok(true) => passed += 1,
            Ok(false) => {
                let (shrunk, shrink_steps) =
                    shrink_assignment(binders, &assignment, premises, goal);
                return RungOutcome::Refuted(CounterexampleWitness {
                    rung: RungId::Rung7,
                    bindings: shrunk,
                    shrink_steps,
                    detail: "BLAKE3-seeded property test falsified obligation".to_owned(),
                });
            }
            Err(_) => return RungOutcome::Open,
        }
    }

    let mut th = Hasher::new(Domain::Cert);
    th.write_str("zed.verify.discharge.rung7.proptest.v1");
    th.write_digest(obligation_digest);
    th.write_u32(passed);
    RungOutcome::Proved {
        grade: ObligationGrade::Obligated {
            test_id: th.finish(),
            case_count: passed,
        },
        witness: None,
    }
}

fn sample_deterministic_val(
    seed: Digest,
    case_idx: u32,
    root_slot: u32,
    root_dom: &BinderDomain,
) -> Option<ProofVal> {
    enum Step<'a> {
        Emit(&'a BinderDomain, u32),
        BuildTuple(usize),
    }
    let mut stack = vec![Step::Emit(root_dom, root_slot)];
    let mut out: Vec<ProofVal> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::BuildTuple(n) => {
                let start = out.len().saturating_sub(n);
                let elems = out.split_off(start);
                out.push(ProofVal::Tuple(elems));
            }
            Step::Emit(dom, slot) => {
                let bits = blake3_u64(seed, case_idx, slot);
                match dom {
                    BinderDomain::Bool => out.push(ProofVal::Bool((bits & 1) == 1)),
                    BinderDomain::FiniteAtoms(atoms) => {
                        out.push(ProofVal::Atom(
                            *atoms.get((bits as usize) % atoms.len().max(1))?,
                        ));
                    }
                    BinderDomain::FiniteVals(vals) => {
                        out.push(vals.get((bits as usize) % vals.len().max(1))?.clone());
                    }
                    BinderDomain::IntRange { lo, hi } => {
                        if hi < lo {
                            return None;
                        }
                        if let (Some(l), Some(h)) = (lo.to_i64(), hi.to_i64()) {
                            let span = (h as i128 - l as i128 + 1) as u128;
                            let off = (u128::from(bits) % span) as i128;
                            out.push(ProofVal::Int(Int::from((l as i128 + off) as i64)));
                        } else {
                            out.push(ProofVal::Int(lo.clone()));
                        }
                    }
                    BinderDomain::Int => {
                        let v = match case_idx {
                            0 => 0,
                            1 => 1,
                            2 => -1,
                            3 => 2,
                            4 => -2,
                            _ => {
                                let mag = (bits & 0x0fff) as i64;
                                if (bits >> 12) & 1 == 1 { -mag } else { mag }
                            }
                        };
                        out.push(ProofVal::Int(Int::from(v)));
                    }
                    BinderDomain::ParametricShape { arity, .. } => {
                        let elems = (0..*arity)
                            .map(|i| ProofVal::Int(Int::from((slot as i64) * 16 + (i as i64))))
                            .collect();
                        out.push(ProofVal::Tuple(elems));
                    }
                    BinderDomain::Tuple(elems) => {
                        stack.push(Step::BuildTuple(elems.len()));
                        for (i, d) in elems.iter().enumerate().rev() {
                            stack.push(Step::Emit(
                                d,
                                slot.wrapping_mul(31).wrapping_add(i as u32 + 1),
                            ));
                        }
                    }
                }
            }
        }
    }
    out.pop()
}

fn blake3_u64(seed: Digest, case_idx: u32, slot: u32) -> u64 {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.prng.v1");
    h.write_digest(seed);
    h.write_u32(case_idx);
    h.write_u32(slot);
    let d = h.finish();
    let b = d.as_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

/// Executes Rung 8: ALWAYS validates `proof` against `premises => goal` via
/// [`ProofKernel::verify`], even if an earlier rung already achieved proof grade!
pub(super) fn run_rung8(
    premises: &[ProofExpr],
    goal: &ProofExpr,
    proof: &ProofTerm,
    law_ctx: Option<&LawContext>,
) -> Result<(Grade, Digest), String> {
    let empty_ctx = LawContext::new();
    let ctx = law_ctx.unwrap_or(&empty_ctx);
    let full_goal = combine_premises_goal(premises, goal);
    let thm = ProofKernel::verify(ctx, &full_goal, proof).map_err(|e| e.to_string())?;
    Ok((thm.grade(), thm.digest()))
}
