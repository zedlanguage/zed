//! Factor-preserving equality, anti-blowup work prediction `W`, GF(2) ANF,
//! and lattice (`min`/`max` + `+`) normal-form helpers for Rung 2.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::expr_util::{RungOutcome, collect_vars, combine_premises_goal, subst_expr};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung2_poly::{expr_to_gf2_anf, normalize_poly, poly_add};
use crate::discharge::stirling::SparsePoly;
use crate::discharge::types::{
    BinderDomain, CounterexampleWitness, ObligationBinder, OperatorSyms, RungId,
};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, expr_digest};

/// Structurally compares canonical multiplicative & power factorizations without expanding.
pub(super) fn is_factor_preserved_eq(
    lhs: &ProofExpr,
    rhs: &ProofExpr,
    op_syms: OperatorSyms,
) -> bool {
    let (Some(lf), Some(rf)) = (
        collect_power_factors(lhs, op_syms.pow),
        collect_power_factors(rhs, op_syms.pow),
    ) else {
        return false;
    };
    lf == rf
}

fn collect_power_factors(
    root: &ProofExpr,
    pow_sym: Option<SymId>,
) -> Option<BTreeMap<Digest, u128>> {
    let mut factors: BTreeMap<Digest, u128> = BTreeMap::new();
    let mut stack = vec![(root, 1u128)];
    while let Some((node, mult)) = stack.pop() {
        match node {
            ProofExpr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => {
                stack.push((lhs, mult));
                stack.push((rhs, mult));
            }
            ProofExpr::Call { func, args } if Some(*func) == pow_sym && args.len() == 2 => {
                if let ProofExpr::Val(ProofVal::Int(exp)) = &args[1]
                    && let Some(e) = exp.to_i64().and_then(|v| u128::try_from(v).ok())
                    && e >= 1
                {
                    let next_m = mult.checked_mul(e)?;
                    stack.push((&args[0], next_m));
                    continue;
                }
                let slot = factors.entry(expr_digest(node)).or_insert(0);
                *slot = slot.checked_add(mult)?;
            }
            _ => {
                let slot = factors.entry(expr_digest(node)).or_insert(0);
                *slot = slot.checked_add(mult)?;
            }
        }
    }
    Some(factors)
}

/// Predicts polynomial expansion term count deterministically prior to expansion.
pub(super) fn predict_expansion_work(root: &ProofExpr, op_syms: OperatorSyms) -> u64 {
    enum Step<'a> {
        Visit(&'a ProofExpr),
        Add,
        Mul,
        PowConst(u64),
    }
    let mut stack = vec![Step::Visit(root)];
    let mut terms: Vec<u64> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                ProofExpr::Val(_) | ProofExpr::Var(_) => terms.push(1),
                ProofExpr::Unary { arg, .. } => stack.push(Step::Visit(arg)),
                ProofExpr::Binary { op, lhs, rhs } => {
                    stack.push(if *op == BinOp::Mul {
                        Step::Mul
                    } else {
                        Step::Add
                    });
                    stack.push(Step::Visit(rhs));
                    stack.push(Step::Visit(lhs));
                }
                ProofExpr::Call { func, args } if Some(*func) == op_syms.pow && args.len() == 2 => {
                    if let ProofExpr::Val(ProofVal::Int(exp)) = &args[1]
                        && let Some(e) = exp.to_i64().and_then(|v| u64::try_from(v).ok())
                    {
                        stack.push(Step::PowConst(e));
                        stack.push(Step::Visit(&args[0]));
                    } else {
                        terms.push(1);
                    }
                }
                _ => terms.push(1),
            },
            Step::Add => {
                let b = terms.pop().unwrap_or(1);
                let a = terms.pop().unwrap_or(1);
                terms.push(a.saturating_add(b));
            }
            Step::Mul => {
                let b = terms.pop().unwrap_or(1);
                let a = terms.pop().unwrap_or(1);
                terms.push(a.saturating_mul(b));
            }
            Step::PowConst(e) => {
                let base = terms.pop().unwrap_or(1);
                let est = if base <= 1 {
                    1
                } else {
                    base.saturating_pow(u32::try_from(e.min(64)).unwrap_or(64))
                };
                terms.push(est);
            }
        }
    }
    terms.pop().unwrap_or(1)
}

/// Decides boolean tautologies and refutations via exact GF(2) ANF.
pub(super) fn try_bool_anf(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> Option<RungOutcome> {
    if binders.is_empty()
        || binders.len() > 10
        || !binders
            .iter()
            .all(|b| matches!(b.domain, BinderDomain::Bool))
    {
        return None;
    }
    let vars: Vec<SymId> = binders.iter().map(|b| b.var).collect();
    let full = combine_premises_goal(premises, goal);
    let anf = expr_to_gf2_anf(&full, &vars)?;
    if anf.len() == 1 && anf.contains_key(&0u16) {
        return Some(RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: rung2_norm_cert("bool_gf2_anf", premises, goal),
            },
            witness: None,
        });
    }
    for mask in 0u16..(1u16 << vars.len()) {
        let mut parity = false;
        for &mon in anf.keys() {
            if (mask & mon) == mon {
                parity = !parity;
            }
        }
        if !parity {
            let bindings = vars
                .iter()
                .enumerate()
                .map(|(i, &s)| (s, ProofVal::Bool(((mask >> i) & 1) == 1)))
                .collect();
            return Some(RungOutcome::Refuted(CounterexampleWitness {
                rung: RungId::Rung2,
                bindings,
                shrink_steps: 0,
                detail: "GF(2) ANF normal form falsified boolean proposition".to_owned(),
            }));
        }
    }
    None
}

/// Decides canonical lattice normal forms for explicitly bound `min`/`max` + `+`.
pub(super) fn try_lattice_normal_form(
    goal: &ProofExpr,
    op_syms: OperatorSyms,
) -> Option<RungOutcome> {
    if op_syms.min.is_none() && op_syms.max.is_none() {
        return None;
    }
    let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = goal
    else {
        return None;
    };
    let (lk, lset) = lattice_terms(lhs, op_syms)?;
    let (rk, rset) = lattice_terms(rhs, op_syms)?;
    if lk == rk && lset == rset {
        return Some(RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: rung2_norm_cert("lattice_normal_form", &[], goal),
            },
            witness: None,
        });
    }
    None
}

fn lattice_terms(
    root: &ProofExpr,
    op_syms: OperatorSyms,
) -> Option<(SymId, BTreeMap<SparsePoly, ()>)> {
    let mut kind: Option<SymId> = None;
    let mut terms: BTreeMap<SparsePoly, ()> = BTreeMap::new();
    let mut stack = vec![(root, SparsePoly::new())];
    while let Some((node, shift)) = stack.pop() {
        match node {
            ProofExpr::Call { func, args }
                if (Some(*func) == op_syms.min || Some(*func) == op_syms.max)
                    && args.len() == 2 =>
            {
                if let Some(prev) = kind {
                    if prev != *func {
                        return None;
                    }
                } else {
                    kind = Some(*func);
                }
                stack.push((&args[0], shift.clone()));
                stack.push((&args[1], shift));
            }
            ProofExpr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => {
                if let Some(p) = normalize_poly(lhs, 1024) {
                    stack.push((rhs, poly_add(&shift, &p, 1024)?));
                } else {
                    let p = normalize_poly(rhs, 1024)?;
                    stack.push((lhs, poly_add(&shift, &p, 1024)?));
                }
            }
            _ => {
                let p = normalize_poly(node, 1024)?;
                terms.insert(poly_add(&shift, &p, 1024)?, ());
            }
        }
    }
    Some((kind?, terms))
}

pub(super) fn rung2_norm_cert(tag: &str, premises: &[ProofExpr], goal: &ProofExpr) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.rung2.v1");
    h.write_str(tag);
    h.write_u64(premises.len() as u64);
    for p in premises {
        h.write_digest(expr_digest(p));
    }
    h.write_digest(expr_digest(goal));
    h.finish()
}

/// Modulus and remainder pair `(m, r)` representing `x % m == r`.
pub(super) type ResidueInfo = (Int, Int);

/// Stage 1: sequential acyclic equality premise substitution.
pub(super) fn apply_equality_premises(
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (Vec<ProofExpr>, ProofExpr, Vec<(SymId, ProofExpr)>) {
    let mut cur_prems = premises.to_vec();
    let mut cur_goal = goal.clone();
    let mut eliminated: FastHashSet<SymId> = FastHashSet::default();
    let mut steps: Vec<(SymId, ProofExpr)> = Vec::new();
    let mut idx = 0usize;
    while idx < cur_prems.len() {
        if let ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = &cur_prems[idx]
            && let ProofExpr::Var(v) = lhs.as_ref()
            && !eliminated.contains(v)
            && !collect_vars(rhs).contains(v)
        {
            let var = *v;
            let repl = (**rhs).clone();
            eliminated.insert(var);
            steps.push((var, repl.clone()));
            let mut single = FastHashMap::default();
            single.insert(var, repl);
            cur_goal = subst_expr(&cur_goal, &single);
            for p in &mut cur_prems {
                *p = subst_expr(p, &single);
            }
        }
        idx += 1;
    }
    (cur_prems, cur_goal, steps)
}

/// Stage 2: CRT-combined Euclidean residue premise substitution.
pub(super) fn apply_residue_premises(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (
    Vec<ProofExpr>,
    ProofExpr,
    FastHashMap<SymId, ResidueInfo>,
    bool,
) {
    let mut residues: FastHashMap<SymId, ResidueInfo> = FastHashMap::default();
    let mut blocked: FastHashSet<SymId> = FastHashSet::default();
    for p in premises {
        if let ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = p
            && let ProofExpr::Binary {
                op: BinOp::ModEuclid,
                lhs: mod_lhs,
                rhs: mod_rhs,
            } = lhs.as_ref()
            && let (
                ProofExpr::Var(var),
                ProofExpr::Val(ProofVal::Int(m)),
                ProofExpr::Val(ProofVal::Int(r)),
            ) = (mod_lhs.as_ref(), mod_rhs.as_ref(), rhs.as_ref())
            && *m > Int::zero()
            && binders.iter().any(|b| {
                b.var == *var
                    && matches!(b.domain, BinderDomain::Int | BinderDomain::IntRange { .. })
            })
        {
            if *r < Int::zero() || r >= m {
                return (premises.to_vec(), goal.clone(), residues, true);
            }
            if blocked.contains(var) {
                continue;
            }
            if let Some((m1, r1)) = residues.get(var).cloned() {
                match combine_crt(&m1, &r1, m, r) {
                    CrtMerge::Contradiction => {
                        return (premises.to_vec(), goal.clone(), residues, true);
                    }
                    CrtMerge::Combined(lm, lr) => {
                        residues.insert(*var, (lm, lr));
                    }
                    CrtMerge::TooLarge => {
                        residues.remove(var);
                        blocked.insert(*var);
                    }
                }
            } else {
                residues.insert(*var, (m.clone(), r.clone()));
            }
        }
    }
    if residues.is_empty() {
        return (premises.to_vec(), goal.clone(), residues, false);
    }
    let mut subst = FastHashMap::default();
    for (&var, (m, r)) in &residues {
        let repl = ProofExpr::binary(
            BinOp::Add,
            ProofExpr::binary(
                BinOp::Mul,
                ProofExpr::Val(ProofVal::Int(m.clone())),
                ProofExpr::Var(var),
            ),
            ProofExpr::Val(ProofVal::Int(r.clone())),
        );
        subst.insert(var, repl);
    }
    let eff_goal = subst_expr(goal, &subst);
    let eff_prems = premises.iter().map(|p| subst_expr(p, &subst)).collect();
    (eff_prems, eff_goal, residues, false)
}

enum CrtMerge {
    Combined(Int, Int),
    Contradiction,
    TooLarge,
}

fn combine_crt(m1: &Int, r1: &Int, m2: &Int, r2: &Int) -> CrtMerge {
    let (g, s, _) = egcd_int(m1, m2);
    let diff = r2.sub(r1);
    let Ok(rem) = diff.rem_euclid(&g) else {
        return CrtMerge::TooLarge;
    };
    if !rem.is_zero() {
        return CrtMerge::Contradiction;
    }
    let (Ok(m1_g), Ok(m2_g), Ok(diff_g)) =
        (m1.div_euclid(&g), m2.div_euclid(&g), diff.div_euclid(&g))
    else {
        return CrtMerge::TooLarge;
    };
    let lcm = m1_g.mul(m2);
    if lcm > Int::from(1i64 << 30) {
        return CrtMerge::TooLarge;
    }
    let Ok(k) = diff_g.mul(&s).rem_euclid(&m2_g) else {
        return CrtMerge::TooLarge;
    };
    let Ok(r_new) = r1.add(&m1.mul(&k)).rem_euclid(&lcm) else {
        return CrtMerge::TooLarge;
    };
    CrtMerge::Combined(lcm, r_new)
}

fn egcd_int(a: &Int, b: &Int) -> (Int, Int, Int) {
    let (mut old_r, mut r) = (a.clone(), b.clone());
    let (mut old_s, mut s) = (Int::one(), Int::zero());
    let (mut old_t, mut t) = (Int::zero(), Int::one());
    while !r.is_zero() {
        let Ok(q) = old_r.div_euclid(&r) else {
            break;
        };
        let nr = old_r.sub(&q.mul(&r));
        old_r = r;
        r = nr;
        let ns = old_s.sub(&q.mul(&s));
        old_s = s;
        s = ns;
        let nt = old_t.sub(&q.mul(&t));
        old_t = t;
        t = nt;
    }
    (old_r, old_s, old_t)
}
