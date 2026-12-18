//! Factor-preserving equality, anti-blowup work prediction `W`, GF(2) ANF,
//! and lattice (`min`/`max` + `+`) normal-form helpers for Rung 2.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::expr_util::{
    RungOutcome, collect_vars, combine_premises_goal, expr_ast_size, subst_expr,
};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung2_poly::{
    CrtMerge, combine_crt, expr_to_gf2_anf, normalize_poly, poly_add,
};
use crate::discharge::stirling::SparsePoly;
use crate::discharge::types::{
    BinderDomain, CounterexampleWitness, ObligationBinder, OperatorSyms, RungId,
};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, expr_digest};

const MAX_EQ_CHAIN_VISITS: usize = 256;

type EqSubPlan = (FastHashMap<SymId, ProofExpr>, Vec<(SymId, ProofExpr)>);
const MAX_EQ_TOTAL_NODES: usize = 65_536;

/// Structurally compares canonical multiplicative & power factorizations without expanding.
pub(super) fn is_factor_preserved_eq(
    lhs: &ProofExpr,
    rhs: &ProofExpr,
    op_syms: OperatorSyms,
) -> bool {
    collect_power_factors(lhs, op_syms.pow)
        .zip(collect_power_factors(rhs, op_syms.pow))
        .is_some_and(|(lf, rf)| lf == rf)
}

fn collect_power_factors(
    root: &ProofExpr,
    pow_sym: Option<SymId>,
) -> Option<BTreeMap<Digest, u128>> {
    let (mut factors, mut stack) = (BTreeMap::<Digest, u128>::new(), vec![(root, 1u128)]);
    while let Some((node, mult)) = stack.pop() {
        match node {
            ProofExpr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => stack.extend([(lhs.as_ref(), mult), (rhs.as_ref(), mult)]),
            ProofExpr::Call { func, args } if Some(*func) == pow_sym && args.len() == 2 => {
                if let ProofExpr::Val(ProofVal::Int(exp)) = &args[1]
                    && let Some(e) = exp.to_i64().and_then(|v| u128::try_from(v).ok())
                    && e >= 1
                {
                    stack.push((&args[0], mult.checked_mul(e)?));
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
    let (mut stack, mut terms) = (vec![Step::Visit(root)], Vec::<u64>::new());
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                ProofExpr::Val(_) | ProofExpr::Var(_) => terms.push(1),
                ProofExpr::Unary { arg, .. } => stack.push(Step::Visit(arg)),
                ProofExpr::Binary { op, lhs, rhs } => {
                    let comb = if *op == BinOp::Mul {
                        Step::Mul
                    } else {
                        Step::Add
                    };
                    stack.extend([comb, Step::Visit(rhs), Step::Visit(lhs)]);
                }
                ProofExpr::Call { func, args } if Some(*func) == op_syms.pow && args.len() == 2 => {
                    if let ProofExpr::Val(ProofVal::Int(exp)) = &args[1]
                        && let Some(e) = exp.to_i64().and_then(|v| u64::try_from(v).ok())
                    {
                        stack.extend([Step::PowConst(e), Step::Visit(&args[0])]);
                    } else {
                        terms.push(1);
                    }
                }
                _ => terms.push(1),
            },
            Step::Add => {
                let (b, a) = (terms.pop().unwrap_or(1), terms.pop().unwrap_or(1));
                terms.push(a.saturating_add(b));
            }
            Step::Mul => {
                let (b, a) = (terms.pop().unwrap_or(1), terms.pop().unwrap_or(1));
                terms.push(a.saturating_mul(b));
            }
            Step::PowConst(e) => {
                let base = terms.pop().unwrap_or(1);
                let exp_u32 = u32::try_from(e.min(64)).unwrap_or(64);
                terms.push(if base <= 1 {
                    1
                } else {
                    base.saturating_pow(exp_u32)
                });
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
    let anf = expr_to_gf2_anf(&combine_premises_goal(premises, goal), &vars)?;
    if anf.len() == 1 && anf.contains_key(&0u16) {
        return Some(RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: rung2_norm_cert("bool_gf2_anf", premises, goal),
            },
            witness: None,
        });
    }
    for mask in 0u16..(1u16 << vars.len()) {
        let parity = anf
            .keys()
            .fold(false, |acc, &mon| acc ^ ((mask & mon) == mon));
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
    let ((lk, lset), (rk, rset)) = (lattice_terms(lhs, op_syms)?, lattice_terms(rhs, op_syms)?);
    (lk == rk && lset == rset).then(|| RungOutcome::Proved {
        grade: ObligationGrade::Proved {
            cert_digest: rung2_norm_cert("lattice_normal_form", &[], goal),
        },
        witness: None,
    })
}

fn lattice_terms(
    root: &ProofExpr,
    op_syms: OperatorSyms,
) -> Option<(SymId, BTreeMap<SparsePoly, ()>)> {
    let (mut kind, mut terms) = (None, BTreeMap::new());
    let mut stack = vec![(root, SparsePoly::new())];
    while let Some((node, shift)) = stack.pop() {
        match node {
            ProofExpr::Call { func, args }
                if (Some(*func) == op_syms.min || Some(*func) == op_syms.max)
                    && args.len() == 2 =>
            {
                if kind.is_some_and(|prev| prev != *func) {
                    return None;
                }
                kind = Some(*func);
                stack.extend([(&args[0], shift.clone()), (&args[1], shift)]);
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

fn resolve_var_alias(mut sym: SymId, aliases: &mut FastHashMap<SymId, SymId>) -> SymId {
    let mut trail: Vec<SymId> = Vec::new();
    while let Some(&next) = aliases.get(&sym) {
        if next == sym {
            break;
        }
        trail.push(sym);
        sym = next;
    }
    for prev in trail {
        aliases.insert(prev, sym);
    }
    sym
}

fn rhs_avoids_var_bounded(
    target: SymId,
    rhs: &ProofExpr,
    aliases: &mut FastHashMap<SymId, SymId>,
    raw_rhs: &FastHashMap<SymId, (ProofExpr, Vec<SymId>)>,
) -> Option<Vec<SymId>> {
    let direct: Vec<SymId> = collect_vars(rhs).into_iter().collect();
    let (mut stack, mut seen) = (direct.clone(), FastHashSet::default());
    while let Some(u) = stack.pop() {
        let root = resolve_var_alias(u, aliases);
        if root == target {
            return None;
        }
        if !seen.insert(root) {
            continue;
        }
        if seen.len() > MAX_EQ_CHAIN_VISITS {
            return None;
        }
        if let Some((_, deps)) = raw_rhs.get(&root) {
            stack.extend_from_slice(deps);
        }
    }
    Some(direct)
}

fn materialize_eq_dag(
    elim_order: &[SymId],
    raw_rhs: &FastHashMap<SymId, (ProofExpr, Vec<SymId>)>,
) -> Option<EqSubPlan> {
    let mut resolved: FastHashMap<SymId, ProofExpr> = FastHashMap::default();
    let mut topo_steps: Vec<(SymId, ProofExpr)> = Vec::with_capacity(elim_order.len());
    let (mut total_nodes, mut stack) = (0usize, Vec::<(SymId, bool)>::new());
    for &start in elim_order {
        if resolved.contains_key(&start) {
            continue;
        }
        stack.push((start, false));
        while let Some((sym, ready)) = stack.pop() {
            if resolved.contains_key(&sym) {
                continue;
            }
            let Some((expr, deps)) = raw_rhs.get(&sym) else {
                continue;
            };
            if !ready {
                stack.push((sym, true));
                for &d in deps {
                    if raw_rhs.contains_key(&d) && !resolved.contains_key(&d) {
                        stack.push((d, false));
                    }
                }
            } else {
                let exp = subst_expr(expr, &resolved);
                total_nodes = total_nodes.saturating_add(expr_ast_size(&exp));
                if total_nodes > MAX_EQ_TOTAL_NODES {
                    return None;
                }
                topo_steps.push((sym, exp.clone()));
                resolved.insert(sym, exp);
            }
        }
    }
    topo_steps.reverse();
    Some((resolved, topo_steps))
}

/// Stage 1: single-pass acyclic equality premise DAG substitution (`O(N)`).
pub(super) fn apply_equality_premises(
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> (Vec<ProofExpr>, ProofExpr, Vec<(SymId, ProofExpr)>) {
    let mut aliases: FastHashMap<SymId, SymId> = FastHashMap::default();
    let mut raw_rhs: FastHashMap<SymId, (ProofExpr, Vec<SymId>)> = FastHashMap::default();
    let (mut elim_order, mut elim_prem) = (Vec::new(), vec![false; premises.len()]);
    for (idx, p) in premises.iter().enumerate() {
        let ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = p
        else {
            continue;
        };
        let ProofExpr::Var(u0) = lhs.as_ref() else {
            continue;
        };
        let v = resolve_var_alias(*u0, &mut aliases);
        if raw_rhs.contains_key(&v) {
            continue;
        }
        if let ProofExpr::Var(r0) = rhs.as_ref() {
            let r_root = resolve_var_alias(*r0, &mut aliases);
            if r_root == v {
                continue;
            }
            if !raw_rhs.contains_key(&r_root) {
                aliases.insert(v, r_root);
                raw_rhs.insert(v, (ProofExpr::Var(r_root), vec![r_root]));
                elim_order.push(v);
                elim_prem[idx] = true;
                continue;
            }
        }
        if let Some(deps) = rhs_avoids_var_bounded(v, rhs, &mut aliases, &raw_rhs) {
            raw_rhs.insert(v, ((**rhs).clone(), deps));
            elim_order.push(v);
            elim_prem[idx] = true;
        }
    }
    let Some((resolved, steps)) = (!elim_order.is_empty())
        .then(|| materialize_eq_dag(&elim_order, &raw_rhs))
        .flatten()
    else {
        return (premises.to_vec(), goal.clone(), Vec::new());
    };
    let cur_goal = subst_expr(goal, &resolved);
    let cur_prems = premises
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if elim_prem[i] {
                ProofExpr::Val(ProofVal::Bool(true))
            } else {
                subst_expr(p, &resolved)
            }
        })
        .collect();
    (cur_prems, cur_goal, steps)
}

fn parse_mod_premise<'a>(
    p: &'a ProofExpr,
    int_binders: &FastHashSet<SymId>,
) -> Option<(SymId, &'a Int, &'a Int)> {
    let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = p
    else {
        return None;
    };
    let ProofExpr::Binary {
        op: BinOp::ModEuclid,
        lhs: mod_lhs,
        rhs: mod_rhs,
    } = lhs.as_ref()
    else {
        return None;
    };
    let (ProofExpr::Var(var), ProofExpr::Val(ProofVal::Int(m)), ProofExpr::Val(ProofVal::Int(r))) =
        (mod_lhs.as_ref(), mod_rhs.as_ref(), rhs.as_ref())
    else {
        return None;
    };
    (*m > Int::zero() && int_binders.contains(var)).then_some((*var, m, r))
}

/// Stage 2: CRT-combined Euclidean residue premise substitution (`O(N)`).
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
    let int_binders: FastHashSet<SymId> = binders
        .iter()
        .filter_map(|b| {
            matches!(b.domain, BinderDomain::Int | BinderDomain::IntRange { .. }).then_some(b.var)
        })
        .collect();
    let (mut residues, mut blocked) = (FastHashMap::default(), FastHashSet::default());
    for p in premises {
        let Some((var, m, r)) = parse_mod_premise(p, &int_binders) else {
            continue;
        };
        if *r < Int::zero() || r >= m {
            return (premises.to_vec(), goal.clone(), residues, true);
        }
        if blocked.contains(&var) {
            continue;
        }
        if let Some((m1, r1)) = residues.get(&var).cloned() {
            match combine_crt(&m1, &r1, m, r) {
                CrtMerge::Contradiction => {
                    return (premises.to_vec(), goal.clone(), residues, true);
                }
                CrtMerge::Combined(lm, lr) => {
                    residues.insert(var, (lm, lr));
                }
                CrtMerge::TooLarge => {
                    residues.remove(&var);
                    blocked.insert(var);
                }
            }
        } else {
            residues.insert(var, (m.clone(), r.clone()));
        }
    }
    if residues.is_empty() {
        return (premises.to_vec(), goal.clone(), residues, false);
    }
    let subst: FastHashMap<SymId, ProofExpr> = residues
        .iter()
        .map(|(&var, (m, r))| {
            let scaled = ProofExpr::binary(
                BinOp::Mul,
                ProofExpr::Val(ProofVal::Int(m.clone())),
                ProofExpr::Var(var),
            );
            (
                var,
                ProofExpr::binary(BinOp::Add, scaled, ProofExpr::Val(ProofVal::Int(r.clone()))),
            )
        })
        .collect();
    let eff_goal = subst_expr(goal, &subst);
    let eff_prems = premises.iter().map(|p| subst_expr(p, &subst)).collect();
    (eff_prems, eff_goal, residues, false)
}
