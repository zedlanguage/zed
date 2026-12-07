//! Sparse multivariate integer polynomial arithmetic, bilinear premise product
//! reasoning, and boolean GF(2) ANF helpers for Rung 2.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::stirling::{Monomial, SparsePoly};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, UnOp};

/// Normalizes an integer polynomial `ProofExpr` iteratively under work ceiling `limit`.
pub(super) fn normalize_poly(expr: &ProofExpr, limit: u64) -> Option<SparsePoly> {
    enum PolyOp {
        Add,
        Sub,
        Mul,
    }
    enum Step<'a> {
        Visit(&'a ProofExpr),
        Neg,
        Bin(PolyOp),
    }
    let mut stack = vec![Step::Visit(expr)];
    let mut vals: Vec<SparsePoly> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                ProofExpr::Val(ProofVal::Int(n)) => vals.push(poly_const(n)),
                ProofExpr::Var(s) => vals.push(poly_var(*s)),
                ProofExpr::Unary { op: UnOp::Neg, arg } => {
                    stack.push(Step::Neg);
                    stack.push(Step::Visit(arg));
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    let next = match op {
                        BinOp::Add => PolyOp::Add,
                        BinOp::Sub => PolyOp::Sub,
                        BinOp::Mul => PolyOp::Mul,
                        _ => return None,
                    };
                    stack.push(Step::Bin(next));
                    stack.push(Step::Visit(rhs));
                    stack.push(Step::Visit(lhs));
                }
                _ => return None,
            },
            Step::Neg => {
                let mut a = vals.pop()?;
                for c in a.values_mut() {
                    *c = c.neg();
                }
                vals.push(a);
            }
            Step::Bin(op) => {
                let (Some(b), Some(a)) = (vals.pop(), vals.pop()) else {
                    return None;
                };
                let res = match op {
                    PolyOp::Add => poly_add(&a, &b, limit)?,
                    PolyOp::Sub => poly_sub(&a, &b, limit)?,
                    PolyOp::Mul => poly_mul(&a, &b, limit)?,
                };
                vals.push(res);
            }
        }
    }
    vals.pop()
}

pub(super) fn poly_const(n: &Int) -> SparsePoly {
    let mut out = BTreeMap::new();
    if !n.is_zero() {
        out.insert(Vec::new(), n.clone());
    }
    out
}

fn poly_var(sym: SymId) -> SparsePoly {
    let mut out = BTreeMap::new();
    out.insert(vec![(sym.raw(), 1)], Int::one());
    out
}

pub(super) fn poly_add(a: &SparsePoly, b: &SparsePoly, limit: u64) -> Option<SparsePoly> {
    let mut out = a.clone();
    for (m, c) in b {
        let next = match out.get(m) {
            Some(prev) => prev.add(c),
            None => c.clone(),
        };
        if next.is_zero() {
            out.remove(m);
        } else {
            out.insert(m.clone(), next);
            if (out.len() as u64) > limit {
                return None;
            }
        }
    }
    Some(out)
}

pub(super) fn poly_sub(a: &SparsePoly, b: &SparsePoly, limit: u64) -> Option<SparsePoly> {
    let mut out = a.clone();
    for (m, c) in b {
        let neg = c.neg();
        let next = match out.get(m) {
            Some(prev) => prev.add(&neg),
            None => neg,
        };
        if next.is_zero() {
            out.remove(m);
        } else {
            out.insert(m.clone(), next);
            if (out.len() as u64) > limit {
                return None;
            }
        }
    }
    Some(out)
}

pub(super) fn poly_mul(a: &SparsePoly, b: &SparsePoly, limit: u64) -> Option<SparsePoly> {
    let mut out: SparsePoly = BTreeMap::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let m = mul_mono(m1, m2)?;
            let prod = c1.mul(c2);
            let next = match out.get(&m) {
                Some(prev) => prev.add(&prod),
                None => prod,
            };
            if next.is_zero() {
                out.remove(&m);
            } else {
                out.insert(m, next);
                if (out.len() as u64) > limit {
                    return None;
                }
            }
        }
    }
    Some(out)
}

fn mul_mono(a: &Monomial, b: &Monomial) -> Option<Monomial> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].0.cmp(&b[j].0) {
            Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            Ordering::Equal => {
                out.push((a[i].0, a[i].1.checked_add(b[j].1)?));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    Some(out)
}

pub(super) fn is_const_nonneg(p: &SparsePoly) -> bool {
    if p.is_empty() {
        return true;
    }
    p.len() == 1 && p.get(&Vec::new()).is_some_and(|c| *c >= Int::zero())
}

pub(super) fn cmp_to_nonneg(
    op: BinOp,
    pl: &SparsePoly,
    pr: &SparsePoly,
    limit: u64,
) -> Option<SparsePoly> {
    match op {
        BinOp::Le => poly_sub(pr, pl, limit),
        BinOp::Lt => {
            let diff = poly_sub(pr, pl, limit)?;
            poly_sub(&diff, &poly_const(&Int::one()), limit)
        }
        BinOp::Ge => poly_sub(pl, pr, limit),
        BinOp::Gt => {
            let diff = poly_sub(pl, pr, limit)?;
            poly_sub(&diff, &poly_const(&Int::one()), limit)
        }
        _ => None,
    }
}

/// Collects linear `p >= 0` premises plus single-round pairwise linear sums,
/// failing closed with `Err(predicted_pairs)` when pairwise work exceeds `limit`.
pub(super) fn collect_nonneg_premises(
    premises: &[ProofExpr],
    limit: u64,
) -> Result<Vec<SparsePoly>, u64> {
    let mut out = Vec::new();
    for p in premises {
        if let ProofExpr::Binary { op, lhs, rhs } = p
            && matches!(op, BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt)
            && let (Some(pl), Some(pr)) = (normalize_poly(lhs, limit), normalize_poly(rhs, limit))
            && let Some(nn) = cmp_to_nonneg(*op, &pl, &pr, limit)
            && !nn.is_empty()
        {
            out.push(nn);
        }
    }
    let base_len = out.len();
    let pairs = (base_len as u64).saturating_mul((base_len as u64).saturating_sub(1)) / 2;
    if pairs > limit {
        return Err(pairs);
    }
    for i in 0..base_len {
        for j in (i + 1)..base_len {
            if let Some(sum) = poly_add(&out[i], &out[j], limit)
                && sum.len() <= 2
                && !sum.is_empty()
            {
                out.push(sum);
            }
        }
    }
    // Sound weakening: if `e - c >= 0` with `c > 0`, then `e >= c > 0` so `e >= 0`.
    let mut seen: BTreeSet<SparsePoly> = out.iter().cloned().collect();
    let sum_len = out.len();
    for i in 0..sum_len {
        if let Some(c) = out[i].get(&Vec::new())
            && *c < Int::zero()
        {
            let mut weakened = out[i].clone();
            weakened.remove(&Vec::new());
            if !weakened.is_empty() && seen.insert(weakened.clone()) {
                out.push(weakened);
            }
        }
    }
    Ok(out)
}

/// Single-round bilinear premise multiplication `p >= 0, q >= 0 => p * q >= 0`,
/// proving symbolic degree-2 stride bounds like `y * w + x < h * w`.
pub(super) fn check_bilinear_discharge(
    prems: &[SparsePoly],
    goal: &SparsePoly,
    limit: u64,
) -> bool {
    let mut candidates: Vec<SparsePoly> = prems.to_vec();
    let mut ops = 0u64;
    for i in 0..prems.len() {
        for j in i..prems.len() {
            ops += 1;
            if ops > limit {
                return false;
            }
            if let Some(prod) = poly_mul(&prems[i], &prems[j], limit)
                && !prod.is_empty()
            {
                candidates.push(prod);
            }
        }
    }
    for p in &candidates {
        ops += 1;
        if ops > limit {
            return false;
        }
        if let Some(rem) = poly_sub(goal, p, limit)
            && is_const_nonneg(&rem)
        {
            return true;
        }
    }
    for i in 0..candidates.len() {
        ops += 1;
        if ops > limit {
            return false;
        }
        if let Some(rem1) = poly_sub(goal, &candidates[i], limit) {
            for cand in &candidates[i..] {
                ops += 1;
                if ops > limit {
                    return false;
                }
                if let Some(rem2) = poly_sub(&rem1, cand, limit)
                    && is_const_nonneg(&rem2)
                {
                    return true;
                }
            }
        }
    }
    false
}

enum AnfStep<'a> {
    Visit(&'a ProofExpr),
    Not,
    Bin(BinOp),
}

/// Converts a boolean `ProofExpr` over `<= 10` variables into GF(2) Algebraic Normal Form.
pub(super) fn expr_to_gf2_anf(root: &ProofExpr, vars: &[SymId]) -> Option<BTreeMap<u16, ()>> {
    let mut stack = vec![AnfStep::Visit(root)];
    let mut vals: Vec<BTreeMap<u16, ()>> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            AnfStep::Visit(node) => push_anf_node(node, vars, &mut stack, &mut vals)?,
            AnfStep::Not => {
                let a = vals.pop()?;
                vals.push(anf_xor(a, &anf_one()));
            }
            AnfStep::Bin(op) => {
                let b = vals.pop()?;
                let a = vals.pop()?;
                vals.push(apply_anf_bin(op, a, &b)?);
            }
        }
    }
    vals.pop()
}

fn push_anf_node<'a>(
    node: &'a ProofExpr,
    vars: &[SymId],
    stack: &mut Vec<AnfStep<'a>>,
    vals: &mut Vec<BTreeMap<u16, ()>>,
) -> Option<()> {
    match node {
        ProofExpr::Val(ProofVal::Bool(b)) => {
            let mut m = BTreeMap::new();
            if *b {
                m.insert(0, ());
            }
            vals.push(m);
        }
        ProofExpr::Var(s) => {
            let pos = vars.iter().position(|v| v == s)?;
            let mut m = BTreeMap::new();
            m.insert(1u16 << pos, ());
            vals.push(m);
        }
        ProofExpr::Unary { op: UnOp::Not, arg } => {
            stack.push(AnfStep::Not);
            stack.push(AnfStep::Visit(arg));
        }
        ProofExpr::Binary { op, lhs, rhs }
            if matches!(
                op,
                BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Eq | BinOp::Ne
            ) =>
        {
            stack.push(AnfStep::Bin(*op));
            stack.push(AnfStep::Visit(rhs));
            stack.push(AnfStep::Visit(lhs));
        }
        _ => return None,
    }
    Some(())
}

fn apply_anf_bin(
    op: BinOp,
    a: BTreeMap<u16, ()>,
    b: &BTreeMap<u16, ()>,
) -> Option<BTreeMap<u16, ()>> {
    match op {
        BinOp::And => Some(anf_mul(&a, b)),
        BinOp::Or => {
            let ab = anf_mul(&a, b);
            Some(anf_xor(anf_xor(a, b), &ab))
        }
        BinOp::Implies => {
            let ab = anf_mul(&a, b);
            Some(anf_xor(anf_xor(anf_one(), &a), &ab))
        }
        BinOp::Eq => Some(anf_xor(anf_xor(a, b), &anf_one())),
        BinOp::Ne => Some(anf_xor(a, b)),
        _ => None,
    }
}

fn anf_one() -> BTreeMap<u16, ()> {
    let mut m = BTreeMap::new();
    m.insert(0, ());
    m
}

fn anf_xor(mut a: BTreeMap<u16, ()>, b: &BTreeMap<u16, ()>) -> BTreeMap<u16, ()> {
    for &k in b.keys() {
        if a.remove(&k).is_none() {
            a.insert(k, ());
        }
    }
    a
}

fn anf_mul(a: &BTreeMap<u16, ()>, b: &BTreeMap<u16, ()>) -> BTreeMap<u16, ()> {
    let mut out = BTreeMap::new();
    for &ka in a.keys() {
        for &kb in b.keys() {
            let k = ka | kb;
            if out.remove(&k).is_none() {
                out.insert(k, ());
            }
        }
    }
    out
}
