//! Sparse multivariate integer polynomial arithmetic, bilinear premise product
//! reasoning, CRT residue combination, and boolean GF(2) ANF helpers for Rung 2.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::stirling::{Monomial, SparsePoly};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, UnOp};

struct SignedPoly {
    poly: SparsePoly,
    negated: bool,
}

impl SignedPoly {
    fn into_poly(mut self) -> SparsePoly {
        if self.negated {
            for c in self.poly.values_mut() {
                *c = c.neg();
            }
        }
        self.poly
    }
}

fn merge_signed_polys(mut a: SignedPoly, mut b: SignedPoly, limit: u64) -> Option<SignedPoly> {
    if a.poly.len() < b.poly.len() {
        std::mem::swap(&mut a, &mut b);
    }
    let same_sign = a.negated == b.negated;
    for (m, cb) in b.poly {
        let delta = if same_sign { cb } else { cb.neg() };
        let next = a
            .poly
            .get(&m)
            .map_or_else(|| delta.clone(), |p| p.add(&delta));
        if next.is_zero() {
            a.poly.remove(&m);
        } else {
            a.poly.insert(m, next);
            if (a.poly.len() as u64) > limit {
                return None;
            }
        }
    }
    Some(a)
}

/// Normalizes an integer polynomial `ProofExpr` iteratively under work ceiling `limit`
/// using small-to-large signed polynomial merging (`<= O(n log^2 n)` across all tree shapes).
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
    let (mut stack, mut vals) = (vec![Step::Visit(expr)], Vec::<SignedPoly>::new());
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                ProofExpr::Val(ProofVal::Int(n)) => vals.push(SignedPoly {
                    poly: poly_const(n),
                    negated: false,
                }),
                ProofExpr::Var(s) => vals.push(SignedPoly {
                    poly: BTreeMap::from([(vec![(s.raw(), 1)], Int::one())]),
                    negated: false,
                }),
                ProofExpr::Unary { op: UnOp::Neg, arg } => {
                    stack.extend([Step::Neg, Step::Visit(arg)]);
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    let next = match op {
                        BinOp::Add => PolyOp::Add,
                        BinOp::Sub => PolyOp::Sub,
                        BinOp::Mul => PolyOp::Mul,
                        _ => return None,
                    };
                    stack.extend([Step::Bin(next), Step::Visit(rhs), Step::Visit(lhs)]);
                }
                _ => return None,
            },
            Step::Neg => {
                let mut a = vals.pop()?;
                a.negated = !a.negated;
                vals.push(a);
            }
            Step::Bin(op) => {
                let (mut b, a) = (vals.pop()?, vals.pop()?);
                let res = match op {
                    PolyOp::Add => merge_signed_polys(a, b, limit)?,
                    PolyOp::Sub => {
                        b.negated = !b.negated;
                        merge_signed_polys(a, b, limit)?
                    }
                    PolyOp::Mul => SignedPoly {
                        poly: poly_mul(&a.poly, &b.poly, limit)?,
                        negated: a.negated ^ b.negated,
                    },
                };
                vals.push(res);
            }
        }
    }
    vals.pop().map(SignedPoly::into_poly)
}

pub(super) fn poly_const(n: &Int) -> SparsePoly {
    let mut out = BTreeMap::new();
    if !n.is_zero() {
        out.insert(Vec::new(), n.clone());
    }
    out
}

pub(super) fn poly_add(a: &SparsePoly, b: &SparsePoly, limit: u64) -> Option<SparsePoly> {
    let (big, small) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = big.clone();
    for (m, c) in small {
        let next = out.get(m).map_or_else(|| c.clone(), |prev| prev.add(c));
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
        let next = out
            .get(m)
            .map_or_else(|| neg.clone(), |prev| prev.add(&neg));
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
            let next = out
                .get(&m)
                .map_or_else(|| prod.clone(), |prev| prev.add(&prod));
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
                (i, j) = (i + 1, j + 1);
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    Some(out)
}

pub(super) fn is_const_nonneg(p: &SparsePoly) -> bool {
    p.is_empty() || (p.len() == 1 && p.get(&Vec::new()).is_some_and(|c| *c >= Int::zero()))
}

pub(super) fn cmp_to_nonneg(
    op: BinOp,
    pl: &SparsePoly,
    pr: &SparsePoly,
    limit: u64,
) -> Option<SparsePoly> {
    match op {
        BinOp::Le => poly_sub(pr, pl, limit),
        BinOp::Lt => poly_sub(&poly_sub(pr, pl, limit)?, &poly_const(&Int::one()), limit),
        BinOp::Ge => poly_sub(pl, pr, limit),
        BinOp::Gt => poly_sub(&poly_sub(pl, pr, limit)?, &poly_const(&Int::one()), limit),
        _ => None,
    }
}

/// Collects linear `p >= 0` premises plus single-round pairwise linear sums.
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
    let mut seen: BTreeSet<SparsePoly> = out.iter().cloned().collect();
    for i in 0..out.len() {
        if out[i].get(&Vec::new()).is_some_and(|c| *c < Int::zero()) {
            let mut weakened = out[i].clone();
            weakened.remove(&Vec::new());
            if !weakened.is_empty() && seen.insert(weakened.clone()) {
                out.push(weakened);
            }
        }
    }
    Ok(out)
}

/// Single-round bilinear premise multiplication `p >= 0, q >= 0 => p * q >= 0`.
pub(super) fn check_bilinear_discharge(
    prems: &[SparsePoly],
    goal: &SparsePoly,
    limit: u64,
) -> bool {
    let (mut candidates, mut ops) = (prems.to_vec(), 0u64);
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
        if poly_sub(goal, p, limit).is_some_and(|rem| is_const_nonneg(&rem)) {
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
                if poly_sub(&rem1, cand, limit).is_some_and(|rem2| is_const_nonneg(&rem2)) {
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
    let (mut stack, mut vals) = (vec![AnfStep::Visit(root)], Vec::new());
    while let Some(step) = stack.pop() {
        match step {
            AnfStep::Visit(node) => push_anf_node(node, vars, &mut stack, &mut vals)?,
            AnfStep::Not => {
                let a = vals.pop()?;
                vals.push(anf_xor(a, &anf_one()));
            }
            AnfStep::Bin(op) => {
                let (b, a) = (vals.pop()?, vals.pop()?);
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
            vals.push(if *b { anf_one() } else { BTreeMap::new() });
        }
        ProofExpr::Var(s) => {
            let pos = vars.iter().position(|v| v == s)?;
            vals.push(BTreeMap::from([(1u16 << pos, ())]));
        }
        ProofExpr::Unary { op: UnOp::Not, arg } => {
            stack.extend([AnfStep::Not, AnfStep::Visit(arg)]);
        }
        ProofExpr::Binary { op, lhs, rhs }
            if matches!(
                op,
                BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Eq | BinOp::Ne
            ) =>
        {
            stack.extend([AnfStep::Bin(*op), AnfStep::Visit(rhs), AnfStep::Visit(lhs)]);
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
    BTreeMap::from([(0u16, ())])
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

pub(super) enum CrtMerge {
    Combined(Int, Int),
    Contradiction,
    TooLarge,
}

pub(super) fn combine_crt(m1: &Int, r1: &Int, m2: &Int, r2: &Int) -> CrtMerge {
    let (g, s) = egcd_int(m1, m2);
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

fn egcd_int(a: &Int, b: &Int) -> (Int, Int) {
    let (mut old_r, mut r) = (a.clone(), b.clone());
    let (mut old_s, mut s) = (Int::one(), Int::zero());
    while !r.is_zero() {
        let Ok(q) = old_r.div_euclid(&r) else {
            break;
        };
        (old_r, r) = (r.clone(), old_r.sub(&q.mul(&r)));
        (old_s, s) = (s.clone(), old_s.sub(&q.mul(&s)));
    }
    (old_r, old_s)
}
