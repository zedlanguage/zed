//! Pure iterative kernel reflection decision procedures for [`ProofTerm::Reflect`].

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, ReflectProc, UnOp};

/// Anti-blowup ceiling on distinct monomials in [`ReflectProc::NormalizedPolyEq`].
const MAX_POLY_MONOMIALS: usize = 4_096;

/// Executes a bound reflection decision procedure iteratively on `formula`.
pub(crate) fn run_reflect_proc(proc: ReflectProc, formula: &ProofExpr) -> bool {
    match proc {
        ReflectProc::Tautology => decide_tautology(formula),
        ReflectProc::NormalizedPolyEq => decide_normalized_poly_eq(formula),
    }
}

/// Decides structural boolean and equality tautologies in `O(|formula|)`.
fn decide_tautology(formula: &ProofExpr) -> bool {
    match formula {
        ProofExpr::Val(ProofVal::Bool(true)) => true,
        ProofExpr::Unary { op: UnOp::Not, arg } => match arg.as_ref() {
            ProofExpr::Val(ProofVal::Bool(false)) => true,
            ProofExpr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => is_negation_pair(lhs, rhs),
            _ => false,
        },
        ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => lhs == rhs,
        ProofExpr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => is_negation_pair(lhs, rhs),
        ProofExpr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
        } => {
            lhs == rhs
                || matches!(
                    lhs.as_ref(),
                    ProofExpr::Binary {
                        op: BinOp::And,
                        lhs: a,
                        rhs: b,
                    } if a == rhs || b == rhs
                )
                || matches!(
                    rhs.as_ref(),
                    ProofExpr::Binary {
                        op: BinOp::Or,
                        lhs: a,
                        rhs: b,
                    } if a == lhs || b == lhs
                )
        }
        _ => false,
    }
}

fn is_negation_pair(a: &ProofExpr, b: &ProofExpr) -> bool {
    matches!(
        a,
        ProofExpr::Unary {
            op: UnOp::Not,
            arg,
        } if arg.as_ref() == b
    ) || matches!(
        b,
        ProofExpr::Unary {
            op: UnOp::Not,
            arg,
        } if arg.as_ref() == a
    )
}

type Monomial = Vec<(u32, u32)>;
type SparsePoly = BTreeMap<Monomial, Int>;

/// Decides exact multivariate integer polynomial equality `lhs == rhs` over
/// `Int` literals, `Var`, unary `-`, `+`, `-`, and `*`.
fn decide_normalized_poly_eq(formula: &ProofExpr) -> bool {
    let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = formula
    else {
        return false;
    };
    let (Some(pl), Some(pr)) = (normalize_poly(lhs), normalize_poly(rhs)) else {
        return false;
    };
    pl == pr
}

fn normalize_poly(expr: &ProofExpr) -> Option<SparsePoly> {
    enum Task<'a> {
        Visit(&'a ProofExpr),
        Neg,
        Add,
        Sub,
        Mul,
    }

    let mut tasks = vec![Task::Visit(expr)];
    let mut vals: Vec<SparsePoly> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(node) => match node {
                ProofExpr::Val(ProofVal::Int(n)) => vals.push(poly_const(n)),
                ProofExpr::Var(sym) => vals.push(poly_var(*sym)),
                ProofExpr::Unary { op: UnOp::Neg, arg } => {
                    tasks.push(Task::Neg);
                    tasks.push(Task::Visit(arg));
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    let next = match op {
                        BinOp::Add => Task::Add,
                        BinOp::Sub => Task::Sub,
                        BinOp::Mul => Task::Mul,
                        _ => return None,
                    };
                    tasks.push(next);
                    tasks.push(Task::Visit(rhs));
                    tasks.push(Task::Visit(lhs));
                }
                _ => return None,
            },
            Task::Neg => {
                let a = pop_poly(&mut vals);
                vals.push(poly_neg(a));
            }
            Task::Add => {
                let b = pop_poly(&mut vals);
                let a = pop_poly(&mut vals);
                vals.push(poly_add(a, &b, false)?);
            }
            Task::Sub => {
                let b = pop_poly(&mut vals);
                let a = pop_poly(&mut vals);
                vals.push(poly_add(a, &b, true)?);
            }
            Task::Mul => {
                let b = pop_poly(&mut vals);
                let a = pop_poly(&mut vals);
                vals.push(poly_mul(&a, &b)?);
            }
        }
    }
    Some(pop_poly(&mut vals))
}

fn pop_poly(vals: &mut Vec<SparsePoly>) -> SparsePoly {
    vals.pop().unwrap_or_default()
}

fn poly_const(n: &Int) -> SparsePoly {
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

fn poly_neg(mut p: SparsePoly) -> SparsePoly {
    for coeff in p.values_mut() {
        *coeff = coeff.neg();
    }
    p
}

fn poly_add(mut a: SparsePoly, b: &SparsePoly, subtract: bool) -> Option<SparsePoly> {
    for (mono, coeff) in b {
        let delta = if subtract { coeff.neg() } else { coeff.clone() };
        let next = match a.get(mono) {
            Some(prev) => prev.add(&delta),
            None => delta,
        };
        if next.is_zero() {
            a.remove(mono);
        } else {
            a.insert(mono.clone(), next);
            if a.len() > MAX_POLY_MONOMIALS {
                return None;
            }
        }
    }
    Some(a)
}

fn poly_mul(a: &SparsePoly, b: &SparsePoly) -> Option<SparsePoly> {
    let mut out: SparsePoly = BTreeMap::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let mono = mul_monomials(m1, m2)?;
            let prod = c1.mul(c2);
            let next = match out.get(&mono) {
                Some(prev) => prev.add(&prod),
                None => prod,
            };
            if next.is_zero() {
                out.remove(&mono);
            } else {
                out.insert(mono, next);
                if out.len() > MAX_POLY_MONOMIALS {
                    return None;
                }
            }
        }
    }
    Some(out)
}

fn mul_monomials(a: &[(u32, u32)], b: &[(u32, u32)]) -> Option<Monomial> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        if a[i].0 == b[j].0 {
            let exp = a[i].1.checked_add(b[j].1)?;
            out.push((a[i].0, exp));
            i += 1;
            j += 1;
        } else if a[i].0 < b[j].0 {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(b[j]);
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    Some(out)
}
