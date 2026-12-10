//! Exact multivariate integer polynomial identity and finite-boolean exhaustive
//! law discharge for concrete `@model(...)` implementations (`R7-03b/theories`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};

use crate::theories::{TheoryBinOp, TheoryExpr, TheoryLaw, TheoryUnOp, TheoryVal, expr_digest};

use super::lower::{ModelOpBody, inline_model_ops};

/// Deterministic polynomial term ceiling (`W`) preventing expansion blowup.
const MAX_POLY_TERMS: usize = 512;

/// Outcome of concrete model-law verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ModelLawDischarge {
    /// Proved via exact polynomial identity or reflexivity.
    Proved(Digest),
    /// Proved via exhaustive finite-domain (`bool`) evaluation.
    CheckedExhaustive(Digest),
    /// Statically refuted with a concrete counterexample witness.
    Refuted(String),
    /// Remained open (fails closed with `E_MODEL_UNPROVED_LAW`).
    Open,
}

type Monomial = Vec<(SymId, u32)>;
type Poly = BTreeMap<Monomial, i128>;

/// Discharges `law` over concrete model `op_bodies` using exact multivariate
/// integer polynomial identity or exhaustive finite-boolean evaluation.
#[must_use]
pub(crate) fn verify_model_law_concrete(
    law: &TheoryLaw,
    op_bodies: &FastHashMap<SymId, ModelOpBody>,
    carrier_name: &str,
    interner: &Interner,
) -> ModelLawDischarge {
    let Some(conc) = inline_model_ops(&law.conclusion, op_bodies) else {
        return ModelLawDischarge::Open;
    };
    let witness_digest = {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zed.check.theories_wire.model_law.v1");
        h.write_digest(expr_digest(&conc, interner));
        h.finish()
    };
    if carrier_name == "bool" && law.binders.len() <= 6 {
        return eval_bool_law(&law.binders, &conc, witness_digest, interner);
    }
    let TheoryExpr::Binary {
        op: TheoryBinOp::Eq,
        lhs,
        rhs,
    } = &conc
    else {
        return ModelLawDischarge::Open;
    };
    if lhs == rhs {
        return ModelLawDischarge::Proved(witness_digest);
    }
    if matches!(carrier_name, "int" | "i64" | "i32" | "u64" | "u32")
        && let (Some(pl), Some(pr)) = (to_int_poly(lhs), to_int_poly(rhs))
    {
        let diff = poly_sub(&pl, &pr);
        if diff.is_empty() {
            return ModelLawDischarge::Proved(witness_digest);
        }
        return ModelLawDischarge::Refuted(find_poly_counterexample(&diff, &law.binders, interner));
    }
    ModelLawDischarge::Open
}

fn to_int_poly(expr: &TheoryExpr) -> Option<Poly> {
    enum Step<'a> {
        Visit(&'a TheoryExpr),
        Neg,
        Add,
        Sub,
        Mul,
    }
    let mut stack = vec![Step::Visit(expr)];
    let mut out: Vec<Poly> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                TheoryExpr::Val(TheoryVal::Int(n)) => {
                    let v = n.to_i128()?;
                    let mut p = Poly::new();
                    if v != 0 {
                        p.insert(Vec::new(), v);
                    }
                    out.push(p);
                }
                TheoryExpr::Var(s) => {
                    let mut p = Poly::new();
                    p.insert(vec![(*s, 1)], 1);
                    out.push(p);
                }
                TheoryExpr::Unary {
                    op: TheoryUnOp::Neg,
                    arg,
                } => {
                    stack.push(Step::Neg);
                    stack.push(Step::Visit(arg));
                }
                TheoryExpr::Binary { op, lhs, rhs } => {
                    let tag = match op {
                        TheoryBinOp::Add => Step::Add,
                        TheoryBinOp::Sub => Step::Sub,
                        TheoryBinOp::Mul => Step::Mul,
                        _ => return None,
                    };
                    stack.push(tag);
                    stack.push(Step::Visit(rhs));
                    stack.push(Step::Visit(lhs));
                }
                _ => return None,
            },
            Step::Neg => {
                let mut p = out.pop().unwrap_or_default();
                for c in p.values_mut() {
                    *c = c.checked_neg()?;
                }
                out.push(p);
            }
            Step::Add => {
                let r = out.pop().unwrap_or_default();
                let l = out.pop().unwrap_or_default();
                out.push(poly_add(&l, &r, 1)?);
            }
            Step::Sub => {
                let r = out.pop().unwrap_or_default();
                let l = out.pop().unwrap_or_default();
                out.push(poly_add(&l, &r, -1)?);
            }
            Step::Mul => {
                let r = out.pop().unwrap_or_default();
                let l = out.pop().unwrap_or_default();
                out.push(poly_mul(&l, &r)?);
            }
        }
    }
    out.pop()
}

fn poly_add(a: &Poly, b: &Poly, sign: i128) -> Option<Poly> {
    let mut out = a.clone();
    for (m, &c) in b {
        let delta = c.checked_mul(sign)?;
        let next = out.get(m).copied().unwrap_or(0).checked_add(delta)?;
        if next == 0 {
            out.remove(m);
        } else {
            out.insert(m.clone(), next);
        }
    }
    (out.len() <= MAX_POLY_TERMS).then_some(out)
}

fn poly_sub(a: &Poly, b: &Poly) -> Poly {
    poly_add(a, b, -1).unwrap_or_else(|| {
        let mut p = Poly::new();
        p.insert(Vec::new(), 1);
        p
    })
}

fn poly_mul(a: &Poly, b: &Poly) -> Option<Poly> {
    if a.len().saturating_mul(b.len()) > MAX_POLY_TERMS {
        return None;
    }
    let mut out = Poly::new();
    for (ma, &ca) in a {
        for (mb, &cb) in b {
            let prod = ca.checked_mul(cb)?;
            let merged = mul_monomials(ma, mb);
            let next = out.get(&merged).copied().unwrap_or(0).checked_add(prod)?;
            if next == 0 {
                out.remove(&merged);
            } else {
                out.insert(merged, next);
            }
        }
    }
    Some(out)
}

fn mul_monomials(a: &Monomial, b: &Monomial) -> Monomial {
    let mut map: BTreeMap<SymId, u32> = BTreeMap::new();
    for &(s, e) in a.iter().chain(b.iter()) {
        *map.entry(s).or_insert(0) += e;
    }
    map.into_iter().collect()
}

fn find_poly_counterexample(diff: &Poly, binders: &[SymId], interner: &Interner) -> String {
    let vals: [i128; 4] = [0, 1, 2, -1];
    let n = binders.len().min(4);
    let total = 4usize.pow(n as u32);
    for idx in 0..total {
        let mut env = FastHashMap::default();
        let mut cur = idx;
        for &b in binders.iter().take(n) {
            env.insert(b, vals[cur % 4]);
            cur /= 4;
        }
        let mut sum = 0i128;
        for (m, &c) in diff {
            let mut term = c;
            for &(s, exp) in m {
                let v = env.get(&s).copied().unwrap_or(1);
                term = term.saturating_mul(v.saturating_pow(exp));
            }
            sum = sum.saturating_add(term);
        }
        if sum != 0 {
            let parts: Vec<String> = binders
                .iter()
                .take(n)
                .map(|&s| {
                    format!(
                        "{}={}",
                        interner.resolve(s).unwrap_or("_"),
                        env.get(&s).copied().unwrap_or(0)
                    )
                })
                .collect();
            return parts.join(", ");
        }
    }
    "non-zero polynomial residual".to_owned()
}

fn eval_bool_law(
    binders: &[SymId],
    expr: &TheoryExpr,
    digest: Digest,
    interner: &Interner,
) -> ModelLawDischarge {
    let count = 1usize << binders.len();
    for mask in 0..count {
        let mut env = FastHashMap::default();
        for (i, &b) in binders.iter().enumerate() {
            env.insert(b, ((mask >> i) & 1) == 1);
        }
        match eval_bool_expr(expr, &env) {
            Some(true) => {}
            Some(false) => {
                let parts: Vec<String> = binders
                    .iter()
                    .enumerate()
                    .map(|(i, &s)| {
                        format!(
                            "{}={}",
                            interner.resolve(s).unwrap_or("_"),
                            ((mask >> i) & 1) == 1
                        )
                    })
                    .collect();
                return ModelLawDischarge::Refuted(parts.join(", "));
            }
            None => return ModelLawDischarge::Open,
        }
    }
    ModelLawDischarge::CheckedExhaustive(digest)
}

fn eval_bool_expr(expr: &TheoryExpr, env: &FastHashMap<SymId, bool>) -> Option<bool> {
    enum Step<'a> {
        Visit(&'a TheoryExpr),
        Not,
        Bin(TheoryBinOp),
    }
    let mut stack = vec![Step::Visit(expr)];
    let mut out: Vec<bool> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                TheoryExpr::Val(TheoryVal::Bool(b)) => out.push(*b),
                TheoryExpr::Var(s) => out.push(*env.get(s)?),
                TheoryExpr::Unary {
                    op: TheoryUnOp::Not,
                    arg,
                } => {
                    stack.push(Step::Not);
                    stack.push(Step::Visit(arg));
                }
                TheoryExpr::Binary { op, lhs, rhs } => {
                    stack.push(Step::Bin(*op));
                    stack.push(Step::Visit(rhs));
                    stack.push(Step::Visit(lhs));
                }
                _ => return None,
            },
            Step::Not => {
                let a = out.pop().unwrap_or(false);
                out.push(!a);
            }
            Step::Bin(op) => {
                let r = out.pop().unwrap_or(false);
                let l = out.pop().unwrap_or(false);
                let v = match op {
                    TheoryBinOp::Eq => l == r,
                    TheoryBinOp::Ne => l != r,
                    TheoryBinOp::And => l && r,
                    TheoryBinOp::Or => l || r,
                    TheoryBinOp::Implies => !l || r,
                    _ => return None,
                };
                out.push(v);
            }
        }
    }
    out.pop()
}
