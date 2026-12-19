//! Iterative sparse integer polynomial & `zed-domains` interval comparison
//! helpers for surface obligation discharge.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_domains::{Bound, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, Param, Pat, Type, TypeId, UnaryOp};

use super::model::SurfaceGrade;
use super::surface_eval::SurfaceEvalOutcome;

pub(super) type Poly = BTreeMap<Vec<(u32, u32)>, Int>;

pub(super) fn ast_to_poly(ast: &AstArena, root: ExprId, interner: &Interner) -> Option<Poly> {
    ast_to_poly_with_vars(ast, root, interner, None)
}

pub(super) fn ast_to_poly_with_vars(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    vars: Option<&FastHashSet<u32>>,
) -> Option<Poly> {
    enum PolyOp {
        Add,
        Sub,
        Mul,
    }
    enum Step {
        Visit(ExprId),
        Neg,
        Bin(PolyOp),
    }
    let mut stack = vec![Step::Visit(root)];
    let mut vals: Vec<Poly> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(id) => match ast.expr(id)? {
                Expr::Int(sym) => {
                    let n = parse_int_sym(*sym, interner)?;
                    let mut p = BTreeMap::new();
                    if !n.is_zero() {
                        p.insert(Vec::new(), n);
                    }
                    vals.push(p);
                }
                Expr::Name(sym) if vars.is_none_or(|v| v.contains(&sym.raw())) => {
                    let mut p = BTreeMap::new();
                    p.insert(vec![(sym.raw(), 1)], Int::one());
                    vals.push(p);
                }
                Expr::Unary {
                    op: UnaryOp::Neg,
                    operand,
                } => {
                    stack.push(Step::Neg);
                    stack.push(Step::Visit(*operand));
                }
                Expr::Binary { op, lhs, rhs } => {
                    let next = match op {
                        BinOp::Add => PolyOp::Add,
                        BinOp::Sub => PolyOp::Sub,
                        BinOp::Mul => PolyOp::Mul,
                        _ => return None,
                    };
                    stack.push(Step::Bin(next));
                    stack.push(Step::Visit(*rhs));
                    stack.push(Step::Visit(*lhs));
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
                    PolyOp::Add => poly_add(&a, &b),
                    PolyOp::Sub => poly_sub(&a, &b),
                    PolyOp::Mul => poly_mul(&a, &b)?,
                };
                vals.push(res);
            }
        }
    }
    vals.pop()
}

pub(super) fn poly_add(a: &Poly, b: &Poly) -> Poly {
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
        }
    }
    out
}

pub(super) fn poly_sub(a: &Poly, b: &Poly) -> Poly {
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
        }
    }
    out
}

fn poly_mul(a: &Poly, b: &Poly) -> Option<Poly> {
    let mut out: Poly = BTreeMap::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let mut m = m1.clone();
            for &(v, e) in m2 {
                if let Some(slot) = m.iter_mut().find(|(k, _)| *k == v) {
                    slot.1 = slot.1.checked_add(e)?;
                } else {
                    m.push((v, e));
                }
            }
            m.sort_unstable_by_key(|&(v, _)| v);
            let prod = c1.mul(c2);
            let next = match out.get(&m) {
                Some(prev) => prev.add(&prod),
                None => prod,
            };
            if next.is_zero() {
                out.remove(&m);
            } else {
                out.insert(m, next);
            }
            if out.len() > 256 {
                return None;
            }
        }
    }
    Some(out)
}

pub(super) fn is_exact_int_type_name(name: &str) -> bool {
    matches!(
        name,
        "int" | "i8" | "i16" | "i32" | "i64" | "i128" | "u8" | "u16" | "u32" | "u64" | "u128"
    )
}

pub(super) fn is_unsigned_int_type_name(name: &str) -> bool {
    matches!(name, "u8" | "u16" | "u32" | "u64" | "u128")
}

pub(super) fn is_exact_numeric_carrier(name: &str) -> bool {
    name == "rat" || is_exact_int_type_name(name)
}

pub(super) fn is_float_type_name(name: &str) -> bool {
    matches!(name, "f64" | "f32" | "f16" | "bf16")
}

pub(super) fn poly_vars_bound(p: &Poly, bound: &FastHashSet<u32>) -> bool {
    p.keys()
        .all(|mono| mono.iter().all(|(raw, _)| bound.contains(raw)))
}

pub(super) fn sample_poly_ne_zero(
    ast: &AstArena,
    diff: &Poly,
    params: &[Param],
    interner: &Interner,
) -> Option<String> {
    let any_unsigned = params
        .iter()
        .any(|p| param_type_name(ast, p, interner).is_some_and(is_unsigned_int_type_name));
    let bases: &[i64] = if any_unsigned {
        &[0, 1, 2, 3]
    } else {
        &[0, 1, 2, -1]
    };
    for &base in bases {
        let mut env: FastHashMap<u32, Int> = FastHashMap::default();
        for (i, p) in params.iter().enumerate() {
            env.insert(p.name.raw(), Int::from(base + (i as i64)));
        }
        let mut acc = Int::zero();
        for (mono, coeff) in diff {
            let mut term = coeff.clone();
            for &(raw, exp) in mono {
                let v = env.get(&raw).cloned().unwrap_or_else(Int::zero);
                for _ in 0..exp {
                    term = term.mul(&v);
                }
            }
            acc = acc.add(&term);
        }
        if !acc.is_zero() {
            let parts: Vec<String> = params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    format!(
                        "{}={}",
                        interner.resolve(p.name).unwrap_or("_"),
                        base + (i as i64)
                    )
                })
                .collect();
            return Some(parts.join(", "));
        }
    }
    None
}

pub(super) fn build_param_intervals(
    ast: &AstArena,
    params: &[Param],
    interner: &Interner,
) -> FastHashMap<u32, Interval> {
    let mut map = FastHashMap::default();
    for p in params {
        let iv = match param_type_name(ast, p, interner) {
            Some("u8") => {
                Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(Int::from(255)))
            }
            Some("u16") => {
                Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(Int::from(65_535)))
            }
            Some("u32" | "u64" | "u128") => Interval::at_least(Int::zero()),
            _ => {
                p.ty.and_then(|ty| crate::contracts::integer_domain(ast, interner, ty))
                    .unwrap_or_else(Interval::top)
            }
        };
        map.insert(p.name.raw(), iv);
    }
    map
}

/// Inspects an `@exhaustive` target expression (strictly requiring an `Expr::Match`
/// with unguarded catch-all or complete unguarded `bool` coverage; refutes missing
/// `bool` arm and returns `Open` for non-matches or incomplete patterns).
pub(super) fn check_exhaustive_expr(ast: &AstArena, root: ExprId) -> SurfaceEvalOutcome {
    let mut cur = root;
    while let Some(next) = match ast.expr(cur) {
        Some(Expr::Annotated { expr, .. }) => Some(*expr),
        Some(Expr::Block {
            stmts,
            tail: Some(expr),
        }) if stmts.is_empty() => Some(*expr),
        _ => None,
    } {
        cur = next;
    }
    let Some(Expr::Match { arms, .. }) = ast.expr(cur) else {
        return SurfaceEvalOutcome::Open;
    };
    let mut has_catch_all = false;
    let mut saw_true = false;
    let mut saw_false = false;
    let mut saw_other_pat = false;
    let mut stack = Vec::new();
    for arm in arms {
        if arm.guard.is_some() {
            continue;
        }
        stack.push(arm.pat);
        while let Some(pid) = stack.pop() {
            match ast.pat(pid) {
                Some(Pat::Wild | Pat::Name(_)) => has_catch_all = true,
                Some(Pat::Bool(true)) => saw_true = true,
                Some(Pat::Bool(false)) => saw_false = true,
                Some(Pat::Or(items)) => stack.extend(items.iter().copied()),
                _ => saw_other_pat = true,
            }
        }
    }
    if has_catch_all || (saw_true && saw_false && !saw_other_pat) {
        return SurfaceEvalOutcome::Proved(SurfaceGrade::CheckedExhaustive);
    }
    if !saw_other_pat && (saw_true ^ saw_false) {
        let missing = if saw_true { "false" } else { "true" };
        return SurfaceEvalOutcome::Refuted {
            witness: format!(
                "non-exhaustive `@exhaustive match`: missing unguarded `{missing}` arm"
            ),
        };
    }
    SurfaceEvalOutcome::Open
}

pub(super) fn check_interval_cmp(
    op: BinOp,
    pl: &Poly,
    pr: &Poly,
    intervals: &FastHashMap<u32, Interval>,
) -> bool {
    let diff = match op {
        BinOp::Eq | BinOp::Ge | BinOp::Gt => poly_sub(pl, pr),
        BinOp::Le | BinOp::Lt => poly_sub(pr, pl),
        _ => return false,
    };
    let mut acc = Interval::singleton(Int::zero());
    for (mono, coeff) in &diff {
        let mut term = Interval::singleton(coeff.clone());
        for &(raw, exp) in mono {
            let base = intervals.get(&raw).cloned().unwrap_or_else(Interval::top);
            for _ in 0..exp {
                term = term.mul(&base);
            }
        }
        acc = acc.add(&term);
    }
    if op == BinOp::Eq {
        return acc.as_singleton().is_some_and(Int::is_zero);
    }
    let need = if matches!(op, BinOp::Gt | BinOp::Lt) {
        Int::one()
    } else {
        Int::zero()
    };
    matches!(acc.lo(), Some(Bound::Finite(lo)) if *lo >= need)
}

pub(super) fn parse_int_sym(sym: SymId, interner: &Interner) -> Option<Int> {
    let raw = interner.resolve(sym)?;
    let bytes = raw.as_bytes();
    let (neg, rest) = if bytes.first() == Some(&b'-') {
        (true, &bytes[1..])
    } else {
        (false, bytes)
    };
    let ten = Int::from(10i64);
    let mut acc = Int::zero();
    let mut saw_digit = false;
    for &b in rest {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        saw_digit = true;
        acc = acc.mul(&ten).add(&Int::from(i64::from(b - b'0')));
    }
    saw_digit.then(|| if neg { acc.neg() } else { acc })
}

pub(super) fn param_type_name<'a>(
    ast: &AstArena,
    param: &Param,
    interner: &'a Interner,
) -> Option<&'a str> {
    type_name(ast, param.ty?, interner)
}

pub(super) fn type_name<'a>(
    ast: &AstArena,
    mut ty: TypeId,
    interner: &'a Interner,
) -> Option<&'a str> {
    while let Some(Type::Range { base, .. }) = ast.ty(ty) {
        ty = *base;
    }
    match ast.ty(ty)? {
        Type::Name(path) => interner.resolve(*path.last()?),
        _ => None,
    }
}

/// Returns `true` iff `root` is guaranteed total and reflexive under `==`
/// (every leaf is an exact non-float literal or a parameter whose type cannot
/// contain IEEE floating-point `NaN`, and every operator is exact total).
pub(super) fn reflexive_safe(
    ast: &AstArena,
    root: ExprId,
    params: &[Param],
    interner: &Interner,
) -> bool {
    let safe_params: FastHashSet<SymId> = params
        .iter()
        .filter(|p| {
            p.ty.is_some_and(|tid| type_is_exact_reflexive(ast, tid, interner))
        })
        .map(|p| p.name)
        .collect();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        let Some(expr) = ast.expr(id) else {
            return false;
        };
        match expr {
            Expr::Int(_) | Expr::Rat(_) | Expr::Bool(_) | Expr::String(_) | Expr::Atom(_) => {}
            Expr::Name(sym) => {
                if !safe_params.contains(sym) {
                    return false;
                }
            }
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::Not,
                operand,
            } => stack.push(*operand),
            Expr::Binary {
                op:
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::IntDiv
                    | BinOp::Mod
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or,
                lhs,
                rhs,
            } => {
                stack.push(*rhs);
                stack.push(*lhs);
            }
            Expr::Tuple(xs) | Expr::Array(xs) => stack.extend(xs.iter().copied()),
            Expr::Annotated { expr: inner, .. } => stack.push(*inner),
            Expr::Block {
                stmts,
                tail: Some(t),
            } if stmts.is_empty() => stack.push(*t),
            _ => return false,
        }
    }
    true
}

fn type_is_exact_reflexive(ast: &AstArena, root: TypeId, interner: &Interner) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            return false;
        };
        match ty {
            Type::Name(path) => {
                let Some(name) = path.last().and_then(|s| interner.resolve(*s)) else {
                    return false;
                };
                if !is_exact_int_type_name(name)
                    && !matches!(name, "bool" | "rat" | "Utf8String" | "char" | "byte")
                {
                    return false;
                }
            }
            Type::Array(elem) | Type::Range { base: elem, .. } => stack.push(*elem),
            Type::Tuple(xs) => stack.extend(xs.iter().copied()),
            _ => return false,
        }
    }
    true
}
