//! Strictly iterative canonical affine `@measure(e)` extractor feeding
//! [`crate::rec_effects`] certificate synthesis (`R4-02a/term-verify`).

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_verify::AffineMeasure;

enum AffOp {
    Eval(ExprId),
    Neg,
    Add,
    Sub,
    Mul,
}

type AffVal = (FastHashMap<u32, Int>, Int);

/// Iteratively extracts a canonical [`AffineMeasure`] over `param_names` from
/// an explicit `@measure(e)` / `@decreases(e)` expression.
pub(crate) fn extract_affine_measure(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    param_names: &[SymId],
    is_method: bool,
) -> Option<AffineMeasure> {
    let mut stack = vec![AffOp::Eval(root)];
    let mut vals: Vec<AffVal> = Vec::new();

    while let Some(op) = stack.pop() {
        match op {
            AffOp::Eval(eid) => {
                eval_affine_node(
                    ast,
                    interner,
                    eid,
                    param_names,
                    is_method,
                    &mut stack,
                    &mut vals,
                )?;
            }
            AffOp::Neg => {
                if let Some((mut m, c)) = vals.pop() {
                    for coeff in m.values_mut() {
                        *coeff = coeff.neg();
                    }
                    vals.push((m, c.neg()));
                }
            }
            AffOp::Add => combine_add_sub(&mut vals, false),
            AffOp::Sub => combine_add_sub(&mut vals, true),
            AffOp::Mul => combine_mul(&mut vals)?,
        }
    }

    let (map, constant) = vals.pop()?;
    let mut terms: Vec<(u32, Int)> = map.into_iter().filter(|(_, c)| !c.is_zero()).collect();
    terms.sort_unstable_by_key(|(v, _)| *v);
    Some(AffineMeasure { terms, constant })
}

fn eval_affine_node(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    param_names: &[SymId],
    is_method: bool,
    stack: &mut Vec<AffOp>,
    vals: &mut Vec<AffVal>,
) -> Option<()> {
    match ast.expr(eid)? {
        Expr::Int(sym) => {
            let s = interner.resolve(*sym)?.replace('_', "");
            let val = Int::from(s.parse::<i128>().ok()?);
            vals.push((FastHashMap::default(), val));
        }
        Expr::Name(sym) => {
            let idx = param_names.iter().position(|p| p == sym)? as u32;
            let mut m = FastHashMap::default();
            m.insert(idx, Int::one());
            vals.push((m, Int::zero()));
        }
        Expr::This if is_method && !param_names.is_empty() => {
            let mut m = FastHashMap::default();
            m.insert(0, Int::one());
            vals.push((m, Int::zero()));
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            stack.push(AffOp::Neg);
            stack.push(AffOp::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            let next = match op {
                BinOp::Add => AffOp::Add,
                BinOp::Sub => AffOp::Sub,
                BinOp::Mul => AffOp::Mul,
                _ => return None,
            };
            stack.push(next);
            stack.push(AffOp::Eval(*rhs));
            stack.push(AffOp::Eval(*lhs));
        }
        _ => return None,
    }
    Some(())
}

fn combine_add_sub(vals: &mut Vec<AffVal>, subtract: bool) {
    if let (Some((r_m, r_c)), Some((mut l_m, l_c))) = (vals.pop(), vals.pop()) {
        for (k, v) in r_m {
            let delta = if subtract { v.neg() } else { v };
            let next = l_m
                .get(&k)
                .map_or_else(|| delta.clone(), |old| old.add(&delta));
            if next.is_zero() {
                l_m.remove(&k);
            } else {
                l_m.insert(k, next);
            }
        }
        let c = if subtract {
            l_c.sub(&r_c)
        } else {
            l_c.add(&r_c)
        };
        vals.push((l_m, c));
    }
}

fn combine_mul(vals: &mut Vec<AffVal>) -> Option<()> {
    let (Some((r_m, r_c)), Some((l_m, l_c))) = (vals.pop(), vals.pop()) else {
        return None;
    };
    let (mut vec_m, vec_c, scale) = if l_m.is_empty() {
        (r_m, r_c, l_c)
    } else if r_m.is_empty() {
        (l_m, l_c, r_c)
    } else {
        return None;
    };
    if scale.is_zero() {
        vals.push((FastHashMap::default(), Int::zero()));
    } else {
        for coeff in vec_m.values_mut() {
            *coeff = coeff.mul(&scale);
        }
        vals.push((vec_m, vec_c.mul(&scale)));
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::FileId;
    use zed_syntax::parse_expr;

    use super::extract_affine_measure;

    fn parse_and_extract(
        src: &str,
        params: &[&str],
        is_method: bool,
    ) -> Option<zed_verify::AffineMeasure> {
        let mut interner = Interner::new();
        let p_syms: Vec<_> = params.iter().map(|s| interner.intern(s)).collect();
        let (arena, root, errors) = parse_expr(FileId(0), src, &mut interner);
        assert!(errors.is_empty(), "{errors:?}");
        extract_affine_measure(&arena, &interner, root, &p_syms, is_method)
    }

    #[test]
    fn affine_extractor_covers_ops_cancellation_method_this_and_budget() {
        assert_eq!(
            parse_and_extract("2 * x - (-y) + 3 * 0 + (x - x) + 1", &["x", "y"], false),
            Some(zed_verify::AffineMeasure {
                terms: vec![(0, Int::from(2)), (1, Int::one())],
                constant: Int::one(),
            })
        );
        assert_eq!(
            parse_and_extract("x * 4 - 2", &["x"], false),
            Some(zed_verify::AffineMeasure {
                terms: vec![(0, Int::from(4))],
                constant: Int::from(-2),
            })
        );
        assert_eq!(
            parse_and_extract("0 * x + 5", &["x"], false),
            Some(zed_verify::AffineMeasure {
                terms: Vec::new(),
                constant: Int::from(5),
            })
        );
        assert_eq!(
            parse_and_extract("this + k", &["Self", "k"], true),
            Some(zed_verify::AffineMeasure {
                terms: vec![(0, Int::one()), (1, Int::one())],
                constant: Int::zero(),
            })
        );

        // Nonlinear product, unsupported division, unknown variable, and non-method `this` rejected.
        assert!(parse_and_extract("x * y", &["x", "y"], false).is_none());
        assert!(parse_and_extract("x div 2", &["x"], false).is_none());
        assert!(parse_and_extract("z + 1", &["x"], false).is_none());
        assert!(parse_and_extract("this", &["x"], false).is_none());
        // Deep 200-term affine expression succeeds without any arbitrary node cutoff.
        let deep = vec!["1"; 200].join(" + ");
        assert_eq!(
            parse_and_extract(&deep, &["x"], false),
            Some(zed_verify::AffineMeasure {
                terms: Vec::new(),
                constant: Int::from(200),
            })
        );
    }
}
