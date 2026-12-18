//! Bit-exact IEEE-754 scalar primitive rewrites for reverse-mode AD cleanup
//! (`a + (-b) -> a - b`, `a - (-b) -> a + b`, `(-a) * (-b) -> a * b`,
//! `x * -1 -> -x`, `x / -1 -> -x`, `x * 2 -> x + x`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ConstVal, PrimOp, Purity, ValueId, ZirModule};

use crate::ad_opt::cleanup_pred::{has_atom_union, is_const_neg_one, is_const_two, same_edge_type};

/// Bit-exact primitive rewrite replacing a pure scalar node's operator and inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PrimRewrite {
    pub(crate) op: PrimOp,
    pub(crate) lhs: ValueId,
    pub(crate) rhs: Option<ValueId>,
}

pub(super) fn try_rewrite_scalar_prim(
    src: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    reg_vals: &FastHashSet<ValueId>,
    consts: &FastHashMap<ValueId, ConstVal>,
    negs: &FastHashMap<ValueId, ValueId>,
) -> Option<PrimRewrite> {
    let pure_scalar = src
        .edge_fact(out)
        .is_some_and(|f| f.purity == Purity::Pure && !has_atom_union(&f.ty));
    if !pure_scalar {
        return None;
    }
    let ok = |v: ValueId| reg_vals.contains(&v) && same_edge_type(src, v, out);
    match (op, ins) {
        (PrimOp::Add, &[a, b]) => rewrite_add(a, b, negs, &ok),
        (PrimOp::Sub, &[a, b]) => {
            if let Some(&y) = negs.get(&b)
                && ok(a)
                && ok(y)
            {
                return Some(PrimRewrite {
                    op: PrimOp::Add,
                    lhs: a,
                    rhs: Some(y),
                });
            }
            None
        }
        (PrimOp::Mul, &[a, b]) => rewrite_mul(a, b, consts, negs, &ok),
        (PrimOp::Div, &[a, b]) if is_const_neg_one(consts, b) && ok(a) => Some(PrimRewrite {
            op: PrimOp::Neg,
            lhs: a,
            rhs: None,
        }),
        _ => None,
    }
}

fn rewrite_add(
    a: ValueId,
    b: ValueId,
    negs: &FastHashMap<ValueId, ValueId>,
    ok: &impl Fn(ValueId) -> bool,
) -> Option<PrimRewrite> {
    if let Some(&y) = negs.get(&b)
        && ok(a)
        && ok(y)
    {
        return Some(PrimRewrite {
            op: PrimOp::Sub,
            lhs: a,
            rhs: Some(y),
        });
    }
    if let Some(&x) = negs.get(&a)
        && ok(b)
        && ok(x)
    {
        return Some(PrimRewrite {
            op: PrimOp::Sub,
            lhs: b,
            rhs: Some(x),
        });
    }
    None
}

fn rewrite_mul(
    a: ValueId,
    b: ValueId,
    consts: &FastHashMap<ValueId, ConstVal>,
    negs: &FastHashMap<ValueId, ValueId>,
    ok: &impl Fn(ValueId) -> bool,
) -> Option<PrimRewrite> {
    if let (Some(&x), Some(&y)) = (negs.get(&a), negs.get(&b))
        && ok(x)
        && ok(y)
    {
        return Some(PrimRewrite {
            op: PrimOp::Mul,
            lhs: x,
            rhs: Some(y),
        });
    }
    if is_const_neg_one(consts, b) && ok(a) {
        return Some(PrimRewrite {
            op: PrimOp::Neg,
            lhs: a,
            rhs: None,
        });
    }
    if is_const_neg_one(consts, a) && ok(b) {
        return Some(PrimRewrite {
            op: PrimOp::Neg,
            lhs: b,
            rhs: None,
        });
    }
    if is_const_two(consts, b) && ok(a) {
        return Some(PrimRewrite {
            op: PrimOp::Add,
            lhs: a,
            rhs: Some(a),
        });
    }
    if is_const_two(consts, a) && ok(b) {
        return Some(PrimRewrite {
            op: PrimOp::Add,
            lhs: b,
            rhs: Some(b),
        });
    }
    None
}
