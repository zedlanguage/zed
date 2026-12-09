//! Constant folding, float `StrictIeee`/`Reals` rules, and failure-safe Boolean
//! identity rules for [`super::simplify::simplify()`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::arena::{SymArena, SymNode};
use super::deriv::{is_one_const, is_zero_const};
use super::simplify::nonzero_under;
use super::{
    AlgebraLaws, BinderAssumptions, MAX_EXACT_POW_BITS, SemanticChange, SymCarrier, SymId,
    SymRefusal, SymRewriteRule,
};

pub(crate) fn fold_constants_node(
    arena: &mut SymArena,
    node: &SymNode,
) -> Result<Option<SymId>, SymRefusal> {
    match *node {
        SymNode::Neg(a) => Ok(match arena.get(a).cloned() {
            Some(SymNode::ConstInt(n)) => Some(arena.int(n.neg())),
            Some(SymNode::ConstRat(r)) => Some(arena.rat(r.neg())),
            Some(SymNode::ConstF64(f)) => Some(arena.f64(CanonF64::new(-f.get()))),
            Some(SymNode::ConstF32(f)) => Some(arena.f32(CanonF32::new(-f.get()))),
            _ => None,
        }),
        SymNode::Not(a) => Ok(match arena.get(a) {
            Some(&SymNode::ConstBool(b)) => Some(arena.bool(!b)),
            _ => None,
        }),
        SymNode::Add(a, b)
        | SymNode::Sub(a, b)
        | SymNode::Mul(a, b)
        | SymNode::Div(a, b)
        | SymNode::Mod(a, b)
        | SymNode::Pow(a, b) => fold_binary_const(arena, node, a, b),
        SymNode::And(a, b) | SymNode::Or(a, b) | SymNode::Xor(a, b) => {
            Ok(match (arena.get(a), arena.get(b)) {
                (Some(&SymNode::ConstBool(x)), Some(&SymNode::ConstBool(y))) => Some(match node {
                    SymNode::And(_, _) => arena.bool(x && y),
                    SymNode::Or(_, _) => arena.bool(x || y),
                    _ => arena.bool(x ^ y),
                }),
                _ => None,
            })
        }
        _ => Ok(None),
    }
}

fn fold_binary_const(
    arena: &mut SymArena,
    node: &SymNode,
    a: SymId,
    b: SymId,
) -> Result<Option<SymId>, SymRefusal> {
    match (arena.get(a).cloned(), arena.get(b).cloned()) {
        (Some(SymNode::ConstInt(x)), Some(SymNode::ConstInt(y))) => {
            let res = match node {
                SymNode::Add(_, _) => x.add(&y),
                SymNode::Sub(_, _) => x.sub(&y),
                SymNode::Mul(_, _) => x.mul(&y),
                SymNode::Div(_, _) => x.div_euclid(&y).map_err(|_| SymRefusal::DivisionByZero)?,
                SymNode::Mod(_, _) => x.rem_positive(&y).map_err(|_| SymRefusal::DivisionByZero)?,
                _ => {
                    if y.is_negative() {
                        return Ok(None);
                    }
                    x.pow_checked(&y, MAX_EXACT_POW_BITS).map_err(|_| {
                        SymRefusal::NumericOverflow {
                            max_bits: MAX_EXACT_POW_BITS,
                        }
                    })?
                }
            };
            Ok(Some(arena.int(res)))
        }
        (Some(SymNode::ConstRat(x)), Some(SymNode::ConstRat(y))) => {
            let res = match node {
                SymNode::Add(_, _) => x.add(&y),
                SymNode::Sub(_, _) => x.sub(&y),
                SymNode::Mul(_, _) => x.mul(&y),
                SymNode::Div(_, _) => x.div(&y).map_err(|_| SymRefusal::DivisionByZero)?,
                SymNode::Pow(_, _) if y.is_integer() => x
                    .pow_checked(y.num_ref(), MAX_EXACT_POW_BITS)
                    .map_err(|e| match e {
                        zed_num::NumError::DivisionByZero => SymRefusal::DivisionByZero,
                        _ => SymRefusal::NumericOverflow {
                            max_bits: MAX_EXACT_POW_BITS,
                        },
                    })?,
                _ => return Ok(None),
            };
            Ok(Some(arena.rat(res)))
        }
        (Some(SymNode::ConstF64(x)), Some(SymNode::ConstF64(y))) => {
            let v = eval_float_bin(node, x.get(), y.get());
            Ok(v.map(|f| arena.f64(CanonF64::new(f))))
        }
        (Some(SymNode::ConstF32(x)), Some(SymNode::ConstF32(y))) => {
            let v = eval_float_bin_f32(node, x.get(), y.get());
            Ok(v.map(|f| arena.f32(CanonF32::new(f))))
        }
        _ => Ok(None),
    }
}

fn eval_float_bin(node: &SymNode, x: f64, y: f64) -> Option<f64> {
    match node {
        SymNode::Add(_, _) => Some(x + y),
        SymNode::Sub(_, _) => Some(x - y),
        SymNode::Mul(_, _) => Some(x * y),
        SymNode::Div(_, _) => Some(x / y),
        _ => None,
    }
}

fn eval_float_bin_f32(node: &SymNode, x: f32, y: f32) -> Option<f32> {
    match node {
        SymNode::Add(_, _) => Some(x + y),
        SymNode::Sub(_, _) => Some(x - y),
        SymNode::Mul(_, _) => Some(x * y),
        SymNode::Div(_, _) => Some(x / y),
        _ => None,
    }
}

pub(crate) fn rewrite_float_node(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    assumptions: &BinderAssumptions,
    laws: AlgebraLaws,
    may_fail: &FastHashMap<SymId, bool>,
) -> (SymId, Option<SymRewriteRule>, SemanticChange) {
    if let Some(exact) = rewrite_float_strict_ieee(arena, node) {
        return (
            exact,
            Some(SymRewriteRule::AlgebraicIdentity),
            SemanticChange::Exact,
        );
    }
    if laws == AlgebraLaws::StrictIeee {
        return (id, None, SemanticChange::Exact);
    }
    if let Some(real) = rewrite_float_reals(arena, node, carrier, assumptions, may_fail) {
        return (
            real,
            Some(SymRewriteRule::FloatRealLaw),
            SemanticChange::FloatRealLaws,
        );
    }
    (id, None, SemanticChange::Exact)
}

fn rewrite_float_strict_ieee(arena: &SymArena, node: &SymNode) -> Option<SymId> {
    match *node {
        SymNode::Neg(a) => match arena.get(a) {
            Some(&SymNode::Neg(inner)) => Some(inner),
            _ => None,
        },
        SymNode::Mul(a, b) if is_one_const(arena, a) => Some(b),
        SymNode::Mul(a, b) | SymNode::Div(a, b) if is_one_const(arena, b) => Some(a),
        _ => None,
    }
}

fn rewrite_float_reals(
    arena: &mut SymArena,
    node: &SymNode,
    carrier: SymCarrier,
    assumptions: &BinderAssumptions,
    may_fail: &FastHashMap<SymId, bool>,
) -> Option<SymId> {
    let pure = |k: SymId| !may_fail.get(&k).copied().unwrap_or(false);
    match *node {
        SymNode::Add(a, b) => {
            if is_zero_const(arena, a) {
                Some(b)
            } else if is_zero_const(arena, b) {
                Some(a)
            } else {
                fold_assoc_add(arena, a, b)
            }
        }
        SymNode::Sub(a, b) => {
            if is_zero_const(arena, b) {
                Some(a)
            } else if a == b && pure(a) {
                Some(arena.zero_of(carrier))
            } else {
                None
            }
        }
        SymNode::Mul(a, b) => {
            if (is_zero_const(arena, a) && pure(b)) || (is_zero_const(arena, b) && pure(a)) {
                Some(arena.zero_of(carrier))
            } else {
                fold_assoc_mul(arena, a, b)
            }
        }
        SymNode::Div(a, b)
            if pure(b) && nonzero_under(arena, b, assumptions, AlgebraLaws::Reals) =>
        {
            if a == b {
                return Some(arena.one_of(carrier));
            }
            match arena.get(a) {
                Some(&SymNode::Mul(x, y)) if y == b => Some(x),
                Some(&SymNode::Mul(x, y)) if x == b => Some(y),
                _ => None,
            }
        }
        SymNode::Pow(a, b) => {
            if is_zero_const(arena, b) && pure(a) {
                Some(arena.one_of(carrier))
            } else if is_one_const(arena, b) {
                Some(a)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn rewrite_bool_node(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    may_fail: &FastHashMap<SymId, bool>,
) -> (SymId, Option<SymRewriteRule>, SemanticChange) {
    let ok = |out: SymId, rule: SymRewriteRule| (out, Some(rule), SemanticChange::Exact);
    let pure = |k: SymId| !may_fail.get(&k).copied().unwrap_or(false);
    match *node {
        SymNode::Not(a) => {
            if let Some(&SymNode::Not(inner)) = arena.get(a) {
                return ok(inner, SymRewriteRule::BoolDoubleNeg);
            }
        }
        SymNode::And(a, b) => {
            if let Some(out) = rewrite_bool_and_or(arena, carrier, may_fail, a, b, false) {
                return ok(out, SymRewriteRule::BoolIdentity);
            }
        }
        SymNode::Or(a, b) => {
            if let Some(out) = rewrite_bool_and_or(arena, carrier, may_fail, a, b, true) {
                return ok(out, SymRewriteRule::BoolIdentity);
            }
        }
        SymNode::Xor(a, b) => {
            if is_bool_false(arena, carrier, a) {
                return ok(b, SymRewriteRule::BoolIdentity);
            }
            if is_bool_false(arena, carrier, b) {
                return ok(a, SymRewriteRule::BoolIdentity);
            }
            if is_bool_true(arena, carrier, a) {
                return ok(arena.not(b), SymRewriteRule::BoolIdentity);
            }
            if is_bool_true(arena, carrier, b) {
                return ok(arena.not(a), SymRewriteRule::BoolIdentity);
            }
            if a == b && pure(a) {
                return ok(
                    bool_const(arena, carrier, false),
                    SymRewriteRule::BoolIdentity,
                );
            }
        }
        _ => {}
    }
    (id, None, SemanticChange::Exact)
}

fn rewrite_bool_and_or(
    arena: &mut SymArena,
    carrier: SymCarrier,
    may_fail: &FastHashMap<SymId, bool>,
    a: SymId,
    b: SymId,
    is_or: bool,
) -> Option<SymId> {
    let (id_val, abs_val) = (!is_or, is_or);
    let pure = |k: SymId| !may_fail.get(&k).copied().unwrap_or(false);
    if is_bool_val(arena, carrier, a, id_val) {
        return Some(b);
    }
    if is_bool_val(arena, carrier, a, abs_val) && (carrier == SymCarrier::Bool || pure(b)) {
        return Some(bool_const(arena, carrier, abs_val));
    }
    if is_bool_val(arena, carrier, b, id_val) {
        return Some(a);
    }
    if is_bool_val(arena, carrier, b, abs_val) && pure(a) {
        return Some(bool_const(arena, carrier, abs_val));
    }
    if a == b && pure(a) {
        return Some(a);
    }
    None
}

fn is_bool_val(arena: &SymArena, carrier: SymCarrier, id: SymId, val: bool) -> bool {
    if val {
        is_bool_true(arena, carrier, id)
    } else {
        is_bool_false(arena, carrier, id)
    }
}

pub(crate) fn fold_assoc_add(arena: &mut SymArena, a: SymId, b: SymId) -> Option<SymId> {
    for (inner, outer) in [(a, b), (b, a)] {
        if let Some(&SymNode::Add(left, right)) = arena.get(inner) {
            for (x, c) in [(left, right), (right, left)] {
                if let Some(merged) = add_consts(arena, c, outer) {
                    return Some(arena.add(x, merged));
                }
            }
        }
    }
    None
}

pub(crate) fn fold_assoc_mul(arena: &mut SymArena, a: SymId, b: SymId) -> Option<SymId> {
    for (inner, outer) in [(a, b), (b, a)] {
        if let Some(&SymNode::Mul(left, right)) = arena.get(inner) {
            for (x, c) in [(left, right), (right, left)] {
                if let Some(merged) = mul_consts(arena, c, outer) {
                    return Some(arena.mul(x, merged));
                }
            }
        }
    }
    None
}

fn add_consts(arena: &mut SymArena, a: SymId, b: SymId) -> Option<SymId> {
    match (arena.get(a).cloned(), arena.get(b).cloned()) {
        (Some(SymNode::ConstInt(x)), Some(SymNode::ConstInt(y))) => Some(arena.int(x.add(&y))),
        (Some(SymNode::ConstRat(x)), Some(SymNode::ConstRat(y))) => Some(arena.rat(x.add(&y))),
        (Some(SymNode::ConstF64(x)), Some(SymNode::ConstF64(y))) => {
            Some(arena.f64(CanonF64::new(x.get() + y.get())))
        }
        (Some(SymNode::ConstF32(x)), Some(SymNode::ConstF32(y))) => {
            Some(arena.f32(CanonF32::new(x.get() + y.get())))
        }
        _ => None,
    }
}

fn mul_consts(arena: &mut SymArena, a: SymId, b: SymId) -> Option<SymId> {
    match (arena.get(a).cloned(), arena.get(b).cloned()) {
        (Some(SymNode::ConstInt(x)), Some(SymNode::ConstInt(y))) => Some(arena.int(x.mul(&y))),
        (Some(SymNode::ConstRat(x)), Some(SymNode::ConstRat(y))) => Some(arena.rat(x.mul(&y))),
        (Some(SymNode::ConstF64(x)), Some(SymNode::ConstF64(y))) => {
            Some(arena.f64(CanonF64::new(x.get() * y.get())))
        }
        (Some(SymNode::ConstF32(x)), Some(SymNode::ConstF32(y))) => {
            Some(arena.f32(CanonF32::new(x.get() * y.get())))
        }
        _ => None,
    }
}

pub(crate) fn is_bool_false(arena: &SymArena, carrier: SymCarrier, id: SymId) -> bool {
    match (carrier, arena.get(id)) {
        (SymCarrier::Bool, Some(SymNode::ConstBool(false))) => true,
        (SymCarrier::Int, Some(SymNode::ConstInt(n))) => n.is_zero(),
        _ => false,
    }
}

pub(crate) fn is_bool_true(arena: &SymArena, carrier: SymCarrier, id: SymId) -> bool {
    match (carrier, arena.get(id)) {
        (SymCarrier::Bool, Some(SymNode::ConstBool(true))) => true,
        (SymCarrier::Int, Some(SymNode::ConstInt(n))) => *n == Int::from(-1),
        _ => false,
    }
}

pub(crate) fn bool_const(arena: &mut SymArena, carrier: SymCarrier, val: bool) -> SymId {
    match carrier {
        SymCarrier::Int => arena.int(if val { Int::from(-1) } else { Int::zero() }),
        _ => arena.bool(val),
    }
}

pub(super) fn is_neg_one_const(arena: &SymArena, id: SymId) -> bool {
    match arena.get(id) {
        Some(SymNode::ConstInt(n)) => *n == Int::from(-1),
        Some(SymNode::ConstRat(r)) => *r == Rat::from_int(Int::from(-1)),
        _ => false,
    }
}
