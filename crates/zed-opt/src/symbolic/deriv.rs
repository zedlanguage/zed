//! Iterative DAG-memoized symbolic differentiation (`derivative`, `§9.1`).
//!
//! Differentiates pure numeric symbolic DAGs with respect to positional binder
//! `var_idx` using exact sum, difference, product, quotient, chain, power, and
//! elementary transcendental (`exp`, `log`, `sin`, `cos`) rules. Shared DAG
//! subexpressions are differentiated once in `O(|DAG|)` time.

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap};
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::arena::{SymArena, SymNode};

use super::{
    AlgebraLaws, SemanticChange, SymCarrier, SymId, SymRefusal, SymRewriteRule, SymRewriteStep,
    SymRewriteTrace, SymTransformResult, WorkBudget,
};

/// Computes the exact symbolic partial derivative `d(root)/d(v_{var_idx})`.
pub fn derivative(
    arena: &mut SymArena,
    root: SymId,
    var_idx: u32,
    laws: AlgebraLaws,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    let initial = arena
        .digest(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let order = collect_postorder(arena, root, budget)?;
    let mut deriv_of: FastHashMap<SymId, SymId> = FastHashMap::default();
    let mut steps = Vec::new();
    let mut sem = SemanticChange::Exact;

    for id in order {
        let node = arena
            .get(id)
            .cloned()
            .ok_or(SymRefusal::InvalidSymId { id })?;
        let carrier = arena.carrier(id).unwrap_or(SymCarrier::Int);
        if !carrier.is_numeric() {
            return Err(SymRefusal::CarrierMismatch {
                expected: SymCarrier::Rat,
                found: carrier,
            });
        }
        let fold_zeros = carrier.is_exact_numeric() || laws == AlgebraLaws::Reals;
        let (d_id, rule, used_reals) =
            diff_node(arena, id, &node, carrier, var_idx, &deriv_of, fold_zeros)?;
        let step_sem = if used_reals {
            SemanticChange::FloatRealLaws
        } else {
            SemanticChange::Exact
        };
        sem = sem.join(step_sem);
        let before = arena.digest(id).unwrap_or(Digest::ZERO);
        let after = arena.digest(d_id).unwrap_or(Digest::ZERO);
        steps.push(SymRewriteStep {
            rule,
            before,
            after,
            semantic_change: step_sem,
        });
        deriv_of.insert(id, d_id);
    }
    let expr = deriv_of
        .get(&root)
        .copied()
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let final_digest = arena.digest(expr).unwrap_or(Digest::ZERO);
    Ok(SymTransformResult {
        expr,
        trace: SymRewriteTrace {
            initial,
            final_digest,
            semantic_change: sem,
            steps,
        },
    })
}

fn collect_postorder(
    arena: &SymArena,
    root: SymId,
    budget: WorkBudget,
) -> Result<Vec<SymId>, SymRefusal> {
    let mut state: FastHashMap<SymId, bool> = FastHashMap::default();
    let mut stack = vec![(root, false)];
    let mut order = Vec::new();
    let mut children = Vec::with_capacity(2);
    let node_cap = budget.limit().saturating_mul(8).max(256);
    while let Some((id, ready)) = stack.pop() {
        if ready {
            order.push(id);
            continue;
        }
        if state.insert(id, true).is_some() {
            continue;
        }
        if state.len() > node_cap {
            return Err(SymRefusal::BudgetExceeded {
                operation: "derivative",
                predicted: state.len(),
                limit: budget.limit(),
            });
        }
        let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
        children.clear();
        node.push_children(&mut children);
        stack.push((id, true));
        for &ch in children.iter().rev() {
            stack.push((ch, false));
        }
    }
    Ok(order)
}

fn diff_node(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    var_idx: u32,
    deriv_of: &FastHashMap<SymId, SymId>,
    fold_zeros: bool,
) -> Result<(SymId, SymRewriteRule, bool), SymRefusal> {
    let reals_flag = carrier.is_float() && fold_zeros;
    match *node {
        SymNode::ConstInt(_)
        | SymNode::ConstRat(_)
        | SymNode::ConstF64(_)
        | SymNode::ConstF32(_) => Ok((arena.zero_of(carrier), SymRewriteRule::DerivConst, false)),
        SymNode::Var { index, .. } => {
            let d = if index == var_idx {
                arena.one_of(carrier)
            } else {
                arena.zero_of(carrier)
            };
            Ok((d, SymRewriteRule::DerivVar, false))
        }
        SymNode::Neg(u) => {
            let du = lookup_d(deriv_of, u);
            let (out, used) = make_neg(arena, carrier, du, fold_zeros);
            Ok((out, SymRewriteRule::DerivNeg, reals_flag && used))
        }
        SymNode::Add(u, v) | SymNode::Sub(u, v) | SymNode::Mul(u, v) | SymNode::Div(u, v) => Ok(
            diff_binary(arena, node, u, v, carrier, deriv_of, fold_zeros),
        ),
        SymNode::Pow(u, v) => {
            let exponent = arena.carrier(v).ok_or(SymRefusal::InvalidSymId { id: v })?;
            if exponent != carrier && !matches!(arena.get(v), Some(SymNode::ConstInt(_))) {
                return Err(SymRefusal::CarrierMismatch {
                    expected: carrier,
                    found: exponent,
                });
            }
            Ok(diff_pow(arena, id, u, v, carrier, deriv_of, fold_zeros))
        }
        SymNode::Exp(u) | SymNode::Log(u) | SymNode::Sin(u) | SymNode::Cos(u) => Ok(diff_elem_fn(
            arena, id, node, u, carrier, deriv_of, fold_zeros,
        )),
        _ => Err(SymRefusal::NonPolynomialExpr { id }),
    }
}

fn diff_binary(
    arena: &mut SymArena,
    node: &SymNode,
    u: SymId,
    v: SymId,
    carrier: SymCarrier,
    deriv_of: &FastHashMap<SymId, SymId>,
    fold_zeros: bool,
) -> (SymId, SymRewriteRule, bool) {
    let reals_flag = carrier.is_float() & fold_zeros;
    let (du, dv) = (lookup_d(deriv_of, u), lookup_d(deriv_of, v));
    match *node {
        SymNode::Add(_, _) => {
            let (out, used) = make_add(arena, du, dv, fold_zeros);
            (out, SymRewriteRule::DerivSum, reals_flag & used)
        }
        SymNode::Sub(_, _) => {
            let (out, used) = make_sub(arena, carrier, du, dv, fold_zeros);
            (out, SymRewriteRule::DerivDiff, reals_flag & used)
        }
        SymNode::Mul(_, _) => {
            let (t1, u1) = make_mul(arena, carrier, du, v, fold_zeros);
            let (t2, u2) = make_mul(arena, carrier, u, dv, fold_zeros);
            let (out, u3) = make_add(arena, t1, t2, fold_zeros);
            (
                out,
                SymRewriteRule::DerivProduct,
                reals_flag & (u1 | u2 | u3),
            )
        }
        _ => {
            let (t1, u1) = make_mul(arena, carrier, du, v, fold_zeros);
            let (t2, u2) = make_mul(arena, carrier, u, dv, fold_zeros);
            let (num, u3) = make_sub(arena, carrier, t1, t2, fold_zeros);
            let den = arena.mul(v, v);
            let out = if fold_zeros && is_zero_const(arena, num) {
                arena.zero_of(carrier)
            } else {
                arena.div(num, den)
            };
            (
                out,
                SymRewriteRule::DerivQuotient,
                reals_flag & (u1 | u2 | u3),
            )
        }
    }
}

fn diff_elem_fn(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    u: SymId,
    carrier: SymCarrier,
    deriv_of: &FastHashMap<SymId, SymId>,
    fold_zeros: bool,
) -> (SymId, SymRewriteRule, bool) {
    let reals_flag = carrier.is_float() & fold_zeros;
    let du = lookup_d(deriv_of, u);
    match *node {
        SymNode::Exp(_) => {
            let (out, used) = make_mul(arena, carrier, id, du, fold_zeros);
            (out, SymRewriteRule::DerivExp, reals_flag & used)
        }
        SymNode::Log(_) => {
            let (out, used) = if fold_zeros && is_zero_const(arena, du) {
                (arena.zero_of(carrier), true)
            } else {
                (arena.div(du, u), false)
            };
            (out, SymRewriteRule::DerivLog, reals_flag & used)
        }
        SymNode::Sin(_) => {
            let c = arena.cos(u);
            let (out, used) = make_mul(arena, carrier, c, du, fold_zeros);
            (out, SymRewriteRule::DerivSin, reals_flag & used)
        }
        _ => {
            let s = arena.sin(u);
            let neg_s = arena.neg(s);
            let (out, used) = make_mul(arena, carrier, neg_s, du, fold_zeros);
            (out, SymRewriteRule::DerivCos, reals_flag & used)
        }
    }
}

fn diff_pow(
    arena: &mut SymArena,
    pow_id: SymId,
    u: SymId,
    v: SymId,
    carrier: SymCarrier,
    deriv_of: &FastHashMap<SymId, SymId>,
    fold_zeros: bool,
) -> (SymId, SymRewriteRule, bool) {
    let reals_flag = carrier.is_float() & fold_zeros;
    let (du, dv) = (lookup_d(deriv_of, u), lookup_d(deriv_of, v));
    if is_zero_const(arena, dv) {
        if let Some(k_minus_1) = decrement_const(arena, v) {
            if is_zero_const(arena, v) {
                return (arena.zero_of(carrier), SymRewriteRule::DerivPower, false);
            }
            let u_pow = if is_zero_const(arena, k_minus_1) {
                arena.one_of(carrier)
            } else if is_one_const(arena, k_minus_1) {
                u
            } else {
                arena.pow(u, k_minus_1)
            };
            let v_coeff = lift_const_to_carrier(arena, v, carrier);
            let (ku, f1) = make_mul(arena, carrier, v_coeff, u_pow, fold_zeros);
            let (out, f2) = make_mul(arena, carrier, ku, du, fold_zeros);
            return (out, SymRewriteRule::DerivPower, reals_flag & (f1 | f2));
        }
        let v_carrier = arena.carrier(v).unwrap_or(carrier);
        let one = arena.one_of(v_carrier);
        let vm1 = arena.sub(v, one);
        let u_pow = arena.pow(u, vm1);
        let (ku, f1) = make_mul(arena, carrier, u_pow, v, fold_zeros);
        let (out, f2) = make_mul(arena, carrier, ku, du, fold_zeros);
        return (out, SymRewriteRule::DerivPower, reals_flag & (f1 | f2));
    }
    let log_u = arena.log(u);
    let (term1, f1) = make_mul(arena, carrier, dv, log_u, fold_zeros);
    let (v_du, f2) = make_mul(arena, carrier, v, du, fold_zeros);
    let term2 = arena.div(v_du, u);
    let (sum, f3) = make_add(arena, term1, term2, fold_zeros);
    let (out, f4) = make_mul(arena, carrier, pow_id, sum, fold_zeros);
    (
        out,
        SymRewriteRule::DerivPower,
        reals_flag & (f1 | f2 | f3 | f4),
    )
}

fn lookup_d(deriv_of: &FastHashMap<SymId, SymId>, id: SymId) -> SymId {
    deriv_of.get(&id).copied().unwrap_or(id)
}

pub(crate) fn is_zero_const(arena: &SymArena, id: SymId) -> bool {
    match arena.get(id) {
        Some(SymNode::ConstInt(n)) => n.is_zero(),
        Some(SymNode::ConstRat(r)) => r.is_zero(),
        Some(SymNode::ConstF64(f)) => f.get() == 0.0,
        Some(SymNode::ConstF32(f)) => f.get() == 0.0,
        _ => false,
    }
}

pub(crate) fn is_one_const(arena: &SymArena, id: SymId) -> bool {
    match arena.get(id) {
        Some(SymNode::ConstInt(n)) => *n == Int::one(),
        Some(SymNode::ConstRat(r)) => *r == Rat::one(),
        Some(SymNode::ConstF64(f)) => f.to_bits() == 1.0_f64.to_bits(),
        Some(SymNode::ConstF32(f)) => f.to_bits() == 1.0_f32.to_bits(),
        _ => false,
    }
}

fn lift_const_to_carrier(arena: &mut SymArena, id: SymId, target: SymCarrier) -> SymId {
    if arena.carrier(id) == Some(target) {
        return id;
    }
    let Some(SymNode::ConstInt(n)) = arena.get(id).cloned() else {
        return id;
    };
    let r = Rat::from_int(n);
    match target {
        SymCarrier::Rat => arena.rat(r),
        SymCarrier::F64 => arena.f64(CanonF64::new(r.to_f64_rne())),
        SymCarrier::F32 => arena.f32(CanonF32::new(r.to_f32_rne())),
        _ => id,
    }
}

fn decrement_const(arena: &mut SymArena, id: SymId) -> Option<SymId> {
    match arena.get(id)?.clone() {
        SymNode::ConstInt(n) => Some(arena.int(n.sub(&Int::one()))),
        SymNode::ConstRat(r) => Some(arena.rat(r.sub(&Rat::one()))),
        SymNode::ConstF64(f) => Some(arena.f64(CanonF64::new(f.get() - 1.0))),
        SymNode::ConstF32(f) => Some(arena.f32(CanonF32::new(f.get() - 1.0))),
        _ => None,
    }
}

fn make_neg(
    arena: &mut SymArena,
    carrier: SymCarrier,
    a: SymId,
    fold_zeros: bool,
) -> (SymId, bool) {
    if fold_zeros && is_zero_const(arena, a) {
        return (arena.zero_of(carrier), true);
    }
    if let Some(&SymNode::Neg(inner)) = arena.get(a) {
        return (inner, false);
    }
    (arena.neg(a), false)
}

fn make_add(arena: &mut SymArena, a: SymId, b: SymId, fold_zeros: bool) -> (SymId, bool) {
    if fold_zeros {
        if is_zero_const(arena, a) {
            return (b, true);
        }
        if is_zero_const(arena, b) {
            return (a, true);
        }
    }
    (arena.add(a, b), false)
}

fn make_sub(
    arena: &mut SymArena,
    carrier: SymCarrier,
    a: SymId,
    b: SymId,
    fold_zeros: bool,
) -> (SymId, bool) {
    if fold_zeros {
        if is_zero_const(arena, b) {
            return (a, true);
        }
        if is_zero_const(arena, a) {
            return (make_neg(arena, carrier, b, fold_zeros).0, true);
        }
    }
    (arena.sub(a, b), false)
}

fn make_mul(
    arena: &mut SymArena,
    carrier: SymCarrier,
    a: SymId,
    b: SymId,
    fold_zeros: bool,
) -> (SymId, bool) {
    if fold_zeros && (is_zero_const(arena, a) || is_zero_const(arena, b)) {
        return (arena.zero_of(carrier), true);
    }
    if is_one_const(arena, a) {
        return (b, false);
    }
    if is_one_const(arena, b) {
        return (a, false);
    }
    (arena.mul(a, b), false)
}
