//! Domain-aware algebraic simplification driver (`§9.1` Rules 1–3).

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap, FastHashSet};

use super::arena::{SymArena, SymNode};
use super::arena_ops::expr_proves_positive;
use super::deriv::{is_one_const, is_zero_const};
use super::simplify_rules::{
    fold_assoc_add, fold_assoc_mul, fold_constants_node, is_neg_one_const, rewrite_bool_node,
    rewrite_float_node,
};
use super::{
    AlgebraLaws, BinderAssumptions, SemanticChange, SymCarrier, SymId, SymRefusal, SymRewriteRule,
    SymRewriteStep, SymRewriteTrace, SymTransformResult, WorkBudget,
};

const MAX_SIMPLIFY_ROUNDS: usize = 8;

/// Returns `true` iff `root` is statically guaranteed non-zero under `assumptions`
/// (exact non-zero constant, binder with non-zero domain, exact product/power of
/// non-zero values, negation of non-zero, or exact-carrier `exp(_)`).
#[must_use]
pub fn domain_proves_nonzero(
    arena: &SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
) -> bool {
    nonzero_under(arena, root, assumptions, AlgebraLaws::StrictIeee)
}

pub(super) fn nonzero_under(
    arena: &SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    laws: AlgebraLaws,
) -> bool {
    let mut visited: FastHashSet<SymId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = arena.get(id) else {
            return false;
        };
        let carrier = arena.carrier(id).unwrap_or(SymCarrier::Int);
        match node {
            SymNode::ConstInt(n) => {
                if n.is_zero() {
                    return false;
                }
            }
            SymNode::ConstRat(r) => {
                if r.is_zero() {
                    return false;
                }
            }
            SymNode::ConstF64(f) => {
                if !f.is_finite() || f.get() == 0.0 {
                    return false;
                }
            }
            SymNode::ConstF32(f) => {
                if !f.is_finite() || f.get() == 0.0 {
                    return false;
                }
            }
            SymNode::Var { index, .. } => {
                if !assumptions.is_nonzero(*index) {
                    return false;
                }
            }
            SymNode::Neg(a) => stack.push(*a),
            SymNode::Mul(a, b) if carrier.is_exact_numeric() => {
                stack.push(*a);
                stack.push(*b);
            }
            SymNode::Pow(base, exp)
                if carrier.is_exact_numeric() && arena.is_const_nonneg_int(*exp) =>
            {
                stack.push(*base);
            }
            SymNode::Exp(_)
                if carrier.is_exact_numeric()
                    || (carrier.is_float() && laws == AlgebraLaws::Reals) => {}
            _ => return false,
        }
    }
    true
}

/// Simplifies `root` iteratively under `assumptions`, `laws`, and `budget`.
pub fn simplify(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    laws: AlgebraLaws,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    let initial = arena
        .digest(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let mut current = root;
    let mut steps = Vec::new();
    let mut sem = SemanticChange::Exact;

    for _ in 0..MAX_SIMPLIFY_ROUNDS {
        let round_start = current;
        let (next, round_steps, round_sem) =
            simplify_round(arena, current, assumptions, laws, budget)?;
        steps.extend(round_steps);
        sem = sem.join(round_sem);
        current = next;
        if current == round_start {
            break;
        }
    }
    let final_digest = arena.digest(current).unwrap_or(Digest::ZERO);
    Ok(SymTransformResult {
        expr: current,
        trace: SymRewriteTrace {
            initial,
            final_digest,
            semantic_change: sem,
            steps,
        },
    })
}

fn simplify_round(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    laws: AlgebraLaws,
    budget: WorkBudget,
) -> Result<(SymId, Vec<SymRewriteStep>, SemanticChange), SymRefusal> {
    let order = postorder_nodes(arena, root, budget)?;
    let mut map: FastHashMap<SymId, SymId> = FastHashMap::default();
    let mut may_fail: FastHashMap<SymId, bool> = FastHashMap::default();
    let mut steps = Vec::new();
    let mut sem = SemanticChange::Exact;

    for (id, orig) in order {
        let rebuilt = rebuild_with_children(arena, id, &orig, &map);
        let before = arena.digest(rebuilt).unwrap_or(Digest::ZERO);
        let carrier = arena.carrier(rebuilt).unwrap_or(SymCarrier::Int);
        let node = arena.get(rebuilt).cloned().unwrap_or(orig);
        let (after_id, rule, step_sem) =
            rewrite_node(arena, rebuilt, &node, carrier, assumptions, laws, &may_fail)?;
        if after_id != rebuilt
            && let Some(r) = rule
        {
            let after = arena.digest(after_id).unwrap_or(Digest::ZERO);
            sem = sem.join(step_sem);
            steps.push(SymRewriteStep {
                rule: r,
                before,
                after,
                semantic_change: step_sem,
            });
        }
        let after_node = arena.get(after_id).cloned().unwrap_or(node);
        let fails = node_may_fail(arena, after_id, &after_node, assumptions, &may_fail);
        may_fail.insert(after_id, fails);
        map.insert(id, after_id);
    }
    let out = map.get(&root).copied().unwrap_or(root);
    Ok((out, steps, sem))
}

fn node_may_fail(
    arena: &SymArena,
    id: SymId,
    node: &SymNode,
    assumptions: &BinderAssumptions,
    may_fail: &FastHashMap<SymId, bool>,
) -> bool {
    if let Some(&cached) = may_fail.get(&id) {
        return cached;
    }
    let mf = |k: SymId| may_fail.get(&k).copied().unwrap_or(false);
    match *node {
        SymNode::Var { index, .. } => assumptions.may_fail(index),
        SymNode::Div(a, b) => mf(a) || mf(b) || !domain_proves_nonzero(arena, b, assumptions),
        SymNode::Mod(a, b) => mf(a) || mf(b) || !expr_proves_positive(arena, b, assumptions),
        SymNode::Log(_) => true,
        SymNode::Pow(a, b) => mf(a) || mf(b) || !arena.is_const_nonneg_int(b),
        SymNode::Neg(a) | SymNode::Exp(a) | SymNode::Sin(a) | SymNode::Cos(a) | SymNode::Not(a) => {
            mf(a)
        }
        SymNode::Add(a, b)
        | SymNode::Sub(a, b)
        | SymNode::Mul(a, b)
        | SymNode::And(a, b)
        | SymNode::Or(a, b)
        | SymNode::Xor(a, b) => mf(a) || mf(b),
        _ => false,
    }
}

fn postorder_nodes(
    arena: &SymArena,
    root: SymId,
    budget: WorkBudget,
) -> Result<Vec<(SymId, SymNode)>, SymRefusal> {
    let mut state: FastHashMap<SymId, bool> = FastHashMap::default();
    let mut stack: Vec<(SymId, Option<SymNode>)> = vec![(root, None)];
    let mut order = Vec::new();
    let mut children = Vec::with_capacity(2);
    let node_cap = budget.limit().saturating_mul(8).max(256);
    while let Some((id, ready)) = stack.pop() {
        if let Some(node) = ready {
            order.push((id, node));
            continue;
        }
        if state.insert(id, true).is_some() {
            continue;
        }
        if state.len() > node_cap {
            return Err(SymRefusal::BudgetExceeded {
                operation: "simplify",
                predicted: state.len(),
                limit: budget.limit(),
            });
        }
        let node = arena
            .get(id)
            .cloned()
            .ok_or(SymRefusal::InvalidSymId { id })?;
        children.clear();
        node.push_children(&mut children);
        stack.push((id, Some(node)));
        for &ch in children.iter().rev() {
            stack.push((ch, None));
        }
    }
    Ok(order)
}

fn rebuild_with_children(
    arena: &mut SymArena,
    orig_id: SymId,
    node: &SymNode,
    map: &FastHashMap<SymId, SymId>,
) -> SymId {
    let r = |x: SymId| map.get(&x).copied().unwrap_or(x);
    match *node {
        SymNode::Neg(a) => arena.neg(r(a)),
        SymNode::Add(a, b) => arena.add(r(a), r(b)),
        SymNode::Sub(a, b) => arena.sub(r(a), r(b)),
        SymNode::Mul(a, b) => arena.mul(r(a), r(b)),
        SymNode::Div(a, b) => arena.div(r(a), r(b)),
        SymNode::Mod(a, b) => arena.rem(r(a), r(b)),
        SymNode::Pow(a, b) => arena.pow(r(a), r(b)),
        SymNode::Exp(a) => arena.exp(r(a)),
        SymNode::Log(a) => arena.log(r(a)),
        SymNode::Sin(a) => arena.sin(r(a)),
        SymNode::Cos(a) => arena.cos(r(a)),
        SymNode::Not(a) => arena.not(r(a)),
        SymNode::And(a, b) => arena.and(r(a), r(b)),
        SymNode::Or(a, b) => arena.or(r(a), r(b)),
        SymNode::Xor(a, b) => arena.xor(r(a), r(b)),
        _ => orig_id,
    }
}

fn rewrite_node(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    assumptions: &BinderAssumptions,
    laws: AlgebraLaws,
    may_fail: &FastHashMap<SymId, bool>,
) -> Result<(SymId, Option<SymRewriteRule>, SemanticChange), SymRefusal> {
    if let Some(folded) = fold_constants_node(arena, node)? {
        return Ok((
            folded,
            Some(SymRewriteRule::ConstantFold),
            SemanticChange::Exact,
        ));
    }
    if carrier.is_float() {
        return Ok(rewrite_float_node(
            arena,
            id,
            node,
            carrier,
            assumptions,
            laws,
            may_fail,
        ));
    }
    if matches!(
        node,
        SymNode::Not(_) | SymNode::And(_, _) | SymNode::Or(_, _) | SymNode::Xor(_, _)
    ) {
        return Ok(rewrite_bool_node(arena, id, node, carrier, may_fail));
    }
    Ok(rewrite_exact_arith(
        arena,
        id,
        node,
        carrier,
        assumptions,
        may_fail,
    ))
}

fn rewrite_exact_arith(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    assumptions: &BinderAssumptions,
    may_fail: &FastHashMap<SymId, bool>,
) -> (SymId, Option<SymRewriteRule>, SemanticChange) {
    match *node {
        SymNode::Neg(_) | SymNode::Add(_, _) | SymNode::Sub(_, _) | SymNode::Mul(_, _) => {
            rewrite_exact_ring(arena, id, node, carrier, may_fail)
        }
        SymNode::Div(_, _) | SymNode::Mod(_, _) | SymNode::Pow(_, _) => {
            rewrite_exact_div_pow(arena, id, node, carrier, assumptions, may_fail)
        }
        _ => (id, None, SemanticChange::Exact),
    }
}

fn rewrite_exact_ring(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    may_fail: &FastHashMap<SymId, bool>,
) -> (SymId, Option<SymRewriteRule>, SemanticChange) {
    let ok = |out: SymId| {
        (
            out,
            Some(SymRewriteRule::AlgebraicIdentity),
            SemanticChange::Exact,
        )
    };
    let pure = |k: SymId| !may_fail.get(&k).copied().unwrap_or(false);
    match *node {
        SymNode::Neg(a) => {
            if let Some(&SymNode::Neg(inner)) = arena.get(a) {
                return ok(inner);
            }
        }
        SymNode::Add(a, b) => {
            if is_zero_const(arena, a) {
                return ok(b);
            }
            if is_zero_const(arena, b) {
                return ok(a);
            }
            if matches!(arena.get(a), Some(SymNode::Neg(x)) if *x == b && pure(b))
                || matches!(arena.get(b), Some(SymNode::Neg(x)) if *x == a && pure(a))
            {
                return ok(arena.zero_of(carrier));
            }
            if let Some(reassoc) = fold_assoc_add(arena, a, b) {
                return ok(reassoc);
            }
        }
        SymNode::Sub(a, b) => {
            if is_zero_const(arena, b) {
                return ok(a);
            }
            if is_zero_const(arena, a) {
                return ok(arena.neg(b));
            }
            if a == b && pure(a) {
                return ok(arena.zero_of(carrier));
            }
        }
        SymNode::Mul(a, b) => {
            if (is_zero_const(arena, a) && pure(b)) || (is_zero_const(arena, b) && pure(a)) {
                return ok(arena.zero_of(carrier));
            }
            if is_one_const(arena, a) {
                return ok(b);
            }
            if is_one_const(arena, b) {
                return ok(a);
            }
            if is_neg_one_const(arena, a) {
                return ok(arena.neg(b));
            }
            if is_neg_one_const(arena, b) {
                return ok(arena.neg(a));
            }
            if let Some(reassoc) = fold_assoc_mul(arena, a, b) {
                return ok(reassoc);
            }
        }
        _ => {}
    }
    (id, None, SemanticChange::Exact)
}

fn rewrite_exact_div_pow(
    arena: &mut SymArena,
    id: SymId,
    node: &SymNode,
    carrier: SymCarrier,
    assumptions: &BinderAssumptions,
    may_fail: &FastHashMap<SymId, bool>,
) -> (SymId, Option<SymRewriteRule>, SemanticChange) {
    let ok = |out: SymId, rule: SymRewriteRule| (out, Some(rule), SemanticChange::Exact);
    let pure = |k: SymId| !may_fail.get(&k).copied().unwrap_or(false);
    match *node {
        SymNode::Div(a, b) => {
            if is_one_const(arena, b) {
                return ok(a, SymRewriteRule::AlgebraicIdentity);
            }
            if pure(b) && domain_proves_nonzero(arena, b, assumptions) {
                if is_zero_const(arena, a) {
                    return ok(arena.zero_of(carrier), SymRewriteRule::DomainNonZeroCancel);
                }
                if a == b {
                    return ok(arena.one_of(carrier), SymRewriteRule::DomainNonZeroCancel);
                }
                if let Some(&SymNode::Mul(x, y)) = arena.get(a) {
                    if y == b {
                        return ok(x, SymRewriteRule::DomainNonZeroCancel);
                    }
                    if x == b {
                        return ok(y, SymRewriteRule::DomainNonZeroCancel);
                    }
                }
            }
        }
        SymNode::Mod(a, b) => {
            if pure(a)
                && pure(b)
                && expr_proves_positive(arena, b, assumptions)
                && (is_zero_const(arena, a)
                    || a == b
                    || matches!(arena.get(a), Some(&SymNode::Mul(x, y)) if x == b || y == b))
            {
                return ok(arena.zero_of(carrier), SymRewriteRule::DomainNonZeroCancel);
            }
        }
        SymNode::Pow(a, b) => {
            if (is_zero_const(arena, b) && pure(a))
                || (is_one_const(arena, a)
                    && pure(b)
                    && pow_one_base_is_safe(arena, carrier, b, assumptions))
            {
                return ok(arena.one_of(carrier), SymRewriteRule::AlgebraicIdentity);
            }
            if is_one_const(arena, b) {
                return ok(a, SymRewriteRule::AlgebraicIdentity);
            }
        }
        _ => {}
    }
    (id, None, SemanticChange::Exact)
}

fn pow_one_base_is_safe(
    arena: &SymArena,
    carrier: SymCarrier,
    exp: SymId,
    assumptions: &BinderAssumptions,
) -> bool {
    match carrier {
        SymCarrier::Int => {
            arena.is_const_nonneg_int(exp)
                || matches!(
                    arena.get(exp),
                    Some(&SymNode::Var {
                        index,
                        carrier: SymCarrier::Int
                    }) if assumptions.is_nonneg(index)
                )
        }
        SymCarrier::Rat => match arena.get(exp) {
            Some(
                SymNode::ConstInt(_)
                | SymNode::Var {
                    carrier: SymCarrier::Int,
                    ..
                },
            ) => true,
            Some(SymNode::ConstRat(r)) => r.is_integer(),
            _ => false,
        },
        _ => false,
    }
}
