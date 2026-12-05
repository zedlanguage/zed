//! Linear-time `O(N)` order-preserving De Morgan Negation Normal Form (`nnf`, `§9.2`).

use zed_hash::FastHashMap;

use super::arena::{SymArena, SymNode};
use super::bool_nf::{check_bool_carrier, make_bool_result};
use super::simplify_rules::{bool_const, is_bool_false, is_bool_true};
use super::{SymCarrier, SymId, SymRefusal, SymRewriteRule, SymTransformResult, WorkBudget};

enum NnfStep {
    Enter(SymId, bool),
    BuildBin {
        key: (SymId, bool),
        op: u8,
        lhs: (SymId, bool),
        rhs: (SymId, bool),
    },
    Forward {
        key: (SymId, bool),
        child: (SymId, bool),
    },
}

/// Linear-time `O(N)` De Morgan Negation Normal Form (`§9.2`).
///
/// Preserves operand evaluation order strictly and never swaps operands, so it
/// is unconditionally sound even when operands may yield failure atoms.
pub fn nnf(
    arena: &mut SymArena,
    root: SymId,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    let initial = arena
        .digest(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let carrier = check_bool_carrier(arena, root)?;
    let expr = compute_nnf(arena, root, carrier, budget)?;
    Ok(make_bool_result(
        arena,
        initial,
        expr,
        SymRewriteRule::BoolDeMorgan,
    ))
}

pub(crate) fn compute_nnf(
    arena: &mut SymArena,
    root: SymId,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    let mut memo: FastHashMap<(SymId, bool), SymId> = FastHashMap::default();
    let mut work = vec![NnfStep::Enter(root, false)];
    let node_cap = budget.limit().saturating_mul(8).max(256);

    while let Some(step) = work.pop() {
        match step {
            NnfStep::Enter(id, neg) => {
                step_enter_nnf(
                    arena, id, neg, carrier, node_cap, budget, &mut memo, &mut work,
                )?;
            }
            NnfStep::Forward { key, child } => {
                let res = memo.get(&child).copied().unwrap_or(child.0);
                memo.insert(key, res);
            }
            NnfStep::BuildBin { key, op, lhs, rhs } => {
                let l_id = memo.get(&lhs).copied().unwrap_or(lhs.0);
                let r_id = memo.get(&rhs).copied().unwrap_or(rhs.0);
                let built = match op {
                    0 => arena.and(l_id, r_id),
                    1 => arena.or(l_id, r_id),
                    _ => arena.xor(l_id, r_id),
                };
                memo.insert(key, built);
            }
        }
    }
    Ok(memo.get(&(root, false)).copied().unwrap_or(root))
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative NNF worklist step threads arena, polarity, carrier, cap, budget, memo, and work stack"
)]
fn step_enter_nnf(
    arena: &mut SymArena,
    id: SymId,
    neg: bool,
    carrier: SymCarrier,
    node_cap: usize,
    budget: WorkBudget,
    memo: &mut FastHashMap<(SymId, bool), SymId>,
    work: &mut Vec<NnfStep>,
) -> Result<(), SymRefusal> {
    let key = (id, neg);
    if memo.contains_key(&key) {
        return Ok(());
    }
    if memo.len() >= node_cap {
        return Err(SymRefusal::BudgetExceeded {
            operation: "nnf",
            predicted: memo.len().saturating_add(1),
            limit: budget.limit(),
        });
    }
    let node = arena
        .get(id)
        .cloned()
        .ok_or(SymRefusal::InvalidSymId { id })?;
    if is_bool_true(arena, carrier, id) {
        memo.insert(key, bool_const(arena, carrier, !neg));
        return Ok(());
    }
    if is_bool_false(arena, carrier, id) {
        memo.insert(key, bool_const(arena, carrier, neg));
        return Ok(());
    }
    match node {
        SymNode::Not(a) => {
            let child = (a, !neg);
            work.push(NnfStep::Forward { key, child });
            work.push(NnfStep::Enter(child.0, child.1));
        }
        SymNode::And(a, b) => {
            let (op, l, r) = if neg {
                (1, (a, true), (b, true))
            } else {
                (0, (a, false), (b, false))
            };
            push_nnf_bin(work, key, op, l, r);
        }
        SymNode::Or(a, b) => {
            let (op, l, r) = if neg {
                (0, (a, true), (b, true))
            } else {
                (1, (a, false), (b, false))
            };
            push_nnf_bin(work, key, op, l, r);
        }
        SymNode::Xor(a, b) => push_nnf_bin(work, key, 2, (a, neg), (b, false)),
        _ => {
            let leaf = if neg { arena.not(id) } else { id };
            memo.insert(key, leaf);
        }
    }
    Ok(())
}

fn push_nnf_bin(
    work: &mut Vec<NnfStep>,
    key: (SymId, bool),
    op: u8,
    lhs: (SymId, bool),
    rhs: (SymId, bool),
) {
    work.push(NnfStep::BuildBin { key, op, lhs, rhs });
    work.push(NnfStep::Enter(rhs.0, rhs.1));
    work.push(NnfStep::Enter(lhs.0, lhs.1));
}
