//! Disjunctive and Conjunctive Normal Forms (`dnf`, `cnf`) with deterministic
//! pre-allocation [`WorkBudget`] refusal (`§9.2`).

use zed_hash::{Digest, FastHashMap, FastHashSet};

use super::arena::{SymArena, SymNode};
use super::bool_nnf::compute_nnf;
use super::simplify_rules::{bool_const, is_bool_false, is_bool_true};
use super::{
    BinderAssumptions, SemanticChange, SymCarrier, SymId, SymRefusal, SymRewriteRule,
    SymRewriteStep, SymRewriteTrace, SymTransformResult, WorkBudget,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Lit {
    atom: SymId,
    negated: bool,
}

impl Lit {
    const fn pos(atom: SymId) -> Self {
        Self {
            atom,
            negated: false,
        }
    }

    const fn neg(atom: SymId) -> Self {
        Self {
            atom,
            negated: true,
        }
    }

    const fn complement(self) -> Self {
        Self {
            atom: self.atom,
            negated: !self.negated,
        }
    }
}

/// Disjunctive Normal Form (`dnf`, OR of AND-clauses) with pre-allocation
/// [`WorkBudget`] refusal (`§9.2`).
pub fn dnf(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    build_clause_nf(arena, root, assumptions, budget, true)
}

/// Conjunctive Normal Form (`cnf`, AND of OR-clauses) with pre-allocation
/// [`WorkBudget`] refusal (`§9.2`).
pub fn cnf(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    build_clause_nf(arena, root, assumptions, budget, false)
}

fn build_clause_nf(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
    is_dnf: bool,
) -> Result<SymTransformResult, SymRefusal> {
    let op_name = if is_dnf { "dnf" } else { "cnf" };
    let carrier = check_bool_carrier(arena, root)?;
    let initial = arena.digest(root).unwrap_or(Digest::ZERO);
    if arena.may_fail_expr(root, assumptions) {
        return Err(SymRefusal::MayFailOperand {
            operation: op_name,
            id: root,
        });
    }
    let nnf_root = compute_nnf(arena, root, carrier, budget)?;
    let clauses = eval_clauses(arena, nnf_root, carrier, is_dnf, op_name, budget)?;
    let expr = emit_clause_nf(arena, carrier, &clauses, is_dnf);
    let rule = if is_dnf {
        SymRewriteRule::BoolDnf
    } else {
        SymRewriteRule::BoolCnf
    };
    Ok(make_bool_result(arena, initial, expr, rule))
}

fn eval_clauses(
    arena: &SymArena,
    root: SymId,
    carrier: SymCarrier,
    is_dnf: bool,
    op_name: &'static str,
    budget: WorkBudget,
) -> Result<Vec<Vec<Lit>>, SymRefusal> {
    let mut memo: FastHashMap<SymId, Vec<Vec<Lit>>> = FastHashMap::default();
    let order = postorder_bool(arena, root, op_name, budget)?;
    for id in order {
        let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
        let val = if is_bool_true(arena, carrier, id) {
            if is_dnf { vec![vec![]] } else { vec![] }
        } else if is_bool_false(arena, carrier, id) {
            if is_dnf { vec![] } else { vec![vec![]] }
        } else {
            eval_clause_node(node, &memo, is_dnf, op_name, budget, id)?
        };
        memo.insert(id, val);
    }
    memo.remove(&root)
        .ok_or(SymRefusal::InvalidSymId { id: root })
}

fn eval_clause_node(
    node: &SymNode,
    memo: &FastHashMap<SymId, Vec<Vec<Lit>>>,
    is_dnf: bool,
    op_name: &'static str,
    budget: WorkBudget,
    id: SymId,
) -> Result<Vec<Vec<Lit>>, SymRefusal> {
    match *node {
        SymNode::Not(a) => Ok(vec![vec![Lit::neg(a)]]),
        SymNode::And(a, b) => {
            let (la, lb) = (get_clauses(memo, a), get_clauses(memo, b));
            if is_dnf {
                distribute_clauses(la, lb, op_name, budget)
            } else {
                concat_clauses(la, lb, op_name, budget)
            }
        }
        SymNode::Or(a, b) => {
            let (la, lb) = (get_clauses(memo, a), get_clauses(memo, b));
            if is_dnf {
                concat_clauses(la, lb, op_name, budget)
            } else {
                distribute_clauses(la, lb, op_name, budget)
            }
        }
        SymNode::Xor(a, b) => {
            let (la, lb) = (get_clauses(memo, a), get_clauses(memo, b));
            let (na, nb) = (
                negate_clauses(la, op_name, budget)?,
                negate_clauses(lb, op_name, budget)?,
            );
            if is_dnf {
                let p1 = distribute_clauses(la, &nb, op_name, budget)?;
                let p2 = distribute_clauses(&na, lb, op_name, budget)?;
                concat_clauses(&p1, &p2, op_name, budget)
            } else {
                let p1 = distribute_clauses(la, lb, op_name, budget)?;
                let p2 = distribute_clauses(&na, &nb, op_name, budget)?;
                concat_clauses(&p1, &p2, op_name, budget)
            }
        }
        _ => Ok(vec![vec![Lit::pos(id)]]),
    }
}

fn get_clauses(memo: &FastHashMap<SymId, Vec<Vec<Lit>>>, id: SymId) -> &[Vec<Lit>] {
    memo.get(&id).map_or(&[], Vec::as_slice)
}

fn concat_clauses(
    lhs: &[Vec<Lit>],
    rhs: &[Vec<Lit>],
    op_name: &'static str,
    budget: WorkBudget,
) -> Result<Vec<Vec<Lit>>, SymRefusal> {
    let predicted = lhs.len().saturating_add(rhs.len());
    if predicted > budget.limit() {
        return Err(SymRefusal::BudgetExceeded {
            operation: op_name,
            predicted,
            limit: budget.limit(),
        });
    }
    let mut out = Vec::with_capacity(predicted);
    let mut seen: FastHashSet<Vec<Lit>> = FastHashSet::default();
    for cl in lhs.iter().chain(rhs.iter()) {
        if cl.is_empty() {
            return Ok(vec![vec![]]);
        }
        if seen.insert(cl.clone()) {
            out.push(cl.clone());
        }
    }
    out.sort();
    Ok(out)
}

fn distribute_clauses(
    lhs: &[Vec<Lit>],
    rhs: &[Vec<Lit>],
    op_name: &'static str,
    budget: WorkBudget,
) -> Result<Vec<Vec<Lit>>, SymRefusal> {
    if lhs.is_empty() || rhs.is_empty() {
        return Ok(Vec::new());
    }
    let predicted = lhs.len().saturating_mul(rhs.len());
    if predicted > budget.limit() {
        return Err(SymRefusal::BudgetExceeded {
            operation: op_name,
            predicted,
            limit: budget.limit(),
        });
    }
    let mut out = Vec::with_capacity(predicted);
    let mut seen: FastHashSet<Vec<Lit>> = FastHashSet::default();
    for a in lhs {
        for b in rhs {
            if let Some(merged) = merge_clause(a, b) {
                if merged.is_empty() {
                    return Ok(vec![vec![]]);
                }
                if seen.insert(merged.clone()) {
                    out.push(merged);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn negate_clauses(
    clauses: &[Vec<Lit>],
    op_name: &'static str,
    budget: WorkBudget,
) -> Result<Vec<Vec<Lit>>, SymRefusal> {
    let mut acc = vec![vec![]];
    for cl in clauses {
        let single: Vec<Vec<Lit>> = cl.iter().map(|&l| vec![l.complement()]).collect();
        acc = distribute_clauses(&acc, &single, op_name, budget)?;
    }
    Ok(acc)
}

fn merge_clause(a: &[Lit], b: &[Lit]) -> Option<Vec<Lit>> {
    let mut merged = Vec::with_capacity(a.len() + b.len());
    merged.extend_from_slice(a);
    merged.extend_from_slice(b);
    merged.sort();
    merged.dedup();
    for pair in merged.windows(2) {
        if pair[0].atom == pair[1].atom && pair[0].negated != pair[1].negated {
            return None;
        }
    }
    Some(merged)
}

fn emit_clause_nf(
    arena: &mut SymArena,
    carrier: SymCarrier,
    clauses: &[Vec<Lit>],
    is_dnf: bool,
) -> SymId {
    if clauses.is_empty() {
        return bool_const(arena, carrier, !is_dnf);
    }
    if clauses.len() == 1 && clauses[0].is_empty() {
        return bool_const(arena, carrier, is_dnf);
    }
    let mut built = Vec::with_capacity(clauses.len());
    for cl in clauses {
        let mut term: Option<SymId> = None;
        for &lit in cl {
            let lid = if lit.negated {
                arena.not(lit.atom)
            } else {
                lit.atom
            };
            term = Some(match term {
                None => lid,
                Some(prev) => {
                    if is_dnf {
                        arena.and(prev, lid)
                    } else {
                        arena.or(prev, lid)
                    }
                }
            });
        }
        if let Some(t) = term {
            built.push(t);
        }
    }
    fold_assoc_bin(arena, &built, is_dnf, carrier)
}

pub(crate) fn fold_assoc_bin(
    arena: &mut SymArena,
    items: &[SymId],
    is_or: bool,
    carrier: SymCarrier,
) -> SymId {
    let mut iter = items.iter().copied();
    let Some(mut acc) = iter.next() else {
        return bool_const(arena, carrier, !is_or);
    };
    for item in iter {
        acc = if is_or {
            arena.or(acc, item)
        } else {
            arena.and(acc, item)
        };
    }
    acc
}

pub(crate) fn check_bool_carrier(arena: &SymArena, root: SymId) -> Result<SymCarrier, SymRefusal> {
    let carrier = arena
        .carrier(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    if matches!(carrier, SymCarrier::Bool | SymCarrier::Int) {
        Ok(carrier)
    } else {
        Err(SymRefusal::CarrierMismatch {
            expected: SymCarrier::Bool,
            found: carrier,
        })
    }
}

pub(crate) fn postorder_bool(
    arena: &SymArena,
    root: SymId,
    op_name: &'static str,
    budget: WorkBudget,
) -> Result<Vec<SymId>, SymRefusal> {
    let mut state: FastHashMap<SymId, bool> = FastHashMap::default();
    let mut stack = vec![(root, false)];
    let mut order = Vec::new();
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
                operation: op_name,
                predicted: state.len(),
                limit: budget.limit(),
            });
        }
        let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
        stack.push((id, true));
        match *node {
            SymNode::Not(a) => stack.push((a, false)),
            SymNode::And(a, b) | SymNode::Or(a, b) | SymNode::Xor(a, b) => {
                stack.push((b, false));
                stack.push((a, false));
            }
            _ => {}
        }
    }
    Ok(order)
}

pub(crate) fn make_bool_result(
    arena: &SymArena,
    initial: Digest,
    expr: SymId,
    rule: SymRewriteRule,
) -> SymTransformResult {
    let final_digest = arena.digest(expr).unwrap_or(Digest::ZERO);
    let steps = if final_digest != initial {
        vec![SymRewriteStep {
            rule,
            before: initial,
            after: final_digest,
            semantic_change: SemanticChange::Exact,
        }]
    } else {
        Vec::new()
    };
    SymTransformResult {
        expr,
        trace: SymRewriteTrace {
            initial,
            final_digest,
            semantic_change: SemanticChange::Exact,
            steps,
        },
    }
}
