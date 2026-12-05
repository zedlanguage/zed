//! Zhegalkin / `BoolRing` Algebraic Normal Form (`anf`) and greedy
//! common-literal factoring (`collect`) with pre-allocation [`WorkBudget`]
//! refusal (`§9.2`).

use std::cmp::Ordering;

use zed_hash::{FastHashMap, FastHashSet};

use super::arena::{SymArena, SymNode};
use super::bool_nf::{check_bool_carrier, fold_assoc_bin, make_bool_result, postorder_bool};
use super::simplify_rules::{bool_const, is_bool_false, is_bool_true};
use super::{
    BinderAssumptions, SymCarrier, SymId, SymRefusal, SymRewriteRule, SymTransformResult,
    WorkBudget,
};

/// Zhegalkin / `BoolRing` Algebraic Normal Form (`anf`, XOR of sorted positive
/// conjunctions) with pre-allocation [`WorkBudget`] refusal (`§9.2`).
pub fn anf(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    let initial = arena
        .digest(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let carrier = check_bool_carrier(arena, root)?;
    if arena.may_fail_expr(root, assumptions) {
        return Err(SymRefusal::MayFailOperand {
            operation: "anf",
            id: root,
        });
    }
    let order = postorder_bool(arena, root, "anf", budget)?;
    let mut memo: FastHashMap<SymId, Vec<Vec<SymId>>> = FastHashMap::default();
    for id in order {
        let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
        let poly = if is_bool_false(arena, carrier, id) {
            Vec::new()
        } else if is_bool_true(arena, carrier, id) {
            vec![Vec::new()]
        } else {
            match *node {
                SymNode::Not(a) => anf_xor(get_anf(&memo, a), &[Vec::new()], budget)?,
                SymNode::Xor(a, b) => anf_xor(get_anf(&memo, a), get_anf(&memo, b), budget)?,
                SymNode::And(a, b) => anf_mul(get_anf(&memo, a), get_anf(&memo, b), budget)?,
                SymNode::Or(a, b) => {
                    let (pa, pb) = (get_anf(&memo, a), get_anf(&memo, b));
                    let prod = anf_mul(pa, pb, budget)?;
                    let sum = anf_xor(pa, pb, budget)?;
                    anf_xor(&sum, &prod, budget)?
                }
                _ => vec![vec![id]],
            }
        };
        memo.insert(id, poly);
    }
    let terms = memo.remove(&root).unwrap_or_default();
    let expr = emit_anf(arena, carrier, &terms);
    Ok(make_bool_result(
        arena,
        initial,
        expr,
        SymRewriteRule::BoolAnf,
    ))
}

fn get_anf(memo: &FastHashMap<SymId, Vec<Vec<SymId>>>, id: SymId) -> &[Vec<SymId>] {
    memo.get(&id).map_or(&[], Vec::as_slice)
}

fn cmp_anf_mono(a: &[SymId], b: &[SymId]) -> Ordering {
    b.len().cmp(&a.len()).then_with(|| a.cmp(b))
}

fn anf_xor(
    a: &[Vec<SymId>],
    b: &[Vec<SymId>],
    budget: WorkBudget,
) -> Result<Vec<Vec<SymId>>, SymRefusal> {
    let mut out = Vec::with_capacity(a.len().max(b.len()));
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        match cmp_anf_mono(&a[i], &b[j]) {
            Ordering::Less => {
                push_anf_checked(&mut out, a[i].clone(), budget)?;
                i += 1;
            }
            Ordering::Greater => {
                push_anf_checked(&mut out, b[j].clone(), budget)?;
                j += 1;
            }
            Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    for m in &a[i..] {
        push_anf_checked(&mut out, m.clone(), budget)?;
    }
    for m in &b[j..] {
        push_anf_checked(&mut out, m.clone(), budget)?;
    }
    Ok(out)
}

fn anf_mul(
    a: &[Vec<SymId>],
    b: &[Vec<SymId>],
    budget: WorkBudget,
) -> Result<Vec<Vec<SymId>>, SymRefusal> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let predicted = a.len().saturating_mul(b.len());
    if predicted > budget.limit().saturating_mul(2).max(budget.limit()) {
        return Err(SymRefusal::BudgetExceeded {
            operation: "anf",
            predicted,
            limit: budget.limit(),
        });
    }
    let mut parity: FastHashMap<Vec<SymId>, bool> = FastHashMap::default();
    for ma in a {
        for mb in b {
            let mut prod = Vec::with_capacity(ma.len() + mb.len());
            prod.extend_from_slice(ma);
            prod.extend_from_slice(mb);
            prod.sort();
            prod.dedup();
            let entry = parity.entry(prod).or_insert(false);
            *entry = !*entry;
            if parity.len() > budget.limit() {
                return Err(SymRefusal::BudgetExceeded {
                    operation: "anf",
                    predicted: parity.len(),
                    limit: budget.limit(),
                });
            }
        }
    }
    let mut out: Vec<Vec<SymId>> = parity
        .into_iter()
        .filter_map(|(m, odd)| odd.then_some(m))
        .collect();
    out.sort_by(|x, y| cmp_anf_mono(x, y));
    Ok(out)
}

fn push_anf_checked(
    out: &mut Vec<Vec<SymId>>,
    m: Vec<SymId>,
    budget: WorkBudget,
) -> Result<(), SymRefusal> {
    if out.len() >= budget.limit() {
        return Err(SymRefusal::BudgetExceeded {
            operation: "anf",
            predicted: out.len().saturating_add(1),
            limit: budget.limit(),
        });
    }
    out.push(m);
    Ok(())
}

fn emit_anf(arena: &mut SymArena, carrier: SymCarrier, terms: &[Vec<SymId>]) -> SymId {
    if terms.is_empty() {
        return bool_const(arena, carrier, false);
    }
    let mut built = Vec::with_capacity(terms.len());
    for m in terms {
        if m.is_empty() {
            built.push(bool_const(arena, carrier, true));
        } else {
            let mut acc = m[0];
            for &atom in &m[1..] {
                acc = arena.and(acc, atom);
            }
            built.push(acc);
        }
    }
    let mut acc = built[0];
    for &t in &built[1..] {
        acc = arena.xor(acc, t);
    }
    acc
}

/// Greedy common-literal factoring (`collect`, `§9.2`), e.g.
/// `(a && b) || (a && c) -> a && (b || c)` and `(a || b) && (a || c) -> a || (b && c)`.
pub fn collect(
    arena: &mut SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    let initial = arena
        .digest(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let carrier = check_bool_carrier(arena, root)?;
    if arena.may_fail_expr(root, assumptions) {
        return Err(SymRefusal::MayFailOperand {
            operation: "collect",
            id: root,
        });
    }
    let _ = postorder_bool(arena, root, "collect", budget)?;
    let (is_outer_or, terms) = match arena.get(root) {
        Some(SymNode::Or(_, _)) => (true, flatten_bin(arena, root, true, budget)?),
        Some(SymNode::And(_, _)) => (false, flatten_bin(arena, root, false, budget)?),
        _ => {
            return Ok(make_bool_result(
                arena,
                initial,
                root,
                SymRewriteRule::BoolCollect,
            ));
        }
    };
    let factored = factor_terms(arena, &terms, is_outer_or, carrier, budget)?;
    Ok(make_bool_result(
        arena,
        initial,
        factored,
        SymRewriteRule::BoolCollect,
    ))
}

fn flatten_bin(
    arena: &SymArena,
    root: SymId,
    is_or: bool,
    budget: WorkBudget,
) -> Result<Vec<SymId>, SymRefusal> {
    let mut out = Vec::new();
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        match (is_or, arena.get(id)) {
            (true, Some(&SymNode::Or(a, b))) | (false, Some(&SymNode::And(a, b))) => {
                stack.push(b);
                stack.push(a);
            }
            _ => {
                if out.len() >= budget.limit() {
                    return Err(SymRefusal::BudgetExceeded {
                        operation: "collect",
                        predicted: out.len().saturating_add(1),
                        limit: budget.limit(),
                    });
                }
                out.push(id);
            }
        }
    }
    Ok(out)
}

fn factor_terms(
    arena: &mut SymArena,
    terms: &[SymId],
    is_outer_or: bool,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    let mut decomposed = Vec::with_capacity(terms.len());
    for &t in terms {
        decomposed.push(flatten_bin(arena, t, !is_outer_or, budget)?);
    }
    let mut freq: FastHashMap<SymId, usize> = FastHashMap::default();
    for factors in &decomposed {
        for &f in factors {
            *freq.entry(f).or_insert(0) += 1;
        }
    }
    let best = freq
        .into_iter()
        .filter(|&(_, c)| c >= 2)
        .max_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)));
    let Some((pivot, _)) = best else {
        return Ok(fold_assoc_bin(arena, terms, is_outer_or, carrier));
    };
    let (mut with_pivot, mut without_pivot) = (Vec::new(), Vec::new());
    for factors in decomposed.drain(..) {
        if let Some(pos) = factors.iter().position(|&f| f == pivot) {
            let mut rem = factors;
            rem.remove(pos);
            let rem_id = if rem.is_empty() {
                bool_const(arena, carrier, is_outer_or)
            } else {
                fold_assoc_bin(arena, &rem, !is_outer_or, carrier)
            };
            with_pivot.push(rem_id);
        } else {
            without_pivot.push(fold_assoc_bin(arena, &factors, !is_outer_or, carrier));
        }
    }
    let grouped_rhs = fold_assoc_bin(arena, &with_pivot, is_outer_or, carrier);
    let combined = if is_outer_or {
        arena.and(pivot, grouped_rhs)
    } else {
        arena.or(pivot, grouped_rhs)
    };
    if without_pivot.is_empty() {
        Ok(combined)
    } else {
        let mut all = vec![combined];
        all.extend(without_pivot);
        Ok(fold_assoc_bin(arena, &all, is_outer_or, carrier))
    }
}
