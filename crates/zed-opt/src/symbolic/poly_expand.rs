//! Iterative DAG-to-[`Poly`] expansion (`expand`) and canonical polynomial
//! emission back into [`SymArena`].

use zed_hash::{Digest, FastHashMap};
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::arena::{SymArena, SymNode};
use super::poly::{Monomial, Poly, check_same_carrier, finish_poly_map};
use super::{
    AlgebraLaws, SemanticChange, SymCarrier, SymId, SymRefusal, SymRewriteRule, SymRewriteStep,
    SymRewriteTrace, SymTransformResult, WorkBudget,
};

/// Expands `root` into its canonical graded-lexicographic [`Poly`] and emits
/// a proof-carrying [`SymTransformResult`].
///
/// Refuses IEEE float graphs under [`AlgebraLaws::StrictIeee`] (`§9.1` Rule 3)
/// and flattens single-use `Add`/`Sub` chains for `O(n log n)` scaling.
pub fn expand(
    arena: &mut SymArena,
    root: SymId,
    laws: AlgebraLaws,
    budget: WorkBudget,
) -> Result<(Poly, SymTransformResult), SymRefusal> {
    let initial = arena
        .digest(root)
        .ok_or(SymRefusal::InvalidSymId { id: root })?;
    let has_float = arena.contains_float(root);
    if has_float && laws == AlgebraLaws::StrictIeee {
        return Err(SymRefusal::FloatRealLawsRequired { op: "expand" });
    }
    let uses = count_uses(arena, root, budget)?;
    let poly = eval_poly_dag(arena, root, &uses, laws, budget)?;
    let expr = poly.to_sym_expr(arena);
    let final_digest = arena.digest(expr).unwrap_or(Digest::ZERO);
    let sem = if has_float {
        SemanticChange::FloatRealLaws
    } else {
        SemanticChange::Exact
    };
    let steps = if final_digest != initial || has_float {
        vec![SymRewriteStep {
            rule: if has_float {
                SymRewriteRule::FloatRealLaw
            } else {
                SymRewriteRule::CommRingExpand
            },
            before: initial,
            after: final_digest,
            semantic_change: sem,
        }]
    } else {
        Vec::new()
    };
    Ok((
        poly,
        SymTransformResult {
            expr,
            trace: SymRewriteTrace {
                initial,
                final_digest,
                semantic_change: sem,
                steps,
            },
        },
    ))
}

fn count_uses(
    arena: &SymArena,
    root: SymId,
    budget: WorkBudget,
) -> Result<FastHashMap<SymId, usize>, SymRefusal> {
    let mut uses: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut stack = vec![root];
    let mut children = Vec::with_capacity(2);
    let node_cap = budget.limit().saturating_mul(8).max(256);
    while let Some(cur) = stack.pop() {
        let entry = uses.entry(cur).or_insert(0);
        *entry += 1;
        if *entry > 1 {
            continue;
        }
        if uses.len() > node_cap {
            return Err(SymRefusal::BudgetExceeded {
                operation: "expand",
                predicted: uses.len(),
                limit: budget.limit(),
            });
        }
        let node = arena.get(cur).ok_or(SymRefusal::InvalidSymId { id: cur })?;
        children.clear();
        node.push_children(&mut children);
        stack.extend(children.iter().copied());
    }
    Ok(uses)
}

fn collect_linear_chain(
    arena: &SymArena,
    root: SymId,
    uses: &FastHashMap<SymId, usize>,
) -> Vec<(bool, SymId)> {
    let mut items = Vec::new();
    let mut stack = vec![(false, root)];
    while let Some((neg, id)) = stack.pop() {
        let single_use = id == root || uses.get(&id).copied().unwrap_or(0) <= 1;
        if single_use {
            match arena.get(id) {
                Some(SymNode::Add(a, b)) => {
                    stack.push((neg, *b));
                    stack.push((neg, *a));
                    continue;
                }
                Some(SymNode::Sub(a, b)) => {
                    stack.push((!neg, *b));
                    stack.push((neg, *a));
                    continue;
                }
                Some(SymNode::Neg(a)) => {
                    stack.push((!neg, *a));
                    continue;
                }
                _ => {}
            }
        }
        items.push((neg, id));
    }
    items
}

enum ExpandStep {
    Enter(SymId),
    CombineChain(SymId, Vec<(bool, SymId)>),
    Finish(SymId),
}

fn eval_poly_dag(
    arena: &SymArena,
    root: SymId,
    uses: &FastHashMap<SymId, usize>,
    laws: AlgebraLaws,
    budget: WorkBudget,
) -> Result<Poly, SymRefusal> {
    let mut memo: FastHashMap<SymId, Poly> = FastHashMap::default();
    let mut work = vec![ExpandStep::Enter(root)];
    while let Some(step) = work.pop() {
        match step {
            ExpandStep::Enter(id) => {
                enter_poly_node(arena, id, uses, laws, &mut memo, &mut work)?;
            }
            ExpandStep::CombineChain(id, items) => {
                let poly = combine_chain(arena, id, &items, &memo, budget)?;
                memo.insert(id, poly);
            }
            ExpandStep::Finish(id) => {
                let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
                let poly = eval_non_add_poly(id, node, &memo, budget)?;
                memo.insert(id, poly);
            }
        }
    }
    memo.remove(&root)
        .ok_or(SymRefusal::InvalidSymId { id: root })
}

fn enter_poly_node(
    arena: &SymArena,
    id: SymId,
    uses: &FastHashMap<SymId, usize>,
    laws: AlgebraLaws,
    memo: &mut FastHashMap<SymId, Poly>,
    work: &mut Vec<ExpandStep>,
) -> Result<(), SymRefusal> {
    if memo.contains_key(&id) {
        return Ok(());
    }
    let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
    match *node {
        SymNode::Add(_, _) | SymNode::Sub(_, _) => {
            let terms = collect_linear_chain(arena, id, uses);
            let deps: Vec<SymId> = terms.iter().map(|&(_, t)| t).collect();
            work.push(ExpandStep::CombineChain(id, terms));
            for dep in deps.into_iter().rev() {
                work.push(ExpandStep::Enter(dep));
            }
        }
        SymNode::Neg(a) => {
            work.push(ExpandStep::Finish(id));
            work.push(ExpandStep::Enter(a));
        }
        SymNode::Mul(a, b) | SymNode::Div(a, b) | SymNode::Pow(a, b) => {
            work.push(ExpandStep::Finish(id));
            work.push(ExpandStep::Enter(b));
            work.push(ExpandStep::Enter(a));
        }
        _ => {
            let p = eval_leaf_poly(arena, id, laws)?;
            memo.insert(id, p);
        }
    }
    Ok(())
}

fn combine_chain(
    arena: &SymArena,
    id: SymId,
    items: &[(bool, SymId)],
    memo: &FastHashMap<SymId, Poly>,
    budget: WorkBudget,
) -> Result<Poly, SymRefusal> {
    let carrier = arena.carrier(id).unwrap_or(SymCarrier::Int);
    let mut acc: FastHashMap<Monomial, Rat> = FastHashMap::default();
    for &(neg, sub_id) in items {
        let p = memo
            .get(&sub_id)
            .ok_or(SymRefusal::InvalidSymId { id: sub_id })?;
        check_same_carrier(carrier, p.carrier)?;
        for (m, c) in &p.terms {
            let signed = if neg { c.neg() } else { c.clone() };
            if let Some(slot) = acc.get_mut(m) {
                *slot = slot.add(&signed);
            } else {
                if acc.len() >= budget.limit() {
                    return Err(SymRefusal::BudgetExceeded {
                        operation: "expand",
                        predicted: acc.len().saturating_add(1),
                        limit: budget.limit(),
                    });
                }
                acc.insert(m.clone(), signed);
            }
        }
    }
    Ok(finish_poly_map(carrier, acc))
}

fn eval_leaf_poly(arena: &SymArena, id: SymId, laws: AlgebraLaws) -> Result<Poly, SymRefusal> {
    let node = arena.get(id).ok_or(SymRefusal::InvalidSymId { id })?;
    match node {
        SymNode::Var { index, carrier } if carrier.is_numeric() => Ok(Poly::var(*carrier, *index)),
        SymNode::ConstInt(n) => Ok(Poly::constant(SymCarrier::Int, Rat::from_int(n.clone()))),
        SymNode::ConstRat(r) => Ok(Poly::constant(SymCarrier::Rat, r.clone())),
        SymNode::ConstF64(f) if laws == AlgebraLaws::Reals => {
            let r = Rat::from_f64(f.get()).map_err(|_| SymRefusal::NonPolynomialExpr { id })?;
            Ok(Poly::constant(SymCarrier::F64, r))
        }
        SymNode::ConstF32(f) if laws == AlgebraLaws::Reals => {
            let r = Rat::from_f32(f.get()).map_err(|_| SymRefusal::NonPolynomialExpr { id })?;
            Ok(Poly::constant(SymCarrier::F32, r))
        }
        _ => Err(SymRefusal::NonPolynomialExpr { id }),
    }
}

fn eval_non_add_poly(
    id: SymId,
    node: &SymNode,
    memo: &FastHashMap<SymId, Poly>,
    budget: WorkBudget,
) -> Result<Poly, SymRefusal> {
    match *node {
        SymNode::Neg(a) => {
            let Some(pa) = memo.get(&a) else {
                return Err(SymRefusal::InvalidSymId { id });
            };
            Ok(pa.neg())
        }
        SymNode::Mul(a, b) | SymNode::Div(a, b) | SymNode::Pow(a, b) => {
            let (Some(pa), Some(pb)) = (memo.get(&a), memo.get(&b)) else {
                return Err(SymRefusal::InvalidSymId { id });
            };
            match *node {
                SymNode::Mul(_, _) => pa.poly_mul(pb, budget),
                SymNode::Div(_, _) => eval_div_poly(id, pa, pb),
                _ => {
                    let exp_rat = pb
                        .as_constant()
                        .ok_or(SymRefusal::NonPolynomialExpr { id })?;
                    let exp = exp_rat
                        .is_integer()
                        .then(|| exp_rat.num_ref().to_u32())
                        .flatten()
                        .ok_or(SymRefusal::NonPolynomialExpr { id })?;
                    pa.poly_pow(exp, budget)
                }
            }
        }
        _ => Err(SymRefusal::NonPolynomialExpr { id }),
    }
}

fn eval_div_poly(id: SymId, pa: &Poly, pb: &Poly) -> Result<Poly, SymRefusal> {
    check_same_carrier(pa.carrier, pb.carrier)?;
    let denom = pb
        .as_constant()
        .ok_or(SymRefusal::NonPolynomialExpr { id })?;
    let Ok(inv) = denom.recip() else {
        return Err(SymRefusal::DivisionByZero);
    };
    let mut terms = Vec::with_capacity(pa.terms.len());
    for (m, c) in &pa.terms {
        let q = c.mul(&inv);
        if pa.carrier == SymCarrier::Int && !q.is_integer() {
            return Err(SymRefusal::NonPolynomialExpr { id });
        }
        terms.push((m.clone(), q));
    }
    Ok(Poly {
        carrier: pa.carrier,
        terms,
    })
}

pub(crate) fn emit_signed_term(
    arena: &mut SymArena,
    carrier: SymCarrier,
    m: &Monomial,
    c: &Rat,
) -> SymId {
    if c.is_negative() {
        if m.is_one() {
            emit_rat_const(arena, carrier, c)
        } else {
            let pos = emit_positive_term(arena, carrier, m, &c.abs());
            arena.neg(pos)
        }
    } else {
        emit_positive_term(arena, carrier, m, c)
    }
}

pub(crate) fn emit_positive_term(
    arena: &mut SymArena,
    carrier: SymCarrier,
    m: &Monomial,
    c: &Rat,
) -> SymId {
    if m.is_one() {
        return emit_rat_const(arena, carrier, c);
    }
    let mono_id = emit_monomial(arena, carrier, m);
    if *c == Rat::one() {
        mono_id
    } else {
        let c_id = emit_rat_const(arena, carrier, c);
        arena.mul(c_id, mono_id)
    }
}

fn emit_monomial(arena: &mut SymArena, carrier: SymCarrier, m: &Monomial) -> SymId {
    let mut iter = m.factors.iter();
    let Some(&(v0, e0)) = iter.next() else {
        return arena.one_of(carrier);
    };
    let mut acc = emit_var_pow(arena, carrier, v0, e0);
    for &(v, e) in iter {
        let factor = emit_var_pow(arena, carrier, v, e);
        acc = arena.mul(acc, factor);
    }
    acc
}

fn emit_var_pow(arena: &mut SymArena, carrier: SymCarrier, var: u32, exp: u32) -> SymId {
    let v = arena.var(var, carrier);
    if exp == 1 {
        v
    } else {
        let e = emit_rat_const(arena, carrier, &Rat::from_int(Int::from(exp)));
        arena.pow(v, e)
    }
}

fn emit_rat_const(arena: &mut SymArena, carrier: SymCarrier, r: &Rat) -> SymId {
    match carrier {
        SymCarrier::Int => arena.int(r.num()),
        SymCarrier::Rat => arena.rat(r.clone()),
        SymCarrier::F64 => arena.f64(rat_to_canon_f64(r)),
        SymCarrier::F32 | SymCarrier::Bool => {
            arena.f32(CanonF32::new(rat_to_canon_f64(r).get() as f32))
        }
    }
}

pub(crate) fn rat_to_canon_f64(r: &Rat) -> CanonF64 {
    let neg = r.is_negative();
    let abs_num = r.num_ref().abs();
    let den = r.den_ref();
    if let (Some(n), Some(d)) = (abs_num.to_u64(), den.to_u64())
        && n <= (1u64 << 53)
        && d <= (1u64 << 53)
    {
        let v = (n as f64) / (d as f64);
        return CanonF64::new(if neg { -v } else { v });
    }
    let top_exp = (abs_num.bit_len() as i64).saturating_sub(den.bit_len() as i64);
    if top_exp > 1025 {
        return CanonF64::new(if neg {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        });
    }
    if top_exp < -1076 {
        return CanonF64::new(if neg { -0.0 } else { 0.0 });
    }
    let shift = 55i64 - top_exp;
    let (scaled_n, scaled_d) = if shift >= 0 {
        let sh = u16::try_from(shift).unwrap_or(u16::MAX);
        (abs_num.mul(&Int::pow2(sh)), den.clone())
    } else {
        let sh = u16::try_from(-shift).unwrap_or(u16::MAX);
        (abs_num, den.mul(&Int::pow2(sh)))
    };
    let q = scaled_n.div_floor(&scaled_d).unwrap_or(Int::zero());
    let mant = q.to_u64().unwrap_or(u64::MAX) as f64;
    let scale = -i32::try_from(shift).unwrap_or(0);
    let val = if scale < -1022 {
        (mant * 2.0_f64.powi(-1022)) * 2.0_f64.powi(scale + 1022)
    } else {
        mant * 2.0_f64.powi(scale)
    };
    CanonF64::new(if neg { -val } else { val })
}
