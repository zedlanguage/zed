//! Elementary linear-substitution antiderivative rules (`exp`, `sin`, `cos`,
//! `log`, `1/(a*x+b)`, `(a*x+b)^n`), Liouville `#notElementary` witnesses,
//! and iterative numerical certification evaluation for [`super::integral`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::arena::{SymArena, SymNode};
use super::integral::{NoClosedFormReason, integrate_poly};
use super::poly_expand::expand;
use super::{AlgebraLaws, SymCarrier, SymId, SymRefusal, WorkBudget};

pub(super) fn integrate_sum_terms(
    arena: &mut SymArena,
    root: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    let mut flat: Vec<(bool, SymId)> = Vec::new();
    let mut stack = vec![(false, root)];
    while let Some((neg, id)) = stack.pop() {
        if flat.len() > budget.limit() {
            return Err(SymRefusal::BudgetExceeded {
                operation: "integral",
                predicted: flat.len(),
                limit: budget.limit(),
            });
        }
        match arena.get(id).cloned() {
            Some(SymNode::Add(a, b)) => {
                stack.push((neg, b));
                stack.push((neg, a));
            }
            Some(SymNode::Sub(a, b)) => {
                stack.push((!neg, b));
                stack.push((neg, a));
            }
            Some(SymNode::Neg(a)) => stack.push((!neg, a)),
            Some(_) => flat.push((neg, id)),
            None => return Err(SymRefusal::InvalidSymId { id }),
        }
    }
    let mut acc: Option<SymId> = None;
    for (neg, term) in flat {
        let raw_anti = integrate_atomic_term(arena, term, var_idx, carrier, budget)?;
        let signed = if neg { arena.neg(raw_anti) } else { raw_anti };
        acc = Some(match acc {
            None => signed,
            Some(prev) => arena.add(prev, signed),
        });
    }
    Ok(acc.unwrap_or(root))
}

fn integrate_atomic_term(
    arena: &mut SymArena,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    if !depends_on_var(arena, term, var_idx) {
        let x = arena.var(var_idx, carrier);
        return Ok(arena.mul(term, x));
    }
    if let Ok((poly, _)) = expand(arena, term, AlgebraLaws::Reals, budget) {
        return integrate_poly(&poly, var_idx)?.to_sym_expr(arena);
    }
    let (scale_num, scale_den, core) = peel_const_factors(arena, term, var_idx);
    if !scale_num.is_empty() || !scale_den.is_empty() {
        let core_anti = integrate_elementary_core(arena, core, var_idx, carrier, budget)?;
        return Ok(reapply_const_factors(
            arena, core_anti, &scale_num, &scale_den,
        ));
    }
    integrate_elementary_core(arena, core, var_idx, carrier, budget)
}

fn peel_const_factors(
    arena: &SymArena,
    root: SymId,
    var_idx: u32,
) -> (Vec<SymId>, Vec<SymId>, SymId) {
    let mut num = Vec::new();
    let mut den = Vec::new();
    let mut cur = root;
    loop {
        match arena.get(cur) {
            Some(&SymNode::Mul(a, b)) if !depends_on_var(arena, a, var_idx) => {
                num.push(a);
                cur = b;
            }
            Some(&SymNode::Mul(a, b)) if !depends_on_var(arena, b, var_idx) => {
                num.push(b);
                cur = a;
            }
            Some(&SymNode::Div(a, b)) if !depends_on_var(arena, b, var_idx) => {
                den.push(b);
                cur = a;
            }
            _ => break,
        }
    }
    (num, den, cur)
}

fn reapply_const_factors(
    arena: &mut SymArena,
    mut expr: SymId,
    num: &[SymId],
    den: &[SymId],
) -> SymId {
    for &c in num.iter().rev() {
        expr = arena.mul(c, expr);
    }
    for &d in den.iter().rev() {
        expr = arena.div(expr, d);
    }
    expr
}

fn integrate_elementary_core(
    arena: &mut SymArena,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    if let Ok((poly, _)) = expand(arena, term, AlgebraLaws::Reals, budget) {
        return integrate_poly(&poly, var_idx)?.to_sym_expr(arena);
    }
    let node = arena
        .get(term)
        .cloned()
        .ok_or(SymRefusal::InvalidSymId { id: term })?;
    match node {
        SymNode::Exp(arg) => integrate_exp(arena, arg, term, var_idx, carrier, budget),
        SymNode::Sin(arg) => integrate_trig(arena, arg, true, term, var_idx, carrier, budget),
        SymNode::Cos(arg) => integrate_trig(arena, arg, false, term, var_idx, carrier, budget),
        SymNode::Log(arg) => integrate_log(arena, arg, term, var_idx, carrier, budget),
        SymNode::Div(num, den) => integrate_div(arena, num, den, term, var_idx, carrier, budget),
        SymNode::Pow(base, exp) => integrate_pow(arena, base, exp, term, var_idx, carrier, budget),
        _ => Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: term },
        }),
    }
}

fn require_float_carrier(carrier: SymCarrier) -> Result<(), SymRefusal> {
    if carrier.is_float() {
        Ok(())
    } else {
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier,
        })
    }
}

/// Extracts `(a, arg)` when `arg = a * x + b` with non-zero constant `a` and
/// returns `Err(true)` when `arg` is a polynomial in `x` of degree `>= 2`.
fn match_linear_in_var(
    arena: &mut SymArena,
    arg: SymId,
    var_idx: u32,
    budget: WorkBudget,
) -> Result<(Rat, SymId), bool> {
    let Ok((poly, _)) = expand(arena, arg, AlgebraLaws::Reals, budget) else {
        return Err(false);
    };
    let mut a_coeff = Rat::zero();
    let mut max_deg = 0u32;
    for (mono, coeff) in poly.terms() {
        let mut var_deg = 0u32;
        for &(v, e) in mono.factors() {
            if v == var_idx {
                var_deg = e;
            } else {
                return Err(false);
            }
        }
        max_deg = max_deg.max(var_deg);
        if var_deg == 1 {
            a_coeff = a_coeff.add(coeff);
        }
    }
    if max_deg >= 2 {
        return Err(true);
    }
    if max_deg == 1 && !a_coeff.is_zero() {
        return Ok((a_coeff, arg));
    }
    Err(false)
}

fn integrate_exp(
    arena: &mut SymArena,
    arg: SymId,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    match match_linear_in_var(arena, arg, var_idx, budget) {
        Ok((a, u)) => {
            require_float_carrier(carrier)?;
            let eu = arena.exp(u);
            Ok(div_by_rat(arena, eu, &a, carrier))
        }
        Err(true) => Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary,
        }),
        Err(false) => Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: term },
        }),
    }
}

fn integrate_trig(
    arena: &mut SymArena,
    arg: SymId,
    is_sin: bool,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    match match_linear_in_var(arena, arg, var_idx, budget) {
        Ok((a, u)) => {
            require_float_carrier(carrier)?;
            let base = if is_sin {
                let c = arena.cos(u);
                arena.neg(c)
            } else {
                arena.sin(u)
            };
            Ok(div_by_rat(arena, base, &a, carrier))
        }
        Err(_) => Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: term },
        }),
    }
}

fn integrate_log(
    arena: &mut SymArena,
    arg: SymId,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    match match_linear_in_var(arena, arg, var_idx, budget) {
        Ok((a, u)) => {
            require_float_carrier(carrier)?;
            let lu = arena.log(u);
            let u_lu = arena.mul(u, lu);
            let diff = arena.sub(u_lu, u);
            Ok(div_by_rat(arena, diff, &a, carrier))
        }
        Err(_) => Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: term },
        }),
    }
}

fn integrate_div(
    arena: &mut SymArena,
    num: SymId,
    den: SymId,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    if !depends_on_var(arena, num, var_idx) {
        if let Ok((a, u)) = match_linear_in_var(arena, den, var_idx, budget) {
            require_float_carrier(carrier)?;
            let lu = arena.log(u);
            let scaled = if is_one_node(arena, num) {
                lu
            } else {
                arena.mul(num, lu)
            };
            return Ok(div_by_rat(arena, scaled, &a, carrier));
        }
        if let Some(SymNode::Log(inner)) = arena.get(den).cloned()
            && match_linear_in_var(arena, inner, var_idx, budget).is_ok()
        {
            return Err(SymRefusal::NoClosedForm {
                reason: NoClosedFormReason::NotElementary,
            });
        }
    }
    if is_liouville_quotient(arena, num, den, var_idx, budget) {
        return Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary,
        });
    }
    Err(SymRefusal::NoClosedForm {
        reason: NoClosedFormReason::OutsideFragment { at: term },
    })
}

fn is_liouville_quotient(
    arena: &mut SymArena,
    num: SymId,
    den: SymId,
    var_idx: u32,
    budget: WorkBudget,
) -> bool {
    if match_linear_in_var(arena, den, var_idx, budget).is_err() {
        return false;
    }
    match arena.get(num).cloned() {
        Some(SymNode::Sin(u) | SymNode::Cos(u) | SymNode::Exp(u)) => {
            match_linear_in_var(arena, u, var_idx, budget).is_ok()
        }
        _ => false,
    }
}

fn integrate_pow(
    arena: &mut SymArena,
    base: SymId,
    exp: SymId,
    term: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<SymId, SymRefusal> {
    let Some(n) = const_i64(arena, exp) else {
        return Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: term },
        });
    };
    let Ok((a, u)) = match_linear_in_var(arena, base, var_idx, budget) else {
        return Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: term },
        });
    };
    if n == -1 {
        require_float_carrier(carrier)?;
        let lu = arena.log(u);
        return Ok(div_by_rat(arena, lu, &a, carrier));
    }
    let next_n = n.checked_add(1).ok_or(SymRefusal::NumericOverflow {
        max_bits: super::MAX_EXACT_POW_BITS,
    })?;
    let denom = a.mul(&Rat::from_int(Int::from(next_n)));
    let exact_int_ok = next_n >= 0 && Rat::one().div(&denom).is_ok_and(|r| r.is_integer());
    if carrier == SymCarrier::Int && !exact_int_ok {
        return Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier,
        });
    }
    let exp_id = const_from_i64(arena, carrier, next_n);
    let pw = arena.pow(u, exp_id);
    Ok(div_by_rat(arena, pw, &denom, carrier))
}

pub(super) fn eval_f64(arena: &SymArena, root: SymId, var_idx: u32, x: f64) -> Option<f64> {
    let mut stack = vec![(root, false)];
    let mut vals: Vec<f64> = Vec::new();
    while let Some((id, ready)) = stack.pop() {
        let node = arena.get(id)?;
        if !ready {
            stack.push((id, true));
            let mut kids = Vec::with_capacity(2);
            node.push_children(&mut kids);
            for &k in kids.iter().rev() {
                stack.push((k, false));
            }
            continue;
        }
        let v = match node {
            SymNode::Var { index, .. } => {
                if *index == var_idx {
                    x
                } else {
                    1.23
                }
            }
            SymNode::ConstInt(n) => Rat::from_int(n.clone()).to_f64_rne(),
            SymNode::ConstRat(r) => r.to_f64_rne(),
            SymNode::ConstF64(f) => f.get(),
            SymNode::ConstF32(f) => f64::from(f.get()),
            SymNode::Neg(_) => -vals.pop()?,
            SymNode::Exp(_) => vals.pop()?.exp(),
            SymNode::Log(_) => vals.pop()?.ln(),
            SymNode::Sin(_) => vals.pop()?.sin(),
            SymNode::Cos(_) => vals.pop()?.cos(),
            SymNode::Add(_, _)
            | SymNode::Sub(_, _)
            | SymNode::Mul(_, _)
            | SymNode::Div(_, _)
            | SymNode::Pow(_, _) => {
                let (b, a) = (vals.pop()?, vals.pop()?);
                match node {
                    SymNode::Add(_, _) => a + b,
                    SymNode::Sub(_, _) => a - b,
                    SymNode::Mul(_, _) => a * b,
                    SymNode::Div(_, _) => a / b,
                    _ => a.powf(b),
                }
            }
            _ => return None,
        };
        vals.push(v);
    }
    vals.pop()
}

fn depends_on_var(arena: &SymArena, root: SymId, var_idx: u32) -> bool {
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    let mut stack = vec![root];
    let mut kids = Vec::with_capacity(2);
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        match arena.get(id) {
            Some(SymNode::Var { index, .. }) if *index == var_idx => return true,
            Some(node) => {
                kids.clear();
                node.push_children(&mut kids);
                stack.extend(kids.iter().copied());
            }
            None => {}
        }
    }
    false
}

fn div_by_rat(arena: &mut SymArena, expr: SymId, a: &Rat, carrier: SymCarrier) -> SymId {
    if *a == Rat::one() {
        return expr;
    }
    if *a == Rat::one().neg() {
        return arena.neg(expr);
    }
    let c = match carrier {
        SymCarrier::Int | SymCarrier::Bool => arena.int(a.num_ref().clone()),
        SymCarrier::Rat => arena.rat(a.clone()),
        SymCarrier::F64 => arena.f64(CanonF64::new(a.to_f64_rne())),
        SymCarrier::F32 => arena.f32(CanonF32::new(a.to_f64_rne() as f32)),
    };
    arena.div(expr, c)
}

fn const_i64(arena: &SymArena, id: SymId) -> Option<i64> {
    match arena.get(id) {
        Some(SymNode::ConstInt(n)) => n.to_i64(),
        Some(SymNode::ConstRat(r)) if r.is_integer() => r.num_ref().to_i64(),
        Some(SymNode::ConstF64(f)) if f.get().fract() == 0.0 && f.get().abs() < 1e9 => {
            Some(f.get() as i64)
        }
        Some(SymNode::ConstF32(f)) if f.get().fract() == 0.0 && f.get().abs() < 1e6 => {
            Some(f.get() as i64)
        }
        _ => None,
    }
}

fn const_from_i64(arena: &mut SymArena, carrier: SymCarrier, v: i64) -> SymId {
    match carrier {
        SymCarrier::Int | SymCarrier::Bool => arena.i64(v),
        SymCarrier::Rat => arena.rat(Rat::from_int(Int::from(v))),
        SymCarrier::F64 => arena.f64(CanonF64::new(v as f64)),
        SymCarrier::F32 => arena.f32(CanonF32::new(v as f32)),
    }
}

pub(super) fn is_zero_node(arena: &SymArena, id: SymId) -> bool {
    match arena.get(id) {
        Some(SymNode::ConstInt(n)) => n.is_zero(),
        Some(SymNode::ConstRat(r)) => r.is_zero(),
        Some(SymNode::ConstF64(f)) => f.get() == 0.0,
        Some(SymNode::ConstF32(f)) => f.get() == 0.0,
        _ => false,
    }
}

fn is_one_node(arena: &SymArena, id: SymId) -> bool {
    match arena.get(id) {
        Some(SymNode::ConstF64(f)) => f.get() == 1.0,
        Some(SymNode::ConstF32(f)) => f.get() == 1.0,
        _ => false,
    }
}
