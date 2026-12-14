//! Strictly iterative exact expression evaluation and finite-domain exhaustive
//! verification for [`crate::proof_kernel::ProofTerm::Eval`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::proof_kernel::error::ProofError;
use crate::proof_kernel::expr::{BinOp, ProofExpr, ProofVal, UnOp};
use crate::proof_kernel::hash::collect_free_vars;
use crate::proof_kernel::linear_bind::{hyps_justify_finite_vals, hyps_justify_int_range};
use crate::proof_kernel::term::{EvalBinding, EvalDomain};
use crate::proof_kernel::{MAX_EVAL_POINTS, MAX_EVAL_STEPS, MAX_PROOF_INT_BITS};

enum IntBinOp {
    Add,
    Sub,
    Mul,
    DivEuclid,
    ModEuclid,
    Lt,
    Le,
    Gt,
    Ge,
}

enum StrictBinOp {
    Eq,
    Ne,
    Int(IntBinOp),
}

enum EvalTask<'a> {
    Eval(&'a ProofExpr),
    ApplyUnary(UnOp),
    AfterBinLhs(BinOp, &'a ProofExpr),
    CheckBool,
    ApplyBinary(StrictBinOp),
    AfterIfCond(&'a ProofExpr, &'a ProofExpr),
    BuildTuple(usize),
    BindLet(SymId, &'a ProofExpr),
    UnbindLet,
}

/// Strictly iterative exact evaluator with short-circuiting boolean operators.
#[cfg(test)]
pub(crate) fn eval_expr(
    expr: &ProofExpr,
    initial_env: &FastHashMap<SymId, ProofVal>,
) -> Result<ProofVal, ProofError> {
    let mut budget = MAX_EVAL_STEPS;
    eval_expr_with_budget(expr, initial_env, &mut budget)
}

fn eval_expr_with_budget(
    expr: &ProofExpr,
    initial_env: &FastHashMap<SymId, ProofVal>,
    budget: &mut u64,
) -> Result<ProofVal, ProofError> {
    let mut env = initial_env.clone();
    let mut shadow_undo: Vec<(SymId, Option<ProofVal>)> = Vec::new();
    let mut tasks = vec![EvalTask::Eval(expr)];
    let mut vals: Vec<ProofVal> = Vec::new();

    while let Some(task) = tasks.pop() {
        if *budget == 0 {
            return Err(eval_err("evaluation step budget exceeded"));
        }
        *budget -= 1;
        match task {
            EvalTask::Eval(node) => dispatch_eval(node, &env, &mut tasks, &mut vals)?,
            EvalTask::ApplyUnary(op) => {
                let arg = pop_val(&mut vals);
                vals.push(apply_unary(op, &arg)?);
            }
            EvalTask::AfterBinLhs(op, rhs) => {
                handle_bin_lhs(op, rhs, &mut tasks, &mut vals)?;
            }
            EvalTask::CheckBool => {
                let v = pop_val(&mut vals);
                match v {
                    ProofVal::Bool(b) => vals.push(ProofVal::Bool(b)),
                    _ => return Err(eval_err("expected boolean operand")),
                }
            }
            EvalTask::ApplyBinary(op) => {
                let rhs = pop_val(&mut vals);
                let lhs = pop_val(&mut vals);
                vals.push(apply_binary(op, &lhs, &rhs)?);
            }
            EvalTask::AfterIfCond(then_branch, else_branch) => {
                let ProofVal::Bool(cond) = pop_val(&mut vals) else {
                    return Err(eval_err("if condition must evaluate to bool"));
                };
                tasks.push(EvalTask::Eval(if cond { then_branch } else { else_branch }));
            }
            EvalTask::BuildTuple(len) => {
                let start = vals.len().saturating_sub(len);
                let elems = vals.split_off(start);
                vals.push(ProofVal::Tuple(elems));
            }
            EvalTask::BindLet(sym, body) => {
                let bound_val = pop_val(&mut vals);
                let prev = env.insert(sym, bound_val);
                shadow_undo.push((sym, prev));
                tasks.push(EvalTask::UnbindLet);
                tasks.push(EvalTask::Eval(body));
            }
            EvalTask::UnbindLet => {
                if let Some((sym, prev)) = shadow_undo.pop() {
                    match prev {
                        Some(v) => {
                            env.insert(sym, v);
                        }
                        None => {
                            env.remove(&sym);
                        }
                    }
                }
            }
        }
    }
    Ok(pop_val(&mut vals))
}

fn dispatch_eval<'a>(
    node: &'a ProofExpr,
    env: &FastHashMap<SymId, ProofVal>,
    tasks: &mut Vec<EvalTask<'a>>,
    vals: &mut Vec<ProofVal>,
) -> Result<(), ProofError> {
    match node {
        ProofExpr::Val(v) => {
            check_val_bits(v)?;
            vals.push(v.clone());
        }
        ProofExpr::Var(sym) => {
            let v = env
                .get(sym)
                .ok_or(ProofError::UnboundEvalVar { var: *sym })?;
            vals.push(v.clone());
        }
        ProofExpr::Unary { op, arg } => {
            tasks.push(EvalTask::ApplyUnary(*op));
            tasks.push(EvalTask::Eval(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            tasks.push(EvalTask::AfterBinLhs(*op, rhs));
            tasks.push(EvalTask::Eval(lhs));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(EvalTask::AfterIfCond(then_branch, else_branch));
            tasks.push(EvalTask::Eval(cond));
        }
        ProofExpr::Tuple(elems) => {
            tasks.push(EvalTask::BuildTuple(elems.len()));
            for e in elems.iter().rev() {
                tasks.push(EvalTask::Eval(e));
            }
        }
        ProofExpr::Call { .. } => {
            return Err(eval_err("cannot evaluate uninterpreted function call"));
        }
        ProofExpr::Let { name, value, body } => {
            tasks.push(EvalTask::BindLet(*name, body));
            tasks.push(EvalTask::Eval(value));
        }
    }
    Ok(())
}

fn handle_bin_lhs<'a>(
    op: BinOp,
    rhs: &'a ProofExpr,
    tasks: &mut Vec<EvalTask<'a>>,
    vals: &mut Vec<ProofVal>,
) -> Result<(), ProofError> {
    match op {
        BinOp::And => {
            let ProofVal::Bool(b) = pop_val(vals) else {
                return Err(eval_err("logical and requires boolean operands"));
            };
            if !b {
                vals.push(ProofVal::Bool(false));
            } else {
                tasks.push(EvalTask::CheckBool);
                tasks.push(EvalTask::Eval(rhs));
            }
        }
        BinOp::Or => {
            let ProofVal::Bool(b) = pop_val(vals) else {
                return Err(eval_err("logical or requires boolean operands"));
            };
            if b {
                vals.push(ProofVal::Bool(true));
            } else {
                tasks.push(EvalTask::CheckBool);
                tasks.push(EvalTask::Eval(rhs));
            }
        }
        BinOp::Implies => {
            let ProofVal::Bool(b) = pop_val(vals) else {
                return Err(eval_err("implication requires boolean operands"));
            };
            if !b {
                vals.push(ProofVal::Bool(true));
            } else {
                tasks.push(EvalTask::CheckBool);
                tasks.push(EvalTask::Eval(rhs));
            }
        }
        other => {
            let strict = match other {
                BinOp::Add => StrictBinOp::Int(IntBinOp::Add),
                BinOp::Sub => StrictBinOp::Int(IntBinOp::Sub),
                BinOp::Mul => StrictBinOp::Int(IntBinOp::Mul),
                BinOp::DivEuclid => StrictBinOp::Int(IntBinOp::DivEuclid),
                BinOp::ModEuclid => StrictBinOp::Int(IntBinOp::ModEuclid),
                BinOp::Eq => StrictBinOp::Eq,
                BinOp::Ne => StrictBinOp::Ne,
                BinOp::Lt => StrictBinOp::Int(IntBinOp::Lt),
                BinOp::Le => StrictBinOp::Int(IntBinOp::Le),
                BinOp::Gt => StrictBinOp::Int(IntBinOp::Gt),
                BinOp::Ge => StrictBinOp::Int(IntBinOp::Ge),
                BinOp::And | BinOp::Or | BinOp::Implies => return Ok(()),
            };
            tasks.push(EvalTask::ApplyBinary(strict));
            tasks.push(EvalTask::Eval(rhs));
        }
    }
    Ok(())
}

fn check_int_bits(n: &Int) -> Result<(), ProofError> {
    if n.bit_len() > MAX_PROOF_INT_BITS {
        return Err(eval_err("integer bit length exceeds proof kernel ceiling"));
    }
    Ok(())
}

fn checked_int_val(n: Int) -> Result<ProofVal, ProofError> {
    check_int_bits(&n).map(|()| ProofVal::Int(n))
}

fn check_val_bits(val: &ProofVal) -> Result<(), ProofError> {
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        match cur {
            ProofVal::Int(n) => check_int_bits(n)?,
            ProofVal::Tuple(elems) => stack.extend(elems.iter()),
            ProofVal::Bool(_) | ProofVal::Atom(_) => {}
        }
    }
    Ok(())
}

fn apply_unary(op: UnOp, arg: &ProofVal) -> Result<ProofVal, ProofError> {
    match (op, arg) {
        (UnOp::Neg, ProofVal::Int(n)) => checked_int_val(n.neg()),
        (UnOp::Abs, ProofVal::Int(n)) => checked_int_val(n.abs()),
        (UnOp::Not, ProofVal::Bool(b)) => Ok(ProofVal::Bool(!*b)),
        _ => Err(eval_err("unary operator type mismatch")),
    }
}

fn apply_binary(op: StrictBinOp, lhs: &ProofVal, rhs: &ProofVal) -> Result<ProofVal, ProofError> {
    match op {
        StrictBinOp::Eq => Ok(ProofVal::Bool(lhs == rhs)),
        StrictBinOp::Ne => Ok(ProofVal::Bool(lhs != rhs)),
        StrictBinOp::Int(int_op) => apply_int_binary(int_op, lhs, rhs),
    }
}

fn apply_int_binary(op: IntBinOp, lhs: &ProofVal, rhs: &ProofVal) -> Result<ProofVal, ProofError> {
    let (ProofVal::Int(a), ProofVal::Int(b)) = (lhs, rhs) else {
        return Err(eval_err("integer operator type mismatch"));
    };
    check_int_bits(a)?;
    check_int_bits(b)?;
    match op {
        IntBinOp::Add => checked_int_val(a.add(b)),
        IntBinOp::Sub => checked_int_val(a.sub(b)),
        IntBinOp::Mul => {
            if !a.is_zero()
                && !b.is_zero()
                && a.bit_len().saturating_add(b.bit_len()).saturating_sub(1) > MAX_PROOF_INT_BITS
            {
                return Err(eval_err("integer bit length exceeds proof kernel ceiling"));
            }
            checked_int_val(a.mul(b))
        }
        IntBinOp::DivEuclid => a
            .div_euclid(b)
            .map_err(|_| eval_err("division by zero"))
            .and_then(checked_int_val),
        IntBinOp::ModEuclid => a
            .rem_euclid(b)
            .map_err(|_| eval_err("modulo by zero"))
            .and_then(checked_int_val),
        IntBinOp::Lt => Ok(ProofVal::Bool(a < b)),
        IntBinOp::Le => Ok(ProofVal::Bool(a <= b)),
        IntBinOp::Gt => Ok(ProofVal::Bool(a > b)),
        IntBinOp::Ge => Ok(ProofVal::Bool(a >= b)),
    }
}

fn pop_val(vals: &mut Vec<ProofVal>) -> ProofVal {
    vals.pop().unwrap_or(ProofVal::Bool(false))
}

const fn eval_err(reason: &'static str) -> ProofError {
    ProofError::EvalFailed { reason }
}

/// Exhaustively verifies `hyps => goal` over the finite Cartesian product of `domains`.
pub(crate) fn eval_exhaustive(
    domains: &[EvalBinding],
    max_points: u32,
    hyps: &[ProofExpr],
    goal: &ProofExpr,
) -> Result<(), ProofError> {
    let limit = max_points.min(MAX_EVAL_POINTS);
    let mut seen_vars = FastHashSet::with_capacity_and_hasher(domains.len(), Default::default());
    let mut domain_vals: Vec<(SymId, Vec<ProofVal>)> = Vec::with_capacity(domains.len());
    let mut total_points: u64 = 1;

    for binding in domains {
        if !seen_vars.insert(binding.var) {
            return Err(ProofError::DuplicateBinder { var: binding.var });
        }
        let values = materialize_domain(binding, limit)?;
        total_points = total_points.saturating_mul(values.len() as u64);
        if total_points > u64::from(limit) {
            return Err(ProofError::EvalDomainTooLarge {
                points: total_points,
                limit,
            });
        }
        domain_vals.push((binding.var, values));
    }
    if u64::from(limit) == 0 {
        return Err(ProofError::EvalDomainTooLarge {
            points: total_points,
            limit,
        });
    }
    for (binding, (_, values)) in domains.iter().zip(domain_vals.iter()) {
        ensure_domain_justified(binding, values, hyps)?;
    }

    ensure_all_vars_bound(goal, hyps, &seen_vars)?;
    let mut indices = vec![0usize; domain_vals.len()];
    let mut env: FastHashMap<SymId, ProofVal> =
        FastHashMap::with_capacity_and_hasher(domain_vals.len(), Default::default());
    let mut step_budget = MAX_EVAL_STEPS;
    loop {
        env.clear();
        for (slot, (var, vals)) in domain_vals.iter().enumerate() {
            env.insert(*var, vals[indices[slot]].clone());
        }
        check_point(&domain_vals, &indices, &env, hyps, goal, &mut step_budget)?;
        if !advance_mixed_radix(&mut indices, &domain_vals) {
            break;
        }
    }
    Ok(())
}

fn materialize_domain(binding: &EvalBinding, limit: u32) -> Result<Vec<ProofVal>, ProofError> {
    match &binding.domain {
        EvalDomain::Bool => Ok(vec![ProofVal::Bool(false), ProofVal::Bool(true)]),
        EvalDomain::IntRange { lo, hi } => {
            if lo > hi {
                return Err(ProofError::EmptyEvalDomain { var: binding.var });
            }
            check_int_bits(lo)?;
            check_int_bits(hi)?;
            let span = hi.sub(lo).add(&Int::one());
            let Some(count_i64) = span.as_small() else {
                return Err(ProofError::EvalDomainTooLarge {
                    points: u64::MAX,
                    limit,
                });
            };
            let count = count_i64 as u64;
            if count > u64::from(limit) {
                return Err(ProofError::EvalDomainTooLarge {
                    points: count,
                    limit,
                });
            }
            let mut out = Vec::with_capacity(count as usize);
            let mut cur = lo.clone();
            let one = Int::one();
            for _ in 0..count {
                out.push(ProofVal::Int(cur.clone()));
                cur = cur.add(&one);
            }
            Ok(out)
        }
        EvalDomain::FiniteVals(vals) => {
            if vals.is_empty() {
                return Err(ProofError::EmptyEvalDomain { var: binding.var });
            }
            for v in vals {
                check_val_bits(v)?;
            }
            Ok(vals.clone())
        }
    }
}

fn ensure_domain_justified(
    binding: &EvalBinding,
    values: &[ProofVal],
    hyps: &[ProofExpr],
) -> Result<(), ProofError> {
    let target = ProofExpr::Var(binding.var);
    let justified = match &binding.domain {
        EvalDomain::IntRange { lo, hi } => hyps_justify_int_range(hyps, &target, lo, hi),
        EvalDomain::Bool | EvalDomain::FiniteVals(_) => {
            let mut allowed: FastHashSet<ProofVal> =
                FastHashSet::with_capacity_and_hasher(values.len(), Default::default());
            for v in values {
                allowed.insert(v.clone());
            }
            hyps_justify_finite_vals(hyps, &target, &allowed)
        }
    };
    if !justified {
        return Err(ProofError::UnjustifiedEvalDomain { var: binding.var });
    }
    Ok(())
}

fn ensure_all_vars_bound(
    goal: &ProofExpr,
    hyps: &[ProofExpr],
    bound: &FastHashSet<SymId>,
) -> Result<(), ProofError> {
    let mut needed = FastHashSet::default();
    collect_free_vars(goal, &mut needed);
    for h in hyps {
        collect_free_vars(h, &mut needed);
    }
    let mut missing: Vec<SymId> = needed.into_iter().filter(|v| !bound.contains(v)).collect();
    missing.sort_unstable();
    if let Some(&var) = missing.first() {
        return Err(ProofError::UnboundEvalVar { var });
    }
    Ok(())
}

fn check_point(
    domain_vals: &[(SymId, Vec<ProofVal>)],
    indices: &[usize],
    env: &FastHashMap<SymId, ProofVal>,
    hyps: &[ProofExpr],
    goal: &ProofExpr,
    step_budget: &mut u64,
) -> Result<(), ProofError> {
    for h in hyps {
        match eval_expr_with_budget(h, env, step_budget)? {
            ProofVal::Bool(true) => {}
            ProofVal::Bool(false) => return Ok(()),
            _ => return Err(eval_err("hypothesis did not evaluate to bool")),
        }
    }
    match eval_expr_with_budget(goal, env, step_budget)? {
        ProofVal::Bool(true) => Ok(()),
        ProofVal::Bool(false) => {
            let bindings = domain_vals
                .iter()
                .enumerate()
                .map(|(slot, (var, vals))| (*var, vals[indices[slot]].clone()))
                .collect();
            Err(ProofError::EvalCounterexample { bindings })
        }
        _ => Err(eval_err("goal did not evaluate to bool")),
    }
}

fn advance_mixed_radix(indices: &mut [usize], domain_vals: &[(SymId, Vec<ProofVal>)]) -> bool {
    for slot in (0..indices.len()).rev() {
        indices[slot] += 1;
        if indices[slot] < domain_vals[slot].1.len() {
            return true;
        }
        indices[slot] = 0;
    }
    false
}
