//! Statement quality analysis: vacuous premise detection and 1-/2-element
//! trivial model probing (`design/04-01 §8.2(6)`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use super::expr::{TheoryBinOp, TheoryExpr, TheoryUnOp, TheoryVal};
use super::model::{TheoryLaw, TheoryOpSpec};

/// Finding describing a vacuous law whose premises are statically unsatisfiable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VacuousLawFinding {
    /// Law name.
    pub law_name: SymId,
    /// Explanation of why premises are unsatisfiable.
    pub reason: String,
}

/// Statement quality analysis report (`design/04-01 §8.2(6)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatementQualityReport {
    /// Laws with statically unsatisfiable premises.
    pub vacuous_laws: Vec<VacuousLawFinding>,
    /// `true` iff every law holds on the 1-element trivial carrier `{0}`.
    pub admits_trivial_1_model: bool,
    /// `true` iff all laws hold on at least one bounded 2-element carrier `{0, 1}` model.
    pub admits_trivial_2_model: bool,
}

/// Runs deterministic statement quality analysis: detects vacuous premises and
/// checks 1- and 2-element trivial models strictly iteratively (`design/04-01 §8.2(6)`).
#[must_use]
pub fn analyze_statement_quality(
    laws: &[TheoryLaw],
    ops: &[TheoryOpSpec],
) -> StatementQualityReport {
    let mut vacuous_laws = Vec::new();
    for law in laws {
        if let Some(reason) = detect_vacuous_premises(&law.premises) {
            vacuous_laws.push(VacuousLawFinding {
                law_name: law.name,
                reason,
            });
        }
    }
    let mut nullary_pos: FastHashMap<SymId, i64> = FastHashMap::default();
    let mut next_nullary = 0i64;
    for op in ops {
        if op.arity == 0 {
            nullary_pos.entry(op.name).or_insert_with(|| {
                let p = next_nullary;
                next_nullary += 1;
                p
            });
        }
    }
    let admits_trivial_1_model = check_finite_carrier_model(laws, &nullary_pos, 1, 0);
    let admits_trivial_2_model = !ops.is_empty()
        && (0..4u8).any(|mode| check_finite_carrier_model(laws, &nullary_pos, 2, mode));
    StatementQualityReport {
        vacuous_laws,
        admits_trivial_1_model,
        admits_trivial_2_model,
    }
}

fn detect_vacuous_premises(premises: &[TheoryExpr]) -> Option<String> {
    let mut seen: FastHashSet<&TheoryExpr> = FastHashSet::default();
    let mut eq_const: FastHashMap<SymId, &TheoryVal> = FastHashMap::default();
    for prem in premises {
        if *prem == TheoryExpr::bool_lit(false) {
            return Some("premise contains literal `false`".to_owned());
        }
        if let TheoryExpr::Unary {
            op: TheoryUnOp::Not,
            arg,
        } = prem
            && seen.contains(arg.as_ref())
        {
            return Some("premises contain both `P` and `!P`".to_owned());
        }
        if let TheoryExpr::Binary {
            op: TheoryBinOp::Ne,
            lhs,
            rhs,
        } = prem
            && lhs == rhs
        {
            return Some("premise asserts contradictory `x != x`".to_owned());
        }
        if let TheoryExpr::Binary {
            op: TheoryBinOp::Eq,
            lhs,
            rhs,
        } = prem
            && let (TheoryExpr::Var(v), TheoryExpr::Val(val)) = (lhs.as_ref(), rhs.as_ref())
        {
            if let Some(&prev) = eq_const.get(v)
                && prev != val
            {
                return Some("premises equate the same variable to two distinct values".to_owned());
            }
            eq_const.insert(*v, val);
        }
        seen.insert(prem);
    }
    for prem in premises {
        if seen.contains(&TheoryExpr::unary(TheoryUnOp::Not, prem.clone())) {
            return Some("premises contain both `P` and `!P`".to_owned());
        }
    }
    None
}

fn check_finite_carrier_model(
    laws: &[TheoryLaw],
    nullary_pos: &FastHashMap<SymId, i64>,
    card: u8,
    op_mode: u8,
) -> bool {
    for law in laws {
        let k = law.binders.len().min(3);
        let total = usize::from(card).pow(k as u32);
        let mut env: FastHashMap<SymId, u8> = FastHashMap::default();
        for mut assign in 0..total {
            env.clear();
            for &b in law.binders.iter().take(k) {
                env.insert(b, (assign % usize::from(card)) as u8);
                assign /= usize::from(card);
            }
            let prems_hold = law
                .premises
                .iter()
                .all(|p| eval_small(p, &env, nullary_pos, card, op_mode) == Some(1));
            if prems_hold
                && eval_small(&law.conclusion, &env, nullary_pos, card, op_mode) != Some(1)
            {
                return false;
            }
        }
    }
    true
}

fn eval_small(
    expr: &TheoryExpr,
    env: &FastHashMap<SymId, u8>,
    nullary_pos: &FastHashMap<SymId, i64>,
    card: u8,
    mode: u8,
) -> Option<i64> {
    enum Step<'a> {
        Visit(&'a TheoryExpr),
        Un(TheoryUnOp),
        Bin(TheoryBinOp),
        Call(SymId, usize),
    }
    let mut stack = vec![Step::Visit(expr)];
    let mut vals: Vec<i64> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => match node {
                TheoryExpr::Val(TheoryVal::Bool(b)) => vals.push(i64::from(*b)),
                TheoryExpr::Val(TheoryVal::Int(n)) => vals.push(n.as_small().unwrap_or(0)),
                TheoryExpr::Val(_) => vals.push(0),
                TheoryExpr::Var(s) => vals.push(i64::from(env.get(s).copied().unwrap_or(0))),
                TheoryExpr::Unary { op, arg } => {
                    stack.push(Step::Un(*op));
                    stack.push(Step::Visit(arg));
                }
                TheoryExpr::Binary { op, lhs, rhs } => {
                    stack.push(Step::Bin(*op));
                    stack.push(Step::Visit(rhs));
                    stack.push(Step::Visit(lhs));
                }
                TheoryExpr::Call { func, args } => {
                    stack.push(Step::Call(*func, args.len()));
                    for a in args.iter().rev() {
                        stack.push(Step::Visit(a));
                    }
                }
                _ => return None,
            },
            Step::Un(op) => {
                let a = vals.pop()?;
                vals.push(eval_small_unary(op, a, i64::from(card)));
            }
            Step::Bin(op) => {
                let r = vals.pop()?;
                let l = vals.pop()?;
                vals.push(eval_small_binary(op, l, r, i64::from(card)));
            }
            Step::Call(func, argc) => {
                let start = vals.len().saturating_sub(argc);
                let args = vals.split_off(start);
                let pos = nullary_pos.get(&func).copied().unwrap_or(0);
                vals.push(eval_small_call(mode, pos, &args, i64::from(card)));
            }
        }
    }
    vals.pop()
}

fn eval_small_unary(op: TheoryUnOp, a: i64, card: i64) -> i64 {
    match op {
        TheoryUnOp::Not => i64::from(a == 0),
        TheoryUnOp::Neg => (-a).rem_euclid(card),
        TheoryUnOp::Abs => a.abs().rem_euclid(card),
    }
}

fn eval_small_binary(op: TheoryBinOp, l: i64, r: i64, card: i64) -> i64 {
    match op {
        TheoryBinOp::Eq => i64::from(l == r),
        TheoryBinOp::Ne => i64::from(l != r),
        TheoryBinOp::Lt => i64::from(l < r),
        TheoryBinOp::Le => i64::from(l <= r),
        TheoryBinOp::Gt => i64::from(l > r),
        TheoryBinOp::Ge => i64::from(l >= r),
        TheoryBinOp::And => i64::from(l != 0 && r != 0),
        TheoryBinOp::Or => i64::from(l != 0 || r != 0),
        TheoryBinOp::Implies => i64::from(l == 0 || r != 0),
        TheoryBinOp::Add => (l.wrapping_add(r)).rem_euclid(card),
        TheoryBinOp::Sub => (l.wrapping_sub(r)).rem_euclid(card),
        TheoryBinOp::Mul => (l.wrapping_mul(r)).rem_euclid(card),
        TheoryBinOp::DivEuclid | TheoryBinOp::ModEuclid => 0,
    }
}

fn eval_small_call(mode: u8, nullary_pos: i64, args: &[i64], card: i64) -> i64 {
    match (mode, args) {
        (0, []) => 0,
        (_, []) => nullary_pos.rem_euclid(card),
        (_, [a]) => a.rem_euclid(card),
        (0, [_, _]) => 0,
        (1, [a, b]) => a.wrapping_add(*b).rem_euclid(card),
        (2, [a, b]) => (a & b).rem_euclid(card),
        (_, [a, b]) => (a | b).rem_euclid(card),
        _ => 0,
    }
}
