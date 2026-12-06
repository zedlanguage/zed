//! Strictly iterative exact ground evaluator over [`ProofExpr`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, UnOp};

enum EvalTask<'a> {
    Eval(&'a ProofExpr),
    ApplyUnary(UnOp),
    AfterBinLhs(BinOp, &'a ProofExpr),
    CheckBool,
    ApplyBinary(BinOp),
    AfterIfCond(&'a ProofExpr, &'a ProofExpr),
    BuildTuple(usize),
    BindLet(SymId, &'a ProofExpr),
    UnbindLet,
}

/// Strictly iterative exact evaluator over `ProofExpr` with short-circuiting
/// `And`/`Or`/`Implies` and lexically scoped `Let`.
pub(super) fn eval_ground(
    expr: &ProofExpr,
    initial_env: &FastHashMap<SymId, ProofVal>,
) -> Result<ProofVal, &'static str> {
    let mut env = initial_env.clone();
    let mut undo: Vec<(SymId, Option<ProofVal>)> = Vec::new();
    let mut tasks = vec![EvalTask::Eval(expr)];
    let mut vals: Vec<ProofVal> = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            EvalTask::Eval(node) => push_eval_node(node, &env, &mut tasks, &mut vals)?,
            EvalTask::ApplyUnary(op) => {
                let a = pop_val(&mut vals)?;
                vals.push(apply_unary(op, &a)?);
            }
            EvalTask::AfterBinLhs(op, rhs) => step_bin_lhs(op, rhs, &mut tasks, &mut vals)?,
            EvalTask::CheckBool | EvalTask::AfterIfCond(..) | EvalTask::BindLet(..) => {
                let top = pop_val(&mut vals)?;
                match task {
                    EvalTask::CheckBool => match top {
                        ProofVal::Bool(b) => vals.push(ProofVal::Bool(b)),
                        _ => return Err("expected boolean operand"),
                    },
                    EvalTask::AfterIfCond(tb, eb) => {
                        let ProofVal::Bool(c) = top else {
                            return Err("if condition must be bool");
                        };
                        tasks.push(EvalTask::Eval(if c { tb } else { eb }));
                    }
                    EvalTask::BindLet(sym, body) => {
                        let prev = env.insert(sym, top);
                        undo.push((sym, prev));
                        tasks.push(EvalTask::UnbindLet);
                        tasks.push(EvalTask::Eval(body));
                    }
                    _ => {}
                }
            }
            EvalTask::ApplyBinary(op) => {
                let (Some(rhs), Some(lhs)) = (vals.pop(), vals.pop()) else {
                    return Err("evaluator stack underflow");
                };
                vals.push(apply_binary(op, &lhs, &rhs)?);
            }
            EvalTask::BuildTuple(n) => {
                let start = vals.len().saturating_sub(n);
                let elems = vals.split_off(start);
                vals.push(ProofVal::Tuple(elems));
            }
            EvalTask::UnbindLet => {
                if let Some((sym, prev)) = undo.pop() {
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
    pop_val(&mut vals)
}

/// Evaluates `premises => goal` under `env`.
pub(super) fn eval_implication(
    premises: &[ProofExpr],
    goal: &ProofExpr,
    env: &FastHashMap<SymId, ProofVal>,
) -> Result<bool, &'static str> {
    for p in premises {
        match eval_ground(p, env)? {
            ProofVal::Bool(false) => return Ok(true),
            ProofVal::Bool(true) => {}
            _ => return Err("premise did not evaluate to bool"),
        }
    }
    match eval_ground(goal, env)? {
        ProofVal::Bool(b) => Ok(b),
        _ => Err("goal did not evaluate to bool"),
    }
}

fn push_eval_node<'a>(
    node: &'a ProofExpr,
    env: &FastHashMap<SymId, ProofVal>,
    tasks: &mut Vec<EvalTask<'a>>,
    vals: &mut Vec<ProofVal>,
) -> Result<(), &'static str> {
    match node {
        ProofExpr::Val(v) => vals.push(v.clone()),
        ProofExpr::Var(sym) => {
            let v = env.get(sym).ok_or("unbound variable")?;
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
        ProofExpr::Call { .. } => return Err("uninterpreted function call"),
        ProofExpr::Let { name, value, body } => {
            tasks.push(EvalTask::BindLet(*name, body));
            tasks.push(EvalTask::Eval(value));
        }
    }
    Ok(())
}

fn step_bin_lhs<'a>(
    op: BinOp,
    rhs: &'a ProofExpr,
    tasks: &mut Vec<EvalTask<'a>>,
    vals: &mut Vec<ProofVal>,
) -> Result<(), &'static str> {
    match op {
        BinOp::And | BinOp::Or | BinOp::Implies => {
            let ProofVal::Bool(b) = pop_val(vals)? else {
                return Err("logical operator requires bool");
            };
            match (op, b) {
                (BinOp::And, false) => vals.push(ProofVal::Bool(false)),
                (BinOp::Or, true) | (BinOp::Implies, false) => vals.push(ProofVal::Bool(true)),
                _ => {
                    tasks.push(EvalTask::CheckBool);
                    tasks.push(EvalTask::Eval(rhs));
                }
            }
        }
        other => {
            tasks.push(EvalTask::ApplyBinary(other));
            tasks.push(EvalTask::Eval(rhs));
        }
    }
    Ok(())
}

fn pop_val(vals: &mut Vec<ProofVal>) -> Result<ProofVal, &'static str> {
    vals.pop().ok_or("evaluation stack underflow")
}

fn apply_unary(op: UnOp, arg: &ProofVal) -> Result<ProofVal, &'static str> {
    match (op, arg) {
        (UnOp::Neg, ProofVal::Int(n)) => Ok(ProofVal::Int(n.neg())),
        (UnOp::Abs, ProofVal::Int(n)) => Ok(ProofVal::Int(n.abs())),
        (UnOp::Not, ProofVal::Bool(b)) => Ok(ProofVal::Bool(!*b)),
        _ => Err("unary type mismatch"),
    }
}

fn apply_binary(op: BinOp, lhs: &ProofVal, rhs: &ProofVal) -> Result<ProofVal, &'static str> {
    match op {
        BinOp::Eq => Ok(ProofVal::Bool(lhs == rhs)),
        BinOp::Ne => Ok(ProofVal::Bool(lhs != rhs)),
        _ => {
            let (ProofVal::Int(a), ProofVal::Int(b)) = (lhs, rhs) else {
                return Err("integer operator type mismatch");
            };
            match op {
                BinOp::Add => Ok(ProofVal::Int(a.add(b))),
                BinOp::Sub => Ok(ProofVal::Int(a.sub(b))),
                BinOp::Mul => Ok(ProofVal::Int(a.mul(b))),
                BinOp::DivEuclid => a
                    .div_euclid(b)
                    .map(ProofVal::Int)
                    .map_err(|_| "division by zero"),
                BinOp::ModEuclid => a
                    .rem_euclid(b)
                    .map(ProofVal::Int)
                    .map_err(|_| "modulo by zero"),
                BinOp::Lt => Ok(ProofVal::Bool(a < b)),
                BinOp::Le => Ok(ProofVal::Bool(a <= b)),
                BinOp::Gt => Ok(ProofVal::Bool(a > b)),
                BinOp::Ge => Ok(ProofVal::Bool(a >= b)),
                _ => Err("unsupported binary operator"),
            }
        }
    }
}
