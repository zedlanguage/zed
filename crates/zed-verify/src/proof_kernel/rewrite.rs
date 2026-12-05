//! Strictly iterative capture-avoiding substitution and structural path
//! rewriting for [`crate::proof_kernel`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::proof_kernel::hash::collect_free_vars;
use crate::proof_kernel::{BinOp, PathStep, ProofError, ProofExpr, ProofPath, UnOp};

enum SubstTask<'a> {
    Visit(&'a ProofExpr),
    BuildUnary(UnOp),
    BuildBinary(BinOp),
    BuildIf,
    BuildTuple(usize),
    BuildCall(SymId, usize),
    EnterLetBody(SymId, &'a ProofExpr),
    FinishLet(SymId),
}

/// Capture-avoiding iterative substitution of `bindings` into `expr`.
///
/// Respects `Let` shadowing and fails closed with [`ProofError::CaptureDetected`]
/// if an active replacement contains a free variable that would be captured by
/// an inner `Let` binder.
pub(crate) fn subst_expr(
    expr: &ProofExpr,
    bindings: &FastHashMap<SymId, ProofExpr>,
) -> Result<ProofExpr, ProofError> {
    if bindings.is_empty() {
        return Ok(expr.clone());
    }
    let mut rhs_free: FastHashMap<SymId, FastHashSet<SymId>> =
        FastHashMap::with_capacity_and_hasher(bindings.len(), Default::default());
    for (k, v) in bindings {
        let mut fvs = FastHashSet::default();
        collect_free_vars(v, &mut fvs);
        rhs_free.insert(*k, fvs);
    }

    let mut shadowed: FastHashMap<SymId, u32> = FastHashMap::default();
    let mut tasks = vec![SubstTask::Visit(expr)];
    let mut out: Vec<ProofExpr> = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            SubstTask::Visit(node) => {
                visit_subst(node, bindings, &rhs_free, &shadowed, &mut tasks, &mut out)?;
            }
            SubstTask::BuildUnary(op) => {
                let arg = pop_expr(&mut out);
                out.push(ProofExpr::unary(op, arg));
            }
            SubstTask::BuildBinary(op) => {
                let rhs = pop_expr(&mut out);
                let lhs = pop_expr(&mut out);
                out.push(ProofExpr::binary(op, lhs, rhs));
            }
            SubstTask::BuildIf => {
                let else_branch = pop_expr(&mut out);
                let then_branch = pop_expr(&mut out);
                let cond = pop_expr(&mut out);
                out.push(ProofExpr::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                });
            }
            SubstTask::BuildTuple(len) => {
                let elems = pop_many(&mut out, len);
                out.push(ProofExpr::Tuple(elems));
            }
            SubstTask::BuildCall(func, len) => {
                let args = pop_many(&mut out, len);
                out.push(ProofExpr::Call { func, args });
            }
            SubstTask::EnterLetBody(name, body) => {
                *shadowed.entry(name).or_insert(0) += 1;
                tasks.push(SubstTask::FinishLet(name));
                tasks.push(SubstTask::Visit(body));
            }
            SubstTask::FinishLet(name) => {
                if let Some(c) = shadowed.get_mut(&name) {
                    *c -= 1;
                    if *c == 0 {
                        shadowed.remove(&name);
                    }
                }
                let body = pop_expr(&mut out);
                let value = pop_expr(&mut out);
                out.push(ProofExpr::Let {
                    name,
                    value: Box::new(value),
                    body: Box::new(body),
                });
            }
        }
    }
    Ok(pop_expr(&mut out))
}

fn visit_subst<'a>(
    node: &'a ProofExpr,
    bindings: &FastHashMap<SymId, ProofExpr>,
    rhs_free: &FastHashMap<SymId, FastHashSet<SymId>>,
    shadowed: &FastHashMap<SymId, u32>,
    tasks: &mut Vec<SubstTask<'a>>,
    out: &mut Vec<ProofExpr>,
) -> Result<(), ProofError> {
    match node {
        ProofExpr::Val(v) => out.push(ProofExpr::Val(v.clone())),
        ProofExpr::Var(sym) => {
            if !shadowed.contains_key(sym)
                && let Some(repl) = bindings.get(sym)
            {
                if let Some(fvs) = rhs_free.get(sym) {
                    let mut captured: Option<SymId> = None;
                    for &fv in fvs {
                        if shadowed.contains_key(&fv) {
                            let is_smaller = match captured {
                                None => true,
                                Some(prev) => fv < prev,
                            };
                            if is_smaller {
                                captured = Some(fv);
                            }
                        }
                    }
                    if let Some(var) = captured {
                        return Err(ProofError::CaptureDetected { var });
                    }
                }
                out.push(repl.clone());
            } else {
                out.push(ProofExpr::Var(*sym));
            }
        }
        ProofExpr::Unary { op, arg } => {
            tasks.push(SubstTask::BuildUnary(*op));
            tasks.push(SubstTask::Visit(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            tasks.push(SubstTask::BuildBinary(*op));
            tasks.push(SubstTask::Visit(rhs));
            tasks.push(SubstTask::Visit(lhs));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(SubstTask::BuildIf);
            tasks.push(SubstTask::Visit(else_branch));
            tasks.push(SubstTask::Visit(then_branch));
            tasks.push(SubstTask::Visit(cond));
        }
        ProofExpr::Tuple(elems) => {
            tasks.push(SubstTask::BuildTuple(elems.len()));
            for e in elems.iter().rev() {
                tasks.push(SubstTask::Visit(e));
            }
        }
        ProofExpr::Call { func, args } => {
            tasks.push(SubstTask::BuildCall(*func, args.len()));
            for a in args.iter().rev() {
                tasks.push(SubstTask::Visit(a));
            }
        }
        ProofExpr::Let { name, value, body } => {
            tasks.push(SubstTask::EnterLetBody(*name, body));
            tasks.push(SubstTask::Visit(value));
        }
    }
    Ok(())
}

/// Replaces the exact subexpression at `path` inside `root` when it equals
/// `expected`, enforcing capture-freedom against enclosing `Let` binders.
pub(crate) fn rewrite_at_path(
    root: &ProofExpr,
    path: &ProofPath,
    expected: &ProofExpr,
    replacement: &ProofExpr,
) -> Result<ProofExpr, ProofError> {
    let mut out = root.clone();
    let mut bound_above: FastHashSet<SymId> = FastHashSet::default();
    let mut cursor: &mut ProofExpr = &mut out;

    for &step in &path.0 {
        cursor = descend_mut(cursor, step, &mut bound_above)?;
    }

    if !bound_above.is_empty() {
        let mut fvs = FastHashSet::default();
        collect_free_vars(expected, &mut fvs);
        collect_free_vars(replacement, &mut fvs);
        let mut captured: Vec<SymId> = fvs
            .into_iter()
            .filter(|v| bound_above.contains(v))
            .collect();
        captured.sort_unstable();
        if let Some(&var) = captured.first() {
            return Err(ProofError::CaptureDetected { var });
        }
    }

    if cursor != expected {
        return Err(ProofError::RewritePatternMismatch);
    }
    *cursor = replacement.clone();
    Ok(out)
}

fn descend_mut<'a>(
    node: &'a mut ProofExpr,
    step: PathStep,
    bound_above: &mut FastHashSet<SymId>,
) -> Result<&'a mut ProofExpr, ProofError> {
    match (node, step) {
        (ProofExpr::Unary { arg, .. }, PathStep::UnaryArg) => Ok(arg),
        (ProofExpr::Binary { lhs, .. }, PathStep::BinaryLhs) => Ok(lhs),
        (ProofExpr::Binary { rhs, .. }, PathStep::BinaryRhs) => Ok(rhs),
        (ProofExpr::If { cond, .. }, PathStep::IfCond) => Ok(cond),
        (ProofExpr::If { then_branch, .. }, PathStep::IfThen) => Ok(then_branch),
        (ProofExpr::If { else_branch, .. }, PathStep::IfElse) => Ok(else_branch),
        (ProofExpr::Tuple(elems), PathStep::TupleElem(idx)) => elems
            .get_mut(idx as usize)
            .ok_or(ProofError::InvalidRewritePath),
        (ProofExpr::Call { args, .. }, PathStep::CallArg(idx)) => args
            .get_mut(idx as usize)
            .ok_or(ProofError::InvalidRewritePath),
        (ProofExpr::Let { value, .. }, PathStep::LetValue) => Ok(value),
        (ProofExpr::Let { name, body, .. }, PathStep::LetBody) => {
            bound_above.insert(*name);
            Ok(body)
        }
        _ => Err(ProofError::InvalidRewritePath),
    }
}

fn pop_expr(stack: &mut Vec<ProofExpr>) -> ProofExpr {
    match stack.pop() {
        Some(expr) => expr,
        None => ProofExpr::bool_lit(false),
    }
}

fn pop_many(stack: &mut Vec<ProofExpr>, len: usize) -> Vec<ProofExpr> {
    let start = stack.len().saturating_sub(len);
    stack.split_off(start)
}
