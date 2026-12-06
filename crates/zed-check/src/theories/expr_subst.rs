//! Strictly iterative BLAKE3 expression hashing, free-variable collection,
//! capture-avoiding substitution, and path rewriting for [`TheoryExpr`].

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::THEORY_EXPR_HASH_TAG;
use super::error::TheoryError;
use super::expr::{
    TheoryBinOp, TheoryExpr, TheoryPath, TheoryPathStep, TheoryUnOp, TheoryVal, pop_expr, pop_many,
};

enum DigestItem<'a> {
    Expr(&'a TheoryExpr),
    Val(&'a TheoryVal),
}

/// Computes a canonical, interning-order-independent `Domain::Cert` BLAKE3 digest
/// of `expr` strictly iteratively.
#[must_use]
pub fn expr_digest(expr: &TheoryExpr, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(THEORY_EXPR_HASH_TAG);
    let mut stack = vec![DigestItem::Expr(expr)];
    while let Some(item) = stack.pop() {
        match item {
            DigestItem::Val(v) => hash_val(&mut h, v, interner, &mut stack),
            DigestItem::Expr(node) => hash_expr(&mut h, node, interner, &mut stack),
        }
    }
    h.finish()
}

fn hash_val<'a>(
    h: &mut Hasher,
    v: &'a TheoryVal,
    interner: &Interner,
    stack: &mut Vec<DigestItem<'a>>,
) {
    match v {
        TheoryVal::Bool(b) => {
            h.write_tag(0);
            h.write_tag(u8::from(*b));
        }
        TheoryVal::Int(n) => {
            h.write_tag(1);
            h.write_bytes(&n.to_bigint().to_signed_bytes_le());
        }
        TheoryVal::Atom(a) => {
            h.write_tag(2);
            h.write_str(interner.resolve(*a).unwrap_or("_"));
        }
        TheoryVal::Tuple(xs) => {
            h.write_tag(3);
            h.write_u64(xs.len() as u64);
            for x in xs.iter().rev() {
                stack.push(DigestItem::Val(x));
            }
        }
    }
}

fn hash_expr<'a>(
    h: &mut Hasher,
    node: &'a TheoryExpr,
    interner: &Interner,
    stack: &mut Vec<DigestItem<'a>>,
) {
    match node {
        TheoryExpr::Val(v) => {
            h.write_tag(10);
            stack.push(DigestItem::Val(v));
        }
        TheoryExpr::Var(s) => {
            h.write_tag(11);
            h.write_str(interner.resolve(*s).unwrap_or("_"));
        }
        TheoryExpr::Unary { op, arg } => {
            h.write_tag(12);
            h.write_tag(unop_tag(*op));
            stack.push(DigestItem::Expr(arg));
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            h.write_tag(13);
            h.write_tag(binop_tag(*op));
            stack.push(DigestItem::Expr(rhs));
            stack.push(DigestItem::Expr(lhs));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(14);
            stack.push(DigestItem::Expr(else_branch));
            stack.push(DigestItem::Expr(then_branch));
            stack.push(DigestItem::Expr(cond));
        }
        TheoryExpr::Tuple(elems) => {
            h.write_tag(15);
            h.write_u64(elems.len() as u64);
            for e in elems.iter().rev() {
                stack.push(DigestItem::Expr(e));
            }
        }
        TheoryExpr::Call { func, args } => {
            h.write_tag(16);
            h.write_str(interner.resolve(*func).unwrap_or("_"));
            h.write_u64(args.len() as u64);
            for a in args.iter().rev() {
                stack.push(DigestItem::Expr(a));
            }
        }
        TheoryExpr::Let { name, value, body } => {
            h.write_tag(17);
            h.write_str(interner.resolve(*name).unwrap_or("_"));
            stack.push(DigestItem::Expr(body));
            stack.push(DigestItem::Expr(value));
        }
    }
}

/// Collects all free variables in `expr` iteratively (respecting `Let` shadowing).
pub fn collect_free_vars(expr: &TheoryExpr, out: &mut FastHashSet<SymId>) {
    enum Act<'a> {
        Visit(&'a TheoryExpr),
        Push(SymId),
        Pop(SymId),
    }
    let mut bound: FastHashMap<SymId, u32> = FastHashMap::default();
    let mut stack = vec![Act::Visit(expr)];
    while let Some(act) = stack.pop() {
        match act {
            Act::Push(s) => *bound.entry(s).or_insert(0) += 1,
            Act::Pop(s) => dec_shadow(&mut bound, s),
            Act::Visit(node) => match node {
                TheoryExpr::Val(_) => {}
                TheoryExpr::Var(s) => {
                    if !bound.contains_key(s) {
                        out.insert(*s);
                    }
                }
                TheoryExpr::Unary { arg, .. } => stack.push(Act::Visit(arg)),
                TheoryExpr::Binary { lhs, rhs, .. } => {
                    stack.push(Act::Visit(rhs));
                    stack.push(Act::Visit(lhs));
                }
                TheoryExpr::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    stack.push(Act::Visit(else_branch));
                    stack.push(Act::Visit(then_branch));
                    stack.push(Act::Visit(cond));
                }
                TheoryExpr::Tuple(xs) | TheoryExpr::Call { args: xs, .. } => {
                    for x in xs.iter().rev() {
                        stack.push(Act::Visit(x));
                    }
                }
                TheoryExpr::Let { name, value, body } => {
                    stack.push(Act::Pop(*name));
                    stack.push(Act::Visit(body));
                    stack.push(Act::Push(*name));
                    stack.push(Act::Visit(value));
                }
            },
        }
    }
}

enum SubstTask<'a> {
    Visit(&'a TheoryExpr),
    BuildUnary(TheoryUnOp),
    BuildBinary(TheoryBinOp),
    BuildIf,
    BuildTuple(usize),
    BuildCall(SymId, usize),
    EnterLet(SymId, &'a TheoryExpr),
    FinishLet(SymId),
}

/// Strictly iterative capture-avoiding substitution of `bindings` into `expr`.
///
/// # Errors
/// Returns [`TheoryError::ChainInvalidStep`] if a replacement would capture a
/// locally bound `Let` variable.
pub fn subst_expr(
    expr: &TheoryExpr,
    bindings: &FastHashMap<SymId, TheoryExpr>,
    span: Span,
) -> Result<TheoryExpr, TheoryError> {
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
    let mut out = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            SubstTask::Visit(node) => {
                visit_subst(
                    node, bindings, &rhs_free, &shadowed, span, &mut tasks, &mut out,
                )?;
            }
            SubstTask::BuildUnary(op) => {
                let arg = pop_expr(&mut out);
                out.push(TheoryExpr::unary(op, arg));
            }
            SubstTask::BuildBinary(op) => {
                let rhs = pop_expr(&mut out);
                let lhs = pop_expr(&mut out);
                out.push(TheoryExpr::binary(op, lhs, rhs));
            }
            SubstTask::BuildIf => {
                let else_branch = pop_expr(&mut out);
                let then_branch = pop_expr(&mut out);
                let cond = pop_expr(&mut out);
                out.push(TheoryExpr::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                });
            }
            SubstTask::BuildTuple(len) => {
                let elems = pop_many(&mut out, len);
                out.push(TheoryExpr::Tuple(elems));
            }
            SubstTask::BuildCall(func, len) => {
                let args = pop_many(&mut out, len);
                out.push(TheoryExpr::Call { func, args });
            }
            SubstTask::EnterLet(name, body) => {
                *shadowed.entry(name).or_insert(0) += 1;
                tasks.push(SubstTask::FinishLet(name));
                tasks.push(SubstTask::Visit(body));
            }
            SubstTask::FinishLet(name) => {
                dec_shadow(&mut shadowed, name);
                let body = pop_expr(&mut out);
                let value = pop_expr(&mut out);
                out.push(TheoryExpr::Let {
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
    node: &'a TheoryExpr,
    bindings: &FastHashMap<SymId, TheoryExpr>,
    rhs_free: &FastHashMap<SymId, FastHashSet<SymId>>,
    shadowed: &FastHashMap<SymId, u32>,
    span: Span,
    tasks: &mut Vec<SubstTask<'a>>,
    out: &mut Vec<TheoryExpr>,
) -> Result<(), TheoryError> {
    match node {
        TheoryExpr::Val(v) => out.push(TheoryExpr::Val(v.clone())),
        TheoryExpr::Var(s) => {
            if !shadowed.contains_key(s)
                && let Some(repl) = bindings.get(s)
            {
                if let Some(fvs) = rhs_free.get(s)
                    && let Some(cap) = fvs
                        .iter()
                        .copied()
                        .filter(|v| shadowed.contains_key(v))
                        .min()
                {
                    return Err(TheoryError::ChainInvalidStep {
                        step: 0,
                        detail: format!("binder capture detected for symbol {cap:?}"),
                        span,
                    });
                }
                out.push(repl.clone());
            } else {
                out.push(TheoryExpr::Var(*s));
            }
        }
        TheoryExpr::Unary { op, arg } => {
            tasks.push(SubstTask::BuildUnary(*op));
            tasks.push(SubstTask::Visit(arg));
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            tasks.push(SubstTask::BuildBinary(*op));
            tasks.push(SubstTask::Visit(rhs));
            tasks.push(SubstTask::Visit(lhs));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(SubstTask::BuildIf);
            tasks.push(SubstTask::Visit(else_branch));
            tasks.push(SubstTask::Visit(then_branch));
            tasks.push(SubstTask::Visit(cond));
        }
        TheoryExpr::Tuple(xs) => {
            tasks.push(SubstTask::BuildTuple(xs.len()));
            for x in xs.iter().rev() {
                tasks.push(SubstTask::Visit(x));
            }
        }
        TheoryExpr::Call { func, args } => {
            tasks.push(SubstTask::BuildCall(*func, args.len()));
            for a in args.iter().rev() {
                tasks.push(SubstTask::Visit(a));
            }
        }
        TheoryExpr::Let { name, value, body } => {
            tasks.push(SubstTask::EnterLet(*name, body));
            tasks.push(SubstTask::Visit(value));
        }
    }
    Ok(())
}

/// Replaces the subexpression at `path` inside `root` when it equals `expected`,
/// failing closed on invalid path, pattern mismatch, or enclosing `Let` capture.
///
/// # Errors
/// Returns [`TheoryError::ChainInvalidStep`] on path, pattern, or capture failure.
pub fn rewrite_at_path(
    root: &TheoryExpr,
    path: &TheoryPath,
    expected: &TheoryExpr,
    replacement: &TheoryExpr,
    step_idx: usize,
    span: Span,
) -> Result<TheoryExpr, TheoryError> {
    let mut out = root.clone();
    let mut bound_above: FastHashSet<SymId> = FastHashSet::default();
    let mut cursor = &mut out;
    for &step in &path.0 {
        cursor = descend_mut(cursor, step, &mut bound_above).ok_or_else(|| {
            TheoryError::ChainInvalidStep {
                step: step_idx,
                detail: "invalid rewrite path into expression".to_owned(),
                span,
            }
        })?;
    }
    if !bound_above.is_empty() {
        let mut fvs = FastHashSet::default();
        collect_free_vars(expected, &mut fvs);
        collect_free_vars(replacement, &mut fvs);
        if let Some(cap) = fvs.into_iter().filter(|v| bound_above.contains(v)).min() {
            return Err(TheoryError::ChainInvalidStep {
                step: step_idx,
                detail: format!("rewrite would capture bound variable {cap:?}"),
                span,
            });
        }
    }
    if cursor != expected {
        return Err(TheoryError::ChainInvalidStep {
            step: step_idx,
            detail: "target subexpression does not match instantiated law pattern".to_owned(),
            span,
        });
    }
    *cursor = replacement.clone();
    Ok(out)
}

fn descend_mut<'a>(
    node: &'a mut TheoryExpr,
    step: TheoryPathStep,
    bound_above: &mut FastHashSet<SymId>,
) -> Option<&'a mut TheoryExpr> {
    match (node, step) {
        (TheoryExpr::Unary { arg, .. }, TheoryPathStep::UnaryArg) => Some(arg),
        (TheoryExpr::Binary { lhs, .. }, TheoryPathStep::BinaryLhs) => Some(lhs),
        (TheoryExpr::Binary { rhs, .. }, TheoryPathStep::BinaryRhs) => Some(rhs),
        (TheoryExpr::If { cond, .. }, TheoryPathStep::IfCond) => Some(cond),
        (TheoryExpr::If { then_branch, .. }, TheoryPathStep::IfThen) => Some(then_branch),
        (TheoryExpr::If { else_branch, .. }, TheoryPathStep::IfElse) => Some(else_branch),
        (TheoryExpr::Tuple(xs), TheoryPathStep::TupleElem(i)) => xs.get_mut(i as usize),
        (TheoryExpr::Call { args, .. }, TheoryPathStep::CallArg(i)) => args.get_mut(i as usize),
        (TheoryExpr::Let { value, .. }, TheoryPathStep::LetValue) => Some(value),
        (TheoryExpr::Let { name, body, .. }, TheoryPathStep::LetBody) => {
            bound_above.insert(*name);
            Some(body)
        }
        _ => None,
    }
}

fn dec_shadow(bound: &mut FastHashMap<SymId, u32>, sym: SymId) {
    if let Some(c) = bound.get_mut(&sym) {
        *c -= 1;
        if *c == 0 {
            bound.remove(&sym);
        }
    }
}

const fn unop_tag(op: TheoryUnOp) -> u8 {
    match op {
        TheoryUnOp::Neg => 0,
        TheoryUnOp::Not => 1,
        TheoryUnOp::Abs => 2,
    }
}

const fn binop_tag(op: TheoryBinOp) -> u8 {
    match op {
        TheoryBinOp::Add => 0,
        TheoryBinOp::Sub => 1,
        TheoryBinOp::Mul => 2,
        TheoryBinOp::DivEuclid => 3,
        TheoryBinOp::ModEuclid => 4,
        TheoryBinOp::Eq => 5,
        TheoryBinOp::Ne => 6,
        TheoryBinOp::Lt => 7,
        TheoryBinOp::Le => 8,
        TheoryBinOp::Gt => 9,
        TheoryBinOp::Ge => 10,
        TheoryBinOp::And => 11,
        TheoryBinOp::Or => 12,
        TheoryBinOp::Implies => 13,
    }
}
