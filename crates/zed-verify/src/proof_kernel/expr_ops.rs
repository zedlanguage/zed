//! Strictly iterative `Drop`, `Clone`, `PartialEq`, and `Hash` implementations
//! for [`ProofVal`] and [`ProofExpr`], preventing native stack overflow on
//! arbitrarily deep untrusted ASTs.

use std::hash::{Hash, Hasher};

use zed_intern::SymId;

use crate::proof_kernel::expr::{BinOp, ProofExpr, ProofVal, UnOp};

impl Drop for ProofVal {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        if let ProofVal::Tuple(xs) = self {
            stack.extend(std::mem::take(xs));
        }
        while let Some(mut val) = stack.pop() {
            if let ProofVal::Tuple(xs) = &mut val {
                stack.extend(std::mem::take(xs));
            }
        }
    }
}

impl Clone for ProofVal {
    fn clone(&self) -> Self {
        enum Task<'a> {
            Visit(&'a ProofVal),
            BuildTuple(usize),
        }
        let mut tasks = vec![Task::Visit(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(val) => match val {
                    Self::Bool(b) => out.push(Self::Bool(*b)),
                    Self::Int(n) => out.push(Self::Int(n.clone())),
                    Self::Atom(a) => out.push(Self::Atom(*a)),
                    Self::Tuple(xs) => {
                        tasks.push(Task::BuildTuple(xs.len()));
                        for x in xs.iter().rev() {
                            tasks.push(Task::Visit(x));
                        }
                    }
                },
                Task::BuildTuple(len) => {
                    let start = out.len().saturating_sub(len);
                    let elems = out.split_off(start);
                    out.push(Self::Tuple(elems));
                }
            }
        }
        out.pop().unwrap_or(Self::Bool(false))
    }
}

impl PartialEq for ProofVal {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (Self::Bool(x), Self::Bool(y)) if x == y => {}
                (Self::Int(x), Self::Int(y)) if x == y => {}
                (Self::Atom(x), Self::Atom(y)) if x == y => {}
                (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                    for (x, y) in xs.iter().zip(ys.iter()) {
                        stack.push((x, y));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Hash for ProofVal {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(val) = stack.pop() {
            match val {
                Self::Bool(b) => {
                    0u8.hash(state);
                    b.hash(state);
                }
                Self::Int(n) => {
                    1u8.hash(state);
                    n.hash(state);
                }
                Self::Atom(a) => {
                    2u8.hash(state);
                    a.hash(state);
                }
                Self::Tuple(xs) => {
                    3u8.hash(state);
                    xs.len().hash(state);
                    for x in xs.iter().rev() {
                        stack.push(x);
                    }
                }
            }
        }
    }
}

impl Drop for ProofExpr {
    fn drop(&mut self) {
        let mut stack: Vec<Self> = Vec::new();
        drain_expr_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_expr_children(&mut node, &mut stack);
        }
    }
}

fn drain_expr_children(expr: &mut ProofExpr, stack: &mut Vec<ProofExpr>) {
    match expr {
        ProofExpr::Val(_) | ProofExpr::Var(_) => {}
        ProofExpr::Unary { arg, .. } => {
            stack.push(std::mem::replace(arg, ProofExpr::bool_lit(false)));
        }
        ProofExpr::Binary { lhs, rhs, .. } => {
            stack.push(std::mem::replace(lhs, ProofExpr::bool_lit(false)));
            stack.push(std::mem::replace(rhs, ProofExpr::bool_lit(false)));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(std::mem::replace(cond, ProofExpr::bool_lit(false)));
            stack.push(std::mem::replace(then_branch, ProofExpr::bool_lit(false)));
            stack.push(std::mem::replace(else_branch, ProofExpr::bool_lit(false)));
        }
        ProofExpr::Tuple(elems) | ProofExpr::Call { args: elems, .. } => {
            stack.extend(std::mem::take(elems));
        }
        ProofExpr::Let { value, body, .. } => {
            stack.push(std::mem::replace(value, ProofExpr::bool_lit(false)));
            stack.push(std::mem::replace(body, ProofExpr::bool_lit(false)));
        }
    }
}

enum ExprCloneTask<'a> {
    Visit(&'a ProofExpr),
    BuildUnary(UnOp),
    BuildBinary(BinOp),
    BuildIf,
    BuildTuple(usize),
    BuildCall(SymId, usize),
    BuildLet(SymId),
}

impl Clone for ProofExpr {
    fn clone(&self) -> Self {
        let mut tasks = vec![ExprCloneTask::Visit(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                ExprCloneTask::Visit(node) => push_expr_clone(node, &mut tasks, &mut out),
                ExprCloneTask::BuildUnary(op) => {
                    let arg = pop_expr(&mut out);
                    out.push(Self::unary(op, arg));
                }
                ExprCloneTask::BuildBinary(op) => {
                    let rhs = pop_expr(&mut out);
                    let lhs = pop_expr(&mut out);
                    out.push(Self::binary(op, lhs, rhs));
                }
                ExprCloneTask::BuildIf => {
                    let else_branch = pop_expr(&mut out);
                    let then_branch = pop_expr(&mut out);
                    let cond = pop_expr(&mut out);
                    out.push(Self::If {
                        cond: Box::new(cond),
                        then_branch: Box::new(then_branch),
                        else_branch: Box::new(else_branch),
                    });
                }
                ExprCloneTask::BuildTuple(len) => {
                    let start = out.len().saturating_sub(len);
                    let elems = out.split_off(start);
                    out.push(Self::Tuple(elems));
                }
                ExprCloneTask::BuildCall(func, len) => {
                    let start = out.len().saturating_sub(len);
                    let args = out.split_off(start);
                    out.push(Self::Call { func, args });
                }
                ExprCloneTask::BuildLet(name) => {
                    let body = pop_expr(&mut out);
                    let value = pop_expr(&mut out);
                    out.push(Self::Let {
                        name,
                        value: Box::new(value),
                        body: Box::new(body),
                    });
                }
            }
        }
        pop_expr(&mut out)
    }
}

fn push_expr_clone<'a>(
    node: &'a ProofExpr,
    tasks: &mut Vec<ExprCloneTask<'a>>,
    out: &mut Vec<ProofExpr>,
) {
    match node {
        ProofExpr::Val(v) => out.push(ProofExpr::Val(v.clone())),
        ProofExpr::Var(sym) => out.push(ProofExpr::Var(*sym)),
        ProofExpr::Unary { op, arg } => {
            tasks.push(ExprCloneTask::BuildUnary(*op));
            tasks.push(ExprCloneTask::Visit(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            tasks.push(ExprCloneTask::BuildBinary(*op));
            tasks.push(ExprCloneTask::Visit(rhs));
            tasks.push(ExprCloneTask::Visit(lhs));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(ExprCloneTask::BuildIf);
            tasks.push(ExprCloneTask::Visit(else_branch));
            tasks.push(ExprCloneTask::Visit(then_branch));
            tasks.push(ExprCloneTask::Visit(cond));
        }
        ProofExpr::Tuple(elems) => {
            tasks.push(ExprCloneTask::BuildTuple(elems.len()));
            for e in elems.iter().rev() {
                tasks.push(ExprCloneTask::Visit(e));
            }
        }
        ProofExpr::Call { func, args } => {
            tasks.push(ExprCloneTask::BuildCall(*func, args.len()));
            for a in args.iter().rev() {
                tasks.push(ExprCloneTask::Visit(a));
            }
        }
        ProofExpr::Let { name, value, body } => {
            tasks.push(ExprCloneTask::BuildLet(*name));
            tasks.push(ExprCloneTask::Visit(body));
            tasks.push(ExprCloneTask::Visit(value));
        }
    }
}

fn pop_expr(out: &mut Vec<ProofExpr>) -> ProofExpr {
    match out.pop() {
        Some(expr) => expr,
        None => ProofExpr::bool_lit(false),
    }
}

impl PartialEq for ProofExpr {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            if !expr_node_eq(a, b, &mut stack) {
                return false;
            }
        }
        true
    }
}

fn expr_node_eq<'a>(
    a: &'a ProofExpr,
    b: &'a ProofExpr,
    stack: &mut Vec<(&'a ProofExpr, &'a ProofExpr)>,
) -> bool {
    if let Some(res) = expr_simple_eq(a, b, stack) {
        return res;
    }
    expr_compound_eq(a, b, stack)
}

fn expr_simple_eq<'a>(
    a: &'a ProofExpr,
    b: &'a ProofExpr,
    stack: &mut Vec<(&'a ProofExpr, &'a ProofExpr)>,
) -> Option<bool> {
    match (a, b) {
        (ProofExpr::Val(x), ProofExpr::Val(y)) => Some(x == y),
        (ProofExpr::Var(x), ProofExpr::Var(y)) => Some(x == y),
        (ProofExpr::Unary { op: o1, arg: a1 }, ProofExpr::Unary { op: o2, arg: a2 }) => {
            if o1 != o2 {
                return Some(false);
            }
            stack.push((a1, a2));
            Some(true)
        }
        (
            ProofExpr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            ProofExpr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            if o1 != o2 {
                return Some(false);
            }
            stack.push((l1, l2));
            stack.push((r1, r2));
            Some(true)
        }
        _ => None,
    }
}

fn expr_compound_eq<'a>(
    a: &'a ProofExpr,
    b: &'a ProofExpr,
    stack: &mut Vec<(&'a ProofExpr, &'a ProofExpr)>,
) -> bool {
    match (a, b) {
        (
            ProofExpr::If {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
            },
            ProofExpr::If {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            stack.push((c1, c2));
            stack.push((t1, t2));
            stack.push((e1, e2));
            true
        }
        (ProofExpr::Tuple(xs), ProofExpr::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return false;
            }
            for (x, y) in xs.iter().zip(ys.iter()) {
                stack.push((x, y));
            }
            true
        }
        (ProofExpr::Call { func: f1, args: a1 }, ProofExpr::Call { func: f2, args: a2 }) => {
            if f1 != f2 || a1.len() != a2.len() {
                return false;
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                stack.push((x, y));
            }
            true
        }
        (
            ProofExpr::Let {
                name: n1,
                value: v1,
                body: b1,
            },
            ProofExpr::Let {
                name: n2,
                value: v2,
                body: b2,
            },
        ) => {
            if n1 != n2 {
                return false;
            }
            stack.push((v1, v2));
            stack.push((b1, b2));
            true
        }
        _ => false,
    }
}

impl Hash for ProofExpr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Self::Val(v) => {
                    0u8.hash(state);
                    v.hash(state);
                }
                Self::Var(sym) => {
                    1u8.hash(state);
                    sym.hash(state);
                }
                Self::Unary { op, arg } => {
                    2u8.hash(state);
                    op.hash(state);
                    stack.push(arg);
                }
                Self::Binary { op, lhs, rhs } => {
                    3u8.hash(state);
                    op.hash(state);
                    stack.push(rhs);
                    stack.push(lhs);
                }
                Self::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    4u8.hash(state);
                    stack.push(else_branch);
                    stack.push(then_branch);
                    stack.push(cond);
                }
                Self::Tuple(elems) => {
                    5u8.hash(state);
                    elems.len().hash(state);
                    for e in elems.iter().rev() {
                        stack.push(e);
                    }
                }
                Self::Call { func, args } => {
                    6u8.hash(state);
                    func.hash(state);
                    args.len().hash(state);
                    for a in args.iter().rev() {
                        stack.push(a);
                    }
                }
                Self::Let { name, value, body } => {
                    7u8.hash(state);
                    name.hash(state);
                    stack.push(body);
                    stack.push(value);
                }
            }
        }
    }
}
