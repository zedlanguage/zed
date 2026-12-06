//! Strictly iterative `Drop`, `Clone`, `PartialEq`, and `Hash` implementations
//! for [`TheoryVal`] and [`TheoryExpr`] (zero native recursion).

#![forbid(unsafe_code)]

use std::hash::{Hash, Hasher as StdHasher};

use zed_intern::SymId;

use super::expr::{TheoryBinOp, TheoryExpr, TheoryUnOp, TheoryVal, pop_expr, pop_many};

impl Drop for TheoryVal {
    fn drop(&mut self) {
        let Self::Tuple(elems) = self else {
            return;
        };
        let mut stack = std::mem::take(elems);
        while let Some(mut cur) = stack.pop() {
            if let Self::Tuple(ref mut inner) = cur {
                stack.append(inner);
            }
        }
    }
}

impl Clone for TheoryVal {
    fn clone(&self) -> Self {
        enum Task<'a> {
            Visit(&'a TheoryVal),
            BuildTuple(usize),
        }
        let mut tasks = vec![Task::Visit(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(Self::Bool(b)) => out.push(Self::Bool(*b)),
                Task::Visit(Self::Int(n)) => out.push(Self::Int(n.clone())),
                Task::Visit(Self::Atom(a)) => out.push(Self::Atom(*a)),
                Task::Visit(Self::Tuple(xs)) => {
                    tasks.push(Task::BuildTuple(xs.len()));
                    for x in xs.iter().rev() {
                        tasks.push(Task::Visit(x));
                    }
                }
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

impl PartialEq for TheoryVal {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (Self::Bool(x), Self::Bool(y)) if x == y => {}
                (Self::Int(x), Self::Int(y)) if x == y => {}
                (Self::Atom(x), Self::Atom(y)) if x == y => {}
                (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                    for (x, y) in xs.iter().zip(ys.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Hash for TheoryVal {
    fn hash<H: StdHasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(v) = stack.pop() {
            match v {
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

impl Drop for TheoryExpr {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        drain_expr_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_expr_children(&mut node, &mut stack);
        }
    }
}

fn drain_expr_children(node: &mut TheoryExpr, stack: &mut Vec<TheoryExpr>) {
    match node {
        TheoryExpr::Val(_) | TheoryExpr::Var(_) => {}
        TheoryExpr::Unary { arg, .. } => {
            stack.push(std::mem::replace(arg.as_mut(), TheoryExpr::bool_lit(false)));
        }
        TheoryExpr::Binary { lhs, rhs, .. } => {
            stack.push(std::mem::replace(lhs.as_mut(), TheoryExpr::bool_lit(false)));
            stack.push(std::mem::replace(rhs.as_mut(), TheoryExpr::bool_lit(false)));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(std::mem::replace(
                cond.as_mut(),
                TheoryExpr::bool_lit(false),
            ));
            stack.push(std::mem::replace(
                then_branch.as_mut(),
                TheoryExpr::bool_lit(false),
            ));
            stack.push(std::mem::replace(
                else_branch.as_mut(),
                TheoryExpr::bool_lit(false),
            ));
        }
        TheoryExpr::Tuple(elems) | TheoryExpr::Call { args: elems, .. } => {
            stack.append(elems);
        }
        TheoryExpr::Let { value, body, .. } => {
            stack.push(std::mem::replace(
                value.as_mut(),
                TheoryExpr::bool_lit(false),
            ));
            stack.push(std::mem::replace(
                body.as_mut(),
                TheoryExpr::bool_lit(false),
            ));
        }
    }
}

enum CloneTask<'a> {
    Visit(&'a TheoryExpr),
    BuildUnary(TheoryUnOp),
    BuildBinary(TheoryBinOp),
    BuildIf,
    BuildTuple(usize),
    BuildCall(SymId, usize),
    BuildLet(SymId),
}

impl Clone for TheoryExpr {
    fn clone(&self) -> Self {
        let mut tasks = vec![CloneTask::Visit(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(task) = tasks.pop() {
            step_clone(task, &mut tasks, &mut out);
        }
        pop_expr(&mut out)
    }
}

fn step_clone<'a>(task: CloneTask<'a>, tasks: &mut Vec<CloneTask<'a>>, out: &mut Vec<TheoryExpr>) {
    match task {
        CloneTask::Visit(node) => push_clone_visit(node, tasks, out),
        CloneTask::BuildUnary(op) => {
            let arg = pop_expr(out);
            out.push(TheoryExpr::unary(op, arg));
        }
        CloneTask::BuildBinary(op) => {
            let rhs = pop_expr(out);
            let lhs = pop_expr(out);
            out.push(TheoryExpr::binary(op, lhs, rhs));
        }
        CloneTask::BuildIf => {
            let else_branch = pop_expr(out);
            let then_branch = pop_expr(out);
            let cond = pop_expr(out);
            out.push(TheoryExpr::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            });
        }
        CloneTask::BuildTuple(len) => {
            let elems = pop_many(out, len);
            out.push(TheoryExpr::Tuple(elems));
        }
        CloneTask::BuildCall(func, len) => {
            let args = pop_many(out, len);
            out.push(TheoryExpr::Call { func, args });
        }
        CloneTask::BuildLet(name) => {
            let body = pop_expr(out);
            let value = pop_expr(out);
            out.push(TheoryExpr::Let {
                name,
                value: Box::new(value),
                body: Box::new(body),
            });
        }
    }
}

fn push_clone_visit<'a>(
    node: &'a TheoryExpr,
    tasks: &mut Vec<CloneTask<'a>>,
    out: &mut Vec<TheoryExpr>,
) {
    match node {
        TheoryExpr::Val(v) => out.push(TheoryExpr::Val(v.clone())),
        TheoryExpr::Var(s) => out.push(TheoryExpr::Var(*s)),
        TheoryExpr::Unary { op, arg } => {
            tasks.push(CloneTask::BuildUnary(*op));
            tasks.push(CloneTask::Visit(arg));
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            tasks.push(CloneTask::BuildBinary(*op));
            tasks.push(CloneTask::Visit(rhs));
            tasks.push(CloneTask::Visit(lhs));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.push(CloneTask::BuildIf);
            tasks.push(CloneTask::Visit(else_branch));
            tasks.push(CloneTask::Visit(then_branch));
            tasks.push(CloneTask::Visit(cond));
        }
        TheoryExpr::Tuple(elems) => {
            tasks.push(CloneTask::BuildTuple(elems.len()));
            for e in elems.iter().rev() {
                tasks.push(CloneTask::Visit(e));
            }
        }
        TheoryExpr::Call { func, args } => {
            tasks.push(CloneTask::BuildCall(*func, args.len()));
            for a in args.iter().rev() {
                tasks.push(CloneTask::Visit(a));
            }
        }
        TheoryExpr::Let { name, value, body } => {
            tasks.push(CloneTask::BuildLet(*name));
            tasks.push(CloneTask::Visit(body));
            tasks.push(CloneTask::Visit(value));
        }
    }
}

impl PartialEq for TheoryExpr {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            if !eq_step(a, b, &mut stack) {
                return false;
            }
        }
        true
    }
}

fn eq_step<'a>(
    a: &'a TheoryExpr,
    b: &'a TheoryExpr,
    stack: &mut Vec<(&'a TheoryExpr, &'a TheoryExpr)>,
) -> bool {
    match (a, b) {
        (TheoryExpr::Val(x), TheoryExpr::Val(y)) => x == y,
        (TheoryExpr::Var(x), TheoryExpr::Var(y)) => x == y,
        (TheoryExpr::Unary { op: o1, arg: a1 }, TheoryExpr::Unary { op: o2, arg: a2 })
            if o1 == o2 =>
        {
            stack.push((a1, a2));
            true
        }
        (
            TheoryExpr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            TheoryExpr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) if o1 == o2 => {
            stack.push((r1, r2));
            stack.push((l1, l2));
            true
        }
        (
            TheoryExpr::If {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
            },
            TheoryExpr::If {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            stack.push((e1, e2));
            stack.push((t1, t2));
            stack.push((c1, c2));
            true
        }
        (TheoryExpr::Tuple(xs), TheoryExpr::Tuple(ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys.iter()).rev() {
                stack.push((x, y));
            }
            true
        }
        (TheoryExpr::Call { func: f1, args: a1 }, TheoryExpr::Call { func: f2, args: a2 })
            if f1 == f2 && a1.len() == a2.len() =>
        {
            for (x, y) in a1.iter().zip(a2.iter()).rev() {
                stack.push((x, y));
            }
            true
        }
        (
            TheoryExpr::Let {
                name: n1,
                value: v1,
                body: b1,
            },
            TheoryExpr::Let {
                name: n2,
                value: v2,
                body: b2,
            },
        ) if n1 == n2 => {
            stack.push((b1, b2));
            stack.push((v1, v2));
            true
        }
        _ => false,
    }
}

impl Hash for TheoryExpr {
    fn hash<H: StdHasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Self::Val(v) => {
                    10u8.hash(state);
                    v.hash(state);
                }
                Self::Var(s) => {
                    11u8.hash(state);
                    s.hash(state);
                }
                Self::Unary { op, arg } => {
                    12u8.hash(state);
                    op.hash(state);
                    stack.push(arg);
                }
                Self::Binary { op, lhs, rhs } => {
                    13u8.hash(state);
                    op.hash(state);
                    stack.push(rhs);
                    stack.push(lhs);
                }
                Self::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    14u8.hash(state);
                    stack.push(else_branch);
                    stack.push(then_branch);
                    stack.push(cond);
                }
                Self::Tuple(elems) => {
                    15u8.hash(state);
                    elems.len().hash(state);
                    for e in elems.iter().rev() {
                        stack.push(e);
                    }
                }
                Self::Call { func, args } => {
                    16u8.hash(state);
                    func.hash(state);
                    args.len().hash(state);
                    for a in args.iter().rev() {
                        stack.push(a);
                    }
                }
                Self::Let { name, value, body } => {
                    17u8.hash(state);
                    name.hash(state);
                    stack.push(body);
                    stack.push(value);
                }
            }
        }
    }
}
