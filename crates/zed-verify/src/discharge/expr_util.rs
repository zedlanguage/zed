//! Strictly iterative capture-avoiding substitution, size counting, free-variable
//! collection, and finite-domain materialization helpers for `discharge`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::discharge::lattice::ObligationGrade;
use crate::discharge::types::{BinderDomain, CounterexampleWitness, StructuralRefusal};
use crate::proof_kernel::{BinOp, ProofExpr, ProofTerm, ProofVal, UnOp};

pub(super) use crate::discharge::eval::eval_implication;

/// Internal outcome returned by each rung in the nine-rung discharge ladder.
pub(super) enum RungOutcome {
    Proved {
        grade: ObligationGrade,
        witness: Option<ProofTerm>,
    },
    Refuted(CounterexampleWitness),
    Refused(StructuralRefusal),
    Open,
}

/// Builds the full curried implication `p0 => (p1 => ... => goal)`.
pub(super) fn combine_premises_goal(premises: &[ProofExpr], goal: &ProofExpr) -> ProofExpr {
    let mut acc = goal.clone();
    for p in premises.iter().rev() {
        acc = ProofExpr::implies(p.clone(), acc);
    }
    acc
}

enum SubstTask<'a> {
    Visit(&'a ProofExpr),
    RebuildUnary(UnOp),
    RebuildBinary(BinOp),
    RebuildIf,
    RebuildTuple(usize),
    RebuildCall(SymId, usize),
    SetOverlay(SymId, Option<ProofExpr>),
    RebuildLet {
        orig_name: SymId,
        bound_name: SymId,
        prev_overlay: Option<Option<ProofExpr>>,
    },
}

/// Strictly iterative capture-avoiding substitution over `ProofExpr`.
fn max_sym_in_expr(root: &ProofExpr) -> u32 {
    let (mut stack, mut max_sym) = (vec![root], 0u32);
    while let Some(node) = stack.pop() {
        match node {
            ProofExpr::Val(_) => {}
            ProofExpr::Var(s) => max_sym = max_sym.max(s.0),
            ProofExpr::Unary { arg, .. } => stack.push(arg),
            ProofExpr::Binary { lhs, rhs, .. } => stack.extend([lhs.as_ref(), rhs.as_ref()]),
            ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.extend([cond.as_ref(), then_branch.as_ref(), else_branch.as_ref()]);
            }
            ProofExpr::Tuple(es) => stack.extend(es.iter()),
            ProofExpr::Call { func, args } => {
                max_sym = max_sym.max(func.0);
                stack.extend(args.iter());
            }
            ProofExpr::Let { name, value, body } => {
                max_sym = max_sym.max(name.0);
                stack.extend([value.as_ref(), body.as_ref()]);
            }
        }
    }
    max_sym
}

struct SubstEnv<'a> {
    root: &'a ProofExpr,
    base: &'a FastHashMap<SymId, ProofExpr>,
    overlay: FastHashMap<SymId, Option<ProofExpr>>,
    next_fresh: Option<u32>,
}

impl<'a> SubstEnv<'a> {
    fn get(&self, s: &SymId) -> Option<&ProofExpr> {
        self.overlay
            .get(s)
            .map_or_else(|| self.base.get(s), Option::as_ref)
    }

    fn would_capture(&self, name: SymId) -> bool {
        for (&k, v) in self.base {
            if k != name && !self.overlay.contains_key(&k) && collect_vars(v).contains(&name) {
                return true;
            }
        }
        for (&k, v) in &self.overlay {
            if let Some(e) = v
                && k != name
                && collect_vars(e).contains(&name)
            {
                return true;
            }
        }
        false
    }

    fn alloc_fresh(&mut self) -> SymId {
        let next = self.next_fresh.get_or_insert_with(|| {
            let mut m = max_sym_in_expr(self.root);
            for (&k, v) in self.base {
                m = m.max(k.0).max(max_sym_in_expr(v));
            }
            m.saturating_add(1)
        });
        let fresh = SymId(*next);
        *next = next.saturating_add(1);
        fresh
    }
}

pub(super) fn subst_expr(root: &ProofExpr, bindings: &FastHashMap<SymId, ProofExpr>) -> ProofExpr {
    if bindings.is_empty() {
        return root.clone();
    }
    let mut env = SubstEnv {
        root,
        base: bindings,
        overlay: FastHashMap::default(),
        next_fresh: None,
    };
    let (mut tasks, mut out) = (vec![SubstTask::Visit(root)], Vec::<ProofExpr>::new());
    while let Some(task) = tasks.pop() {
        match task {
            SubstTask::Visit(node) => push_subst_visit(node, &mut env, &mut tasks, &mut out),
            SubstTask::SetOverlay(sym, val) => {
                env.overlay.insert(sym, val);
            }
            SubstTask::RebuildUnary(op) => {
                if let Some(a) = out.pop() {
                    out.push(ProofExpr::unary(op, a));
                }
            }
            SubstTask::RebuildBinary(op) => {
                if let (Some(r), Some(l)) = (out.pop(), out.pop()) {
                    out.push(ProofExpr::binary(op, l, r));
                }
            }
            SubstTask::RebuildIf => {
                if let (Some(e), Some(t), Some(c)) = (out.pop(), out.pop(), out.pop()) {
                    out.push(ProofExpr::If {
                        cond: Box::new(c),
                        then_branch: Box::new(t),
                        else_branch: Box::new(e),
                    });
                }
            }
            SubstTask::RebuildTuple(n) => {
                let elems = out.split_off(out.len().saturating_sub(n));
                out.push(ProofExpr::Tuple(elems));
            }
            SubstTask::RebuildCall(func, n) => {
                let args = out.split_off(out.len().saturating_sub(n));
                out.push(ProofExpr::Call { func, args });
            }
            SubstTask::RebuildLet {
                orig_name,
                bound_name,
                prev_overlay,
            } => {
                if let Some(p) = prev_overlay {
                    env.overlay.insert(orig_name, p);
                } else {
                    env.overlay.remove(&orig_name);
                }
                if let (Some(b), Some(v)) = (out.pop(), out.pop()) {
                    out.push(ProofExpr::Let {
                        name: bound_name,
                        value: Box::new(v),
                        body: Box::new(b),
                    });
                }
            }
        }
    }
    if let Some(v) = out.pop() {
        return v;
    }
    root.clone()
}

fn push_subst_visit<'a>(
    node: &'a ProofExpr,
    env: &mut SubstEnv<'a>,
    tasks: &mut Vec<SubstTask<'a>>,
    out: &mut Vec<ProofExpr>,
) {
    match node {
        ProofExpr::Val(v) => out.push(ProofExpr::Val(v.clone())),
        ProofExpr::Var(s) => out.push(env.get(s).cloned().unwrap_or_else(|| ProofExpr::Var(*s))),
        ProofExpr::Unary { op, arg } => {
            tasks.extend([SubstTask::RebuildUnary(*op), SubstTask::Visit(arg)])
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            tasks.extend([
                SubstTask::RebuildBinary(*op),
                SubstTask::Visit(rhs),
                SubstTask::Visit(lhs),
            ]);
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            tasks.extend([
                SubstTask::RebuildIf,
                SubstTask::Visit(else_branch),
                SubstTask::Visit(then_branch),
                SubstTask::Visit(cond),
            ]);
        }
        ProofExpr::Tuple(es) => {
            tasks.push(SubstTask::RebuildTuple(es.len()));
            tasks.extend(es.iter().rev().map(SubstTask::Visit));
        }
        ProofExpr::Call { func, args } => {
            tasks.push(SubstTask::RebuildCall(*func, args.len()));
            tasks.extend(args.iter().rev().map(SubstTask::Visit));
        }
        ProofExpr::Let { name, value, body } => {
            let prev_overlay = env.overlay.get(name).cloned();
            let bound_name = if env.would_capture(*name) {
                env.alloc_fresh()
            } else {
                *name
            };
            tasks.push(SubstTask::RebuildLet {
                orig_name: *name,
                bound_name,
                prev_overlay,
            });
            tasks.push(SubstTask::Visit(body));
            let next_val = (bound_name != *name).then(|| ProofExpr::Var(bound_name));
            tasks.push(SubstTask::SetOverlay(*name, next_val));
            tasks.push(SubstTask::Visit(value));
        }
    }
}

/// Counts AST nodes iteratively in `O(|expr|)`.
pub(super) fn expr_ast_size(root: &ProofExpr) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(node) = stack.pop() {
        count += 1;
        match node {
            ProofExpr::Val(_) | ProofExpr::Var(_) => {}
            ProofExpr::Unary { arg, .. } => stack.push(arg),
            ProofExpr::Binary { lhs, rhs, .. } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(cond);
                stack.push(then_branch);
                stack.push(else_branch);
            }
            ProofExpr::Tuple(es) | ProofExpr::Call { args: es, .. } => {
                stack.extend(es.iter());
            }
            ProofExpr::Let { value, body, .. } => {
                stack.push(value);
                stack.push(body);
            }
        }
    }
    count
}

/// Collects all free variable symbols iteratively in `O(|expr|)`.
pub(super) fn collect_vars(root: &ProofExpr) -> FastHashSet<SymId> {
    enum Step<'a> {
        Visit(&'a ProofExpr),
        Bind(SymId),
        Unbind(SymId),
    }
    let mut vars = FastHashSet::default();
    let mut bound: FastHashMap<SymId, u32> = FastHashMap::default();
    let mut stack = vec![Step::Visit(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Bind(sym) => {
                *bound.entry(sym).or_insert(0) += 1;
            }
            Step::Unbind(sym) => {
                if let Some(c) = bound.get_mut(&sym) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&sym);
                    }
                }
            }
            Step::Visit(node) => match node {
                ProofExpr::Val(_) => {}
                ProofExpr::Var(s) => {
                    if !bound.contains_key(s) {
                        vars.insert(*s);
                    }
                }
                ProofExpr::Unary { arg, .. } => stack.push(Step::Visit(arg)),
                ProofExpr::Binary { lhs, rhs, .. } => {
                    stack.push(Step::Visit(rhs));
                    stack.push(Step::Visit(lhs));
                }
                ProofExpr::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    stack.push(Step::Visit(else_branch));
                    stack.push(Step::Visit(then_branch));
                    stack.push(Step::Visit(cond));
                }
                ProofExpr::Tuple(es) | ProofExpr::Call { args: es, .. } => {
                    for e in es.iter().rev() {
                        stack.push(Step::Visit(e));
                    }
                }
                ProofExpr::Let { name, value, body } => {
                    stack.push(Step::Unbind(*name));
                    stack.push(Step::Visit(body));
                    stack.push(Step::Bind(*name));
                    stack.push(Step::Visit(value));
                }
            },
        }
    }
    vars
}

/// Strictly iterative membership predicate checking `val` belongs to `dom`.
pub(super) fn val_in_domain(val: &ProofVal, dom: &BinderDomain) -> bool {
    let mut stack = vec![(val, dom)];
    while let Some((v, d)) = stack.pop() {
        match (v, d) {
            (ProofVal::Bool(_), BinderDomain::Bool) | (ProofVal::Int(_), BinderDomain::Int) => {}
            (ProofVal::Atom(a), BinderDomain::FiniteAtoms(atoms)) if atoms.contains(a) => {}
            (v, BinderDomain::FiniteVals(vals)) if vals.contains(v) => {}
            (ProofVal::Int(n), BinderDomain::IntRange { lo, hi }) if n >= lo && n <= hi => {}
            (ProofVal::Tuple(es), BinderDomain::ParametricShape { arity, .. })
                if es.len() == *arity && es.iter().all(|e| matches!(e, ProofVal::Int(_))) => {}
            (ProofVal::Tuple(es), BinderDomain::Tuple(ds)) if es.len() == ds.len() => {
                for (ev, ed) in es.iter().zip(ds.iter()) {
                    stack.push((ev, ed));
                }
            }
            _ => return false,
        }
    }
    true
}

/// Returns one deterministic in-domain value for `dom`, or `None` if `dom` is empty.
pub(super) fn default_domain_val(dom: &BinderDomain) -> Option<ProofVal> {
    enum Step<'a> {
        Emit(&'a BinderDomain),
        BuildTuple(usize),
    }
    let mut stack = vec![Step::Emit(dom)];
    let mut out: Vec<ProofVal> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Emit(d) => match d {
                BinderDomain::Bool => out.push(ProofVal::Bool(false)),
                BinderDomain::Int => out.push(ProofVal::Int(Int::zero())),
                BinderDomain::FiniteAtoms(atoms) => out.push(ProofVal::Atom(*atoms.first()?)),
                BinderDomain::FiniteVals(vals) => out.push(vals.first()?.clone()),
                BinderDomain::IntRange { lo, hi } => {
                    if hi < lo {
                        return None;
                    }
                    let zero = Int::zero();
                    let pick = if zero >= *lo && zero <= *hi {
                        zero
                    } else {
                        lo.clone()
                    };
                    out.push(ProofVal::Int(pick));
                }
                BinderDomain::ParametricShape { arity, .. } => {
                    let slots = (0..*arity)
                        .map(|i| ProofVal::Int(Int::from(i as i64)))
                        .collect();
                    out.push(ProofVal::Tuple(slots));
                }
                BinderDomain::Tuple(elems) => {
                    stack.push(Step::BuildTuple(elems.len()));
                    for e in elems.iter().rev() {
                        stack.push(Step::Emit(e));
                    }
                }
            },
            Step::BuildTuple(n) => {
                let start = out.len().saturating_sub(n);
                let elems = out.split_off(start);
                out.push(ProofVal::Tuple(elems));
            }
        }
    }
    out.pop()
}

/// Materializes all values of a finite listed domain up to `limit`, returning `None`
/// if unbounded or exceeding `limit`.
pub(super) fn materialize_finite_domain(
    dom: &BinderDomain,
    limit: u64,
    next_index: &mut i64,
) -> Option<Vec<ProofVal>> {
    if dom.finite_cardinality()? > limit {
        return None;
    }
    match dom {
        BinderDomain::Bool => Some(vec![ProofVal::Bool(false), ProofVal::Bool(true)]),
        BinderDomain::FiniteAtoms(atoms) => {
            Some(atoms.iter().map(|&a| ProofVal::Atom(a)).collect())
        }
        BinderDomain::FiniteVals(vals) => Some(vals.clone()),
        BinderDomain::IntRange { lo, hi } => {
            let mut out = Vec::new();
            let mut cur = lo.clone();
            while cur <= *hi {
                out.push(ProofVal::Int(cur.clone()));
                cur = cur.add(&Int::one());
            }
            Some(out)
        }
        BinderDomain::ParametricShape { arity, .. } => {
            let mut slots = Vec::with_capacity(*arity);
            for _ in 0..*arity {
                slots.push(ProofVal::Int(Int::from(*next_index)));
                *next_index += 1;
            }
            Some(vec![ProofVal::Tuple(slots)])
        }
        BinderDomain::Tuple(elems) => materialize_tuple_domain(elems, limit, next_index),
        BinderDomain::Int => None,
    }
}

fn materialize_tuple_domain(
    elems: &[BinderDomain],
    limit: u64,
    next_index: &mut i64,
) -> Option<Vec<ProofVal>> {
    let mut parts: Vec<Vec<ProofVal>> = Vec::with_capacity(elems.len());
    for e in elems {
        parts.push(materialize_finite_domain(e, limit, next_index)?);
    }
    if parts.iter().any(Vec::is_empty) {
        return Some(Vec::new());
    }
    let mut idx = vec![0usize; parts.len()];
    let mut out = Vec::new();
    loop {
        let tuple = parts
            .iter()
            .enumerate()
            .map(|(i, part)| part[idx[i]].clone())
            .collect();
        out.push(ProofVal::Tuple(tuple));
        let mut pos = parts.len();
        let mut advanced = false;
        while pos > 0 {
            pos -= 1;
            idx[pos] += 1;
            if idx[pos] < parts[pos].len() {
                advanced = true;
                break;
            }
            idx[pos] = 0;
        }
        if !advanced {
            break;
        }
    }
    Some(out)
}
#[cfg(test)]
#[path = "expr_util_tests.rs"]
mod tests;
