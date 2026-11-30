//! Iterative static analyses over [`TermArena`]: free variables, pattern
//! bindings, and non-speculatable port detection.
//!
//! All traversals use explicit heap worklists (zero native recursion) so
//! arbitrarily deep term graphs never overflow the call stack.

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;

use crate::port::PortHost;
use crate::term::{FixKind, FoldOp, Pattern, PortOp, Term, TermArena, TermId};

enum FvWork {
    Visit(TermId),
    Bind(SymId),
    Unbind(SymId),
}

/// Computes the deterministic sorted set of free variables in `root`,
/// excluding variables listed in `initial_bound`.
///
/// Properly accounts for shadowing by `Lambda`, `Let`, `Fam`, `Reindex`,
/// `Discard`, `Fix`, `Gen`, `Else`, and `Match` binders so closure captures
/// never leak shadowed parameters.
#[must_use]
pub fn free_vars(arena: &TermArena, root: TermId, initial_bound: &[SymId]) -> BTreeSet<SymId> {
    let mut bound_counts: BTreeMap<SymId, usize> = BTreeMap::new();
    for &sym in initial_bound {
        *bound_counts.entry(sym).or_insert(0) += 1;
    }

    let mut free = BTreeSet::new();
    let mut work = vec![FvWork::Visit(root)];

    while let Some(item) = work.pop() {
        match item {
            FvWork::Bind(sym) => {
                *bound_counts.entry(sym).or_insert(0) += 1;
            }
            FvWork::Unbind(sym) => {
                if let Some(entry) = bound_counts.get_mut(&sym) {
                    *entry = entry.saturating_sub(1);
                    if *entry == 0 {
                        bound_counts.remove(&sym);
                    }
                }
            }
            FvWork::Visit(id) => {
                let Some(term) = arena.get(id) else {
                    continue;
                };
                push_free_vars_work(term, &bound_counts, &mut free, &mut work);
            }
        }
    }

    free
}

fn push_scoped_body(work: &mut Vec<FvWork>, syms: &[SymId], bodies: &[TermId]) {
    for &sym in syms {
        work.push(FvWork::Unbind(sym));
    }
    for &body in bodies.iter().rev() {
        work.push(FvWork::Visit(body));
    }
    for &sym in syms.iter().rev() {
        work.push(FvWork::Bind(sym));
    }
}

fn push_free_vars_work(
    term: &Term,
    bound: &BTreeMap<SymId, usize>,
    free: &mut BTreeSet<SymId>,
    work: &mut Vec<FvWork>,
) {
    match term {
        Term::Lit(_) => {}
        Term::Var(sym) => {
            if !bound.contains_key(sym) {
                free.insert(*sym);
            }
        }
        Term::Let { name, value, body } => {
            push_scoped_body(work, &[*name], &[*body]);
            work.push(FvWork::Visit(*value));
        }
        Term::Lambda { params, body } => {
            push_scoped_body(work, params, &[*body]);
        }
        Term::App { callee, args } => {
            for &arg in args.iter().rev() {
                work.push(FvWork::Visit(arg));
            }
            work.push(FvWork::Visit(*callee));
        }
        Term::Tuple(items) | Term::KeyPath(items) | Term::Atom { payload: items, .. } => {
            for &item in items.iter().rev() {
                work.push(FvWork::Visit(item));
            }
        }
        Term::Record(fields) => {
            for &(_, val) in fields.iter().rev() {
                work.push(FvWork::Visit(val));
            }
        }
        Term::RecordWith { target, updates } => {
            for &(_, val) in updates.iter().rev() {
                work.push(FvWork::Visit(val));
            }
            work.push(FvWork::Visit(*target));
        }
        Term::Field { target, .. } => work.push(FvWork::Visit(*target)),
        Term::Range { start, end, .. } => {
            if let Some(e) = end {
                work.push(FvWork::Visit(*e));
            }
            work.push(FvWork::Visit(*start));
        }
        Term::Prim { args, .. } => {
            for &arg in args.iter().rev() {
                work.push(FvWork::Visit(arg));
            }
        }
        Term::If { .. } | Term::Else { .. } | Term::Match { .. } => {
            push_control_free_vars(term, work);
        }
        Term::Fam { .. }
        | Term::Reindex { .. }
        | Term::Discard { .. }
        | Term::Fold { .. }
        | Term::Fix { .. }
        | Term::Gen { .. }
        | Term::Port(_) => push_generator_free_vars(term, work),
    }
}

fn push_control_free_vars(term: &Term, work: &mut Vec<FvWork>) {
    match term {
        Term::If {
            cond,
            then_br,
            else_br,
        } => {
            work.push(FvWork::Visit(*else_br));
            work.push(FvWork::Visit(*then_br));
            work.push(FvWork::Visit(*cond));
        }
        Term::Else {
            expr,
            bind,
            fallback,
            ..
        } => {
            if let Some(b) = bind {
                push_scoped_body(work, &[*b], &[*fallback]);
            } else {
                work.push(FvWork::Visit(*fallback));
            }
            work.push(FvWork::Visit(*expr));
        }
        Term::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                let mut pat_syms = Vec::new();
                collect_pattern_bindings(&arm.pattern, &mut pat_syms);
                push_scoped_body(work, &pat_syms, &[arm.body]);
            }
            work.push(FvWork::Visit(*scrutinee));
        }
        _ => {}
    }
}

fn push_generator_free_vars(term: &Term, work: &mut Vec<FvWork>) {
    match term {
        Term::Fam {
            domain,
            key_var,
            body,
        } => {
            push_scoped_body(work, &[*key_var], &[*body]);
            work.push(FvWork::Visit(*domain));
        }
        Term::Reindex {
            source,
            key_var,
            val_var,
            new_key,
            new_val,
            ..
        } => {
            let mut vars = vec![*key_var];
            if let Some(v) = val_var {
                vars.push(*v);
            }
            let mut bodies = vec![*new_key];
            if let Some(nv) = new_val {
                bodies.push(*nv);
            }
            push_scoped_body(work, &vars, &bodies);
            work.push(FvWork::Visit(*source));
        }
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            ..
        } => {
            push_scoped_body(work, &[*key_var, *val_var], &[*pred]);
            work.push(FvWork::Visit(*source));
        }
        Term::Fold {
            source,
            op,
            identity,
            ..
        } => {
            if let Some(id_term) = identity {
                work.push(FvWork::Visit(*id_term));
            }
            if let FoldOp::Func { func, .. } = op {
                work.push(FvWork::Visit(*func));
            }
            work.push(FvWork::Visit(*source));
        }
        _ => push_fix_gen_port_free_vars(term, work),
    }
}

fn push_fix_gen_port_free_vars(term: &Term, work: &mut Vec<FvWork>) {
    match term {
        Term::Fix {
            self_var,
            init,
            step,
            kind,
        } => {
            let mut vars = vec![*self_var];
            if let FixKind::Definedness { key_var, .. } = kind {
                vars.push(*key_var);
            }
            push_scoped_body(work, &vars, &[*step]);
            match kind {
                FixKind::Lattice { join } => work.push(FvWork::Visit(*join)),
                FixKind::Definedness { domain, .. } => {
                    if let Some(d) = domain {
                        work.push(FvWork::Visit(*d));
                    }
                }
            }
            work.push(FvWork::Visit(*init));
        }
        Term::Gen {
            state_var,
            step_var,
            init,
            step,
            guard,
            ..
        } => {
            let mut vars = vec![*state_var];
            if let Some(sv) = step_var {
                vars.push(*sv);
            }
            push_scoped_body(work, &vars, &[*step, *guard]);
            work.push(FvWork::Visit(*init));
        }
        Term::Port(op) => match op {
            PortOp::Read { .. } => {}
            PortOp::Lookup { key, .. } => work.push(FvWork::Visit(*key)),
            PortOp::Push { key, value, .. } => {
                work.push(FvWork::Visit(*value));
                if let Some(k) = key {
                    work.push(FvWork::Visit(*k));
                }
            }
        },
        _ => {}
    }
}

/// Collects all variable symbols bound by `pattern` iteratively.
pub fn collect_pattern_bindings(pattern: &Pattern, out: &mut Vec<SymId>) {
    let mut stack = vec![pattern];
    while let Some(pat) = stack.pop() {
        match pat {
            Pattern::Wildcard | Pattern::Lit(_) => {}
            Pattern::Bind(sym) => out.push(*sym),
            Pattern::AnyAtom(Some(sym)) => out.push(*sym),
            Pattern::AnyAtom(None) => {}
            Pattern::Atom { payload, .. } | Pattern::Tuple(payload) => {
                for sub in payload {
                    stack.push(sub);
                }
            }
        }
    }
}

/// Returns `true` if `root` directly contains a non-`log` port push that may
/// not be speculated (so a finite family holding it evaluates entries eagerly
/// when constructed, while pure/`log`/read-only entries remain lazy by need).
#[must_use]
pub fn has_eager_port_push(arena: &TermArena, root: TermId, ports: &dyn PortHost) -> bool {
    let mut work = vec![root];
    while let Some(id) = work.pop() {
        let Some(term) = arena.get(id) else {
            continue;
        };
        match term {
            Term::Port(PortOp::Push { port, key, value }) => {
                if !ports.is_log(*port) {
                    return true;
                }
                work.push(*value);
                if let Some(k) = key {
                    work.push(*k);
                }
            }
            Term::Port(PortOp::Lookup { key, .. }) => work.push(*key),
            Term::Lit(_) | Term::Var(_) | Term::Lambda { .. } | Term::Port(PortOp::Read { .. }) => {
            }
            Term::Let { value, body, .. } => {
                work.push(*value);
                work.push(*body);
            }
            Term::App { callee, args } => {
                work.push(*callee);
                work.extend_from_slice(args);
            }
            Term::Tuple(xs)
            | Term::KeyPath(xs)
            | Term::Atom { payload: xs, .. }
            | Term::Prim { args: xs, .. } => {
                work.extend_from_slice(xs);
            }
            Term::Record(fields) => {
                for &(_, v) in fields {
                    work.push(v);
                }
            }
            Term::RecordWith { target, updates } => {
                work.push(*target);
                for &(_, v) in updates {
                    work.push(v);
                }
            }
            Term::Field { target, .. } => work.push(*target),
            Term::Range { start, end, .. } => {
                work.push(*start);
                if let Some(e) = end {
                    work.push(*e);
                }
            }
            Term::If {
                cond,
                then_br,
                else_br,
            } => {
                work.push(*cond);
                work.push(*then_br);
                work.push(*else_br);
            }
            Term::Else { expr, fallback, .. } => {
                work.push(*expr);
                work.push(*fallback);
            }
            Term::Match { scrutinee, arms } => {
                work.push(*scrutinee);
                for arm in arms {
                    work.push(arm.body);
                }
            }
            other => push_generator_children_for_ports(other, &mut work),
        }
    }
    false
}

fn push_generator_children_for_ports(term: &Term, work: &mut Vec<TermId>) {
    match term {
        Term::Fam { domain, body, .. } => {
            work.push(*domain);
            work.push(*body);
        }
        Term::Reindex {
            source,
            new_key,
            new_val,
            ..
        } => {
            work.push(*source);
            work.push(*new_key);
            if let Some(nv) = new_val {
                work.push(*nv);
            }
        }
        Term::Discard { source, pred, .. } => {
            work.push(*source);
            work.push(*pred);
        }
        Term::Fold {
            source,
            op,
            identity,
            ..
        } => {
            work.push(*source);
            if let FoldOp::Func { func, .. } = op {
                work.push(*func);
            }
            if let Some(id_t) = identity {
                work.push(*id_t);
            }
        }
        Term::Fix {
            init, step, kind, ..
        } => {
            work.push(*init);
            work.push(*step);
            if let FixKind::Lattice { join } = kind {
                work.push(*join);
            } else if let FixKind::Definedness {
                domain: Some(d), ..
            } = kind
            {
                work.push(*d);
            }
        }
        Term::Gen {
            init, step, guard, ..
        } => {
            work.push(*init);
            work.push(*step);
            work.push(*guard);
        }
        _ => {}
    }
}
