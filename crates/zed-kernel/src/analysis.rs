//! Iterative, DAG-memoized static analyses over [`TermArena`]: free variables,
//! pattern bindings, and non-speculatable port detection.
//!
//! All traversals use explicit heap worklists and per-`TermId` memoization so
//! shared DAGs of size `n` run in `O(V + E)` time and never overflow the stack.

use std::collections::BTreeSet;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

pub use crate::analysis_ports::has_eager_port_push;
pub(crate) use crate::analysis_ports::has_eager_port_push_with_captures;
use crate::term::{FixKind, FoldOp, Pattern, PortOp, Term, TermArena, TermId};

enum FvPhase {
    Enter(TermId),
    Finish(TermId),
}

/// Computes the deterministic sorted set of free variables in `root`,
/// excluding variables listed in `initial_bound`, in `O(V + E)` over shared DAGs.
#[must_use]
pub fn free_vars(arena: &TermArena, root: TermId, initial_bound: &[SymId]) -> BTreeSet<SymId> {
    let mut memo: FastHashMap<TermId, BTreeSet<SymId>> = FastHashMap::default();
    let mut out = free_vars_memoized(arena, root, &mut memo).clone();
    for sym in initial_bound {
        out.remove(sym);
    }
    out
}

/// Computes and caches the intrinsic free-variable set for `root` inside `memo`
/// so repeated calls and shared `TermId` sub-DAGs never re-traverse any node.
pub(crate) fn free_vars_memoized<'m>(
    arena: &TermArena,
    root: TermId,
    memo: &'m mut FastHashMap<TermId, BTreeSet<SymId>>,
) -> &'m BTreeSet<SymId> {
    if !memo.contains_key(&root) {
        let mut stack = vec![FvPhase::Enter(root)];
        let mut expanded: FastHashSet<TermId> = FastHashSet::default();
        let mut children = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                FvPhase::Enter(id) => {
                    if memo.contains_key(&id) || !expanded.insert(id) {
                        continue;
                    }
                    let Some(term) = arena.get(id) else {
                        memo.insert(id, BTreeSet::new());
                        continue;
                    };
                    children.clear();
                    collect_term_children(term, &mut children);
                    if children.is_empty() {
                        let mut leaf = BTreeSet::new();
                        if let Term::Var(sym) = term {
                            leaf.insert(*sym);
                        }
                        memo.insert(id, leaf);
                        continue;
                    }
                    stack.push(FvPhase::Finish(id));
                    for &cid in children.iter().rev() {
                        if !memo.contains_key(&cid) {
                            stack.push(FvPhase::Enter(cid));
                        }
                    }
                }
                FvPhase::Finish(id) => {
                    if memo.contains_key(&id) {
                        continue;
                    }
                    let fv = arena
                        .get(id)
                        .map_or_else(BTreeSet::new, |t| combine_term_fvs(t, memo));
                    memo.insert(id, fv);
                }
            }
        }
    }
    memo.entry(root).or_default()
}

pub(crate) fn collect_term_children(term: &Term, out: &mut Vec<TermId>) {
    match term {
        Term::Lit(_) | Term::Var(_) | Term::Port(PortOp::Read { .. }) => {}
        Term::Let { value, body, .. } => {
            out.push(*value);
            out.push(*body);
        }
        Term::Lambda { body, .. } | Term::Field { target: body, .. } => out.push(*body),
        Term::App { callee, args } => {
            out.push(*callee);
            out.extend_from_slice(args);
        }
        Term::Tuple(xs)
        | Term::KeyPath(xs)
        | Term::Atom { payload: xs, .. }
        | Term::Prim { args: xs, .. }
        | Term::ParBool { operands: xs, .. }
        | Term::ParFork { branches: xs, .. } => out.extend_from_slice(xs),
        Term::DagSchedule { chunks, .. } => out.extend(chunks.iter().map(|c| c.body)),
        Term::Record(fields) => out.extend(fields.iter().map(|&(_, v)| v)),
        Term::RecordWith { target, updates } => {
            out.push(*target);
            out.extend(updates.iter().map(|&(_, v)| v));
        }
        Term::Range { start, end, .. } => {
            out.push(*start);
            if let Some(e) = end {
                out.push(*e);
            }
        }
        Term::If {
            cond,
            then_br,
            else_br,
        } => {
            out.push(*cond);
            out.push(*then_br);
            out.push(*else_br);
        }
        Term::Else { expr, fallback, .. } => {
            out.push(*expr);
            out.push(*fallback);
        }
        Term::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            out.extend(arms.iter().map(|a| a.body));
        }
        other => collect_generator_children(other, out),
    }
}

fn collect_generator_children(term: &Term, out: &mut Vec<TermId>) {
    match term {
        Term::Fam { domain, body, .. } => {
            out.push(*domain);
            out.push(*body);
        }
        Term::Reindex {
            source,
            new_key,
            new_val,
            ..
        } => {
            out.push(*source);
            out.push(*new_key);
            if let Some(nv) = new_val {
                out.push(*nv);
            }
        }
        Term::Discard { source, pred, .. } => {
            out.push(*source);
            out.push(*pred);
        }
        Term::Fold {
            source,
            op,
            identity,
            ..
        } => {
            out.push(*source);
            if let FoldOp::Func { func, .. } = op {
                out.push(*func);
            }
            if let Some(id_t) = identity {
                out.push(*id_t);
            }
        }
        Term::Fix {
            init, step, kind, ..
        } => {
            out.push(*init);
            out.push(*step);
            match kind {
                FixKind::Lattice { join } => out.push(*join),
                FixKind::Definedness {
                    domain: Some(d), ..
                } => out.push(*d),
                FixKind::Definedness { domain: None, .. } => {}
            }
        }
        Term::Gen {
            init, step, guard, ..
        } => {
            out.push(*init);
            out.push(*step);
            out.push(*guard);
        }
        Term::Port(PortOp::Lookup { key, .. }) => out.push(*key),
        Term::Port(PortOp::Push { key, value, .. }) => {
            if let Some(k) = key {
                out.push(*k);
            }
            out.push(*value);
        }
        Term::Port(PortOp::Sync { args, .. }) => out.push(*args),
        _ => {}
    }
}

fn union_fv(
    dst: &mut BTreeSet<SymId>,
    memo: &FastHashMap<TermId, BTreeSet<SymId>>,
    id: TermId,
    exclude: &[SymId],
) {
    let Some(src) = memo.get(&id) else {
        return;
    };
    if exclude.is_empty() {
        dst.extend(src.iter().copied());
    } else {
        for &sym in src {
            if !exclude.contains(&sym) {
                dst.insert(sym);
            }
        }
    }
}

fn combine_term_fvs(term: &Term, memo: &FastHashMap<TermId, BTreeSet<SymId>>) -> BTreeSet<SymId> {
    let mut out = BTreeSet::new();
    match term {
        Term::Let { name, value, body } => {
            union_fv(&mut out, memo, *value, &[]);
            union_fv(&mut out, memo, *body, &[*name]);
        }
        Term::Lambda { params, body } => union_fv(&mut out, memo, *body, params),
        Term::Else {
            expr,
            bind,
            fallback,
            ..
        } => {
            union_fv(&mut out, memo, *expr, &[]);
            let excl: &[SymId] = bind.as_ref().map_or(&[], std::slice::from_ref);
            union_fv(&mut out, memo, *fallback, excl);
        }
        Term::Match { scrutinee, arms } => {
            union_fv(&mut out, memo, *scrutinee, &[]);
            let mut pat_syms = Vec::new();
            for arm in arms {
                pat_syms.clear();
                collect_pattern_bindings(&arm.pattern, &mut pat_syms);
                union_fv(&mut out, memo, arm.body, &pat_syms);
            }
        }
        Term::DagSchedule { chunks, outputs } => {
            let mut bound: FastHashSet<SymId> = FastHashSet::default();
            for ch in chunks {
                if let Some(src) = memo.get(&ch.body) {
                    out.extend(src.iter().copied().filter(|s| !bound.contains(s)));
                }
                bound.insert(ch.bind);
            }
            out.extend(outputs.iter().copied().filter(|s| !bound.contains(s)));
        }
        other => combine_gen_term_fvs(other, memo, &mut out),
    }
    out
}

fn combine_gen_term_fvs(
    term: &Term,
    memo: &FastHashMap<TermId, BTreeSet<SymId>>,
    out: &mut BTreeSet<SymId>,
) {
    match term {
        Term::Fam {
            domain,
            key_var,
            body,
        } => {
            union_fv(out, memo, *domain, &[]);
            union_fv(out, memo, *body, &[*key_var]);
        }
        Term::Reindex {
            source,
            key_var,
            val_var,
            new_key,
            new_val,
            ..
        } => {
            union_fv(out, memo, *source, &[]);
            let mut vars = vec![*key_var];
            if let Some(v) = val_var {
                vars.push(*v);
            }
            union_fv(out, memo, *new_key, &vars);
            if let Some(nv) = new_val {
                union_fv(out, memo, *nv, &vars);
            }
        }
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            ..
        } => {
            union_fv(out, memo, *source, &[]);
            union_fv(out, memo, *pred, &[*key_var, *val_var]);
        }
        Term::Fix {
            self_var,
            init,
            step,
            kind,
        } => {
            combine_fix_fvs(*self_var, *init, *step, kind, memo, out);
        }
        Term::Gen {
            state_var,
            step_var,
            init,
            step,
            guard,
            ..
        } => {
            union_fv(out, memo, *init, &[]);
            let mut vars = vec![*state_var];
            if let Some(sv) = step_var {
                vars.push(*sv);
            }
            union_fv(out, memo, *step, &vars);
            union_fv(out, memo, *guard, &vars);
        }
        other => {
            let mut children = Vec::new();
            collect_term_children(other, &mut children);
            for cid in children {
                union_fv(out, memo, cid, &[]);
            }
        }
    }
}

fn combine_fix_fvs(
    self_var: SymId,
    init: TermId,
    step: TermId,
    kind: &FixKind,
    memo: &FastHashMap<TermId, BTreeSet<SymId>>,
    out: &mut BTreeSet<SymId>,
) {
    union_fv(out, memo, init, &[]);
    let mut vars = vec![self_var];
    match kind {
        FixKind::Lattice { join } => union_fv(out, memo, *join, &[]),
        FixKind::Definedness { key_var, domain } => {
            vars.push(*key_var);
            if let Some(d) = domain {
                union_fv(out, memo, *d, &[]);
            }
        }
    }
    union_fv(out, memo, step, &vars);
}

/// Collects all variable symbols bound by `pattern` iteratively.
pub fn collect_pattern_bindings(pattern: &Pattern, out: &mut Vec<SymId>) {
    let mut stack = vec![pattern];
    while let Some(pat) = stack.pop() {
        match pat {
            Pattern::Wildcard | Pattern::Lit(_) | Pattern::AnyAtom(None) => {}
            Pattern::Bind(sym) | Pattern::AnyAtom(Some(sym)) => out.push(*sym),
            Pattern::Atom { payload, .. } | Pattern::Tuple(payload) => {
                stack.extend(payload.iter());
            }
        }
    }
}
