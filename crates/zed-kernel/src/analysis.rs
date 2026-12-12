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

struct FvState<'m> {
    memo: &'m mut FastHashMap<TermId, BTreeSet<SymId>>,
    local: FastHashMap<TermId, FastHashSet<SymId>>,
    rem_refs: FastHashMap<TermId, u32>,
}

/// Computes the deterministic sorted set of free variables in `root`,
/// excluding variables listed in `initial_bound`, in `<= O((V + E) log V)` time
/// and `O(V)` memory via ownership-transfer small-to-large merging.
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
/// so repeated calls never re-traverse `root` and single-parent expression chains
/// transfer ownership in `O(V + E)` without `O(V^2)` intermediate `BTreeSet` copies.
pub(crate) fn free_vars_memoized<'m>(
    arena: &TermArena,
    root: TermId,
    memo: &'m mut FastHashMap<TermId, BTreeSet<SymId>>,
) -> &'m BTreeSet<SymId> {
    if !memo.contains_key(&root) {
        let mut rem_refs: FastHashMap<TermId, u32> = FastHashMap::default();
        let mut post_order: Vec<TermId> = Vec::new();
        collect_fv_postorder(arena, root, memo, &mut rem_refs, &mut post_order);
        let mut state = FvState {
            memo,
            local: FastHashMap::default(),
            rem_refs,
        };
        for id in post_order {
            let fv = match arena.get(id) {
                None => FastHashSet::default(),
                Some(Term::Var(sym)) => {
                    let mut s = FastHashSet::default();
                    s.insert(*sym);
                    s
                }
                Some(term) => combine_term_fvs(term, &mut state),
            };
            state.local.insert(id, fv);
        }
        let final_set: BTreeSet<SymId> = state
            .local
            .remove(&root)
            .map_or_else(BTreeSet::new, |s| s.into_iter().collect());
        state.memo.insert(root, final_set);
    }
    memo.entry(root).or_default()
}

fn collect_fv_postorder(
    arena: &TermArena,
    root: TermId,
    memo: &FastHashMap<TermId, BTreeSet<SymId>>,
    rem_refs: &mut FastHashMap<TermId, u32>,
    post_order: &mut Vec<TermId>,
) {
    let mut stack = vec![FvPhase::Enter(root)];
    let mut expanded: FastHashSet<TermId> = FastHashSet::default();
    let mut children = Vec::new();
    rem_refs.insert(root, 1);
    while let Some(step) = stack.pop() {
        match step {
            FvPhase::Enter(id) => {
                if memo.contains_key(&id) || !expanded.insert(id) {
                    continue;
                }
                let Some(term) = arena.get(id) else {
                    post_order.push(id);
                    continue;
                };
                children.clear();
                collect_fv_children(term, &mut children);
                stack.push(FvPhase::Finish(id));
                for &cid in children.iter().rev() {
                    if !memo.contains_key(&cid) {
                        *rem_refs.entry(cid).or_insert(0) += 1;
                        if !expanded.contains(&cid) {
                            stack.push(FvPhase::Enter(cid));
                        }
                    }
                }
            }
            FvPhase::Finish(id) => post_order.push(id),
        }
    }
}

fn is_binding_term(term: &Term) -> bool {
    matches!(
        term,
        Term::Let { .. }
            | Term::Lambda { .. }
            | Term::Else { .. }
            | Term::Match { .. }
            | Term::DagSchedule { .. }
            | Term::Fam { .. }
            | Term::Reindex { .. }
            | Term::Discard { .. }
            | Term::Fix { .. }
            | Term::Gen { .. }
    )
}

fn collect_fv_children(term: &Term, out: &mut Vec<TermId>) {
    collect_term_children(term, out);
    if !is_binding_term(term) && out.len() > 1 {
        out.sort_unstable();
        out.dedup();
    }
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

fn extend_excluding(
    dst: &mut FastHashSet<SymId>,
    iter: impl Iterator<Item = SymId>,
    exclude: &[SymId],
) {
    if exclude.is_empty() {
        dst.extend(iter);
    } else {
        for sym in iter {
            if !exclude.contains(&sym) {
                dst.insert(sym);
            }
        }
    }
}

fn union_fv(dst: &mut FastHashSet<SymId>, state: &mut FvState<'_>, id: TermId, exclude: &[SymId]) {
    if let Some(cached) = state.memo.get(&id) {
        extend_excluding(dst, cached.iter().copied(), exclude);
        return;
    }
    let last_use = state.rem_refs.get_mut(&id).is_some_and(|r| {
        *r = r.saturating_sub(1);
        *r == 0
    });
    if last_use {
        if let Some(mut owned) = state.local.remove(&id) {
            for &sym in exclude {
                owned.remove(&sym);
            }
            if dst.len() < owned.len() {
                std::mem::swap(dst, &mut owned);
            }
            dst.extend(owned);
        }
    } else if let Some(src) = state.local.get(&id) {
        extend_excluding(dst, src.iter().copied(), exclude);
    }
}

fn union_fv_excluding_set(
    dst: &mut FastHashSet<SymId>,
    state: &mut FvState<'_>,
    id: TermId,
    bound: &FastHashSet<SymId>,
) {
    if let Some(cached) = state.memo.get(&id) {
        dst.extend(cached.iter().copied().filter(|s| !bound.contains(s)));
        return;
    }
    let last_use = state.rem_refs.get_mut(&id).is_some_and(|r| {
        *r = r.saturating_sub(1);
        *r == 0
    });
    if last_use {
        if let Some(mut owned) = state.local.remove(&id) {
            if bound.len() <= owned.len() {
                for sym in bound {
                    owned.remove(sym);
                }
                if dst.len() < owned.len() {
                    std::mem::swap(dst, &mut owned);
                }
                dst.extend(owned);
            } else {
                dst.extend(owned.into_iter().filter(|s| !bound.contains(s)));
            }
        }
    } else if let Some(src) = state.local.get(&id) {
        dst.extend(src.iter().copied().filter(|s| !bound.contains(s)));
    }
}

fn combine_term_fvs(term: &Term, state: &mut FvState<'_>) -> FastHashSet<SymId> {
    let mut out = FastHashSet::default();
    match term {
        Term::Let { name, value, body } => {
            union_fv(&mut out, state, *value, &[]);
            union_fv(&mut out, state, *body, &[*name]);
        }
        Term::Lambda { params, body } => union_fv(&mut out, state, *body, params),
        Term::Else {
            expr,
            bind,
            fallback,
            ..
        } => {
            union_fv(&mut out, state, *expr, &[]);
            let excl: &[SymId] = bind.as_ref().map_or(&[], std::slice::from_ref);
            union_fv(&mut out, state, *fallback, excl);
        }
        Term::Match { scrutinee, arms } => {
            union_fv(&mut out, state, *scrutinee, &[]);
            let mut pat_syms = Vec::new();
            for arm in arms {
                pat_syms.clear();
                collect_pattern_bindings(&arm.pattern, &mut pat_syms);
                union_fv(&mut out, state, arm.body, &pat_syms);
            }
        }
        Term::DagSchedule { chunks, outputs } => {
            let mut bound: FastHashSet<SymId> = FastHashSet::default();
            for ch in chunks {
                union_fv_excluding_set(&mut out, state, ch.body, &bound);
                bound.insert(ch.bind);
            }
            out.extend(outputs.iter().copied().filter(|s| !bound.contains(s)));
        }
        other => combine_gen_term_fvs(other, state, &mut out),
    }
    out
}

fn combine_gen_term_fvs(term: &Term, state: &mut FvState<'_>, out: &mut FastHashSet<SymId>) {
    match term {
        Term::Fam {
            domain,
            key_var,
            body,
        } => {
            union_fv(out, state, *domain, &[]);
            union_fv(out, state, *body, &[*key_var]);
        }
        Term::Reindex {
            source,
            key_var,
            val_var,
            new_key,
            new_val,
            ..
        } => {
            union_fv(out, state, *source, &[]);
            let mut vars = vec![*key_var];
            if let Some(v) = val_var {
                vars.push(*v);
            }
            union_fv(out, state, *new_key, &vars);
            if let Some(nv) = new_val {
                union_fv(out, state, *nv, &vars);
            }
        }
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            ..
        } => {
            union_fv(out, state, *source, &[]);
            union_fv(out, state, *pred, &[*key_var, *val_var]);
        }
        Term::Fix {
            self_var,
            init,
            step,
            kind,
        } => {
            combine_fix_fvs(*self_var, *init, *step, kind, state, out);
        }
        Term::Gen {
            state_var,
            step_var,
            init,
            step,
            guard,
            ..
        } => {
            union_fv(out, state, *init, &[]);
            let mut vars = vec![*state_var];
            if let Some(sv) = step_var {
                vars.push(*sv);
            }
            union_fv(out, state, *step, &vars);
            union_fv(out, state, *guard, &vars);
        }
        other => {
            let mut children = Vec::new();
            collect_fv_children(other, &mut children);
            for cid in children {
                union_fv(out, state, cid, &[]);
            }
        }
    }
}

fn combine_fix_fvs(
    self_var: SymId,
    init: TermId,
    step: TermId,
    kind: &FixKind,
    state: &mut FvState<'_>,
    out: &mut FastHashSet<SymId>,
) {
    union_fv(out, state, init, &[]);
    let mut vars = vec![self_var];
    match kind {
        FixKind::Lattice { join } => union_fv(out, state, *join, &[]),
        FixKind::Definedness { key_var, domain } => {
            vars.push(*key_var);
            if let Some(d) = domain {
                union_fv(out, state, *d, &[]);
            }
        }
    }
    union_fv(out, state, step, &vars);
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
