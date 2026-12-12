//! Memoized eager-port-push detection through direct terms, invoked lambdas,
//! local `Let`-bound lambdas, and captured closures.

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::analysis::collect_term_children;
use crate::port::PortHost;
use crate::term::{FixKind, FoldOp, PortOp, Term, TermArena, TermId};
use crate::value::Value;

/// Returns `true` if `root` contains a non-`log` port push that may execute
/// during entry evaluation (including through invoked lambdas, memoized `O(V + E)`).
#[must_use]
pub fn has_eager_port_push(arena: &TermArena, root: TermId, ports: &dyn PortHost) -> bool {
    let empty = BTreeMap::new();
    has_eager_port_push_with_captures(arena, root, ports, &empty)
}

/// Memoized eager-port-push detector that also follows
/// invoked `Lambda` bodies, local `Let`-bound lambdas, and captured `Closure`s
/// in strictly `O(V + E)` by deduplicating borrowed capture maps by identity.
#[must_use]
pub(crate) fn has_eager_port_push_with_captures(
    arena: &TermArena,
    root: TermId,
    ports: &dyn PortHost,
    captures: &BTreeMap<SymId, Value>,
) -> bool {
    let mut visited: FastHashSet<(TermId, bool, usize)> = FastHashSet::default();
    let mut local_defs: FastHashMap<SymId, Vec<TermId>> = FastHashMap::default();
    let mut closure_caps: Vec<&BTreeMap<SymId, Value>> = vec![captures];
    let mut cap_intern: FastHashMap<*const BTreeMap<SymId, Value>, usize> = FastHashMap::default();
    cap_intern.insert(std::ptr::from_ref(captures), 0);
    let mut work: Vec<(TermId, bool, usize)> = vec![(root, false, 0)];

    while let Some((id, call_pos, cap_idx)) = work.pop() {
        if !visited.insert((id, call_pos, cap_idx)) {
            continue;
        }
        let Some(term) = arena.get(id) else {
            continue;
        };
        if step_eager_push_term(
            term,
            call_pos,
            cap_idx,
            ports,
            &mut local_defs,
            &mut closure_caps,
            &mut cap_intern,
            &mut work,
        ) {
            return true;
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal traversal state avoids allocating a wrapper struct per call"
)]
fn step_eager_push_term<'a>(
    term: &Term,
    call_pos: bool,
    cap_idx: usize,
    ports: &dyn PortHost,
    local_defs: &mut FastHashMap<SymId, Vec<TermId>>,
    closure_caps: &mut Vec<&'a BTreeMap<SymId, Value>>,
    cap_intern: &mut FastHashMap<*const BTreeMap<SymId, Value>, usize>,
    work: &mut Vec<(TermId, bool, usize)>,
) -> bool {
    match term {
        Term::Port(PortOp::Push { port, key, value }) => {
            if !ports.is_log(*port) {
                return true;
            }
            work.push((*value, false, cap_idx));
            if let Some(k) = key {
                work.push((*k, false, cap_idx));
            }
        }
        Term::Port(PortOp::Sync { .. }) => return true,
        Term::Lambda { body, .. } if call_pos => work.push((*body, false, cap_idx)),
        Term::Lambda { .. } => {}
        Term::Var(sym) if call_pos => {
            if let Some(defs) = local_defs.get(sym) {
                for &def_tid in defs {
                    work.push((def_tid, true, cap_idx));
                }
            }
            if let Some(Value::Closure(cl)) = closure_caps[cap_idx].get(sym) {
                let cap_ref: &'a BTreeMap<SymId, Value> = &cl.captures;
                let ptr = std::ptr::from_ref(cap_ref);
                let next_cap = *cap_intern.entry(ptr).or_insert_with(|| {
                    let idx = closure_caps.len();
                    closure_caps.push(cap_ref);
                    idx
                });
                work.push((cl.body, false, next_cap));
            }
        }
        Term::Let { name, value, body } => {
            local_defs.entry(*name).or_default().push(*value);
            work.push((*value, false, cap_idx));
            work.push((*body, call_pos, cap_idx));
        }
        Term::App { callee, args } => {
            work.push((*callee, true, cap_idx));
            work.extend(args.iter().map(|&a| (a, false, cap_idx)));
        }
        other => push_eager_control_children(other, call_pos, cap_idx, work),
    }
    false
}

fn push_eager_control_children(
    term: &Term,
    call_pos: bool,
    cap_idx: usize,
    work: &mut Vec<(TermId, bool, usize)>,
) {
    match term {
        Term::If {
            cond,
            then_br,
            else_br,
        } => {
            work.push((*cond, false, cap_idx));
            work.push((*then_br, call_pos, cap_idx));
            work.push((*else_br, call_pos, cap_idx));
        }
        Term::Else { expr, fallback, .. } => {
            work.push((*expr, call_pos, cap_idx));
            work.push((*fallback, call_pos, cap_idx));
        }
        Term::Match { scrutinee, arms } => {
            work.push((*scrutinee, false, cap_idx));
            work.extend(arms.iter().map(|arm| (arm.body, call_pos, cap_idx)));
        }
        Term::Fold {
            source,
            op: FoldOp::Func { func, .. },
            identity,
            ..
        } => {
            work.push((*source, false, cap_idx));
            work.push((*func, true, cap_idx));
            if let Some(id_t) = identity {
                work.push((*id_t, false, cap_idx));
            }
        }
        Term::Fix {
            init,
            step,
            kind: FixKind::Lattice { join },
            ..
        } => {
            work.push((*init, false, cap_idx));
            work.push((*step, false, cap_idx));
            work.push((*join, true, cap_idx));
        }
        other => {
            let mut children = Vec::new();
            collect_term_children(other, &mut children);
            work.extend(children.into_iter().map(|cid| (cid, false, cap_idx)));
        }
    }
}
