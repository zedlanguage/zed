//! Iterative failure-atom stripping (`without_atoms`, `without_atom_tag`) and
//! extraction (`extract_atoms`, `atom_tags`) over [`TypeArena`].
//!
//! Prunes BOTH bare atoms (`#tag`) and payload-carrying atoms (`#tag(payload)`)
//! cleanly so no stale payload branch ever survives `without_atoms`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::Carrier;

/// Removes every top-level atom value (`#tag`, `#tag(payload)`, `#_`) from `ty`,
/// returning `ty \ #_` with full pruning of bare and payload-carrying atom
/// branches.
pub fn without_atoms(arena: &mut TypeArena, ty: TypeId) -> TypeId {
    if !arena.carriers(ty).contains(Carrier::Atom) {
        return ty;
    }
    if arena.carriers(ty) == Carrier::Atom.mask() {
        return arena.never;
    }
    rewrite_atom_filter(arena, ty, AtomFilter::StripAll)
}

/// Extracts only the top-level atom members (`ty & #_`) from `ty`, preserving
/// both bare atoms and payload-carrying atoms.
pub fn extract_atoms(arena: &mut TypeArena, ty: TypeId) -> TypeId {
    if !arena.carriers(ty).contains(Carrier::Atom) {
        return arena.never;
    }
    if arena.carriers(ty) == Carrier::Atom.mask() {
        return ty;
    }
    rewrite_atom_filter(arena, ty, AtomFilter::KeepAll)
}

/// Removes both bare `#tag` and payload-carrying `#tag(..)` from `ty`, matching
/// Zed's `e else #tag -> d` narrowing rule `ty \ (#tag | #tag(..))`.
pub fn without_atom_tag(arena: &mut TypeArena, ty: TypeId, tag: SymId) -> TypeId {
    if !arena.carriers(ty).contains(Carrier::Atom) {
        return ty;
    }
    rewrite_atom_filter(arena, ty, AtomFilter::StripTag(tag))
}

/// Returns `true` when `ty` may contain any bare or payload-carrying atom.
#[must_use]
pub fn has_atoms(arena: &TypeArena, ty: TypeId) -> bool {
    arena.carriers(ty).contains(Carrier::Atom)
}

/// Collects all concrete atom tag symbols occurring at the top-level value
/// position of `ty` in deterministic ascending [`SymId`] order.
#[must_use]
pub fn atom_tags(arena: &TypeArena, ty: TypeId) -> Vec<SymId> {
    let mut tags = Vec::new();
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if !arena.carriers(cur).contains(Carrier::Atom) || !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur) else {
            continue;
        };
        match node {
            TypeNode::Atom(sym) | TypeNode::AtomPayload { tag: sym, .. } => tags.push(*sym),
            TypeNode::Union(items) | TypeNode::Inter(items) => {
                stack.extend(items.iter().copied());
            }
            TypeNode::Diff(lhs, _) => stack.push(*lhs),
            TypeNode::Mu { .. } => {
                if let Some(unfolded) = arena.unfolded_mu(cur) {
                    stack.push(unfolded);
                }
            }
            _ => {}
        }
    }
    tags.sort_unstable();
    tags.dedup();
    tags
}

#[derive(Clone, Copy)]
enum AtomFilter {
    StripAll,
    KeepAll,
    StripTag(SymId),
}

enum RewriteStep {
    Enter(TypeId),
    FinishUnion { orig: TypeId, count: usize },
    FinishInter { orig: TypeId, count: usize },
    FinishDiff { orig: TypeId, rhs: TypeId },
}

fn rewrite_atom_filter(arena: &mut TypeArena, root: TypeId, mode: AtomFilter) -> TypeId {
    let mut memo: FastHashMap<TypeId, TypeId> = FastHashMap::default();
    let mut work: Vec<RewriteStep> = vec![RewriteStep::Enter(root)];
    let mut vals: Vec<TypeId> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            RewriteStep::Enter(id) => {
                if let Some(&cached) = memo.get(&id) {
                    vals.push(cached);
                    continue;
                }
                if let Some(direct) = try_filter_leaf(arena, id, mode) {
                    memo.insert(id, direct);
                    vals.push(direct);
                    continue;
                }
                schedule_compound(arena, id, &mut work, &mut vals);
            }
            RewriteStep::FinishUnion { orig, count } => {
                let start = vals.len().saturating_sub(count);
                let out = arena.union(vals.drain(start..));
                memo.insert(orig, out);
                vals.push(out);
            }
            RewriteStep::FinishInter { orig, count } => {
                let start = vals.len().saturating_sub(count);
                let out = arena.inter(vals.drain(start..));
                memo.insert(orig, out);
                vals.push(out);
            }
            RewriteStep::FinishDiff { orig, rhs } => {
                let lhs_filtered = vals.pop().unwrap_or(arena.never);
                let out = arena.diff(lhs_filtered, rhs);
                memo.insert(orig, out);
                vals.push(out);
            }
        }
    }
    vals.pop().unwrap_or(arena.never)
}

fn filter_opaque(arena: &mut TypeArena, id: TypeId, mode: AtomFilter) -> TypeId {
    match mode {
        AtomFilter::StripAll => {
            let not_atom = arena.neg(arena.any_atom);
            arena.inter([id, not_atom])
        }
        AtomFilter::KeepAll => arena.inter([id, arena.any_atom]),
        AtomFilter::StripTag(target) => {
            let bare = arena.atom(target);
            let with_payload = arena.atom_any_payload(target);
            let both = arena.union([bare, with_payload]);
            arena.diff(id, both)
        }
    }
}

fn try_filter_leaf(arena: &mut TypeArena, id: TypeId, mode: AtomFilter) -> Option<TypeId> {
    let carriers = arena.carriers(id);
    if !carriers.contains(Carrier::Atom) {
        return Some(match mode {
            AtomFilter::StripAll | AtomFilter::StripTag(_) => id,
            AtomFilter::KeepAll => arena.never,
        });
    }
    let node = arena.get(id)?;
    if matches!(node, TypeNode::Mu { .. }) && arena.unfolded_mu(id).is_none() {
        return Some(filter_opaque(arena, id, mode));
    }
    match (mode, node) {
        (
            AtomFilter::StripAll,
            TypeNode::AnyAtom | TypeNode::Atom(_) | TypeNode::AtomPayload { .. },
        ) => Some(arena.never),
        (AtomFilter::StripAll, TypeNode::Any) => Some(arena.neg(arena.any_atom)),
        (
            AtomFilter::KeepAll,
            TypeNode::AnyAtom | TypeNode::Atom(_) | TypeNode::AtomPayload { .. },
        ) => Some(id),
        (AtomFilter::KeepAll, TypeNode::Any) => Some(arena.any_atom),
        (AtomFilter::StripTag(target), TypeNode::Atom(sym)) => {
            Some(if *sym == target { arena.never } else { id })
        }
        (AtomFilter::StripTag(target), TypeNode::AtomPayload { tag, .. }) => {
            Some(if *tag == target { arena.never } else { id })
        }
        (AtomFilter::StripTag(_), TypeNode::Any | TypeNode::AnyAtom)
        | (_, TypeNode::Neg(_) | TypeNode::MuVar(_)) => Some(filter_opaque(arena, id, mode)),
        (
            _,
            TypeNode::Union(_) | TypeNode::Inter(_) | TypeNode::Diff(_, _) | TypeNode::Mu { .. },
        ) => None,
        (
            _,
            TypeNode::Never
            | TypeNode::Unit
            | TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Int(_)
            | TypeNode::Rat
            | TypeNode::Float(_)
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::Tuple(_)
            | TypeNode::Record(_)
            | TypeNode::Fn { .. }
            | TypeNode::Array { .. }
            | TypeNode::Set(_)
            | TypeNode::Morphism { .. }
            | TypeNode::BiMap { .. }
            | TypeNode::Range { .. },
        ) => None,
    }
}

fn schedule_compound(
    arena: &TypeArena,
    id: TypeId,
    work: &mut Vec<RewriteStep>,
    vals: &mut Vec<TypeId>,
) {
    let Some(node) = arena.get(id) else {
        vals.push(id);
        return;
    };
    match node {
        TypeNode::Union(items) => {
            work.push(RewriteStep::FinishUnion {
                orig: id,
                count: items.len(),
            });
            for &child in items.iter().rev() {
                work.push(RewriteStep::Enter(child));
            }
        }
        TypeNode::Inter(items) => {
            work.push(RewriteStep::FinishInter {
                orig: id,
                count: items.len(),
            });
            for &child in items.iter().rev() {
                work.push(RewriteStep::Enter(child));
            }
        }
        TypeNode::Diff(lhs, rhs) => {
            work.push(RewriteStep::FinishDiff {
                orig: id,
                rhs: *rhs,
            });
            work.push(RewriteStep::Enter(*lhs));
        }
        TypeNode::Mu { .. } => {
            if let Some(unfolded) = arena.unfolded_mu(id) {
                work.push(RewriteStep::Enter(unfolded));
            } else {
                vals.push(id);
            }
        }
        _ => vals.push(id),
    }
}
