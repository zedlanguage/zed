//! Memoized loose failure-atom reachability shared by all tuple-slot element
//! checks of one `tuple_slot_has_loose_atoms` traversal, so element types that
//! share structure below `Union`, `Inter`, `Diff`, or `Mu` are walked once.

use zed_hash::FastHashMap;
use zed_types::{TypeArena, TypeId, TypeNode, has_atoms};

/// Memoized [`super::wild::has_explicit_loose_atoms`]: one depth-first search
/// per call over the same edges, caching every node whose answer that search
/// settles.
pub(super) fn has_explicit_loose_atoms_memo(
    arena: &TypeArena,
    ty: TypeId,
    memo: &mut FastHashMap<TypeId, bool>,
) -> bool {
    if let Some(&cached) = memo.get(&ty) {
        return cached;
    }
    // `Some(id)` enters a node; `None` closes the innermost open node.
    let (mut work, mut open, mut closed) = (vec![Some(ty)], Vec::new(), Vec::new());
    let mut seen: FastHashMap<TypeId, bool> = FastHashMap::default();
    let (mut found, mut cyclic) = (false, false);
    while let Some(step) = work.pop() {
        let Some(id) = step else {
            if let Some(done) = open.pop() {
                seen.insert(done, false);
                closed.push(done);
            }
            continue;
        };
        if !has_atoms(arena, id) || memo.get(&id) == Some(&false) {
            continue;
        }
        if let Some(&is_open) = seen.get(&id) {
            cyclic |= is_open;
            continue;
        }
        seen.insert(id, true);
        open.push(id);
        work.push(None);
        match arena.get(id) {
            _ if memo.contains_key(&id) => found = true,
            Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. }) => found = true,
            Some(TypeNode::AnyAtom | TypeNode::Any | TypeNode::Neg(_)) => found = true,
            Some(TypeNode::Union(sub) | TypeNode::Inter(sub)) => {
                work.extend(sub.iter().rev().copied().map(Some));
            }
            Some(TypeNode::Diff(lhs, _)) => work.push(Some(*lhs)),
            Some(TypeNode::Mu { .. }) => work.extend(arena.unfolded_mu(id).map(Some)),
            _ => {}
        }
        if found {
            break;
        }
    }
    // A hit settles every open node; a closed node is settled as hit-free
    // unless it may reach a still-open node through a cycle. Closed contractive
    // `Mu` types guard recursive occurrences below constructors not entered here,
    // so `cyclic` is defensive against future non-contractive traversal edges.
    for id in open {
        memo.insert(id, true);
    }
    if !(found && cyclic) {
        for id in closed {
            memo.insert(id, false);
        }
    }
    found
}
