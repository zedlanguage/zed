//! Iterative component projection helpers over narrowed unions, intersections,
//! and diffs (tuples, atom payloads, and structural record fields).

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::Carrier;

#[derive(Clone, Copy)]
enum ProjKind {
    Tuple { arity: usize, index: usize },
    AtomPayload(SymId),
    RecordField(SymId),
}

enum ProjStep {
    Enter(TypeId),
    SaveMemo(TypeId),
    FinishUnion(usize),
    FinishInter(usize),
}

/// Projects the narrowed semantic type of tuple slot `index` (for arity `arity`)
/// across unions, intersections, and diffs.
#[must_use]
pub fn project_tuple_elem(
    arena: &mut TypeArena,
    root: TypeId,
    arity: usize,
    index: usize,
) -> TypeId {
    project_iter(arena, root, ProjKind::Tuple { arity, index })
}

/// Projects the narrowed payload type for atom tag `tag` across unions,
/// intersections, and diffs.
#[must_use]
pub fn project_atom_payload(arena: &mut TypeArena, root: TypeId, tag: SymId) -> TypeId {
    project_iter(arena, root, ProjKind::AtomPayload(tag))
}

/// Projects the narrowed field type for `field` across structural records,
/// unions, intersections, and diffs (open records missing `field` yield `any`).
#[must_use]
pub fn project_record_field(arena: &mut TypeArena, root: TypeId, field: SymId) -> TypeId {
    project_iter(arena, root, ProjKind::RecordField(field))
}

fn project_iter(arena: &mut TypeArena, root: TypeId, kind: ProjKind) -> TypeId {
    let mut work = vec![ProjStep::Enter(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    let mut memo: FastHashMap<TypeId, TypeId> = FastHashMap::default();
    while let Some(step) = work.pop() {
        match step {
            ProjStep::SaveMemo(id) => {
                if let Some(&v) = vals.last() {
                    memo.insert(id, v);
                }
            }
            ProjStep::Enter(id) => {
                if let Some(&cached) = memo.get(&id) {
                    vals.push(cached);
                    continue;
                }
                work.push(ProjStep::SaveMemo(id));
                enter_proj(arena, id, kind, &mut work, &mut vals);
            }
            ProjStep::FinishUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let parts: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.union(parts));
            }
            ProjStep::FinishInter(n) => {
                let start = vals.len().saturating_sub(n);
                let parts: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.inter(parts));
            }
        }
    }
    vals.pop().unwrap_or(arena.never)
}

fn enter_proj(
    arena: &TypeArena,
    id: TypeId,
    kind: ProjKind,
    work: &mut Vec<ProjStep>,
    vals: &mut Vec<TypeId>,
) {
    let Some(node) = arena.get(id) else {
        vals.push(arena.never);
        return;
    };
    match node {
        TypeNode::Union(arms) => {
            work.push(ProjStep::FinishUnion(arms.len()));
            for &a in arms.iter().rev() {
                work.push(ProjStep::Enter(a));
            }
        }
        TypeNode::Inter(arms) => {
            let pos: Vec<TypeId> = arms
                .iter()
                .copied()
                .filter(|&a| !matches!(arena.get(a), Some(TypeNode::Neg(_))))
                .collect();
            if pos.is_empty() {
                vals.push(if arena.carriers(id).contains(kind_carrier(kind)) {
                    arena.any
                } else {
                    arena.never
                });
            } else {
                work.push(ProjStep::FinishInter(pos.len()));
                for a in pos.into_iter().rev() {
                    work.push(ProjStep::Enter(a));
                }
            }
        }
        TypeNode::Diff(lhs, _) => work.push(ProjStep::Enter(*lhs)),
        TypeNode::Mu { .. } => {
            if let Some(unfolded) = arena.unfolded_mu(id) {
                work.push(ProjStep::Enter(unfolded));
            } else {
                vals.push(arena.never);
            }
        }
        TypeNode::Neg(_) => {
            vals.push(if arena.carriers(id).contains(kind_carrier(kind)) {
                arena.any
            } else {
                arena.never
            });
        }
        TypeNode::Any => vals.push(arena.any),
        other => vals.push(project_leaf(arena, other, kind)),
    }
}

const fn kind_carrier(kind: ProjKind) -> Carrier {
    match kind {
        ProjKind::Tuple { .. } => Carrier::Tuple,
        ProjKind::AtomPayload(_) => Carrier::Atom,
        ProjKind::RecordField(_) => Carrier::Struct,
    }
}

fn project_leaf(arena: &TypeArena, node: &TypeNode, kind: ProjKind) -> TypeId {
    match (kind, node) {
        (ProjKind::Tuple { arity, index }, TypeNode::Tuple(elems)) if elems.len() == arity => {
            elems.get(index).copied().unwrap_or(arena.never)
        }
        (ProjKind::AtomPayload(target), TypeNode::AtomPayload { tag, payload })
            if *tag == target =>
        {
            *payload
        }
        (ProjKind::AtomPayload(_), TypeNode::AnyAtom) => arena.any,
        (ProjKind::RecordField(field), TypeNode::Record(rec)) => match rec.field(field) {
            Some(t) => t,
            None if rec.open => arena.any,
            None => arena.never,
        },
        _ => arena.never,
    }
}

/// Tag- and tuple-arity-indexed pattern-arm bucketing for [`crate::union::narrow_union_type`].
///
/// Complexity note (`RUST_STANDARDS.md` §4): for tagged atom unions and fixed-arity
/// tuples, each scrutinee arm visits only its matching tag/arity bucket plus
/// wildcard arms (`O(s + p)` for 1-to-1 tagged unions). In the degenerate all-wild
/// case where every `(scrutinee, pattern)` pair can intersect, worst-case `O(s * p)`
/// is output-sensitive.
pub(crate) struct ArmBuckets {
    by_tag: FastHashMap<SymId, Vec<TypeId>>,
    by_tuple: FastHashMap<usize, Vec<TypeId>>,
    wild: Vec<TypeId>,
    all: Vec<TypeId>,
}

impl ArmBuckets {
    pub(crate) fn build(arena: &TypeArena, pat_arms: &[TypeId]) -> Self {
        let mut by_tag: FastHashMap<SymId, Vec<TypeId>> = FastHashMap::default();
        let mut by_tuple: FastHashMap<usize, Vec<TypeId>> = FastHashMap::default();
        let mut wild = Vec::new();
        for &pa in pat_arms {
            match arena.get(pa) {
                Some(TypeNode::Atom(sym)) | Some(TypeNode::AtomPayload { tag: sym, .. }) => {
                    by_tag.entry(*sym).or_default().push(pa);
                }
                Some(TypeNode::Tuple(elems)) => {
                    by_tuple.entry(elems.len()).or_default().push(pa);
                }
                _ => wild.push(pa),
            }
        }
        Self {
            by_tag,
            by_tuple,
            wild,
            all: pat_arms.to_vec(),
        }
    }

    pub(crate) fn visit_matching(&self, arena: &TypeArena, sa: TypeId, mut f: impl FnMut(TypeId)) {
        match arena.get(sa) {
            Some(TypeNode::Atom(sym)) | Some(TypeNode::AtomPayload { tag: sym, .. }) => {
                if let Some(bucket) = self.by_tag.get(sym) {
                    for &pa in bucket {
                        f(pa);
                    }
                }
                for &pa in &self.wild {
                    f(pa);
                }
            }
            Some(TypeNode::Tuple(elems)) => {
                if let Some(bucket) = self.by_tuple.get(&elems.len()) {
                    for &pa in bucket {
                        f(pa);
                    }
                }
                for &pa in &self.wild {
                    f(pa);
                }
            }
            _ => {
                for &pa in &self.all {
                    f(pa);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;

    use crate::arena::TypeArena;
    use crate::union_tracker_fast::subtract_flat_union;

    #[test]
    fn subtract_flat_union_has_no_64_arm_cutoff() {
        for n in [64usize, 65usize] {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let arms: Vec<_> = (0..n)
                .map(|i| {
                    let t = interner.intern(&format!("t_{i}"));
                    arena.atom_payload(t, int_ty)
                })
                .collect();
            let rem = arena.union(arms.iter().copied());
            let cover = arms[0];
            let expected = arena.union(arms[1..].iter().copied());
            let got = subtract_flat_union(&mut arena, rem, cover);
            assert_eq!(got, Ok(expected), "failed for n={n}");
        }
    }
}
