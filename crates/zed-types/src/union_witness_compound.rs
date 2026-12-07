//! Tuple/record witness candidate collection, coordinate expansion, and
//! iterative witness-to-type conversion for [`crate::union_witness`].

use std::cmp::Ordering;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::dnf::Dnf;
use crate::dnf_compound::{CompoundClause, CompoundDnf};
use crate::record::{RecordField, RecordType, intersect_records};
use crate::union_witness::TypeWitness;

#[derive(Clone)]
pub(crate) enum NextBoxMode {
    ClearAll,
    KeepSame,
    FilterByWitness { excluded_box: usize },
}

pub(crate) enum CompoundCandidate {
    Immediate(TypeWitness),
    Coords {
        field_names: Option<Vec<SymId>>,
        coords: Vec<TypeId>,
        boxes: Vec<Vec<TypeId>>,
    },
}

pub(crate) fn collect_compound_candidates(
    arena: &mut TypeArena,
    interner: &Interner,
    dnf: &Dnf,
) -> Vec<CompoundCandidate> {
    let mut out = Vec::new();
    match &dnf.tuples {
        CompoundDnf::UniverseMinus(neg) => {
            let mut neg_arities = FastHashSet::default();
            for &n in neg {
                if let Some(TypeNode::Tuple(elems)) = arena.get(n) {
                    neg_arities.insert(elems.len());
                }
            }
            let mut arity = 2usize;
            while neg_arities.contains(&arity) {
                arity += 1;
            }
            out.push(CompoundCandidate::Immediate(TypeWitness::Tuple(vec![
                TypeWitness::Unit;
                arity
            ])));
        }
        CompoundDnf::Clauses(cs) => collect_tuple_candidates(arena, cs, &mut out),
        CompoundDnf::Empty => {}
    }
    match &dnf.structs {
        CompoundDnf::UniverseMinus(neg) => {
            let covered = neg
                .iter()
                .any(|&n| matches!(arena.get(n), Some(TypeNode::Record(r)) if r.is_any_struct()));
            if !covered {
                out.push(CompoundCandidate::Immediate(TypeWitness::AnyRecord));
            }
        }
        CompoundDnf::Clauses(cs) => collect_record_candidates(arena, interner, cs, &mut out),
        CompoundDnf::Empty => {}
    }
    out
}

fn collect_tuple_candidates(
    arena: &mut TypeArena,
    clauses: &[CompoundClause],
    out: &mut Vec<CompoundCandidate>,
) {
    for clause in clauses {
        let mut neg_by_arity: FastHashMap<usize, Vec<Vec<TypeId>>> = FastHashMap::default();
        for &n in &clause.neg {
            if let Some(TypeNode::Tuple(elems)) = arena.get(n) {
                neg_by_arity
                    .entry(elems.len())
                    .or_default()
                    .push(elems.to_vec());
            }
        }
        let pos_tuples = collect_pos_tuples(arena, &clause.pos_conj, &clause.pos_disj);
        for coords in pos_tuples {
            let boxes = neg_by_arity.get(&coords.len()).cloned().unwrap_or_default();
            out.push(CompoundCandidate::Coords {
                field_names: None,
                coords,
                boxes,
            });
        }
    }
}

fn collect_pos_tuples(
    arena: &mut TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
) -> Vec<Vec<TypeId>> {
    if !pos_conj.is_empty() {
        let mut acc: Option<Vec<TypeId>> = None;
        for &p in pos_conj {
            let Some(TypeNode::Tuple(elems)) = arena.get(p).cloned() else {
                continue;
            };
            match &mut acc {
                None => acc = Some(elems.to_vec()),
                Some(prev) if prev.len() != elems.len() => return Vec::new(),
                Some(prev) => {
                    for (slot, &e) in prev.iter_mut().zip(elems.iter()) {
                        *slot = arena.inter([*slot, e]);
                    }
                }
            }
        }
        return acc.into_iter().collect();
    }
    pos_disj
        .iter()
        .filter_map(|&p| {
            let TypeNode::Tuple(elems) = arena.get(p)? else {
                return None;
            };
            Some(elems.to_vec())
        })
        .collect()
}

fn collect_record_candidates(
    arena: &mut TypeArena,
    interner: &Interner,
    clauses: &[CompoundClause],
    out: &mut Vec<CompoundCandidate>,
) {
    for clause in clauses {
        let neg_recs: Vec<RecordType> = clause
            .neg
            .iter()
            .filter_map(|&id| match arena.get(id) {
                Some(TypeNode::Record(r)) => Some(r.clone()),
                _ => None,
            })
            .collect();
        let pos_recs = collect_pos_records(arena, &clause.pos_conj, &clause.pos_disj);
        for rec in pos_recs {
            let pos_names_raw: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
            let surviving: Vec<&RecordType> = neg_recs
                .iter()
                .filter(|n| neg_rec_can_cover(n, &pos_names_raw))
                .collect();
            let mut order: Vec<usize> = (0..rec.fields.len()).collect();
            order.sort_by(|&a, &b| {
                interner
                    .resolve(rec.fields[a].name)
                    .cmp(&interner.resolve(rec.fields[b].name))
            });
            let field_names: Vec<SymId> = order.iter().map(|&i| rec.fields[i].name).collect();
            let coords: Vec<TypeId> = order.iter().map(|&i| rec.fields[i].ty).collect();
            let boxes: Vec<Vec<TypeId>> = surviving
                .iter()
                .map(|n| {
                    order
                        .iter()
                        .map(|&i| n.field(rec.fields[i].name).unwrap_or(arena.any))
                        .collect()
                })
                .collect();
            out.push(CompoundCandidate::Coords {
                field_names: Some(field_names),
                coords,
                boxes,
            });
        }
    }
}

fn collect_pos_records(
    arena: &mut TypeArena,
    pos_conj: &[TypeId],
    pos_disj: &[TypeId],
) -> Vec<RecordType> {
    if !pos_conj.is_empty() {
        let recs: Vec<RecordType> = pos_conj
            .iter()
            .filter_map(|&p| arena_record(arena, p))
            .collect();
        return intersect_records(arena, &recs).into_iter().collect();
    }
    pos_disj
        .iter()
        .filter_map(|&p| arena_record(arena, p))
        .collect()
}

fn arena_record(arena: &TypeArena, id: TypeId) -> Option<RecordType> {
    match arena.get(id) {
        Some(TypeNode::Record(r)) => Some(r.clone()),
        _ => None,
    }
}

fn neg_rec_can_cover(neg: &RecordType, pos_names: &[SymId]) -> bool {
    if neg.open {
        field_subset(&neg.fields, pos_names)
    } else {
        neg.fields.len() == pos_names.len() && field_subset(&neg.fields, pos_names)
    }
}

fn field_subset(sub: &[RecordField], sup: &[SymId]) -> bool {
    let (mut i, mut j) = (0usize, 0usize);
    while i < sub.len() && j < sup.len() {
        match sub[i].name.cmp(&sup[j]) {
            Ordering::Equal => {
                i += 1;
                j += 1;
            }
            Ordering::Greater => j += 1,
            Ordering::Less => return false,
        }
    }
    i == sub.len()
}

/// Expands candidate coordinate regions `(region_ty, next_mode)` at `coord_idx`.
pub(crate) fn expand_coord_at(
    arena: &mut TypeArena,
    base_ty: TypeId,
    boxes: &[Vec<TypeId>],
    active: &[usize],
    coord_idx: usize,
) -> Vec<(TypeId, NextBoxMode)> {
    let all_neg = arena.union(active.iter().map(|&bi| boxes[bi][coord_idx]));
    let outside_all = arena.diff(base_ty, all_neg);
    let mut out = Vec::new();
    if outside_all != arena.never {
        out.push((outside_all, NextBoxMode::ClearAll));
    }
    let mut seen = Vec::new();
    for &bi in active {
        let region = arena.diff(base_ty, boxes[bi][coord_idx]);
        if region != arena.never && !seen.contains(&region) {
            seen.push(region);
            out.push((region, NextBoxMode::FilterByWitness { excluded_box: bi }));
        }
    }
    if out.is_empty() && base_ty != arena.never {
        out.push((base_ty, NextBoxMode::KeepSame));
    }
    out
}

pub(crate) type ReducedCoordBoxes = (Vec<TypeId>, Vec<Vec<TypeId>>);

/// Eliminates unit boxes (those covering `arity - 1` coordinates) to fixpoint
/// before any coupled-cover backtracking, mirroring `empty_tuple.rs`.
///
/// Any uncoupled tuple cover of arbitrary arity or box count collapses to zero
/// remaining boxes (or exposes a single falsifying axis) with zero branching.
pub(crate) fn reduce_unit_boxes(
    arena: &mut TypeArena,
    mut coords: Vec<TypeId>,
    mut boxes: Vec<Vec<TypeId>>,
) -> Result<Option<ReducedCoordBoxes>, crate::error::TypeRefusal> {
    while !boxes.is_empty() {
        let mut next_boxes = Vec::with_capacity(boxes.len());
        let mut unit_negs: Vec<Vec<TypeId>> = vec![Vec::new(); coords.len()];
        let mut unit_applied = false;
        for b in boxes {
            let mut diffs = Vec::new();
            for (r, &c_ty) in coords.iter().enumerate() {
                if b[r] != c_ty {
                    diffs.push((r, arena.diff(c_ty, b[r])));
                }
            }
            let mut uncovered = Vec::new();
            {
                let mut engine = crate::empty::EmptyEngine::new(arena);
                for (r, d) in diffs {
                    if !engine.is_empty(d)? {
                        uncovered.push(r);
                        if uncovered.len() >= 2 {
                            break;
                        }
                    }
                }
            }
            match uncovered.as_slice() {
                [] => return Ok(None),
                [only_r] => {
                    unit_negs[*only_r].push(b[*only_r]);
                    unit_applied = true;
                }
                _ => next_boxes.push(b),
            }
        }
        if !unit_applied {
            boxes = next_boxes;
            break;
        }
        for (r, negs) in unit_negs.into_iter().enumerate() {
            if !negs.is_empty() {
                let u = arena.union(negs);
                coords[r] = arena.diff(coords[r], u);
            }
        }
        let mut engine = crate::empty::EmptyEngine::new(arena);
        for &c_ty in &coords {
            if engine.is_empty(c_ty)? {
                return Ok(None);
            }
        }
        boxes = next_boxes;
    }
    Ok(Some((coords, boxes)))
}

/// Iteratively converts an exact [`TypeWitness`] into its singleton [`TypeId`].
pub(crate) fn witness_to_exact_type(arena: &mut TypeArena, root: &TypeWitness) -> Option<TypeId> {
    enum Step<'a> {
        Visit(&'a TypeWitness),
        FinishAtom(SymId),
        FinishTuple(usize),
        FinishRecord(Vec<SymId>),
    }
    let mut work = vec![Step::Visit(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(w) => match w {
                TypeWitness::Unit => vals.push(arena.unit),
                TypeWitness::Bool(b) => vals.push(arena.bool_lit(*b)),
                TypeWitness::Int(n) => vals.push(arena.int_singleton(n.clone())),
                TypeWitness::Atom {
                    name,
                    payload: None,
                } => vals.push(arena.atom(*name)),
                TypeWitness::Atom {
                    name,
                    payload: Some(inner),
                } => {
                    work.push(Step::FinishAtom(*name));
                    work.push(Step::Visit(inner));
                }
                TypeWitness::Tuple(elems) => {
                    work.push(Step::FinishTuple(elems.len()));
                    for e in elems.iter().rev() {
                        work.push(Step::Visit(e));
                    }
                }
                TypeWitness::Record(fields) => {
                    let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
                    work.push(Step::FinishRecord(names));
                    for (_, v) in fields.iter().rev() {
                        work.push(Step::Visit(v));
                    }
                }
                _ => return None,
            },
            Step::FinishAtom(name) => {
                let pty = vals.pop().unwrap_or(arena.never);
                vals.push(arena.atom_payload(name, pty));
            }
            Step::FinishTuple(n) => {
                let start = vals.len().saturating_sub(n);
                let elems: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.tuple(elems));
            }
            Step::FinishRecord(names) => {
                let start = vals.len().saturating_sub(names.len());
                let tys: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.closed_record(names.into_iter().zip(tys)));
            }
        }
    }
    vals.pop()
}
