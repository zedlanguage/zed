//! Scalar witness pickers, tuple/record clause collection, coordinate candidate
//! expansion, and iterative witness-to-type conversion for [`crate::union_witness`].

use std::cmp::Ordering;

use zed_domains::{Bound, IntDomain};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int, Rat};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::dnf::{Dnf, FloatSet, IntSet};
use crate::dnf_compound::CompoundClause;
use crate::error::TypeRefusal;
use crate::float_domain::{
    FloatKind, bf16_to_key, f16_to_key, f32_to_key, f64_to_key, format_float_endpoint, key_to_bf16,
    key_to_f16, key_to_f32, key_to_f64,
};
use crate::int_set::int_diff_is_empty;
use crate::record::{RecordField, RecordType, intersect_records};
use crate::union_witness::{TypeWitness, WitnessHints};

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

pub(crate) fn synth_scalar_witness(
    dnf: &Dnf,
    interner: &Interner,
    hints: &WitnessHints<'_>,
) -> Result<Option<TypeWitness>, TypeRefusal> {
    if dnf.unit {
        return Ok(Some(TypeWitness::Unit));
    }
    if (dnf.bool_bits & 0b01) != 0 {
        return Ok(Some(TypeWitness::Bool(false)));
    }
    if (dnf.bool_bits & 0b10) != 0 {
        return Ok(Some(TypeWitness::Bool(true)));
    }
    if let Some(n) = synth_int_witness(&dnf.int)? {
        return Ok(Some(TypeWitness::Int(n)));
    }
    for (kind, fset) in [
        (FloatKind::F64, &dnf.f64),
        (FloatKind::F32, &dnf.f32),
        (FloatKind::F16, &dnf.f16),
        (FloatKind::Bf16, &dnf.bf16),
    ] {
        if let Some(w) = synth_float_witness(kind, fset) {
            return Ok(Some(w));
        }
    }
    if dnf.rat {
        return Ok(Some(TypeWitness::Rat(pick_fresh_rat(hints.excluded_rats))));
    }
    if dnf.str_ty {
        return Ok(Some(TypeWitness::Str(pick_fresh_str(
            interner,
            hints.excluded_strs,
        ))));
    }
    if dnf.bytes_ty {
        return Ok(Some(TypeWitness::Bytes));
    }
    Ok(None)
}

fn synth_int_witness(set: &IntSet) -> Result<Option<Int>, TypeRefusal> {
    match set {
        IntSet::Pure(spans) => {
            for sp in spans {
                if sp.contains(&Int::zero()) {
                    return Ok(Some(Int::zero()));
                }
            }
            let Some(first) = spans.first() else {
                return Ok(None);
            };
            let pick = if let Bound::Finite(a) = &first.lo {
                a.clone()
            } else if let Bound::Finite(b) = &first.hi {
                b.clone()
            } else {
                Int::zero()
            };
            Ok(Some(pick))
        }
        IntSet::General(clauses) => {
            for clause in clauses {
                if int_diff_is_empty(&clause.pos, &clause.neg)? {
                    continue;
                }
                if let Some(n) = search_int_clause_witness(&clause.pos, &clause.neg) {
                    return Ok(Some(n));
                }
            }
            Ok(None)
        }
    }
}

fn search_int_clause_witness(pos: &[IntDomain], neg: &[IntDomain]) -> Option<Int> {
    for p in pos {
        let cong = p.congruence();
        let step = &cong.modulus;
        let seed = match p.interval().lo() {
            Some(Bound::Finite(lo)) => {
                let rem = lo.rem_euclid(step).unwrap_or_default();
                let delta = cong.residue.sub(&rem).rem_euclid(step).unwrap_or_default();
                lo.add(&delta)
            }
            _ => cong.residue.clone(),
        };
        for k in 0i64..4096 {
            let offset = step.mul(&Int::from(k));
            let up = seed.add(&offset);
            if p.contains(&up) && !neg.iter().any(|n| n.contains(&up)) {
                return Some(up);
            }
            if k > 0 {
                let down = seed.sub(&offset);
                if p.contains(&down) && !neg.iter().any(|n| n.contains(&down)) {
                    return Some(down);
                }
            }
        }
    }
    None
}

fn synth_float_witness(kind: FloatKind, fset: &FloatSet) -> Option<TypeWitness> {
    if !fset.ranges.is_empty() {
        for key in preferred_float_keys(kind) {
            if fset.ranges.iter().any(|&(lo, hi)| key >= lo && key <= hi) {
                return Some(TypeWitness::Float {
                    kind,
                    text: format_key_float(kind, key),
                });
            }
        }
        let (lo, _) = fset.ranges[0];
        return Some(TypeWitness::Float {
            kind,
            text: format_key_float(kind, lo),
        });
    }
    if fset.may_nan {
        return Some(TypeWitness::Float {
            kind,
            text: "NaN".to_owned(),
        });
    }
    None
}

fn preferred_float_keys(kind: FloatKind) -> [u64; 3] {
    match kind {
        FloatKind::F64 => [
            f64_to_key(CanonF64::new(0.0)),
            f64_to_key(CanonF64::new(1.0)),
            f64_to_key(CanonF64::new(-1.0)),
        ],
        FloatKind::F32 => [
            f32_to_key(CanonF32::new(0.0)),
            f32_to_key(CanonF32::new(1.0)),
            f32_to_key(CanonF32::new(-1.0)),
        ],
        FloatKind::F16 => [
            f16_to_key(CanonF16::from_f32(0.0)),
            f16_to_key(CanonF16::from_f32(1.0)),
            f16_to_key(CanonF16::from_f32(-1.0)),
        ],
        FloatKind::Bf16 => [
            bf16_to_key(CanonBf16::from_f32(0.0)),
            bf16_to_key(CanonBf16::from_f32(1.0)),
            bf16_to_key(CanonBf16::from_f32(-1.0)),
        ],
    }
}

fn format_key_float(kind: FloatKind, key: u64) -> String {
    match kind {
        FloatKind::F64 => format_float_endpoint(key_to_f64(key)),
        FloatKind::F32 => format_float_endpoint(key_to_f32(key)),
        FloatKind::F16 => format_float_endpoint(key_to_f16(key)),
        FloatKind::Bf16 => format_float_endpoint(key_to_bf16(key)),
    }
}

pub(crate) fn collect_tuple_candidates(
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

pub(crate) fn collect_record_candidates(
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
                .filter(|n| neg_rec_can_cover(n, &pos_names_raw, rec.open))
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

fn neg_rec_can_cover(neg: &RecordType, pos_names: &[SymId], pos_open: bool) -> bool {
    if pos_open {
        neg.open && field_subset(&neg.fields, pos_names)
    } else if neg.open {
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
                vals.push(arena.record(names.into_iter().zip(tys)));
            }
        }
    }
    vals.pop()
}

fn pick_fresh_str(interner: &Interner, excluded: &FastHashSet<SymId>) -> String {
    let excluded_text: FastHashSet<&str> = excluded
        .iter()
        .filter_map(|&s| interner.resolve(s))
        .collect();
    for cand in ["", "a", "b", "c", "x", "other"] {
        if !excluded_text.contains(cand) && !excluded_text.contains(format!("\"{cand}\"").as_str())
        {
            return cand.to_owned();
        }
    }
    for i in 0usize..1024 {
        let cand = format!("s{i}");
        if !excluded_text.contains(cand.as_str())
            && !excluded_text.contains(format!("\"{cand}\"").as_str())
        {
            return cand;
        }
    }
    "other".to_owned()
}

fn pick_fresh_rat(excluded: &[Rat]) -> Rat {
    for k in 0i64..1024 {
        let cand = Rat::from_int(Int::from(k));
        if !excluded.contains(&cand) {
            return cand;
        }
    }
    Rat::from_int(Int::zero())
}
