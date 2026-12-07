//! Fast-path `O(1)` / `O(log n)` residue modes for [`crate::MatchTracker`]
//! covering finite atom sets, integer intervals, float ranges, and
//! atom-discriminated structural record unions.

use std::collections::BTreeMap;

use zed_domains::Bound;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::Carrier;
use crate::dnf::{IntSet, normalize_dnf};
use crate::dnf_atom::PayloadExpr;
use crate::empty::EmptyEngine;
use crate::error::TypeRefusal;
use crate::float_domain::{FloatDomain, FloatKind};
use crate::union::{intersect_branch_structural, narrow_union_type, payload_expr_to_ty};
use crate::union_tracker_spans::{
    check_fast_int_direct, dnf_float_set, extract_record_disc_tags, fast_int_is_empty,
    flush_int_holes, intersect_btree_int_spans, intersect_btree_u64_ranges, materialize_atoms,
    materialize_float_ranges, materialize_int_with_holes, subtract_btree_int_span,
    subtract_btree_u64_range, try_index_discriminated_records,
};

pub(crate) enum TrackerMode {
    FastAtoms {
        live_bare: FastHashSet<SymId>,
        live_payloads: FastHashMap<SymId, TypeId>,
    },
    FastInt {
        spans: BTreeMap<Bound, Bound>,
        holes: FastHashSet<Int>,
    },
    FastFloat {
        kind: FloatKind,
        ranges: BTreeMap<u64, u64>,
        may_nan: bool,
    },
    FastDiscrimRecords {
        disc_field: SymId,
        by_tag: FastHashMap<SymId, TypeId>,
    },
    General {
        remaining_ty: TypeId,
    },
}

pub(crate) fn classify_scrutinee_mode(
    arena: &TypeArena,
    scrutinee: TypeId,
) -> Result<TrackerMode, TypeRefusal> {
    if scrutinee == arena.never {
        return Ok(TrackerMode::General {
            remaining_ty: arena.never,
        });
    }
    let carriers = arena.carriers(scrutinee);
    if carriers == Carrier::Atom.mask() {
        let dnf = normalize_dnf(arena, scrutinee)?;
        if !dnf.atoms.cofinite {
            let mut live_payloads = FastHashMap::default();
            for (tag, pexpr) in dnf.atoms.sorted_payloads() {
                if let PayloadExpr::Pos(ty) = pexpr {
                    live_payloads.insert(tag, ty);
                } else {
                    return Ok(TrackerMode::General {
                        remaining_ty: scrutinee,
                    });
                }
            }
            return Ok(TrackerMode::FastAtoms {
                live_bare: dnf.atoms.bare,
                live_payloads,
            });
        }
    }
    if carriers == Carrier::Int.mask() {
        let dnf = normalize_dnf(arena, scrutinee)?;
        if let IntSet::Pure(int_spans) = dnf.int {
            let mut spans = BTreeMap::new();
            for sp in int_spans {
                spans.insert(sp.lo, sp.hi);
            }
            return Ok(TrackerMode::FastInt {
                spans,
                holes: FastHashSet::default(),
            });
        }
    }
    for kind in [
        FloatKind::F64,
        FloatKind::F32,
        FloatKind::F16,
        FloatKind::Bf16,
    ] {
        if carriers == kind.carrier().mask() {
            let dnf = normalize_dnf(arena, scrutinee)?;
            let fset = dnf_float_set(&dnf, kind);
            let mut ranges = BTreeMap::new();
            for &(lo, hi) in &fset.ranges {
                ranges.insert(lo, hi);
            }
            return Ok(TrackerMode::FastFloat {
                kind,
                ranges,
                may_nan: fset.may_nan,
            });
        }
    }
    if carriers == Carrier::Struct.mask()
        && let Some((disc_field, by_tag)) = try_index_discriminated_records(arena, scrutinee)
    {
        return Ok(TrackerMode::FastDiscrimRecords { disc_field, by_tag });
    }
    Ok(TrackerMode::General {
        remaining_ty: scrutinee,
    })
}

pub(crate) fn mode_is_empty(mode: &TrackerMode, arena: &TypeArena) -> Result<bool, TypeRefusal> {
    match mode {
        TrackerMode::FastAtoms {
            live_bare,
            live_payloads,
        } => Ok(live_bare.is_empty() && live_payloads.is_empty()),
        TrackerMode::FastInt { spans, holes } => Ok(fast_int_is_empty(spans, holes)),
        TrackerMode::FastFloat {
            ranges, may_nan, ..
        } => Ok(ranges.is_empty() && !*may_nan),
        TrackerMode::FastDiscrimRecords { by_tag, .. } => Ok(by_tag.is_empty()),
        TrackerMode::General { remaining_ty } => {
            let mut engine = EmptyEngine::new(arena);
            engine.is_empty(*remaining_ty)
        }
    }
}

pub(crate) fn materialize_mode(mode: &TrackerMode, arena: &mut TypeArena) -> TypeId {
    match mode {
        TrackerMode::FastAtoms {
            live_bare,
            live_payloads,
        } => materialize_atoms(arena, live_bare, live_payloads),
        TrackerMode::FastInt { spans, holes } => materialize_int_with_holes(arena, spans, holes),
        TrackerMode::FastFloat {
            kind,
            ranges,
            may_nan,
        } => materialize_float_ranges(arena, *kind, ranges, *may_nan),
        TrackerMode::FastDiscrimRecords { by_tag, .. } => {
            let mut items: Vec<(SymId, TypeId)> = by_tag.iter().map(|(&k, &v)| (k, v)).collect();
            items.sort_unstable_by_key(|(k, _)| *k);
            let tys: Vec<TypeId> = items.into_iter().map(|(_, v)| v).collect();
            arena.union(tys)
        }
        TrackerMode::General { remaining_ty } => *remaining_ty,
    }
}

pub(crate) fn check_fast_atoms(
    arena: &mut TypeArena,
    live_bare: &mut FastHashSet<SymId>,
    live_payloads: &mut FastHashMap<SymId, TypeId>,
    accept_ty: TypeId,
    cover_ty: TypeId,
    guarded: bool,
) -> Result<Option<TypeId>, TypeRefusal> {
    if !arena.carriers(accept_ty).contains(Carrier::Atom) {
        return Ok(Some(arena.never));
    }
    if accept_ty == arena.any || accept_ty == arena.any_atom {
        let matched = materialize_atoms(arena, live_bare, live_payloads);
        if matched != arena.never && !guarded {
            if cover_ty == arena.any || cover_ty == arena.any_atom {
                live_bare.clear();
                live_payloads.clear();
            } else if cover_ty != arena.never {
                return Ok(None);
            }
        }
        return Ok(Some(matched));
    }
    if let Some(&TypeNode::Atom(tag)) = arena.get(accept_ty) {
        if !live_bare.contains(&tag) {
            return Ok(Some(arena.never));
        }
        if !guarded && cover_ty == accept_ty {
            live_bare.remove(&tag);
        }
        return Ok(Some(accept_ty));
    }
    let pat_dnf = normalize_dnf(arena, accept_ty)?;
    if pat_dnf.atoms.cofinite {
        return Ok(None);
    }
    let cover_dnf = if cover_ty == accept_ty {
        None
    } else {
        Some(normalize_dnf(arena, cover_ty)?)
    };
    let mut matched_parts = Vec::new();
    for &tag in &pat_dnf.atoms.bare {
        if live_bare.contains(&tag) {
            matched_parts.push(arena.atom(tag));
            let covered = cover_dnf
                .as_ref()
                .is_none_or(|cd| cd.atoms.bare.contains(&tag));
            if !guarded && covered {
                live_bare.remove(&tag);
            }
        }
    }
    for (tag, pexpr) in pat_dnf.atoms.sorted_payloads() {
        let Some(&cur_pay) = live_payloads.get(&tag) else {
            continue;
        };
        let pat_pay = payload_expr_to_ty(arena, &pexpr);
        let narrowed = narrow_union_type(arena, cur_pay, pat_pay)?;
        if narrowed != arena.never {
            matched_parts.push(arena.atom_payload(tag, narrowed));
            if !guarded {
                subtract_atom_payload(arena, live_payloads, &cover_dnf, tag, cur_pay, pat_pay)?;
            }
        }
    }
    Ok(Some(arena.union(matched_parts)))
}

fn subtract_atom_payload(
    arena: &mut TypeArena,
    live_payloads: &mut FastHashMap<SymId, TypeId>,
    cover_dnf: &Option<crate::dnf::Dnf>,
    tag: SymId,
    cur_pay: TypeId,
    pat_pay: TypeId,
) -> Result<(), TypeRefusal> {
    let cov_pay = match cover_dnf {
        None => pat_pay,
        Some(cd) => cd
            .atoms
            .payloads
            .get(&tag)
            .map_or(arena.never, |pe| payload_expr_to_ty(arena, pe)),
    };
    let rem_pay = arena.diff(cur_pay, cov_pay);
    let mut engine = EmptyEngine::new(arena);
    if engine.is_empty(rem_pay)? {
        live_payloads.remove(&tag);
    } else {
        live_payloads.insert(tag, rem_pay);
    }
    Ok(())
}

pub(crate) fn check_fast_int(
    arena: &mut TypeArena,
    spans: &mut BTreeMap<Bound, Bound>,
    holes: &mut FastHashSet<Int>,
    accept_ty: TypeId,
    cover_ty: TypeId,
    guarded: bool,
) -> Result<Option<TypeId>, TypeRefusal> {
    if !arena.carriers(accept_ty).contains(Carrier::Int) {
        return Ok(Some(arena.never));
    }
    if accept_ty == arena.any || accept_ty == arena.int_ty {
        if fast_int_is_empty(spans, holes) {
            return Ok(Some(arena.never));
        }
        if !guarded && cover_ty != arena.never && cover_ty != arena.any && cover_ty != arena.int_ty
        {
            return Ok(None);
        }
        let matched = materialize_int_with_holes(arena, spans, holes);
        if !guarded && (cover_ty == arena.any || cover_ty == arena.int_ty) {
            spans.clear();
            holes.clear();
        }
        return Ok(Some(matched));
    }
    if cover_ty == accept_ty
        && let Some(matched) = check_fast_int_direct(arena, spans, holes, accept_ty, guarded)
    {
        return Ok(Some(matched));
    }
    if !holes.is_empty() {
        flush_int_holes(spans, holes);
    }
    let IntSet::Pure(acc_spans) = normalize_dnf(arena, accept_ty)?.int else {
        return Ok(None);
    };
    let cov_spans = if cover_ty == accept_ty {
        acc_spans.clone()
    } else {
        match normalize_dnf(arena, cover_ty)?.int {
            IntSet::Pure(s) => s,
            IntSet::General(_) => return Ok(None),
        }
    };
    let matched_spans = intersect_btree_int_spans(spans, &acc_spans);
    if !matched_spans.is_empty() && !guarded {
        for sp in &cov_spans {
            subtract_btree_int_span(spans, sp);
        }
    }
    let tys: Vec<TypeId> = matched_spans
        .into_iter()
        .map(|sp| arena.int_interval(sp.to_interval()))
        .collect();
    Ok(Some(arena.union(tys)))
}

pub(crate) fn check_fast_float(
    arena: &mut TypeArena,
    kind: FloatKind,
    ranges: &mut BTreeMap<u64, u64>,
    may_nan: &mut bool,
    accept_ty: TypeId,
    cover_ty: TypeId,
    guarded: bool,
) -> Result<Option<TypeId>, TypeRefusal> {
    if !arena.carriers(accept_ty).contains(kind.carrier()) {
        return Ok(Some(arena.never));
    }
    if cover_ty == accept_ty
        && let Some(&TypeNode::Float(fd)) = arena.get(accept_ty)
        && fd.kind() == kind
    {
        let q_ranges: Vec<(u64, u64)> = fd.key_range().into_iter().collect();
        let matched_ranges = intersect_btree_u64_ranges(ranges, &q_ranges);
        let matched_nan = *may_nan && fd.may_nan();
        if matched_ranges.is_empty() && !matched_nan {
            return Ok(Some(arena.never));
        }
        if !guarded {
            for &(lo, hi) in &q_ranges {
                subtract_btree_u64_range(ranges, lo, hi);
            }
            if fd.may_nan() {
                *may_nan = false;
            }
        }
        return Ok(Some(build_float_union(
            arena,
            kind,
            matched_ranges,
            matched_nan,
        )));
    }
    let acc_dnf = normalize_dnf(arena, accept_ty)?;
    let fset = dnf_float_set(&acc_dnf, kind);
    let cov_dnf = if cover_ty == accept_ty {
        None
    } else {
        Some(normalize_dnf(arena, cover_ty)?)
    };
    let cov_fset = cov_dnf.as_ref().map_or(fset, |d| dnf_float_set(d, kind));
    let matched_ranges = intersect_btree_u64_ranges(ranges, &fset.ranges);
    let matched_nan = *may_nan && fset.may_nan;
    if (!matched_ranges.is_empty() || matched_nan) && !guarded {
        for &(lo, hi) in &cov_fset.ranges {
            subtract_btree_u64_range(ranges, lo, hi);
        }
        if cov_fset.may_nan {
            *may_nan = false;
        }
    }
    Ok(Some(build_float_union(
        arena,
        kind,
        matched_ranges,
        matched_nan,
    )))
}

fn build_float_union(
    arena: &mut TypeArena,
    kind: FloatKind,
    matched_ranges: Vec<(u64, u64)>,
    matched_nan: bool,
) -> TypeId {
    let mut parts = Vec::with_capacity(matched_ranges.len() + usize::from(matched_nan));
    for (idx, r) in matched_ranges.into_iter().enumerate() {
        parts.push(arena.float(FloatDomain::from_key_range(
            kind,
            Some(r),
            idx == 0 && matched_nan,
        )));
    }
    if parts.is_empty() && matched_nan {
        parts.push(arena.float(FloatDomain::from_key_range(kind, None, true)));
    }
    arena.union(parts)
}

pub(crate) fn check_fast_records(
    arena: &mut TypeArena,
    disc_field: SymId,
    by_tag: &mut FastHashMap<SymId, TypeId>,
    accept_ty: TypeId,
    cover_ty: TypeId,
    guarded: bool,
) -> Result<Option<TypeId>, TypeRefusal> {
    if !arena.carriers(accept_ty).contains(Carrier::Struct) {
        return Ok(Some(arena.never));
    }
    if accept_ty == arena.any || accept_ty == arena.any_struct {
        let mut items: Vec<(SymId, TypeId)> = by_tag.iter().map(|(&k, &v)| (k, v)).collect();
        items.sort_unstable_by_key(|(k, _)| *k);
        let matched = arena.union(items.into_iter().map(|(_, v)| v));
        if matched != arena.never && !guarded {
            if cover_ty == arena.any || cover_ty == arena.any_struct {
                by_tag.clear();
            } else if cover_ty != arena.never {
                return Ok(None);
            }
        }
        return Ok(Some(matched));
    }
    let Some(tags) = extract_record_disc_tags(arena, accept_ty, disc_field) else {
        return Ok(None);
    };
    let mut matched_parts = Vec::new();
    for tag in tags {
        let Some(&cur) = by_tag.get(&tag) else {
            continue;
        };
        let narrowed = narrow_union_type(arena, cur, accept_ty)?;
        if narrowed != arena.never {
            matched_parts.push(narrowed);
            if !guarded && cover_ty != arena.never {
                let rem = arena.diff(cur, cover_ty);
                let mut engine = EmptyEngine::new(arena);
                if engine.is_empty(rem)? {
                    by_tag.remove(&tag);
                } else {
                    by_tag.insert(tag, rem);
                }
            }
        }
    }
    Ok(Some(arena.union(matched_parts)))
}

pub(crate) fn subtract_flat_union(
    arena: &mut TypeArena,
    rem: TypeId,
    cover: TypeId,
) -> Result<TypeId, TypeRefusal> {
    let Some(TypeNode::Union(arms)) = arena.get(rem).cloned() else {
        return Ok(arena.diff(rem, cover));
    };
    let cover_carriers = arena.carriers(cover);
    let mut pending: Vec<(TypeId, Option<(TypeId, TypeId)>)> = Vec::with_capacity(arms.len());
    for &arm in arms.iter() {
        if !arena.carriers(arm).intersects(cover_carriers) {
            pending.push((arm, None));
        } else {
            let d = arena.diff(arm, cover);
            let inter = intersect_branch_structural(arena, arm, cover);
            pending.push((arm, Some((d, inter))));
        }
    }
    let mut next = Vec::with_capacity(arms.len());
    {
        let mut engine = EmptyEngine::new(arena);
        for (arm, pair) in pending {
            let Some((d, inter)) = pair else {
                next.push(arm);
                continue;
            };
            if engine.is_empty(d)? {
                continue;
            }
            if engine.is_empty(inter)? {
                next.push(arm);
            } else {
                next.push(d);
            }
        }
    }
    Ok(arena.union(next))
}
