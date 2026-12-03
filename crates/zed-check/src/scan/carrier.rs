//! Carrier classification, `ScanFSM` finite state-space cardinality counting,
//! and pure bare-atom state-set recognition (`R3-02b2`).

use zed_domains::Bound;
use zed_intern::SymId;
use zed_num::Int;
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode, is_subtype};
use zed_zir::{MAX_FSM_STATES, ScanDirection, ScanScalarCarrier};

/// Maps a pure semantic [`TypeId`] to its ZIR [`ScanScalarCarrier`], if scalar/collection.
#[must_use]
pub fn scalar_carrier_of_type(arena: &TypeArena, ty: TypeId) -> Option<ScanScalarCarrier> {
    let mut stack = vec![ty];
    let mut found: Option<ScanScalarCarrier> = None;
    while let Some(cur) = stack.pop() {
        let c = match arena.get(cur) {
            Some(TypeNode::Int(_)) => ScanScalarCarrier::Int,
            Some(TypeNode::Rat) => ScanScalarCarrier::Rat,
            Some(TypeNode::Bool | TypeNode::BoolLit(_)) => ScanScalarCarrier::Bool,
            Some(TypeNode::Float(FloatDomain::F64(_))) => ScanScalarCarrier::F64,
            Some(TypeNode::Float(FloatDomain::F32(_))) => ScanScalarCarrier::F32,
            Some(TypeNode::Utf8String) => ScanScalarCarrier::Str,
            Some(TypeNode::Bytes) => ScanScalarCarrier::Bytes,
            Some(TypeNode::Array { .. }) => ScanScalarCarrier::Array,
            Some(TypeNode::Union(members)) if !members.is_empty() => {
                stack.extend(members.iter().copied());
                continue;
            }
            _ => return None,
        };
        match found {
            None => found = Some(c),
            Some(prev) if prev == c => {}
            Some(_) => return None,
        }
    }
    found
}

/// Computes the exact finite state-space cardinality `|S|` for `ScanFSM` lifting
/// (`1 <= |S| <= MAX_FSM_STATES = 64`), returning `None` if infinite, open,
/// empty, or larger than `MAX_FSM_STATES`. 100% iterative.
#[must_use]
pub fn finite_state_cardinality(arena: &TypeArena, root: TypeId) -> Option<u32> {
    enum Step {
        Visit(TypeId),
        Sum(usize),
        Prod(usize),
    }
    let mut work = vec![Step::Visit(root)];
    let mut counts: Vec<u32> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Sum(n) => {
                let start = counts.len().saturating_sub(n);
                let total = counts.drain(start..).fold(0u32, u32::saturating_add);
                if total > MAX_FSM_STATES {
                    return None;
                }
                counts.push(total);
            }
            Step::Prod(n) => {
                let start = counts.len().saturating_sub(n);
                let prod = counts.drain(start..).fold(1u32, u32::saturating_mul);
                if prod > MAX_FSM_STATES {
                    return None;
                }
                counts.push(prod);
            }
            Step::Visit(tid) => match arena.get(tid) {
                Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => counts.push(1),
                Some(TypeNode::Bool) => counts.push(2),
                Some(TypeNode::Int(dom)) => counts.push(int_domain_cardinality(dom)?),
                Some(TypeNode::Union(members)) if !members.is_empty() => {
                    work.push(Step::Sum(members.len()));
                    for &m in members.iter().rev() {
                        work.push(Step::Visit(m));
                    }
                }
                Some(TypeNode::Tuple(elems)) if !elems.is_empty() => {
                    work.push(Step::Prod(elems.len()));
                    for &e in elems.iter().rev() {
                        work.push(Step::Visit(e));
                    }
                }
                Some(TypeNode::Record(rec)) if !rec.open && !rec.fields.is_empty() => {
                    work.push(Step::Prod(rec.fields.len()));
                    for f in rec.fields.iter().rev() {
                        work.push(Step::Visit(f.ty));
                    }
                }
                _ => return None,
            },
        }
    }
    let total = counts.pop()?;
    (1..=MAX_FSM_STATES).contains(&total).then_some(total)
}

fn int_domain_cardinality(dom: &zed_domains::IntDomain) -> Option<u32> {
    if let Some(fs) = dom.finite_set() {
        let len = fs.len();
        return (1..=MAX_FSM_STATES as usize)
            .contains(&len)
            .then_some(len as u32);
    }
    let iv = dom.interval();
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) = (iv.lo(), iv.hi()) else {
        return None;
    };
    let span = hi.sub(lo).add(&Int::one());
    if span > Int::from(MAX_FSM_STATES) {
        return None;
    }
    let mut n = 0u32;
    let mut cur = lo.clone();
    while cur <= *hi {
        if dom.contains(&cur) {
            n += 1;
        }
        cur = cur.add(&Int::one());
    }
    (1..=MAX_FSM_STATES).contains(&n).then_some(n)
}

/// Returns `true` iff `root` is a closed finite union of bare atoms (`#a` or
/// `#a | #b`) with no payload atoms, no `#_`, and no non-atom carriers.
#[must_use]
pub(crate) fn is_pure_bare_atom_set(arena: &TypeArena, root: TypeId) -> bool {
    let mut stack = vec![root];
    let mut count = 0u32;
    while let Some(tid) = stack.pop() {
        match arena.get(tid) {
            Some(TypeNode::Atom(_)) => {
                count += 1;
                if count > MAX_FSM_STATES {
                    return false;
                }
            }
            Some(TypeNode::Union(members)) if !members.is_empty() => {
                stack.extend(members.iter().copied());
            }
            _ => return false,
        }
    }
    count >= 1
}

pub(crate) fn is_int_singleton(dom: &zed_domains::IntDomain) -> bool {
    if let Some(fs) = dom.finite_set() {
        return fs.len() == 1;
    }
    let iv = dom.interval();
    matches!(
        (iv.lo(), iv.hi()),
        (Some(Bound::Finite(a)), Some(Bound::Finite(b))) if a == b
    )
}

pub(crate) fn allowed_fsm_atoms_of_acc(arena: &mut TypeArena, acc_ty: TypeId) -> Option<TypeId> {
    if is_pure_bare_atom_set(arena, acc_ty) {
        return Some(acc_ty);
    }
    let mut parts: Vec<TypeId> = Vec::new();
    match arena.get(acc_ty).cloned() {
        Some(TypeNode::Tuple(elems)) => {
            for e in elems {
                if is_pure_bare_atom_set(arena, e) {
                    parts.push(e);
                }
            }
        }
        Some(TypeNode::Record(rec)) => {
            for f in rec.fields {
                if is_pure_bare_atom_set(arena, f.ty) {
                    parts.push(f.ty);
                }
            }
        }
        _ => {}
    }
    (!parts.is_empty()).then(|| arena.union(parts))
}

pub(crate) fn widen_scan_acc_type(
    arena: &mut TypeArena,
    root: TypeId,
    widen_all_ints: bool,
) -> TypeId {
    enum Step {
        Visit(TypeId),
        Array,
        Union(usize),
        Tuple(usize),
        Record(Vec<SymId>, bool),
    }
    let mut work = vec![Step::Visit(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Array => {
                let elem = vals.pop().unwrap_or(arena.never);
                vals.push(arena.array(elem));
            }
            Step::Union(n) => {
                let start = vals.len().saturating_sub(n);
                let members: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.union(members));
            }
            Step::Tuple(n) => {
                let start = vals.len().saturating_sub(n);
                let elems: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.tuple(elems));
            }
            Step::Record(names, open) => {
                let start = vals.len().saturating_sub(names.len());
                let fvals: Vec<TypeId> = vals.drain(start..).collect();
                let pairs = names.into_iter().zip(fvals);
                vals.push(if open {
                    arena.record(pairs)
                } else {
                    arena.closed_record(pairs)
                });
            }
            Step::Visit(tid) => match arena.get(tid).cloned() {
                Some(TypeNode::Int(dom)) if widen_all_ints || is_int_singleton(&dom) => {
                    vals.push(arena.int_ty);
                }
                Some(TypeNode::BoolLit(_)) => vals.push(arena.bool_ty),
                Some(TypeNode::Float(FloatDomain::F64(_))) => vals.push(arena.f64_ty),
                Some(TypeNode::Float(FloatDomain::F32(_))) => vals.push(arena.f32_ty),
                Some(TypeNode::Array { elem, .. }) => {
                    work.push(Step::Array);
                    work.push(Step::Visit(elem));
                }
                Some(TypeNode::Union(members))
                    if !members.is_empty() && !is_pure_bare_atom_set(arena, tid) =>
                {
                    work.push(Step::Union(members.len()));
                    for &m in members.iter().rev() {
                        work.push(Step::Visit(m));
                    }
                }
                Some(TypeNode::Tuple(elems)) => {
                    work.push(Step::Tuple(elems.len()));
                    for &e in elems.iter().rev() {
                        work.push(Step::Visit(e));
                    }
                }
                Some(TypeNode::Record(rec)) => {
                    let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
                    work.push(Step::Record(names, rec.open));
                    for f in rec.fields.iter().rev() {
                        work.push(Step::Visit(f.ty));
                    }
                }
                _ => vals.push(tid),
            },
        }
    }
    vals.pop().unwrap_or(root)
}

pub(crate) fn choose_plan_acc_type(
    arena: &mut TypeArena,
    raw_seed_ty: TypeId,
    pure_step_ret: TypeId,
    widened_seed: TypeId,
) -> TypeId {
    if pure_step_ret != arena.never && pure_step_ret != arena.any {
        if matches!(arena.get(raw_seed_ty), Some(TypeNode::Atom(_)))
            && matches!(
                arena.get(pure_step_ret),
                Some(TypeNode::Atom(_) | TypeNode::Union(_))
            )
        {
            return arena.union([raw_seed_ty, pure_step_ret]);
        }
        if matches!(arena.get(raw_seed_ty), Some(TypeNode::Int(dom)) if !is_int_singleton(dom))
            && is_subtype(arena, pure_step_ret, raw_seed_ty).unwrap_or(false)
        {
            return raw_seed_ty;
        }
        if matches!(
            arena.get(pure_step_ret),
            Some(TypeNode::Tuple(_) | TypeNode::Record(_))
        ) {
            return widened_seed;
        }
        return widen_scan_acc_type(arena, pure_step_ret, false);
    }
    widened_seed
}

pub(crate) fn compute_output_elem_type(
    arena: &mut TypeArena,
    dir: ScanDirection,
    raw_seed_ty: TypeId,
    pure_step_ret: TypeId,
) -> TypeId {
    if pure_step_ret == arena.never {
        return raw_seed_ty;
    }
    match dir {
        ScanDirection::Inclusive => pure_step_ret,
        ScanDirection::Exclusive => arena.union([raw_seed_ty, pure_step_ret]),
    }
}
