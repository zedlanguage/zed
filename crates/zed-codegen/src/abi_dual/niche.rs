//! Strictly zero-allocation safe niche classifier, iterative `LayoutWitnessTable`
//! builder, and Sealed Result Row planner (`design/05-01 §3.1`, `design/05-04 §1.5`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_rt::tag;
use zed_zir::{DomainSummary, ZirType};

use super::model::{
    DualNicheContext, DualNicheKind, DualNichePlan, LayoutWitnessTable, MAX_INLINE_NICHE_ATOMS,
    MAX_NICHED_PTR_ATOMS, SealedResultRow, hash_layout_witness,
};

const EMPTY_ATOMS: [u32; MAX_INLINE_NICHE_ATOMS] = [0; MAX_INLINE_NICHE_ATOMS];

const fn make_plan(
    kind: DualNicheKind,
    register_bytes: u8,
    tag_bits_eliminated: bool,
    skips_rc_on_sentinels: bool,
    atoms: ([u32; MAX_INLINE_NICHE_ATOMS], u8),
    singleton_wrapper_tag: u32,
    scalar_word_tag: u64,
) -> DualNichePlan {
    DualNichePlan {
        kind,
        register_bytes,
        tag_bits_eliminated,
        skips_rc_on_sentinels,
        abi_boundary_materializes_word: true,
        inline_atoms: atoms.0,
        inline_atom_len: atoms.1,
        singleton_wrapper_tag,
        scalar_word_tag,
    }
}

const STANDARD_WORD_PLAN: DualNichePlan = make_plan(
    DualNicheKind::StandardWord,
    16,
    false,
    false,
    (EMPTY_ATOMS, 0),
    0,
    tag::UNIT,
);

const fn is_guaranteed_heap_rc(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Rat
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Tuple(_)
            | ZirType::Record(_)
            | ZirType::Array(_)
            | ZirType::Map(_, _)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Function { .. }
    )
}

const fn word_tag_for_type(ty: &ZirType) -> u64 {
    match ty {
        ZirType::Unit | ZirType::State(_) => tag::UNIT,
        ZirType::Bool => tag::BOOL,
        ZirType::Int => tag::INT,
        ZirType::F64 | ZirType::F32 => tag::F64,
        ZirType::Atom(_) => tag::ATOM,
        _ => tag::HEAP_PTR,
    }
}

fn int_domain_fits_bounds(dom: &DomainSummary, min_bound: i64, max_bound: i64) -> bool {
    if dom.is_bottom
        || dom.interval.as_ref().is_some_and(|i| i.is_inverted())
        || dom.congruence.as_ref().is_some_and(|c| !c.is_valid())
        || dom.finite_set.as_ref().is_some_and(Vec::is_empty)
    {
        return false;
    }
    let bound_lo = Int::from(min_bound);
    let bound_hi = Int::from(max_bound);
    if let Some(interval) = &dom.interval
        && let (Some(lo), Some(hi)) = (&interval.lo, &interval.hi)
        && *lo >= bound_lo
        && *hi <= bound_hi
    {
        return true;
    }
    if let Some(cong) = &dom.congruence
        && cong.modulus.is_zero()
        && cong.rem >= bound_lo
        && cong.rem <= bound_hi
    {
        return true;
    }
    dom.finite_set
        .as_ref()
        .is_some_and(|vals| vals.iter().all(|v| *v >= bound_lo && *v <= bound_hi))
}

fn classify_non_union(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: DualNicheContext,
) -> DualNichePlan {
    if ctx.sole_singleton_wrapper && !matches!(ty, ZirType::Unknown | ZirType::Atom(None)) {
        let int_is_mixed = matches!(ty, ZirType::Int)
            && !domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX));
        let register_bytes = if int_is_mixed { 16 } else { 8 };
        let skips_rc = !is_guaranteed_heap_rc(ty) && !int_is_mixed;
        return make_plan(
            DualNicheKind::UnboxedSingleton,
            register_bytes,
            true,
            skips_rc,
            (EMPTY_ATOMS, 0),
            ctx.singleton_wrapper_tag,
            word_tag_for_type(ty),
        );
    }
    match ty {
        ZirType::Unit | ZirType::Bool | ZirType::F64 | ZirType::F32 | ZirType::State(_) => {
            make_plan(
                DualNicheKind::UnboxedScalar,
                8,
                false,
                true,
                (EMPTY_ATOMS, 0),
                0,
                word_tag_for_type(ty),
            )
        }
        ZirType::Atom(Some(sym)) => {
            let mut atoms = EMPTY_ATOMS;
            atoms[0] = sym.0;
            make_plan(
                DualNicheKind::UnboxedScalar,
                8,
                false,
                true,
                (atoms, 1),
                0,
                tag::ATOM,
            )
        }
        ZirType::Int => {
            if domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX)) {
                make_plan(
                    DualNicheKind::UnboxedScalar,
                    8,
                    false,
                    true,
                    (EMPTY_ATOMS, 0),
                    0,
                    tag::INT,
                )
            } else {
                STANDARD_WORD_PLAN
            }
        }
        _ => STANDARD_WORD_PLAN,
    }
}

fn flatten_union_atoms<'a>(
    ty: &'a ZirType,
    root_arms: &'a [ZirType],
) -> Option<(Option<&'a ZirType>, [u32; MAX_INLINE_NICHE_ATOMS], u8)> {
    let mut stack: [&'a ZirType; MAX_INLINE_NICHE_ATOMS] = [ty; MAX_INLINE_NICHE_ATOMS];
    let mut sp = 0usize;
    for arm in root_arms {
        if sp >= MAX_INLINE_NICHE_ATOMS {
            return None;
        }
        stack[sp] = arm;
        sp += 1;
    }
    let mut atoms = EMPTY_ATOMS;
    let mut atom_count = 0usize;
    let mut payload: Option<&'a ZirType> = None;
    while sp > 0 {
        sp -= 1;
        match stack[sp] {
            ZirType::Union(nested) => {
                for sub in nested {
                    if sp >= MAX_INLINE_NICHE_ATOMS {
                        return None;
                    }
                    stack[sp] = sub;
                    sp += 1;
                }
            }
            ZirType::Atom(Some(sym)) => {
                let id = sym.0;
                if !atoms[..atom_count].contains(&id) {
                    if atom_count >= MAX_INLINE_NICHE_ATOMS {
                        return None;
                    }
                    atoms[atom_count] = id;
                    atom_count += 1;
                }
            }
            ZirType::Atom(None) | ZirType::Unknown => return None,
            other => {
                if payload.is_some() {
                    return None;
                }
                payload = Some(other);
            }
        }
    }
    atoms[..atom_count].sort_unstable();
    Some((payload, atoms, atom_count as u8))
}

/// Strictly zero-allocation, fail-closed safe niche classifier (`design/05-01 §3.1`).
///
/// External `@export("c")`, `@foreign`, and generic `Word` boundaries fail closed
/// to [`DualNicheKind::StandardWord`] with `abi_boundary_materializes_word == true`.
#[must_use]
pub fn classify_dual_niche(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: DualNicheContext,
) -> DualNichePlan {
    if !ctx.boundary.allows_internal_niche() {
        return STANDARD_WORD_PLAN;
    }
    let ZirType::Union(root_arms) = ty else {
        return classify_non_union(ty, domain, ctx);
    };
    if root_arms.is_empty() {
        return STANDARD_WORD_PLAN;
    }
    let Some((payload, atoms, atom_count)) = flatten_union_atoms(ty, root_arms) else {
        return STANDARD_WORD_PLAN;
    };
    match (payload, atom_count) {
        (None, k) if k >= 1 => make_plan(
            DualNicheKind::UnboxedScalar,
            8,
            false,
            true,
            (atoms, k),
            0,
            tag::ATOM,
        ),
        (Some(p), 0) => classify_non_union(p, domain, ctx),
        (Some(ZirType::Int), k) if k >= 1 => {
            if domain.is_some_and(|d| int_domain_fits_bounds(d, 0, i64::MAX)) {
                make_plan(
                    DualNicheKind::NichedI64 {
                        bare_atom_count: u32::from(k),
                    },
                    8,
                    true,
                    true,
                    (atoms, k),
                    0,
                    tag::INT,
                )
            } else {
                STANDARD_WORD_PLAN
            }
        }
        (Some(p), k) if is_guaranteed_heap_rc(p) && (1..=MAX_NICHED_PTR_ATOMS).contains(&k) => {
            make_plan(
                DualNicheKind::NichedPtr { bare_atom_count: k },
                8,
                true,
                true,
                (atoms, k),
                0,
                tag::HEAP_PTR,
            )
        }
        (Some(ZirType::F64), 1) if ctx.non_nan_proved => make_plan(
            DualNicheKind::NichedF64,
            8,
            true,
            true,
            (atoms, 1),
            0,
            tag::F64,
        ),
        _ => STANDARD_WORD_PLAN,
    }
}

/// Seals a positive-position return union into a site-local [`SealedResultRow`]
/// (`design/05-04 §1.5(3)`), eliminating layout witness-table overhead.
#[must_use]
pub fn seal_result_row(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: DualNicheContext,
) -> SealedResultRow {
    let niche_plan = classify_dual_niche(ty, domain, ctx);
    let is_sealed = match ty {
        ZirType::Union(arms) => !arms.is_empty() && flatten_union_atoms(ty, arms).is_some(),
        _ => !matches!(ty, ZirType::Unknown | ZirType::Atom(None)),
    };
    SealedResultRow {
        niche_plan,
        is_sealed_monomorphic: is_sealed,
        requires_witness_table: false,
    }
}

/// Computes the canonical One-Representation-Per-Type [`LayoutWitnessTable`]
/// iteratively (zero recursion) from `(ty, domain)`.
#[must_use]
pub fn compute_layout_witness(ty: &ZirType, domain: Option<&DomainSummary>) -> LayoutWitnessTable {
    let repr = ty.value_repr(domain);
    let (size, align) = match ty {
        ZirType::Unit | ZirType::State(_) => (0u32, 1u32),
        ZirType::Bool => (1u32, 1u32),
        ZirType::F32 => (4u32, 4u32),
        ZirType::F64 | ZirType::Atom(Some(_)) => (8u32, 8u32),
        ZirType::Int => {
            if domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX)) {
                (8, 8)
            } else {
                (16, 8)
            }
        }
        ZirType::Rat
        | ZirType::Str
        | ZirType::Bytes
        | ZirType::Tuple(_)
        | ZirType::Record(_)
        | ZirType::Array(_)
        | ZirType::Map(_, _)
        | ZirType::Set(_)
        | ZirType::Range(_)
        | ZirType::Function { .. } => (8, 8),
        ZirType::Unknown | ZirType::Atom(None) | ZirType::Union(_) => (16, 8),
    };

    let needs_rc = repr.needs_rc();
    let ownership_slots = u32::from(needs_rc);
    let has_fn = type_contains_function(ty);
    let mut w = LayoutWitnessTable {
        size,
        align,
        ownership_slots,
        needs_drop: needs_rc,
        needs_dup: needs_rc,
        has_eq: !has_fn && !matches!(ty, ZirType::State(_)),
        has_cmp: !has_fn && !matches!(ty, ZirType::State(_) | ZirType::Unknown),
        pass_by_address: size > 0,
        layout_digest: [0u8; 32],
    };
    w.layout_digest = hash_layout_witness(&w);
    w
}

fn type_contains_function(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Function { .. } => return true,
            ZirType::Array(i) | ZirType::Set(i) | ZirType::Range(i) => stack.push(i),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(es) | ZirType::Union(es) => stack.extend(es.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}
