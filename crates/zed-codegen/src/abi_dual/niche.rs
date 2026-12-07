//! Fail-closed safe niche classifier (delegating to [`zed_zir::classify_canonical_niche`]),
//! iterative `LayoutWitnessTable` builder, and Sealed Result Row planner
//! (`design/05-01 §3.1`, `design/05-04 §1.5`).

#![forbid(unsafe_code)]

use zed_rt::tag;
use zed_zir::{
    CanonicalNicheContext, CanonicalNicheKind, CanonicalScalarKind, DomainSummary, ZirType,
    classify_canonical_niche, int_domain_fits_bounds, is_sealed_monomorphic_niche_type,
};

use super::model::{
    DualNicheContext, DualNicheKind, DualNichePlan, LayoutWitnessTable, MAX_INLINE_NICHE_ATOMS,
    SealedResultRow, hash_layout_witness,
};

const EMPTY_ATOMS: [u32; MAX_INLINE_NICHE_ATOMS] = [0; MAX_INLINE_NICHE_ATOMS];

const STANDARD_WORD_PLAN: DualNichePlan = DualNichePlan {
    kind: DualNicheKind::StandardWord,
    register_bytes: 16,
    tag_bits_eliminated: false,
    skips_rc_on_sentinels: false,
    abi_boundary_materializes_word: true,
    inline_atoms: EMPTY_ATOMS,
    inline_atom_len: 0,
    singleton_wrapper_tag: 0,
    scalar_word_tag: tag::UNIT,
    scalar_is_f32: false,
};

const fn from_canonical_kind(kind: CanonicalNicheKind) -> DualNicheKind {
    match kind {
        CanonicalNicheKind::NichedI64 { bare_atom_count } => {
            DualNicheKind::NichedI64 { bare_atom_count }
        }
        CanonicalNicheKind::NichedPtr { bare_atom_count } => {
            DualNicheKind::NichedPtr { bare_atom_count }
        }
        CanonicalNicheKind::NichedF64 => DualNicheKind::NichedF64,
        CanonicalNicheKind::UnboxedSingleton => DualNicheKind::UnboxedSingleton,
        CanonicalNicheKind::UnboxedScalar => DualNicheKind::UnboxedScalar,
        CanonicalNicheKind::StandardWord => DualNicheKind::StandardWord,
    }
}

const fn word_tag_for_scalar_kind(kind: CanonicalScalarKind) -> u64 {
    match kind {
        CanonicalScalarKind::Unit => tag::UNIT,
        CanonicalScalarKind::Bool => tag::BOOL,
        CanonicalScalarKind::Int => tag::INT,
        CanonicalScalarKind::F64 | CanonicalScalarKind::F32 => tag::F64,
        CanonicalScalarKind::Atom => tag::ATOM,
        CanonicalScalarKind::HeapPtr => tag::HEAP_PTR,
    }
}

/// Fail-closed safe niche classifier (`design/05-01 §3.1`), delegating directly
/// to [`zed_zir::classify_canonical_niche`] for canonical cross-crate parity
/// with `zed-opt`.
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
    let canonical = classify_canonical_niche(
        ty,
        domain,
        CanonicalNicheContext {
            non_nan_proved: ctx.non_nan_proved,
            sole_singleton_wrapper: ctx.sole_singleton_wrapper,
            singleton_wrapper_tag: ctx.singleton_wrapper_tag,
        },
    );
    DualNichePlan {
        kind: from_canonical_kind(canonical.kind),
        register_bytes: canonical.register_bytes,
        tag_bits_eliminated: canonical.tag_bits_eliminated,
        skips_rc_on_sentinels: canonical.skips_rc_on_sentinels,
        abi_boundary_materializes_word: canonical.abi_boundary_materializes_word,
        inline_atoms: canonical.inline_atoms,
        inline_atom_len: canonical.inline_atom_len,
        singleton_wrapper_tag: canonical.singleton_wrapper_tag,
        scalar_word_tag: word_tag_for_scalar_kind(canonical.scalar_kind),
        scalar_is_f32: canonical.scalar_kind == CanonicalScalarKind::F32,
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
    let is_sealed = is_sealed_monomorphic_niche_type(ty);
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
