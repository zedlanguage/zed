//! Shared validation, absence-atom wrapping, and sound emptiness/subtyping
//! helpers used across binary, n-way, diff, and range-algebra join checkers.

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{
    KeyValidity, TypeArena, TypeId, TypeNode, is_disjoint, is_empty, is_subtype, is_valid_key_type,
};

/// Pre-interned atom symbols required by static join and diff checkers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct JoinAtomSyms {
    pub(crate) assert_empty: SymId,
    pub(crate) none: SymId,
    pub(crate) not_found: SymId,
    pub(crate) left: SymId,
    pub(crate) right: SymId,
    pub(crate) removed: SymId,
    pub(crate) changed: SymId,
    pub(crate) added: SymId,
}

impl JoinAtomSyms {
    #[must_use]
    pub(crate) fn from_interner(interner: &mut Interner) -> Self {
        Self {
            assert_empty: interner.intern("assertEmpty"),
            none: interner.intern("none"),
            not_found: interner.intern("notFound"),
            left: interner.intern("left"),
            right: interner.intern("right"),
            removed: interner.intern("removed"),
            changed: interner.intern("changed"),
            added: interner.intern("added"),
        }
    }
}

use crate::join::diag::{diag_incompatible_keys, diag_invalid_key, diag_non_collection};
use crate::join::policy::{AbsenceTag, JoinInput};
use crate::remap::{CollShape, extract_collection_shape};

/// Validates that both operands are joinable collections with valid, carrier-compatible keys.
pub(crate) fn validate_binary_shapes(
    arena: &mut TypeArena,
    interner: &Interner,
    op_name: &str,
    left: &JoinInput,
    right: &JoinInput,
    call_span: Span,
) -> Result<(CollShape, CollShape), Box<DiagDoc>> {
    let sa = extract_collection_shape(arena, left.ty).ok_or_else(|| {
        Box::new(diag_non_collection(
            arena, interner, op_name, left.ty, left.span,
        ))
    })?;
    let sb = extract_collection_shape(arena, right.ty).ok_or_else(|| {
        Box::new(diag_non_collection(
            arena, interner, op_name, right.ty, right.span,
        ))
    })?;
    check_key_validity(arena, interner, op_name, sa.permission, left.span)?;
    check_key_validity(arena, interner, op_name, sb.permission, right.span)?;
    check_key_carrier_compat(
        arena,
        interner,
        op_name,
        (sa.permission, left.span),
        (sb.permission, right.span),
        call_span,
    )?;
    Ok((sa, sb))
}

pub(crate) fn check_key_validity(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    key_ty: TypeId,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let validity = is_valid_key_type(arena, key_ty);
    if validity != KeyValidity::Valid {
        return Err(Box::new(diag_invalid_key(
            arena, interner, op_name, key_ty, validity, span,
        )));
    }
    Ok(())
}

pub(crate) fn check_key_carrier_compat(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    left: (TypeId, Span),
    right: (TypeId, Span),
    call_span: Span,
) -> Result<(), Box<DiagDoc>> {
    let (ka, kb) = (left.0, right.0);
    if ka == arena.never || kb == arena.never {
        return Ok(());
    }
    if !arena.carriers(ka).intersects(arena.carriers(kb)) {
        return Err(Box::new(diag_incompatible_keys(
            arena, interner, op_name, left, right, call_span,
        )));
    }
    Ok(())
}

/// Wraps `val_ty` with `#none` (or `#notFound` if `val_ty` already inhabits `#none`).
pub(crate) fn wrap_absence_with_syms(
    arena: &mut TypeArena,
    syms: JoinAtomSyms,
    val_ty: TypeId,
) -> (TypeId, AbsenceTag) {
    let none_atom = arena.atom(syms.none);
    let stored_has_none = !is_disjoint_sound(arena, val_ty, none_atom);
    if stored_has_none {
        let nf_atom = arena.atom(syms.not_found);
        (arena.union([val_ty, nf_atom]), AbsenceTag::NotFoundAtom)
    } else {
        (arena.union([val_ty, none_atom]), AbsenceTag::NoneAtom)
    }
}

pub(crate) fn is_empty_sound(arena: &TypeArena, ty: TypeId) -> bool {
    is_empty(arena, ty).unwrap_or(false)
}

pub(crate) fn is_subtype_sound(arena: &TypeArena, sub: TypeId, sup: TypeId) -> bool {
    is_subtype(arena, sub, sup).unwrap_or(false)
}

pub(crate) fn is_disjoint_sound(arena: &TypeArena, a: TypeId, b: TypeId) -> bool {
    is_disjoint(arena, a, b).unwrap_or(false)
}

pub(crate) fn is_trivial_domain(arena: &TypeArena, ty: TypeId) -> bool {
    if is_empty_sound(arena, ty) {
        return true;
    }
    match arena.get(ty) {
        Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => true,
        Some(TypeNode::Int(dom)) => dom.interval().as_singleton().is_some(),
        _ => false,
    }
}

pub(crate) fn hash_nway_plan(p: &crate::join::nway::NWayJoinPlan) -> zed_hash::ContentAddress {
    use crate::join::policy::write_type_id;
    let mut h = zed_hash::Hasher::new(zed_hash::Domain::Cert);
    h.write_str("zed.join.nway.v1");
    h.write_u8(p.kind.hash_tag());
    h.write_u8(p.shape.hash_tag());
    write_type_id(&mut h, p.guarantee);
    write_type_id(&mut h, p.permission);
    write_type_id(&mut h, p.val_ty);
    write_type_id(&mut h, p.result_ty);
    h.write_u64(p.slot_absences.len() as u64);
    for tag in &p.slot_absences {
        h.write_u8(tag.hash_tag());
    }
    h.write_u8(u8::from(p.needs_runtime_assert_empty));
    h.write_u8(u8::from(p.finite));
    h.write_bytes(p.output_order.digest().as_bytes());
    h.finish()
}

pub(crate) fn hash_diff_plan(p: &crate::join::nway::DiffPlan) -> zed_hash::ContentAddress {
    use crate::join::policy::write_type_id;
    let mut h = zed_hash::Hasher::new(zed_hash::Domain::Cert);
    h.write_str("zed.join.diff.v1");
    h.write_u8(p.mode.hash_tag());
    write_type_id(&mut h, p.guarantee);
    write_type_id(&mut h, p.permission);
    write_type_id(&mut h, p.val_ty);
    write_type_id(&mut h, p.result_ty);
    h.write_u8(u8::from(p.may_have_removed));
    h.write_u8(u8::from(p.may_have_changed));
    h.write_u8(u8::from(p.may_have_added));
    h.write_u8(u8::from(p.finite));
    h.write_bytes(p.output_order.digest().as_bytes());
    h.finish()
}

pub(crate) fn symmetric_diff_val_ty(
    arena: &mut TypeArena,
    syms: JoinAtomSyms,
    sa_val: TypeId,
    sb_val: TypeId,
    may_have_removed: bool,
    may_have_changed: bool,
    may_have_added: bool,
) -> TypeId {
    let mut variants = Vec::with_capacity(3);
    if may_have_removed {
        variants.push(arena.atom_payload(syms.removed, sa_val));
    }
    if may_have_changed {
        let pair = arena.tuple([sa_val, sb_val]);
        variants.push(arena.atom_payload(syms.changed, pair));
    }
    if may_have_added {
        variants.push(arena.atom_payload(syms.added, sb_val));
    }
    arena.union(variants)
}
