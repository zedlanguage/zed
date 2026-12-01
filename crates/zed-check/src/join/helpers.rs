//! Shared validation, absence-atom wrapping, and sound emptiness/subtyping
//! helpers used across binary, n-way, diff, and range-algebra join checkers.

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{
    KeyValidity, TypeArena, TypeId, TypeNode, is_disjoint, is_empty, is_subtype, is_valid_key_type,
};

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
pub(crate) fn wrap_absence(
    arena: &mut TypeArena,
    interner: &mut Interner,
    val_ty: TypeId,
) -> (TypeId, AbsenceTag) {
    let none_atom = arena.atom(interner.intern("none"));
    let stored_has_none = !is_disjoint_sound(arena, val_ty, none_atom);
    if stored_has_none {
        let nf_atom = arena.atom(interner.intern("notFound"));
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
