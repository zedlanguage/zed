//! Deterministic monotone widening over `zed-domains` (`Interval::widen`,
//! `FloatInterval::widen`) and finite-height carrier tops backing
//! [`super::wto`] Bourdoncle WTO fixpoints (`R4-02a/rec-scc`).

use zed_types::{
    Carrier, CarrierMask, FloatDomain, TypeArena, TypeId, TypeNode, extract_atoms, is_subtype,
    without_atoms,
};

use crate::ops::extract_int_domain;
use crate::ops_num::extract_float_domain;

/// Monotone widening (`prev <: out && next <: out`) guaranteed to terminate in
/// finite height (`<= 3` widening rounds) without oscillation.
pub(crate) fn widen_type(
    arena: &mut TypeArena,
    prev: TypeId,
    next: TypeId,
    widen_step: usize,
) -> TypeId {
    if prev == arena.never {
        return next;
    }
    if is_subtype(arena, next, prev).unwrap_or(false) {
        return prev;
    }
    if widen_step >= 2 {
        return arena.any;
    }
    let joined_mask = arena.carriers(prev).union(arena.carriers(next));
    if widen_step == 1 {
        return carrier_mask_top(arena, joined_mask);
    }

    let atoms_p = extract_atoms(arena, prev);
    let atoms_n = extract_atoms(arena, next);
    let pure_p = without_atoms(arena, prev);
    let pure_n = without_atoms(arena, next);

    let widened_pure = widen_pure_part(arena, pure_p, pure_n);
    let widened_atoms = widen_atom_part(arena, atoms_p, atoms_n);
    arena.union([widened_pure, widened_atoms])
}

fn widen_pure_part(arena: &mut TypeArena, prev: TypeId, next: TypeId) -> TypeId {
    if prev == arena.never {
        return next;
    }
    if next == arena.never || is_subtype(arena, next, prev).unwrap_or(false) {
        return prev;
    }
    if let (Some(dp), Some(dn)) = (
        extract_int_domain(arena, prev),
        extract_int_domain(arena, next),
    ) {
        return arena.int_interval(dp.interval().widen(dn.interval()));
    }
    if let (Some(fp), Some(fn_)) = (
        extract_float_domain(arena, prev),
        extract_float_domain(arena, next),
    ) && fp.kind() == fn_.kind()
    {
        return arena.float(widen_float_domain(fp, fn_));
    }
    let mask = arena.carriers(prev).union(arena.carriers(next));
    carrier_mask_top(arena, mask)
}

fn widen_float_domain(prev: FloatDomain, next: FloatDomain) -> FloatDomain {
    match (prev, next) {
        (FloatDomain::F16(a), FloatDomain::F16(b)) => FloatDomain::F16(a.widen(b)),
        (FloatDomain::Bf16(a), FloatDomain::Bf16(b)) => FloatDomain::Bf16(a.widen(b)),
        (FloatDomain::F32(a), FloatDomain::F32(b)) => FloatDomain::F32(a.widen(b)),
        (FloatDomain::F64(a), FloatDomain::F64(b)) => FloatDomain::F64(a.widen(b)),
        (a, _) => FloatDomain::top(a.kind()),
    }
}

fn widen_atom_part(arena: &mut TypeArena, prev: TypeId, next: TypeId) -> TypeId {
    if prev == arena.never {
        return next;
    }
    if next == arena.never || is_subtype(arena, next, prev).unwrap_or(false) {
        return prev;
    }
    let mut parts = Vec::new();
    let mut stack = vec![prev, next];
    while let Some(id) = stack.pop() {
        match arena.get(id).cloned() {
            Some(TypeNode::Union(items)) => stack.extend(items.iter().copied()),
            Some(TypeNode::Atom(sym)) => parts.push(arena.atom(sym)),
            Some(TypeNode::AtomPayload { tag, .. }) => parts.push(arena.atom_any_payload(tag)),
            Some(TypeNode::Never) | None => {}
            _ => return arena.any_atom,
        }
    }
    arena.union(parts)
}

fn carrier_mask_top(arena: &mut TypeArena, mask: CarrierMask) -> TypeId {
    if mask.is_empty() {
        return arena.never;
    }
    let mut parts = Vec::new();
    for carrier in mask.iter() {
        let ty = match carrier {
            Carrier::Unit => arena.unit,
            Carrier::Bool => arena.bool_ty,
            Carrier::Int => arena.int_ty,
            Carrier::Rat => arena.rat_ty,
            Carrier::F16 => arena.f16_ty,
            Carrier::Bf16 => arena.bf16_ty,
            Carrier::F32 => arena.f32_ty,
            Carrier::F64 => arena.f64_ty,
            Carrier::Utf8String => arena.str_ty,
            Carrier::Bytes => arena.bytes_ty,
            Carrier::Atom => arena.any_atom,
            Carrier::Struct => arena.any_struct,
            Carrier::Array => arena.array(arena.any),
            Carrier::Set => arena.set(arena.any),
            Carrier::Map => arena.morphism(arena.any, arena.any, true),
            Carrier::Range => arena.range(arena.any),
            Carrier::Tuple | Carrier::Fn => arena.any,
        };
        parts.push(ty);
    }
    arena.union(parts)
}

#[cfg(test)]
mod tests {
    use zed_domains::FloatInterval;
    use zed_intern::SymId;
    use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
    use zed_types::{Carrier, CarrierMask, FloatDomain, TypeArena, is_subtype};

    use super::{carrier_mask_top, widen_float_domain, widen_type};

    #[test]
    fn widen_covers_floats_atoms_steps_and_all_carriers() {
        let mut arena = TypeArena::new();
        let never = arena.never;
        let int_ty = arena.int_ty;
        let str_ty = arena.str_ty;
        let any_atom = arena.any_atom;
        let i0 = arena.int_singleton(Int::from(0i64));
        let i1 = arena.int_singleton(Int::from(1i64));
        assert_eq!(widen_type(&mut arena, never, i0, 0), i0);
        assert_eq!(widen_type(&mut arena, int_ty, i1, 0), int_ty);
        assert_eq!(widen_type(&mut arena, i0, i1, 2), arena.any);

        // Step 1 widens to carrier-mask top over mixed carriers.
        let s1 = widen_type(&mut arena, i0, str_ty, 1);
        assert!(is_subtype(&arena, i0, s1).unwrap_or(false));
        assert!(is_subtype(&arena, str_ty, s1).unwrap_or(false));

        // All 4 float precisions widen monotonically via FloatInterval::widen.
        let f16_a = arena.float(FloatDomain::F16(FloatInterval::singleton(
            CanonF16::from_f32(1.0),
        )));
        let f16_b = arena.float(FloatDomain::F16(FloatInterval::singleton(
            CanonF16::from_f32(2.0),
        )));
        let wf16 = widen_type(&mut arena, f16_a, f16_b, 0);
        assert!(is_subtype(&arena, f16_b, wf16).unwrap_or(false));

        let bf_a = arena.float(FloatDomain::Bf16(FloatInterval::singleton(
            CanonBf16::from_f32(1.0),
        )));
        let bf_b = arena.float(FloatDomain::Bf16(FloatInterval::singleton(
            CanonBf16::from_f32(2.0),
        )));
        let wbf = widen_type(&mut arena, bf_a, bf_b, 0);
        assert!(is_subtype(&arena, bf_b, wbf).unwrap_or(false));

        let f32_a = arena.float(FloatDomain::F32(FloatInterval::singleton(CanonF32::new(
            1.0,
        ))));
        let f32_b = arena.float(FloatDomain::F32(FloatInterval::singleton(CanonF32::new(
            2.0,
        ))));
        let wf32 = widen_type(&mut arena, f32_a, f32_b, 0);
        assert!(is_subtype(&arena, f32_b, wf32).unwrap_or(false));

        let f64_a = arena.float(FloatDomain::F64(FloatInterval::singleton(CanonF64::new(
            1.0,
        ))));
        let f64_b = arena.float(FloatDomain::F64(FloatInterval::singleton(CanonF64::new(
            2.0,
        ))));
        let wf64 = widen_type(&mut arena, f64_a, f64_b, 0);
        assert!(is_subtype(&arena, f64_b, wf64).unwrap_or(false));
        let mixed = widen_float_domain(
            FloatDomain::F32(FloatInterval::singleton(CanonF32::new(1.0))),
            FloatDomain::F64(FloatInterval::singleton(CanonF64::new(2.0))),
        );
        assert_eq!(mixed, FloatDomain::top(zed_types::FloatKind::F32));

        // Pure + atom widening including AnyAtom fallback and pure unchanged.
        let tag = SymId(1);
        let a_tag = arena.atom(tag);
        let a_p = arena.atom_payload(tag, i0);
        let a_p1 = arena.atom_payload(tag, i1);
        let a_n = arena.union([i0, any_atom]);
        let wa = widen_type(&mut arena, a_p, a_n, 0);
        assert!(is_subtype(&arena, a_n, wa).unwrap_or(false));
        let same_atom_grow_pure = arena.union([i0, a_tag]);
        let grow_pure = arena.union([i1, a_tag]);
        let wp = widen_type(&mut arena, same_atom_grow_pure, grow_pure, 0);
        assert!(is_subtype(&arena, grow_pure, wp).unwrap_or(false));
        let grow_atom = arena.union([i0, a_p1]);
        let wg = widen_type(&mut arena, same_atom_grow_pure, grow_atom, 0);
        assert!(is_subtype(&arena, grow_atom, wg).unwrap_or(false));

        // Carrier mask top across empty and every single Carrier variant.
        assert_eq!(
            carrier_mask_top(&mut arena, CarrierMask::EMPTY),
            arena.never
        );
        let all_carriers = [
            Carrier::Unit,
            Carrier::Bool,
            Carrier::Int,
            Carrier::Rat,
            Carrier::F16,
            Carrier::Bf16,
            Carrier::F32,
            Carrier::F64,
            Carrier::Utf8String,
            Carrier::Bytes,
            Carrier::Atom,
            Carrier::Struct,
            Carrier::Array,
            Carrier::Set,
            Carrier::Map,
            Carrier::Range,
            Carrier::Tuple,
            Carrier::Fn,
        ];
        for c in all_carriers {
            let top = carrier_mask_top(&mut arena, CarrierMask::from_carrier(c));
            assert_ne!(top, arena.never);
        }
    }
}
