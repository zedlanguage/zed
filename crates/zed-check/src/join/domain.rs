//! Unified three-region binary join typing and two-bound domain propagation
//! (`design/03-03 §3.5`, `design/04-01 §3.2`).
//!
//! Computes exact `(L', U')` key domains using `zed-types` set-theoretic
//! operations, discharges `#assertEmpty` obligations statically whenever
//! `P_r == never`, rejects statically guaranteed `#assertEmpty` violations
//! (`G_r != never` or `L' ⊄ U'`), applies static region deletion to omit
//! unreachable `#none` arms, preserves stored `#none` vs outer `#notFound`,
//! and propagates [`SeqOrderFact`].

use zed_diag::DiagDoc;
use zed_hash::{ContentAddress, Domain, Hasher};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, is_finite_type};

use crate::join::diag::diag_assert_empty_violated;
use crate::join::helpers::{
    JoinAtomSyms, is_empty_sound, is_subtype_sound, is_trivial_domain, validate_binary_shapes,
    wrap_absence_with_syms,
};
use crate::join::order::propagate_binary_join_order;
use crate::join::policy::{
    AbsenceTag, Join3Kind, Join3Policy, JoinInput, JoinRegion, RegionPolicy, RegionPresence,
    write_policy, write_type_id,
};
use crate::order::SeqOrderFact;
use crate::remap::CollShape;

const JOIN3_PLAN_TAG: &str = "zed.join.binary3.v1";

/// Exact domain-algebra results produced by the unified 3-region join law.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Join3DomainBounds {
    /// Output guaranteed key domain `L'`.
    pub guarantee: TypeId,
    /// Output permitted key domain `U'`.
    pub permission: TypeId,
    /// Output entry value type `V'`.
    pub val_ty: TypeId,
    /// Full result type (`Morphism(L', U', V', finite)` or `... | #assertEmpty`).
    pub result_ty: TypeId,
    /// Possible keys in `LeftOnly` (`U_a \ L_b`, `never` if asserted empty).
    pub p_left: TypeId,
    /// Possible keys in `Both` (`U_a & U_b`, `never` if asserted empty).
    pub p_both: TypeId,
    /// Possible keys in `RightOnly` (`U_b \ L_a`, `never` if asserted empty).
    pub p_right: TypeId,
    /// Guaranteed keys in `LeftOnly` (`L_a \ U_b`).
    pub g_left: TypeId,
    /// Guaranteed keys in `Both` (`L_a & L_b`).
    pub g_both: TypeId,
    /// Guaranteed keys in `RightOnly` (`L_b \ U_a`).
    pub g_right: TypeId,
    /// Static occupancy classification of `LeftOnly`.
    pub left_presence: RegionPresence,
    /// Static occupancy classification of `Both`.
    pub both_presence: RegionPresence,
    /// Static occupancy classification of `RightOnly`.
    pub right_presence: RegionPresence,
    /// `true` iff at least one `#assertEmpty` region could not be discharged statically.
    pub needs_runtime_assert_empty: bool,
    /// `true` iff the output collection domain is statically guaranteed finite.
    pub finite: bool,
    /// Absence atom emitted for the left value slot (if any).
    pub left_absence: AbsenceTag,
    /// Absence atom emitted for the right value slot (if any).
    pub right_absence: AbsenceTag,
}

/// Content-addressed static plan for a checked binary three-region join.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Join3Plan {
    /// Named join kind (one of the 15 meaningful forms or `Degenerate`).
    pub kind: Join3Kind,
    /// Exact region policy triple.
    pub policy: Join3Policy,
    /// Computed two-bound domain algebra and output value/result types.
    pub bounds: Join3DomainBounds,
    /// Propagated output sequence/collection order fact.
    pub output_order: SeqOrderFact,
    /// Framed BLAKE3-256 digest (`Domain::Cert`) of this static plan.
    pub digest: ContentAddress,
}

impl Join3Plan {
    /// Recomputes and verifies [`Self::digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_join3_plan(self.policy, &self.bounds, &self.output_order) == self.digest
    }
}

/// Result of statically checking a binary three-region join.
#[derive(Clone, Debug)]
pub enum Join3CheckOutcome {
    /// Join is statically well-typed and consistent.
    Checked(Join3Plan),
    /// Join failed a static collection, key-compatibility, or `#assertEmpty` obligation.
    Rejected(Box<DiagDoc>),
}

/// Statically checks a binary three-region join `join(left, right, policy)`
/// against `design/03-03 §3.5` and `design/04-01 §3.2`.
#[must_use]
pub fn check_binary_join3(
    arena: &mut TypeArena,
    interner: &mut Interner,
    left: &JoinInput,
    right: &JoinInput,
    policy: Join3Policy,
    call_span: Span,
) -> Join3CheckOutcome {
    let syms = JoinAtomSyms::from_interner(interner);
    check_binary_join3_with_syms(arena, interner, syms, left, right, policy, call_span)
}

#[must_use]
pub(crate) fn check_binary_join3_with_syms(
    arena: &mut TypeArena,
    interner: &Interner,
    syms: JoinAtomSyms,
    left: &JoinInput,
    right: &JoinInput,
    policy: Join3Policy,
    call_span: Span,
) -> Join3CheckOutcome {
    let op_name = "join";
    let (sa, sb) = match validate_binary_shapes(arena, interner, op_name, left, right, call_span) {
        Ok(pair) => pair,
        Err(diag) => return Join3CheckOutcome::Rejected(diag),
    };
    let bounds =
        match compute_join3_bounds(arena, interner, syms, op_name, sa, sb, policy, call_span) {
            Ok(b) => b,
            Err(diag) => return Join3CheckOutcome::Rejected(diag),
        };
    let output_trivial = is_trivial_domain(arena, bounds.permission);
    let keyed_unique = !(sa.is_array && sb.is_array);
    let output_order = propagate_binary_join_order(
        policy,
        &left.order,
        &right.order,
        output_trivial,
        keyed_unique,
    );
    let digest = hash_join3_plan(policy, &bounds, &output_order);
    Join3CheckOutcome::Checked(Join3Plan {
        kind: policy.classify(),
        policy,
        bounds,
        output_order,
        digest,
    })
}

struct EffectiveRegions {
    guarantee: TypeId,
    permission: TypeId,
    p_left: TypeId,
    p_both: TypeId,
    p_right: TypeId,
    g_left: TypeId,
    g_both: TypeId,
    g_right: TypeId,
    needs_runtime_assert_empty: bool,
}

fn compute_effective_regions(
    arena: &mut TypeArena,
    interner: &Interner,
    op_name: &str,
    sa: CollShape,
    sb: CollShape,
    policy: Join3Policy,
    call_span: Span,
) -> Result<EffectiveRegions, Box<DiagDoc>> {
    let raw_p_left = arena.diff(sa.permission, sb.guarantee);
    let raw_p_both = arena.inter([sa.permission, sb.permission]);
    let raw_p_right = arena.diff(sb.permission, sa.guarantee);
    let g_left = arena.diff(sa.guarantee, sb.permission);
    let g_both = arena.inter([sa.guarantee, sb.guarantee]);
    let g_right = arena.diff(sb.guarantee, sa.permission);

    for (pol, region, g) in [
        (policy.left_only, JoinRegion::LeftOnly, g_left),
        (policy.both, JoinRegion::Both, g_both),
        (policy.right_only, JoinRegion::RightOnly, g_right),
    ] {
        check_assert_empty_region(arena, interner, op_name, pol, region, g, call_span)?;
    }

    let (la_eff, ua_eff, lb_eff, ub_eff) = refine_asserted_bounds(arena, sa, sb, policy);
    let p_left = if policy.left_only == RegionPolicy::AssertEmpty {
        arena.never
    } else {
        arena.diff(ua_eff, lb_eff)
    };
    let p_both = if policy.both == RegionPolicy::AssertEmpty {
        arena.never
    } else {
        arena.inter([ua_eff, ub_eff])
    };
    let p_right = if policy.right_only == RegionPolicy::AssertEmpty {
        arena.never
    } else {
        arena.diff(ub_eff, la_eff)
    };
    let (guarantee, permission) =
        combine_region_domains(arena, la_eff, lb_eff, (p_left, p_both, p_right), policy);
    if !is_subtype_sound(arena, guarantee, permission) {
        let excess = arena.diff(guarantee, permission);
        let region = first_asserted_region(policy).unwrap_or(JoinRegion::Both);
        return Err(Box::new(diag_assert_empty_violated(
            arena, interner, op_name, region, excess, call_span,
        )));
    }
    let needs_runtime_assert_empty =
        region_needs_runtime_check(arena, policy.left_only, raw_p_left)
            || region_needs_runtime_check(arena, policy.both, raw_p_both)
            || region_needs_runtime_check(arena, policy.right_only, raw_p_right);
    Ok(EffectiveRegions {
        guarantee,
        permission,
        p_left,
        p_both,
        p_right,
        g_left,
        g_both,
        g_right,
        needs_runtime_assert_empty,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes exact two-bound domain algebra from shapes, policy, and pre-interned join atoms"
)]
fn compute_join3_bounds(
    arena: &mut TypeArena,
    interner: &Interner,
    syms: JoinAtomSyms,
    op_name: &str,
    sa: CollShape,
    sb: CollShape,
    policy: Join3Policy,
    call_span: Span,
) -> Result<Join3DomainBounds, Box<DiagDoc>> {
    let eff = compute_effective_regions(arena, interner, op_name, sa, sb, policy, call_span)?;
    let left_presence = classify_presence(arena, eff.p_left, eff.g_left);
    let both_presence = classify_presence(arena, eff.p_both, eff.g_both);
    let right_presence = classify_presence(arena, eff.p_right, eff.g_right);

    let (val_ty, left_absence, right_absence) = compute_join3_val_type(
        arena,
        syms,
        sa.val,
        sb.val,
        policy,
        (left_presence, both_presence, right_presence),
    );
    let finite = compute_output_finite(arena, sa, sb, policy, eff.permission);
    let morph = arena.bounded_morphism(eff.guarantee, eff.permission, val_ty, finite);
    let result_ty = if eff.needs_runtime_assert_empty {
        let ae_atom = arena.atom(syms.assert_empty);
        arena.union([morph, ae_atom])
    } else {
        morph
    };

    Ok(Join3DomainBounds {
        guarantee: eff.guarantee,
        permission: eff.permission,
        val_ty,
        result_ty,
        p_left: eff.p_left,
        p_both: eff.p_both,
        p_right: eff.p_right,
        g_left: eff.g_left,
        g_both: eff.g_both,
        g_right: eff.g_right,
        left_presence,
        both_presence,
        right_presence,
        needs_runtime_assert_empty: eff.needs_runtime_assert_empty,
        finite,
        left_absence,
        right_absence,
    })
}

fn check_assert_empty_region(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    pol: RegionPolicy,
    region: JoinRegion,
    guaranteed: TypeId,
    call_span: Span,
) -> Result<(), Box<DiagDoc>> {
    if pol == RegionPolicy::AssertEmpty && !is_empty_sound(arena, guaranteed) {
        return Err(Box::new(diag_assert_empty_violated(
            arena, interner, op_name, region, guaranteed, call_span,
        )));
    }
    Ok(())
}

fn refine_asserted_bounds(
    arena: &mut TypeArena,
    sa: CollShape,
    sb: CollShape,
    policy: Join3Policy,
) -> (TypeId, TypeId, TypeId, TypeId) {
    let (mut la, mut ua) = (sa.guarantee, sa.permission);
    let (mut lb, mut ub) = (sb.guarantee, sb.permission);
    if policy.left_only == RegionPolicy::AssertEmpty {
        ua = arena.inter([ua, ub]);
        lb = arena.union([lb, la]);
    }
    if policy.right_only == RegionPolicy::AssertEmpty {
        ub = arena.inter([ua, ub]);
        la = arena.union([la, lb]);
    }
    if policy.both == RegionPolicy::AssertEmpty {
        let next_ua = arena.diff(ua, lb);
        let next_ub = arena.diff(ub, la);
        ua = next_ua;
        ub = next_ub;
    }
    (la, ua, lb, ub)
}

fn combine_region_domains(
    arena: &mut TypeArena,
    la_eff: TypeId,
    lb_eff: TypeId,
    possible: (TypeId, TypeId, TypeId),
    policy: Join3Policy,
) -> (TypeId, TypeId) {
    let (p_left, p_both, p_right) = possible;
    let mut kept = Vec::with_capacity(3);
    let mut dropped = Vec::with_capacity(3);
    for (pol, p) in [
        (policy.left_only, p_left),
        (policy.both, p_both),
        (policy.right_only, p_right),
    ] {
        match pol {
            RegionPolicy::Keep => kept.push(p),
            RegionPolicy::Drop => dropped.push(p),
            RegionPolicy::AssertEmpty => {}
        }
    }
    let permission = arena.union(kept);
    let l_union = arena.union([la_eff, lb_eff]);
    let dropped_union = arena.union(dropped);
    let guarantee = arena.diff(l_union, dropped_union);
    (guarantee, permission)
}

fn compute_join3_val_type(
    arena: &mut TypeArena,
    syms: JoinAtomSyms,
    va: TypeId,
    vb: TypeId,
    policy: Join3Policy,
    presence: (RegionPresence, RegionPresence, RegionPresence),
) -> (TypeId, AbsenceTag, AbsenceTag) {
    let (pl, pb, pr) = presence;
    let left_kept = policy.left_only == RegionPolicy::Keep && pl != RegionPresence::Empty;
    let both_kept = policy.both == RegionPolicy::Keep && pb != RegionPresence::Empty;
    let right_kept = policy.right_only == RegionPolicy::Keep && pr != RegionPresence::Empty;

    if policy.both == RegionPolicy::Keep {
        let (va_slot, left_abs) = if right_kept {
            wrap_absence_with_syms(arena, syms, va)
        } else {
            (va, AbsenceTag::Omitted)
        };
        let (vb_slot, right_abs) = if left_kept {
            wrap_absence_with_syms(arena, syms, vb)
        } else {
            (vb, AbsenceTag::Omitted)
        };
        if !left_kept && !both_kept && !right_kept {
            return (arena.never, AbsenceTag::Omitted, AbsenceTag::Omitted);
        }
        return (arena.tuple([va_slot, vb_slot]), left_abs, right_abs);
    }

    // `both` is Drop or AssertEmpty.
    match (left_kept, right_kept) {
        (true, false) => (va, AbsenceTag::Omitted, AbsenceTag::Omitted),
        (false, true) => (vb, AbsenceTag::Omitted, AbsenceTag::Omitted),
        (false, false) => (arena.never, AbsenceTag::Omitted, AbsenceTag::Omitted),
        (true, true) => {
            if policy.both == RegionPolicy::Drop {
                let l_atom = arena.atom_payload(syms.left, va);
                let r_atom = arena.atom_payload(syms.right, vb);
                (
                    arena.union([l_atom, r_atom]),
                    AbsenceTag::Omitted,
                    AbsenceTag::Omitted,
                )
            } else {
                (
                    arena.union([va, vb]),
                    AbsenceTag::Omitted,
                    AbsenceTag::Omitted,
                )
            }
        }
    }
}

fn compute_output_finite(
    arena: &TypeArena,
    sa: CollShape,
    sb: CollShape,
    policy: Join3Policy,
    permission: TypeId,
) -> bool {
    if is_finite_type(arena, permission) {
        return true;
    }
    let uses_a = policy.left_only == RegionPolicy::Keep || policy.both == RegionPolicy::Keep;
    let uses_b = policy.right_only == RegionPolicy::Keep || policy.both == RegionPolicy::Keep;
    match (uses_a, uses_b) {
        (true, true)
            if policy.left_only != RegionPolicy::Keep
                && policy.right_only != RegionPolicy::Keep =>
        {
            sa.finite || sb.finite
        }
        (true, true) => sa.finite && sb.finite,
        (true, false) => sa.finite,
        (false, true) => sb.finite,
        (false, false) => true,
    }
}

fn classify_presence(arena: &TypeArena, possible: TypeId, guaranteed: TypeId) -> RegionPresence {
    if is_empty_sound(arena, possible) {
        RegionPresence::Empty
    } else if !is_empty_sound(arena, guaranteed) {
        RegionPresence::Guaranteed
    } else {
        RegionPresence::Maybe
    }
}

fn region_needs_runtime_check(arena: &TypeArena, pol: RegionPolicy, raw_possible: TypeId) -> bool {
    pol == RegionPolicy::AssertEmpty && !is_empty_sound(arena, raw_possible)
}

const fn first_asserted_region(policy: Join3Policy) -> Option<JoinRegion> {
    if matches!(policy.left_only, RegionPolicy::AssertEmpty) {
        Some(JoinRegion::LeftOnly)
    } else if matches!(policy.both, RegionPolicy::AssertEmpty) {
        Some(JoinRegion::Both)
    } else if matches!(policy.right_only, RegionPolicy::AssertEmpty) {
        Some(JoinRegion::RightOnly)
    } else {
        None
    }
}

fn hash_join3_plan(
    policy: Join3Policy,
    b: &Join3DomainBounds,
    order: &SeqOrderFact,
) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(JOIN3_PLAN_TAG);
    write_policy(&mut h, policy);
    write_type_id(&mut h, b.guarantee);
    write_type_id(&mut h, b.permission);
    write_type_id(&mut h, b.p_left);
    write_type_id(&mut h, b.p_both);
    write_type_id(&mut h, b.p_right);
    write_type_id(&mut h, b.g_left);
    write_type_id(&mut h, b.g_both);
    write_type_id(&mut h, b.g_right);
    write_type_id(&mut h, b.val_ty);
    write_type_id(&mut h, b.result_ty);
    h.write_u8(b.left_presence.hash_tag());
    h.write_u8(b.both_presence.hash_tag());
    h.write_u8(b.right_presence.hash_tag());
    h.write_u8(u8::from(b.needs_runtime_assert_empty));
    h.write_u8(u8::from(b.finite));
    h.write_u8(b.left_absence.hash_tag());
    h.write_u8(b.right_absence.hash_tag());
    h.write_bytes(order.digest().as_bytes());
    h.finish()
}
