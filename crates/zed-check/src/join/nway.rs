//! Static typing for n-way relational joins (`Inner`, `Zip`, `LeftOuter`,
//! `FullOuter`, `DisjointUnion`, flat chains vs parenthesized tuples) and
//! structural `diff` (`Symmetric`, `LeftOnly`, `RightOnly`, `AddedOrChanged`).

use zed_diag::DiagDoc;
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, is_finite_type};

use crate::join::diag::{diag_assert_empty_violated, diag_non_collection, diag_nway_too_few};
use crate::join::helpers::{
    JoinAtomSyms, check_key_carrier_compat, check_key_validity, hash_diff_plan, hash_nway_plan,
    is_empty_sound, is_subtype_sound, is_trivial_domain, symmetric_diff_val_ty,
    validate_binary_shapes, wrap_absence_with_syms,
};
use crate::join::order::{propagate_diff_order, propagate_nway_join_order};
use crate::join::policy::{
    AbsenceTag, DiffMode, JoinInput, JoinRegion, NWayJoinKind, NWayJoinShape,
};
use crate::order::SeqOrderFact;
use crate::remap::{CollShape, extract_collection_shape};

/// Content-addressed static plan for an n-way relational join over `k >= 2` inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NWayJoinPlan {
    /// N-way join semantics.
    pub kind: NWayJoinKind,
    /// Flat vs nested tuple layout (`design/03-03 §3.5`).
    pub shape: NWayJoinShape,
    /// Output guaranteed key domain `L'`.
    pub guarantee: TypeId,
    /// Output permitted key domain `U'`.
    pub permission: TypeId,
    /// Output entry value type `V'`.
    pub val_ty: TypeId,
    /// Full result type (including `| #assertEmpty` when needed).
    pub result_ty: TypeId,
    /// Per-input absence tags (`Omitted` when statically guaranteed covered).
    pub slot_absences: Vec<AbsenceTag>,
    /// `true` iff `#assertEmpty` requires a runtime check.
    pub needs_runtime_assert_empty: bool,
    /// `true` iff output domain is statically finite.
    pub finite: bool,
    /// Propagated output order fact.
    pub output_order: SeqOrderFact,
    /// Framed BLAKE3-256 digest (`Domain::Cert`).
    pub digest: ContentAddress,
}

impl NWayJoinPlan {
    /// Recomputes and verifies [`Self::digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_nway_plan(self) == self.digest
    }
}

/// Outcome of statically checking an n-way relational join.
#[derive(Clone, Debug)]
pub enum NWayCheckOutcome {
    /// Well-typed n-way join plan.
    Checked(NWayJoinPlan),
    /// Rejected with structured diagnostic.
    Rejected(Box<DiagDoc>),
}

/// Statically checks an n-way join over `inputs` (`len >= 2`).
#[must_use]
pub fn check_nway_join(
    arena: &mut TypeArena,
    interner: &mut Interner,
    inputs: &[JoinInput],
    kind: NWayJoinKind,
    shape: NWayJoinShape,
    call_span: Span,
) -> NWayCheckOutcome {
    let syms = JoinAtomSyms::from_interner(interner);
    check_nway_join_with_syms(arena, interner, syms, inputs, kind, shape, call_span)
}

#[must_use]
pub(crate) fn check_nway_join_with_syms(
    arena: &mut TypeArena,
    interner: &Interner,
    syms: JoinAtomSyms,
    inputs: &[JoinInput],
    kind: NWayJoinKind,
    shape: NWayJoinShape,
    call_span: Span,
) -> NWayCheckOutcome {
    if inputs.len() < 2 {
        return NWayCheckOutcome::Rejected(Box::new(diag_nway_too_few(inputs.len(), call_span)));
    }
    let shapes = match validate_nway_shapes(arena, interner, inputs, call_span) {
        Ok(s) => s,
        Err(diag) => return NWayCheckOutcome::Rejected(diag),
    };
    let (guarantee, permission, needs_ae) =
        match compute_nway_domains(arena, interner, &shapes, kind, call_span) {
            Ok(res) => res,
            Err(diag) => return NWayCheckOutcome::Rejected(diag),
        };
    let (val_ty, slot_absences) =
        compute_nway_val_type(arena, syms, &shapes, kind, shape, permission);
    let finite = compute_nway_finite(arena, &shapes, kind, permission);
    let morph = arena.bounded_morphism(guarantee, permission, val_ty, finite);
    let result_ty = if needs_ae {
        let ae_atom = arena.atom(syms.assert_empty);
        arena.union([morph, ae_atom])
    } else {
        morph
    };
    let orders: Vec<SeqOrderFact> = inputs.iter().map(|i| i.order.clone()).collect();
    let output_trivial = is_trivial_domain(arena, permission);
    let keyed_unique = !shapes.iter().all(|s| s.is_array);
    let output_order = propagate_nway_join_order(kind, &orders, output_trivial, keyed_unique);
    let mut plan = NWayJoinPlan {
        kind,
        shape,
        guarantee,
        permission,
        val_ty,
        result_ty,
        slot_absences,
        needs_runtime_assert_empty: needs_ae,
        finite,
        output_order,
        digest: ContentAddress::ZERO,
    };
    plan.digest = hash_nway_plan(&plan);
    NWayCheckOutcome::Checked(plan)
}

fn validate_nway_shapes(
    arena: &mut TypeArena,
    interner: &Interner,
    inputs: &[JoinInput],
    call_span: Span,
) -> Result<Vec<CollShape>, Box<DiagDoc>> {
    let op_name = "nwayJoin";
    let mut shapes = Vec::with_capacity(inputs.len());
    for input in inputs {
        let shape = extract_collection_shape(arena, input.ty).ok_or_else(|| {
            Box::new(diag_non_collection(
                arena, interner, op_name, input.ty, input.span,
            ))
        })?;
        check_key_validity(arena, interner, op_name, shape.permission, input.span)?;
        shapes.push(shape);
    }
    // Check carrier compatibility between every pair with non-empty permission.
    for i in 0..shapes.len() {
        for j in (i + 1)..shapes.len() {
            check_key_carrier_compat(
                arena,
                interner,
                op_name,
                (shapes[i].permission, inputs[i].span),
                (shapes[j].permission, inputs[j].span),
                call_span,
            )?;
        }
    }
    Ok(shapes)
}

fn compute_nway_domains(
    arena: &mut TypeArena,
    interner: &Interner,
    shapes: &[CollShape],
    kind: NWayJoinKind,
    call_span: Span,
) -> Result<(TypeId, TypeId, bool), Box<DiagDoc>> {
    let gs: Vec<TypeId> = shapes.iter().map(|s| s.guarantee).collect();
    let ps: Vec<TypeId> = shapes.iter().map(|s| s.permission).collect();
    match kind {
        NWayJoinKind::Inner => {
            let l = arena.inter(gs);
            let u = arena.inter(ps);
            Ok((l, u, false))
        }
        NWayJoinKind::Zip => {
            let l_union = arena.union(gs);
            let u_inter = arena.inter(ps.clone());
            if !is_subtype_sound(arena, l_union, u_inter) {
                let witness = arena.diff(l_union, u_inter);
                return Err(Box::new(diag_assert_empty_violated(
                    arena,
                    interner,
                    "zip",
                    JoinRegion::LeftOnly,
                    witness,
                    call_span,
                )));
            }
            let u_union = arena.union(ps);
            let l_inter = arena.inter(shapes.iter().map(|s| s.guarantee));
            let needs_ae = !is_subtype_sound(arena, u_union, l_inter);
            Ok((l_union, u_inter, needs_ae))
        }
        NWayJoinKind::LeftOuter => Ok((shapes[0].guarantee, shapes[0].permission, false)),
        NWayJoinKind::FullOuter => {
            let l = arena.union(gs);
            let u = arena.union(ps);
            Ok((l, u, false))
        }
        NWayJoinKind::DisjointUnion => {
            let mut needs_ae = false;
            for i in 0..shapes.len() {
                for j in (i + 1)..shapes.len() {
                    let g_both = arena.inter([shapes[i].guarantee, shapes[j].guarantee]);
                    if !is_empty_sound(arena, g_both) {
                        return Err(Box::new(diag_assert_empty_violated(
                            arena,
                            interner,
                            "disjointUnion",
                            JoinRegion::Both,
                            g_both,
                            call_span,
                        )));
                    }
                    let p_both = arena.inter([shapes[i].permission, shapes[j].permission]);
                    if !is_empty_sound(arena, p_both) {
                        needs_ae = true;
                    }
                }
            }
            let l = arena.union(gs);
            let u = arena.union(ps);
            Ok((l, u, needs_ae))
        }
    }
}

fn compute_nway_val_type(
    arena: &mut TypeArena,
    syms: JoinAtomSyms,
    shapes: &[CollShape],
    kind: NWayJoinKind,
    shape: NWayJoinShape,
    out_permission: TypeId,
) -> (TypeId, Vec<AbsenceTag>) {
    if kind == NWayJoinKind::DisjointUnion {
        let vals: Vec<TypeId> = shapes.iter().map(|s| s.val).collect();
        return (arena.union(vals), vec![AbsenceTag::Omitted; shapes.len()]);
    }
    let mut slot_tys = Vec::with_capacity(shapes.len());
    let mut absences = Vec::with_capacity(shapes.len());
    for (idx, s) in shapes.iter().enumerate() {
        let may_be_absent = match kind {
            NWayJoinKind::Inner | NWayJoinKind::Zip | NWayJoinKind::DisjointUnion => false,
            NWayJoinKind::LeftOuter => {
                idx > 0 && !is_subtype_sound(arena, out_permission, s.guarantee)
            }
            NWayJoinKind::FullOuter => !is_subtype_sound(arena, out_permission, s.guarantee),
        };
        if may_be_absent {
            let (wrapped, tag) = wrap_absence_with_syms(arena, syms, s.val);
            slot_tys.push(wrapped);
            absences.push(tag);
        } else {
            slot_tys.push(s.val);
            absences.push(AbsenceTag::Omitted);
        }
    }
    let val_ty = match shape {
        NWayJoinShape::Flat => arena.tuple(slot_tys),
        NWayJoinShape::NestedRight => {
            let mut acc = slot_tys[slot_tys.len() - 1];
            for &ty in slot_tys[..slot_tys.len() - 1].iter().rev() {
                acc = arena.tuple([ty, acc]);
            }
            acc
        }
    };
    (val_ty, absences)
}

fn compute_nway_finite(
    arena: &TypeArena,
    shapes: &[CollShape],
    kind: NWayJoinKind,
    permission: TypeId,
) -> bool {
    if is_finite_type(arena, permission) {
        return true;
    }
    match kind {
        NWayJoinKind::Inner | NWayJoinKind::Zip => shapes.iter().any(|s| s.finite),
        NWayJoinKind::LeftOuter => shapes[0].finite,
        NWayJoinKind::FullOuter | NWayJoinKind::DisjointUnion => shapes.iter().all(|s| s.finite),
    }
}

/// Content-addressed static plan for a structural `diff` operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiffPlan {
    /// Diff direction/filter mode.
    pub mode: DiffMode,
    /// Output guaranteed key domain `L'`.
    pub guarantee: TypeId,
    /// Output permitted key domain `U'`.
    pub permission: TypeId,
    /// Output entry value type (with unreachable `#removed`/`#changed`/`#added` variants pruned).
    pub val_ty: TypeId,
    /// Full morphism result type `Morphism(L', U', V', finite)`.
    pub result_ty: TypeId,
    /// `true` iff `#removed` entries may occur.
    pub may_have_removed: bool,
    /// `true` iff `#changed` entries may occur.
    pub may_have_changed: bool,
    /// `true` iff `#added` entries may occur.
    pub may_have_added: bool,
    /// `true` iff output domain is statically finite.
    pub finite: bool,
    /// Propagated output order fact.
    pub output_order: SeqOrderFact,
    /// Framed BLAKE3-256 digest (`Domain::Cert`).
    pub digest: ContentAddress,
}

impl DiffPlan {
    /// Recomputes and verifies [`Self::digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_diff_plan(self) == self.digest
    }
}

/// Outcome of statically checking a structural `diff` operation.
#[derive(Clone, Debug)]
pub enum DiffCheckOutcome {
    /// Well-typed structural diff plan.
    Checked(DiffPlan),
    /// Rejected with structured diagnostic.
    Rejected(Box<DiagDoc>),
}

struct DiffBounds {
    guarantee: TypeId,
    permission: TypeId,
    val_ty: TypeId,
    finite: bool,
    may_have_removed: bool,
    may_have_changed: bool,
    may_have_added: bool,
}

fn compute_diff_bounds(
    arena: &mut TypeArena,
    syms: JoinAtomSyms,
    sa: CollShape,
    sb: CollShape,
    mode: DiffMode,
) -> DiffBounds {
    let p_removed = arena.diff(sa.permission, sb.guarantee);
    let p_both = arena.inter([sa.permission, sb.permission]);
    let p_added = arena.diff(sb.permission, sa.guarantee);
    let g_removed = arena.diff(sa.guarantee, sb.permission);
    let g_added = arena.diff(sb.guarantee, sa.permission);
    let may_have_removed = matches!(mode, DiffMode::Symmetric | DiffMode::LeftOnly)
        && !is_empty_sound(arena, p_removed);
    let may_have_changed = matches!(mode, DiffMode::Symmetric | DiffMode::AddedOrChanged)
        && !is_empty_sound(arena, p_both);
    let may_have_added = matches!(
        mode,
        DiffMode::Symmetric | DiffMode::RightOnly | DiffMode::AddedOrChanged
    ) && !is_empty_sound(arena, p_added);
    let (guarantee, permission, val_ty, finite) = match mode {
        DiffMode::Symmetric => {
            let l = arena.union([g_removed, g_added]);
            let u = arena.union([sa.permission, sb.permission]);
            let v = symmetric_diff_val_ty(
                arena,
                syms,
                sa.val,
                sb.val,
                may_have_removed,
                may_have_changed,
                may_have_added,
            );
            (
                l,
                u,
                v,
                is_finite_type(arena, u) || (sa.finite && sb.finite),
            )
        }
        DiffMode::LeftOnly => (
            g_removed,
            p_removed,
            if may_have_removed {
                sa.val
            } else {
                arena.never
            },
            is_finite_type(arena, p_removed) || sa.finite,
        ),
        DiffMode::RightOnly => (
            g_added,
            p_added,
            if may_have_added { sb.val } else { arena.never },
            is_finite_type(arena, p_added) || sb.finite,
        ),
        DiffMode::AddedOrChanged => (
            g_added,
            sb.permission,
            if may_have_added || may_have_changed {
                sb.val
            } else {
                arena.never
            },
            is_finite_type(arena, sb.permission) || sb.finite,
        ),
    };
    DiffBounds {
        guarantee,
        permission,
        val_ty,
        finite,
        may_have_removed,
        may_have_changed,
        may_have_added,
    }
}

/// Statically checks `diff(old, new, mode)` with exact two-bound domain
/// propagation, variant pruning, and order preservation.
#[must_use]
pub fn check_diff(
    arena: &mut TypeArena,
    interner: &mut Interner,
    old: &JoinInput,
    new: &JoinInput,
    mode: DiffMode,
    call_span: Span,
) -> DiffCheckOutcome {
    let syms = JoinAtomSyms::from_interner(interner);
    check_diff_with_syms(arena, interner, syms, old, new, mode, call_span)
}

#[must_use]
pub(crate) fn check_diff_with_syms(
    arena: &mut TypeArena,
    interner: &Interner,
    syms: JoinAtomSyms,
    old: &JoinInput,
    new: &JoinInput,
    mode: DiffMode,
    call_span: Span,
) -> DiffCheckOutcome {
    let (sa, sb) = match validate_binary_shapes(arena, interner, "diff", old, new, call_span) {
        Ok(pair) => pair,
        Err(diag) => return DiffCheckOutcome::Rejected(diag),
    };
    let b = compute_diff_bounds(arena, syms, sa, sb, mode);
    let result_ty = arena.bounded_morphism(b.guarantee, b.permission, b.val_ty, b.finite);
    let output_trivial = is_trivial_domain(arena, b.permission);
    let keyed_unique = !(sa.is_array && sb.is_array);
    let output_order =
        propagate_diff_order(mode, &old.order, &new.order, output_trivial, keyed_unique);

    let mut plan = DiffPlan {
        mode,
        guarantee: b.guarantee,
        permission: b.permission,
        val_ty: b.val_ty,
        result_ty,
        may_have_removed: b.may_have_removed,
        may_have_changed: b.may_have_changed,
        may_have_added: b.may_have_added,
        finite: b.finite,
        output_order,
        digest: ContentAddress::ZERO,
    };
    plan.digest = crate::join::helpers::hash_diff_plan(&plan);
    DiffCheckOutcome::Checked(plan)
}
