//! Fixed spec-versioned 10-entry algebraic injectivity witness catalog,
//! deterministic structural collision counterexamples, and tractable refusal
//! rules for `reindex` / collection remapping (`R3-02a`).

use zed_num::{Int, Rat};

mod affine;
pub mod bit_swizzle;
mod bit_swizzle_check;
mod eval;
mod facet;
mod packing;
mod piecewise;
mod piecewise_cover;
mod power;
mod tuple;
mod types;

pub use bit_swizzle::{
    Gf2SolveResult, MAX_SWIZZLE_WIDTH, apply_gf2_masks, is_diagonal_identity_basis,
    solve_gf2_stack, swizzle_basis_masks, verify_gf2_inverse, width_mask,
};
pub use bit_swizzle_check::{eval_bit_swizzle_int, invert_bit_swizzle_int};
pub use types::{
    CatalogEntry, CollisionCounterexample, EdgeInvertibility, FacetProofGrade,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityRefusal, InjectivityWitness,
    KeyDomain, KeyExpr, PieceBranch, WitnessDetail, WitnessVal,
};

use bit_swizzle_check::check_bit_swizzle;
use eval::{constant_collision, dropped_coord_collision};
use facet::{check_unique_field, check_verified_call};
use packing::{check_contiguous_mod, check_div_alone, check_euclidean_packing};
use piecewise::check_piecewise_monotone;
use power::check_int_pow;
use tuple::check_tuple_expr;

/// Controls whether non-proven checks spend `O(d)` work synthesizing a concrete
/// collision counterexample (`Full`) or short-circuit to `Refused` (`ProveOnly`)
/// when the caller discards collisions on non-isolated sub-expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckMode {
    Full,
    ProveOnly,
}

impl CheckMode {
    pub(crate) const fn wants_collision(self) -> bool {
        matches!(self, Self::Full)
    }
}

/// Checks whether `expr` is injective over coordinate domains `domains` using
/// Zed's fixed spec-versioned 10-entry catalog.
#[must_use]
pub fn check_injective(expr: &KeyExpr, domains: &[KeyDomain]) -> InjectivityOutcome {
    if domains.iter().any(KeyDomain::is_empty) {
        return InjectivityOutcome::Proven(trivial_identity_witness(EdgeInvertibility::Bijective));
    }
    let active: Vec<u32> = domains
        .iter()
        .enumerate()
        .filter_map(|(i, d)| (!d.is_singleton()).then_some(i as u32))
        .collect();
    if active.is_empty() {
        return InjectivityOutcome::Proven(trivial_identity_witness(EdgeInvertibility::Bijective));
    }
    check_expr_for_active(expr, domains, &active, CheckMode::Full)
}

pub(crate) fn check_expr_for_active(
    expr: &KeyExpr,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    match expr {
        KeyExpr::Coord(c) if active.len() == 1 && active[0] == *c => {
            InjectivityOutcome::Proven(trivial_identity_witness(EdgeInvertibility::Bijective))
        }
        KeyExpr::Coord(_) => dropped_or_refuse(expr, domains, active, CatalogEntry::Identity, mode),
        KeyExpr::ConstInt(_) | KeyExpr::ConstRat(_) | KeyExpr::ConstTag(_) => constant_collision(
            expr,
            domains,
            active,
            CatalogEntry::Identity,
            "constant key map sends every input key to a single output key",
            mode,
        ),
        KeyExpr::Tag { tag_id, inner } => check_tagged(*tag_id, inner, domains, active, mode),
        KeyExpr::Tuple(_) => check_tuple_expr(expr, domains, active, mode),
        KeyExpr::IntLinear { terms, offset } => {
            check_int_linear(expr, terms, offset, domains, active, mode)
        }
        KeyExpr::RatLinear { terms, offset } => {
            check_rat_linear(expr, terms, offset, domains, active, mode)
        }
        KeyExpr::IntPow { coord, exp } if active.len() == 1 && active[0] == *coord => {
            check_int_pow(expr, *coord, *exp, domains, mode)
        }
        KeyExpr::IntPow { .. } => {
            dropped_or_refuse(expr, domains, active, CatalogEntry::StrictMonotone, mode)
        }
        KeyExpr::Mod { inner, modulus } => {
            check_contiguous_mod(expr, inner, modulus, domains, active, mode)
        }
        KeyExpr::Div { divisor, .. } => check_div_alone(expr, divisor, domains, active, mode),
        KeyExpr::Piecewise { coord, branches } if active.len() == 1 && active[0] == *coord => {
            check_piecewise_monotone(expr, *coord, branches, domains, mode)
        }
        KeyExpr::Piecewise { .. } => {
            dropped_or_refuse(expr, domains, active, CatalogEntry::StrictMonotone, mode)
        }
        KeyExpr::VerifiedCall {
            target_id,
            args,
            grade,
            bijective,
        } => check_verified_call(*target_id, args, *grade, *bijective, domains, active, mode),
        KeyExpr::UniqueField {
            field_id,
            receiver_coord,
            grade,
            transactional,
        } => check_unique_field(*field_id, *receiver_coord, *grade, *transactional, active),
        KeyExpr::BitSwizzle {
            coord,
            width_bits,
            basis_masks,
            outer_affine,
        } => check_bit_swizzle(
            expr,
            *coord,
            *width_bits,
            basis_masks,
            outer_affine.as_ref(),
            domains,
            active,
            mode,
        ),
        KeyExpr::Opaque { .. } => {
            dropped_or_refuse(expr, domains, active, CatalogEntry::WideningResidue, mode)
        }
    }
}

fn check_tagged(
    tag_id: u32,
    inner: &KeyExpr,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    let mut tags = vec![tag_id];
    let mut cur = inner;
    while let KeyExpr::Tag {
        tag_id: next_tag,
        inner: next_inner,
    } = cur
    {
        tags.push(*next_tag);
        cur = next_inner;
    }
    match check_expr_for_active(cur, domains, active, mode) {
        InjectivityOutcome::Proven(mut w) => {
            for t in tags.into_iter().rev() {
                w = InjectivityWitness {
                    catalog_version: INJECTIVITY_CATALOG_VERSION,
                    entry: CatalogEntry::Identity,
                    invertibility: w.invertibility.meet(EdgeInvertibility::Injective),
                    requires_collision_atom: w.requires_collision_atom,
                    sub_witnesses: vec![w],
                    detail: WitnessDetail::Tagged { tag_id: t },
                };
            }
            InjectivityOutcome::Proven(w)
        }
        InjectivityOutcome::Collision(mut col) => {
            for t in tags.into_iter().rev() {
                col.shared_output = WitnessVal::Tag {
                    tag_id: t,
                    payload: Box::new(col.shared_output),
                };
            }
            InjectivityOutcome::Collision(col)
        }
        InjectivityOutcome::Refused(r) => InjectivityOutcome::Refused(r),
    }
}

fn check_int_linear(
    expr: &KeyExpr,
    terms: &[(u32, Int)],
    offset: &Int,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    if active.len() == 1 {
        let c = active[0];
        if !matches!(domains[c as usize], KeyDomain::Int(_)) {
            return dropped_or_refuse(expr, domains, active, CatalogEntry::StrictMonotone, mode);
        }
        let slope = terms
            .iter()
            .filter(|(k, _)| *k == c)
            .fold(Int::zero(), |acc, (_, v)| acc.add(v));
        if slope.is_zero() {
            return constant_collision(
                expr,
                domains,
                active,
                CatalogEntry::StrictMonotone,
                "zero linear slope maps every input key to a constant",
                mode,
            );
        }
        let inv = if slope.abs() == Int::one() {
            EdgeInvertibility::Bijective
        } else {
            EdgeInvertibility::Injective
        };
        return InjectivityOutcome::Proven(InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::StrictMonotone,
            invertibility: inv,
            requires_collision_atom: false,
            sub_witnesses: Vec::new(),
            detail: WitnessDetail::MonotoneIntAffine {
                slope,
                offset: offset.clone(),
            },
        });
    }
    if let Some(outcome) = check_euclidean_packing(expr, terms, domains, active, mode) {
        return outcome;
    }
    dropped_or_refuse(
        expr,
        domains,
        active,
        CatalogEntry::EuclideanPackUnpack,
        mode,
    )
}

fn check_rat_linear(
    expr: &KeyExpr,
    terms: &[(u32, Rat)],
    offset: &Rat,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    if active.len() == 1 {
        let c = active[0];
        let inv = match domains[c as usize] {
            KeyDomain::Rat { .. } => EdgeInvertibility::Bijective,
            KeyDomain::Int(_) => EdgeInvertibility::Injective,
            _ => {
                return dropped_or_refuse(
                    expr,
                    domains,
                    active,
                    CatalogEntry::StrictMonotone,
                    mode,
                );
            }
        };
        let slope = terms
            .iter()
            .filter(|(k, _)| *k == c)
            .fold(Rat::zero(), |acc, (_, v)| acc.add(v));
        if slope.is_zero() {
            return constant_collision(
                expr,
                domains,
                active,
                CatalogEntry::StrictMonotone,
                "zero rational slope maps every input key to a constant",
                mode,
            );
        }
        return InjectivityOutcome::Proven(InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::StrictMonotone,
            invertibility: inv,
            requires_collision_atom: false,
            sub_witnesses: Vec::new(),
            detail: WitnessDetail::MonotoneRatAffine {
                slope,
                offset: offset.clone(),
            },
        });
    }
    dropped_or_refuse(expr, domains, active, CatalogEntry::StrictMonotone, mode)
}

pub(crate) fn dropped_or_refuse(
    expr: &KeyExpr,
    domains: &[KeyDomain],
    active: &[u32],
    nearest_entry: CatalogEntry,
    mode: CheckMode,
) -> InjectivityOutcome {
    if mode.wants_collision() {
        let used = referenced_active_coords(expr, active);
        for &c in active {
            if used.binary_search(&c).is_err()
                && let Some(col) = dropped_coord_collision(expr, c, domains, nearest_entry)
            {
                return InjectivityOutcome::Collision(col);
            }
        }
    }
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry,
        domain_refusal: None,
        reason: "key map does not match any entry of the fixed 10-entry injectivity catalog"
            .to_string(),
        repair_hint: "widen with `.group(...)`, aggregate with `><`, or attach a verified `@injective` witness",
    })
}

pub(crate) fn referenced_active_coords(expr: &KeyExpr, active: &[u32]) -> Vec<u32> {
    let mut seen = Vec::new();
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            KeyExpr::Coord(c)
            | KeyExpr::IntPow { coord: c, .. }
            | KeyExpr::BitSwizzle { coord: c, .. }
            | KeyExpr::UniqueField {
                receiver_coord: c, ..
            } => record_active(*c, active, &mut seen),
            KeyExpr::IntLinear { terms, .. } => {
                for (c, v) in terms {
                    if !v.is_zero() {
                        record_active(*c, active, &mut seen);
                    }
                }
            }
            KeyExpr::RatLinear { terms, .. } => {
                for (c, v) in terms {
                    if !v.is_zero() {
                        record_active(*c, active, &mut seen);
                    }
                }
            }
            KeyExpr::Tag { inner, .. }
            | KeyExpr::Mod { inner, .. }
            | KeyExpr::Div { inner, .. } => stack.push(inner),
            KeyExpr::Tuple(es) | KeyExpr::VerifiedCall { args: es, .. } => {
                stack.extend(es.iter());
            }
            KeyExpr::Piecewise { coord, branches } => {
                record_active(*coord, active, &mut seen);
                stack.extend(branches.iter().map(|b| &b.expr));
            }
            KeyExpr::Opaque {
                depends_on_coords, ..
            } => {
                for &c in depends_on_coords {
                    record_active(c, active, &mut seen);
                }
            }
            KeyExpr::ConstInt(_) | KeyExpr::ConstRat(_) | KeyExpr::ConstTag(_) => {}
        }
    }
    seen.sort_unstable();
    seen.dedup();
    seen
}

fn record_active(coord: u32, active: &[u32], out: &mut Vec<u32>) {
    if active.binary_search(&coord).is_ok() {
        out.push(coord);
    }
}

/// Returns `true` iff any nested subexpression of `expr` reads the entry value `v`.
pub(crate) fn expr_depends_on_value(expr: &KeyExpr) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            KeyExpr::Opaque {
                depends_on_value: true,
                ..
            } => return true,
            KeyExpr::Tag { inner, .. }
            | KeyExpr::Mod { inner, .. }
            | KeyExpr::Div { inner, .. } => stack.push(inner),
            KeyExpr::Tuple(es) | KeyExpr::VerifiedCall { args: es, .. } => {
                stack.extend(es.iter());
            }
            KeyExpr::Piecewise { branches, .. } => {
                stack.extend(branches.iter().map(|b| &b.expr));
            }
            _ => {}
        }
    }
    false
}

fn trivial_identity_witness(invertibility: EdgeInvertibility) -> InjectivityWitness {
    InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::Identity,
        invertibility,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::Identity,
    }
}

/// Adjusts `shared_output` on a collision returned by delegating a nested
/// 1-element `KeyExpr::Tuple([..[inner]..])` to `check_expr_for_active(inner)`.
pub(crate) fn wrap_singleton_tuple_outcome(
    outer: &KeyExpr,
    mut outcome: InjectivityOutcome,
) -> InjectivityOutcome {
    if let InjectivityOutcome::Collision(ref mut col) = outcome {
        let mut depth = 0usize;
        let mut cur = outer;
        while let KeyExpr::Tuple(elems) = cur
            && elems.len() == 1
        {
            depth += 1;
            cur = &elems[0];
        }
        let mut wrapped = std::mem::replace(&mut col.shared_output, WitnessVal::OpaqueVal);
        for _ in 0..depth {
            wrapped = WitnessVal::Tuple(vec![wrapped]);
        }
        col.shared_output = wrapped;
    }
    outcome
}

impl Drop for InjectivityWitness {
    fn drop(&mut self) {
        if self.sub_witnesses.is_empty() {
            return;
        }
        let mut stack = std::mem::take(&mut self.sub_witnesses);
        while let Some(mut w) = stack.pop() {
            stack.append(&mut w.sub_witnesses);
        }
    }
}
