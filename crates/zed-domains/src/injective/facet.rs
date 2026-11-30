//! Catalog Entry 9: verified `@injective` function calls and proven or
//! `#transactional` `unique` field projections.

use crate::injective::{
    CatalogEntry, CheckMode, EdgeInvertibility, FacetProofGrade, INJECTIVITY_CATALOG_VERSION,
    InjectivityOutcome, InjectivityRefusal, InjectivityWitness, KeyDomain, KeyExpr, WitnessDetail,
    WitnessVal, check_expr_for_active,
};

/// Checks Catalog Entry 9 (`@injective` call).
pub(crate) fn check_verified_call(
    target_id: u32,
    args: &[KeyExpr],
    grade: FacetProofGrade,
    bijective: bool,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    if !grade.is_proof_grade() {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::VerifiedFacet,
            domain_refusal: None,
            reason: format!("`@injective` claim has grade `{grade:?}`, below required proof grade"),
            repair_hint: "prove `@injective` via `proof { ... }`, widen with `.group(...)`, or reduce with `><`",
        });
    }
    let arg_expr = if args.len() == 1 {
        args[0].clone()
    } else {
        KeyExpr::Tuple(args.to_vec())
    };
    match check_expr_for_active(&arg_expr, domains, active, mode) {
        InjectivityOutcome::Proven(sub) => {
            let call_inv = if bijective {
                EdgeInvertibility::Bijective
            } else {
                EdgeInvertibility::Injective
            };
            InjectivityOutcome::Proven(InjectivityWitness {
                catalog_version: INJECTIVITY_CATALOG_VERSION,
                entry: CatalogEntry::VerifiedFacet,
                invertibility: sub.invertibility.meet(call_inv),
                requires_collision_atom: sub.requires_collision_atom,
                sub_witnesses: vec![sub],
                detail: WitnessDetail::VerifiedCall { target_id, grade },
            })
        }
        InjectivityOutcome::Collision(mut col) => {
            col.shared_output = WitnessVal::OpaqueVal;
            InjectivityOutcome::Collision(col)
        }
        InjectivityOutcome::Refused(r) => InjectivityOutcome::Refused(r),
    }
}

/// Checks Catalog Entry 9 (proven or `#transactional` `unique` field).
pub(crate) fn check_unique_field(
    field_id: u32,
    receiver_coord: u32,
    grade: FacetProofGrade,
    transactional: bool,
    active: &[u32],
) -> InjectivityOutcome {
    if active.len() != 1 || active[0] != receiver_coord {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::VerifiedFacet,
            domain_refusal: None,
            reason: "unique field projection does not cover all active source coordinates"
                .to_string(),
            repair_hint: "retain remaining source coordinates or widen with `.group(...)`",
        });
    }
    if grade.is_proof_grade() || transactional {
        let req_atom = transactional && !grade.is_proof_grade();
        return InjectivityOutcome::Proven(InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::VerifiedFacet,
            invertibility: if req_atom {
                EdgeInvertibility::Backlinked
            } else {
                EdgeInvertibility::Injective
            },
            requires_collision_atom: req_atom,
            sub_witnesses: Vec::new(),
            detail: WitnessDetail::UniqueField {
                field_id,
                grade,
                transactional,
            },
        });
    }
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::VerifiedFacet,
        domain_refusal: None,
        reason: format!("`unique` field claim has grade `{grade:?}`, below required proof grade"),
        repair_hint: "prove the `unique` invariant, mark `#transactional`, or widen with `.group(...)`",
    })
}
