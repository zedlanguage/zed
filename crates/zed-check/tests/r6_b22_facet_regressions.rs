//! `#1077` regressions for `PB22` W5 (`P0-1 -> P1`): sampled `#evidence` facets
//! (`domain_complete: false`) must be graded `ProofGrade::Unproved` and never license
//! rewrites, while complete finite domains (`domain_complete: true`) earn `CheckedExhaustive`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::facet::{
    FiniteFacetSpec, ProofGrade, evidence_licenses_rewrite, verify_facet_laws,
    verify_reduction_laws,
};
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary, FacetTarget, FiniteLattice,
    PrintedForm, ReductionDef, ReductionDefInput, TransferClass, TypeChangeKind,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_ev_def(name: &str, lattice: FiniteLattice) -> Result<FacetDef, Box<dyn Error>> {
    Ok(FacetDef::new(FacetDefInput {
        name: name.into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice,
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?)
}

#[test]
fn b22_w5_sampled_evidence_facet_is_unproved_and_never_licenses_rewrites() -> TestRes {
    // `bounded`: holds(0, x) = x < 1000; unsound for full i64 under `add(0, 0) = 0`
    // (600 + 600 = 1200 >= 1000), yet passes on the sample `-4..=4`!
    let lat = FiniteLattice::chain(vec!["bounded".into(), "any".into()])?;
    let def = make_ev_def("bounded", lat)?;
    let sampled_spec = FiniteFacetSpec {
        def,
        values: (-4..=4_i64).collect(),
        domain_complete: false,
        holds: Some(Box::new(|e, &x| if e == 0 { x < 1000 } else { true })),
        eval_unary: Box::new(|op, &x| match op {
            FacetOpUnary::Neg => -x,
            FacetOpUnary::Abs => x.abs(),
            FacetOpUnary::Not => !x,
        }),
        eval_binary: Box::new(|op, &x, &y| match op {
            FacetOpBinary::Add => x + y,
            FacetOpBinary::Sub => x - y,
            FacetOpBinary::Mul => x * y,
            _ => 0,
        }),
        transfer_unary: Box::new(|_, _| 1),
        transfer_binary: Box::new(|op, a, b| {
            if op == FacetOpBinary::Add && a == 0 && b == 0 {
                0
            } else {
                1
            }
        }),
        project1: None,
        project2: None,
        shares: None,
    };

    let grade = verify_facet_laws(&sampled_spec).map_err(|e| format!("{e:?}"))?;
    assert_eq!(grade, ProofGrade::Unproved);
    assert!(
        !evidence_licenses_rewrite(grade),
        "partial sample must NEVER license evidence rewrites"
    );
    Ok(())
}

#[test]
fn b22_w5_complete_bool_domain_earns_checked_exhaustive_and_reduction_gates_completeness() -> TestRes
{
    let lat_a = FiniteLattice::chain(vec!["isFalse".into(), "any".into()])?;
    let def_a = make_ev_def("boolFalseA", lat_a)?;
    let complete_a = FiniteFacetSpec {
        def: def_a,
        values: vec![false, true],
        domain_complete: true,
        holds: Some(Box::new(|e, &b| if e == 0 { !b } else { true })),
        eval_unary: Box::new(|op, &b| match op {
            FacetOpUnary::Not => !b,
            _ => b,
        }),
        eval_binary: Box::new(|op, &a, &b| match op {
            FacetOpBinary::And => a && b,
            FacetOpBinary::Or => a || b,
            _ => a,
        }),
        transfer_unary: Box::new(|op, a| if op == FacetOpUnary::Not { 1 } else { a }),
        transfer_binary: Box::new(|op, a, b| match op {
            FacetOpBinary::And if a == 0 || b == 0 => 0,
            FacetOpBinary::Or if a == 0 && b == 0 => 0,
            _ => 1,
        }),
        project1: None,
        project2: None,
        shares: Some(Box::new(|e| (e == 0).then_some(false))),
    };
    let grade_ok = verify_facet_laws(&complete_a).map_err(|e| format!("{e:?}"))?;
    assert_eq!(grade_ok, ProofGrade::CheckedExhaustive);
    assert!(evidence_licenses_rewrite(grade_ok));

    let lat_b = FiniteLattice::chain(vec!["isFalse".into(), "any".into()])?;
    let def_b = make_ev_def("boolFalseB", lat_b)?;
    let mut complete_b = FiniteFacetSpec {
        def: def_b,
        values: vec![false, true],
        domain_complete: true,
        holds: Some(Box::new(|e, &b| if e == 0 { !b } else { true })),
        eval_unary: Box::new(|_, &b| b),
        eval_binary: Box::new(|_, &a, _| a),
        transfer_unary: Box::new(|_, _| 1),
        transfer_binary: Box::new(|_, _, _| 1),
        project1: None,
        project2: None,
        shares: None,
    };
    let red = ReductionDef::new(ReductionDefInput {
        name: "a_from_b".into(),
        of: complete_a.def.id,
        from: complete_b.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 0, 0, 1],
    })?;
    assert_eq!(
        verify_reduction_laws(&red, &complete_a, &complete_b).map_err(|e| format!("{e:?}"))?,
        ProofGrade::CheckedExhaustive
    );
    complete_b.domain_complete = false;
    assert_eq!(
        verify_reduction_laws(&red, &complete_a, &complete_b).map_err(|e| format!("{e:?}"))?,
        ProofGrade::Unproved
    );
    Ok(())
}
