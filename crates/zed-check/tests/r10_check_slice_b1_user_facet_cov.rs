//! Coverage suite for `unit_check/user_facet.rs` and remaining `unit_check` error paths.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::facet::{CheckerStageProfile, FiniteFacetSpec, ProofGrade};
use zed_check::unit_check::{
    E_UNIT_USER_FACET_LAW, FacetReadStage, GradedUnit, QuantityType, UnitCheckEnv, UnitDef,
    UnitSpelling, UserFacetChecker, fn_return_subtype_ok,
};
use zed_domains::units_affine::NumericKind;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{
    FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary,
    FacetOrigin, FacetRegistry, FacetSet, FacetTarget, FiniteLattice, PrintedForm, ReductionDef,
    ReductionDefInput, TransferClass, TypeArena, TypeChangeKind,
};

fn sp() -> Span {
    Span::synthetic()
}

fn two_point_lattice() -> FiniteLattice {
    FiniteLattice::chain(vec!["bot".into(), "top".into()]).expect("valid 2-point chain")
}

fn make_def(name: &str, kind: FacetKind) -> FacetDef {
    FacetDef::new(FacetDefInput {
        name: name.into(),
        kind,
        transfer_class: TransferClass::EvidenceHint,
        lattice: two_point_lattice(),
        has_holds: kind == FacetKind::Evidence,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })
    .expect("valid facet def")
}

fn make_bool_spec(name: &str, kind: FacetKind) -> FiniteFacetSpec<bool> {
    FiniteFacetSpec {
        def: make_def(name, kind),
        values: vec![false, true],
        domain_complete: true,
        holds: if kind == FacetKind::Evidence {
            Some(Box::new(|e, &b| if e == 0 { !b } else { true }))
        } else {
            None
        },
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
        shares: None,
    }
}

fn clean_stage(name: &str, is_evidence: bool) -> CheckerStageProfile {
    CheckerStageProfile {
        name: name.to_owned(),
        is_evidence,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: sp(),
    }
}

#[test]
fn user_facet_checker_full_lifecycle_and_errors() {
    let mut reg = FacetRegistry::with_prelude();
    let mut checker = UserFacetChecker::with_prelude(&reg);
    let units_id = reg.id_by_name("units").expect("prelude units");
    assert!(checker.record(units_id).is_some());

    let spec_ev = make_bool_spec("b1_ev_false", FacetKind::Evidence);
    let rec_ev = checker
        .register_user_facet(&mut reg, &spec_ev, &clean_stage("b1_ev_false", true))
        .expect("register evidence");
    assert!(rec_ev.compile_time_only_read && rec_ev.licenses_rewrite);

    let spec_hint = make_bool_spec("b1_hint_f", FacetKind::Hint);
    let rec_hint = checker
        .register_user_facet(&mut reg, &spec_hint, &clean_stage("b1_hint_f", false))
        .expect("register hint");
    assert!(!rec_hint.compile_time_only_read);

    let mut bad_stage = clean_stage("b1_bad_stage", true);
    bad_stage.reaches_ports = true;
    assert!(
        checker
            .register_user_facet(&mut reg, &spec_ev, &bad_stage)
            .is_err()
    );

    let spec_ev2 = make_bool_spec("b1_ev_false_2", FacetKind::Evidence);
    let _ = checker
        .register_user_facet(&mut reg, &spec_ev2, &clean_stage("b1_ev_false_2", true))
        .expect("register evidence 2");
    let red_ok = ReductionDef::new(ReductionDefInput {
        name: "b1_red_ok".into(),
        of: spec_ev.def.id,
        from: spec_ev2.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 0, 0, 1],
    })
    .expect("valid red_ok");
    let _ = checker
        .register_user_reduction(
            &mut reg,
            red_ok,
            &spec_ev,
            &spec_ev2,
            &clean_stage("b1_red_ok", true),
        )
        .expect("register reduction");
    let red_bad = ReductionDef::new(ReductionDefInput {
        name: "b1_red_bad".into(),
        of: spec_ev.def.id,
        from: spec_ev2.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![1, 1, 1, 1],
    })
    .expect("valid red_bad");
    assert!(
        checker
            .register_user_reduction(
                &mut reg,
                red_bad,
                &spec_ev,
                &spec_ev2,
                &clean_stage("b1_red_bad", true)
            )
            .is_err()
    );

    let mut init = FastHashMap::default();
    init.insert(spec_ev.def.id, 1);
    init.insert(spec_ev2.def.id, 0);
    assert_eq!(
        checker
            .run_reductions(&reg, &init, sp())
            .expect("run reductions")
            .state
            .get(&spec_ev.def.id),
        Some(&0)
    );

    assert!(
        checker
            .check_read_stage(&reg, "b1_ev_false", FacetReadStage::CompileTime, sp())
            .is_ok()
    );
    assert_eq!(
        checker
            .check_read_stage(&reg, "b1_ev_false", FacetReadStage::Runtime, sp())
            .unwrap_err()
            .code,
        E_UNIT_USER_FACET_LAW
    );
    assert_eq!(
        checker
            .check_read_stage(&reg, "no_such_facet", FacetReadStage::CompileTime, sp())
            .unwrap_err()
            .code,
        E_UNIT_USER_FACET_LAW
    );
    let _ = reg
        .register_facet(make_def("b1_unverified", FacetKind::Hint))
        .unwrap();
    assert_eq!(
        checker
            .check_read_stage(&reg, "b1_unverified", FacetReadStage::CompileTime, sp())
            .unwrap_err()
            .code,
        E_UNIT_USER_FACET_LAW
    );

    let arena = TypeArena::new();
    let mut fset = FacetSet::new();
    let att = FacetAttachment {
        facet_id: units_id,
        arg: FacetArg::Str("m".into()),
        origin: FacetOrigin::Written,
        site: None,
    };
    let _ = checker
        .check_attach_facet(
            &reg,
            &arena,
            &mut fset,
            att,
            FacetTarget::VALUE,
            Some(arena.f64_ty),
            sp(),
        )
        .expect("attach");
    checker
        .check_without_facet(
            &reg,
            &mut fset,
            "units",
            &FacetArg::Str("m".into()),
            false,
            sp(),
        )
        .expect("without units");
    assert!(
        !checker
            .check_without_facet(&reg, &mut fset, "taint", &FacetArg::Unit, false, sp())
            .unwrap_err()
            .repairs
            .is_empty()
    );
    assert_eq!(
        checker
            .check_without_facet(&reg, &mut fset, "no_such", &FacetArg::Unit, false, sp())
            .unwrap_err()
            .code,
        E_UNIT_USER_FACET_LAW
    );
}

#[test]
fn unit_check_model_registry_and_user_facet_remaining_branches() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = sp();

    assert!(
        env.register_unit_def(UnitDef::derived("m", "s"), &mut interner)
            .is_err()
    );
    let mut env_bad = env.clone();
    assert!(
        env_bad
            .register_unit_spelling(
                UnitSpelling {
                    spelling: "b1_bad_sp".into(),
                    means: "nonexistent_unit_xyz".into()
                },
                &mut interner
            )
            .is_err()
    );

    let dimless = QuantityType::unitless(NumericKind::F64).drop_assumed();
    assert!(dimless.unit.is_none());
    let m = env.resolve_unit_text("m", &mut interner, s).expect("m");
    let gm = GradedUnit {
        unit: m,
        assumed: false,
    };
    assert!(!fn_return_subtype_ok(None, Some(&gm)));
    assert!(!fn_return_subtype_ok(Some(&gm), None));
    let _ = env.resolve_unit_text("metr", &mut interner, s).unwrap_err();
    let _ = env
        .resolve_unit_text("m * s", &mut interner, s)
        .unwrap_err();
    let _ = env
        .resolve_unit_text("m/s/s", &mut interner, s)
        .unwrap_err();
    let _ = env.resolve_unit_text("m**2", &mut interner, s).unwrap_err();
    let _ = env.register_unit_def(UnitDef::derived("b1_cyc_a", "b1_cyc_b"), &mut interner);
    let _ = env.register_unit_def(UnitDef::derived("b1_cyc_b", "b1_cyc_a"), &mut interner);
    assert!(env.resolve_unit_text("b1_cyc_a", &mut interner, s).is_err());

    let mut reg = FacetRegistry::with_prelude();
    let mut checker = UserFacetChecker::with_prelude(&reg);
    let spec_a = make_bool_spec("b1_fin_a", FacetKind::Evidence);
    let spec_b = make_bool_spec("b1_fin_b", FacetKind::Evidence);
    let stage = clean_stage("b1_stage", true);
    checker
        .register_user_facet(&mut reg, &spec_a, &stage)
        .expect("first reg");
    let spec_a_conflict = make_bool_spec("b1_fin_a", FacetKind::Hint);
    let mut hint_stage = clean_stage("b1_hint_stage", false);
    hint_stage.is_evidence = false;
    assert_eq!(
        checker
            .register_user_facet(&mut reg, &spec_a_conflict, &hint_stage)
            .unwrap_err()[0]
            .code,
        E_UNIT_USER_FACET_LAW
    );
    checker
        .register_user_facet(&mut reg, &spec_b, &stage)
        .expect("reg b");
    let non_mono = ReductionDef::new(ReductionDefInput {
        name: "b1_non_mono".into(),
        of: spec_a.def.id,
        from: spec_b.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 1, 0, 0],
    })
    .expect("non_mono");
    assert!(
        checker
            .register_user_reduction(&mut reg, non_mono, &spec_a, &spec_b, &stage)
            .is_err()
    );
    let ok_red = ReductionDef::new(ReductionDefInput {
        name: "b1_dup_red".into(),
        of: spec_a.def.id,
        from: spec_b.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 0, 0, 1],
    })
    .expect("ok_red");
    checker
        .register_user_reduction(&mut reg, ok_red.clone(), &spec_a, &spec_b, &stage)
        .expect("first red");
    let dup_red_conflict = ReductionDef::new(ReductionDefInput {
        name: "b1_dup_red".into(),
        of: spec_a.def.id,
        from: spec_b.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 0, 0, 0],
    })
    .expect("dup_red_conflict");
    assert!(
        checker
            .register_user_reduction(&mut reg, dup_red_conflict, &spec_a, &spec_b, &stage)
            .is_err()
    );
    let mut fset = FacetSet::new();
    let err_nonzero = checker
        .check_without_facet(&reg, &mut fset, "nonzero", &FacetArg::Unit, false, s)
        .unwrap_err();
    assert!(err_nonzero.repairs.is_empty());
}
