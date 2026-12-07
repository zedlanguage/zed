//! Comprehensive integration tests for `zed_check::facet` (`design/04-04 §2` & `§3`):
//! checker-stage rules, user `parity` evidence facet,
//! all 14 law counterexamples, curried function-result forwarding, duplicate &
//! derived-fact conflicts, `@export` repeatable validation, `without` rules,
//! and registration-order-invariant content-addressed `apply_reductions`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    AttachmentResolution, AttachmentSite, CheckerStageProfile, E_FACET_CHECKER_STAGE,
    E_FACET_DUPLICATE_CONFLICT, E_FACET_INVALID_TARGET, E_FACET_INVALID_WITHOUT,
    E_FACET_LAW_VIOLATION, E_FACET_REDUCTION_NON_MONOTONE, ExportEntry, FacetLawKind,
    FiniteFacetSpec, ProofGrade, apply_reductions, apply_type_change, apply_without_checked,
    attach_checked, attach_checked_with_validator, check_extension_stage,
    evidence_licenses_rewrite, is_reduction_monotone, validate_and_resolve_attachment,
    validate_export_repeatable_set, verify_facet_laws, verify_reduction_laws,
};
use zed_hash::{FastHashMap, Hasher};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{
    AttachOutcome, FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetId, FacetKind,
    FacetOpBinary, FacetOpUnary, FacetOrigin, FacetRegistry, FacetSet, FacetTarget, FiniteLattice,
    PrintedForm, ReductionDef, ReductionDefInput, TransferClass, TypeArena, TypeChangeKind,
};

type TestRes = Result<(), Box<dyn Error>>;

fn eval_int_unary(op: FacetOpUnary, x: &i64) -> i64 {
    match op {
        FacetOpUnary::Neg => -x,
        FacetOpUnary::Abs => x.abs(),
        FacetOpUnary::Not => !x,
    }
}

fn eval_int_binary(op: FacetOpBinary, x: &i64, y: &i64) -> i64 {
    match op {
        FacetOpBinary::Add => x + y,
        FacetOpBinary::Sub => x - y,
        FacetOpBinary::Mul => x * y,
        FacetOpBinary::Div => {
            if *y == 0 {
                0
            } else {
                x / y
            }
        }
        FacetOpBinary::Mod => {
            if *y == 0 {
                0
            } else {
                x.rem_euclid(*y)
            }
        }
        FacetOpBinary::And => x & y,
        FacetOpBinary::Or => x | y,
    }
}

fn make_evidence_def(name: &str, lattice: FiniteLattice) -> Result<FacetDef, Box<dyn Error>> {
    Ok(FacetDef::new(FacetDefInput {
        name: name.into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice,
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?)
}

/// Exact `parity` evidence facet from `design/04-04 §2.2` (`0=#even, 1=#odd, 2=#either`).
fn build_parity_spec() -> Result<FiniteFacetSpec<i64>, Box<dyn Error>> {
    let lat = FiniteLattice::flat(vec!["even".into(), "odd".into()], "either")?;
    let def = make_evidence_def("parity", lat)?;
    Ok(FiniteFacetSpec {
        def,
        values: (-4..=4).collect(),
        domain_complete: false,
        holds: Some(Box::new(|e, &x| match e {
            0 => x.rem_euclid(2) == 0,
            1 => x.rem_euclid(2) == 1,
            _ => true,
        })),
        eval_unary: Box::new(eval_int_unary),
        eval_binary: Box::new(eval_int_binary),
        transfer_unary: Box::new(|op, a| match op {
            FacetOpUnary::Neg | FacetOpUnary::Abs => a,
            FacetOpUnary::Not => match a {
                0 => 1,
                1 => 0,
                _ => 2,
            },
        }),
        transfer_binary: Box::new(|op, a, b| match op {
            FacetOpBinary::Add | FacetOpBinary::Sub => {
                if a == 2 || b == 2 {
                    2
                } else if a == b {
                    0
                } else {
                    1
                }
            }
            FacetOpBinary::Mul => {
                if a == 0 || b == 0 {
                    0
                } else if a == 1 && b == 1 {
                    1
                } else {
                    2
                }
            }
            _ => 2,
        }),
        project1: None,
        project2: None,
        shares: None,
    })
}

/// 2-element evidence facet `isZero` (`0=#zero, 1=#any`) with `shares(#zero) = Some(0)`.
fn build_zero_spec() -> Result<FiniteFacetSpec<i64>, Box<dyn Error>> {
    let lat = FiniteLattice::chain(vec!["zero".into(), "any".into()])?;
    let def = make_evidence_def("isZero", lat)?;
    Ok(FiniteFacetSpec {
        def,
        values: (-4..=4).collect(),
        domain_complete: false,
        holds: Some(Box::new(|e, &x| if e == 0 { x == 0 } else { true })),
        eval_unary: Box::new(eval_int_unary),
        eval_binary: Box::new(eval_int_binary),
        transfer_unary: Box::new(|op, a| match op {
            FacetOpUnary::Neg | FacetOpUnary::Abs => a,
            FacetOpUnary::Not => 1,
        }),
        transfer_binary: Box::new(|op, a, b| match op {
            FacetOpBinary::Mul if a == 0 || b == 0 => 0,
            FacetOpBinary::Add | FacetOpBinary::Sub if a == 0 && b == 0 => 0,
            _ => 1,
        }),
        project1: Some(Box::new(|op, a, r, i| match (op, i) {
            (FacetOpUnary::Neg, 0 | 1) if a == 0 || r == 0 => 0,
            _ => 1,
        })),
        project2: Some(Box::new(|op, a, b, r, i| match (op, i) {
            (FacetOpBinary::Add, 2) if a == 0 && b == 0 => 0,
            (FacetOpBinary::Add, 0) if b == 0 && r == 0 => 0,
            (FacetOpBinary::Add, 1) if a == 0 && r == 0 => 0,
            _ => 1,
        })),
        shares: Some(Box::new(|e| (e == 0).then_some(0))),
    })
}

/// 4-element evidence facet `parityBot` (`0=#bottom, 1=#even, 2=#odd, 3=#either`).
fn build_parity_with_bottom_spec() -> Result<FiniteFacetSpec<i64>, Box<dyn Error>> {
    let meet_tbl: Vec<Option<u16>> = [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0, 1, 2, 3]
        .into_iter()
        .map(Some)
        .collect();
    let lat = FiniteLattice::new(
        vec![
            "bottom".into(),
            "even".into(),
            "odd".into(),
            "either".into(),
        ],
        3,
        vec![
            true, true, true, true, false, true, false, true, false, false, true, true, false,
            false, false, true,
        ],
        vec![0, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3],
        Some(meet_tbl),
        None,
        None,
    )?;
    let def = make_evidence_def("parityBot", lat)?;
    Ok(FiniteFacetSpec {
        def,
        values: (-4..=4).collect(),
        domain_complete: false,
        holds: Some(Box::new(|e, &x| match e {
            0 => false,
            1 => x.rem_euclid(2) == 0,
            2 => x.rem_euclid(2) == 1,
            _ => true,
        })),
        eval_unary: Box::new(eval_int_unary),
        eval_binary: Box::new(eval_int_binary),
        transfer_unary: Box::new(|op, a| {
            if a == 0 {
                0
            } else if op == FacetOpUnary::Not {
                match a {
                    1 => 2,
                    2 => 1,
                    _ => 3,
                }
            } else {
                a
            }
        }),
        transfer_binary: Box::new(|_, a, b| if a == 0 || b == 0 { 0 } else { 3 }),
        project1: None,
        project2: None,
        shares: None,
    })
}

#[test]
fn checker_stage_rules_reject_fuel_ports_dynamic_and_axiom() -> TestRes {
    let base = CheckerStageProfile {
        name: "parity".into(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::CheckedExhaustive,
        span: Span::synthetic(),
    };
    let grade = check_extension_stage(&base).map_err(|d| format!("unexpected: {d:?}"))?;
    assert_eq!(grade, ProofGrade::CheckedExhaustive);
    assert!(evidence_licenses_rewrite(ProofGrade::Proved));
    assert!(evidence_licenses_rewrite(ProofGrade::CheckedExhaustive));
    assert!(!evidence_licenses_rewrite(ProofGrade::Assumed));
    assert!(!evidence_licenses_rewrite(ProofGrade::Unproved));

    let sem = CheckerStageProfile {
        is_evidence: false,
        soundness_grade: ProofGrade::Unproved,
        ..base.clone()
    };
    assert_eq!(
        check_extension_stage(&sem).map_err(|d| format!("{d:?}"))?,
        ProofGrade::Proved
    );

    let all_bad = CheckerStageProfile {
        uses_fuel: true,
        has_unproved_cycle: true,
        reaches_ports: true,
        has_residual_dynamic_branch: true,
        claims_axiom: true,
        ..base
    };
    let errs = match check_extension_stage(&all_bad) {
        Err(ds) => ds,
        Ok(g) => return Err(format!("expected 5 stage errors, got Ok({g:?})").into()),
    };
    assert_eq!(errs.len(), 5);
    assert!(errs.iter().all(|d| d.code.0 == E_FACET_CHECKER_STAGE));
    assert!(errs.iter().any(|d| d.headline.contains("@fuel")));
    assert!(errs.iter().any(|d| d.headline.contains("termination")));
    assert!(errs.iter().any(|d| d.headline.contains("port")));
    assert!(errs.iter().any(|d| d.headline.contains("definite verdict")));
    assert!(errs.iter().any(|d| d.headline.contains("Axiom")));
    Ok(())
}

#[test]
fn parity_and_zero_evidence_facets_and_all_law_counterexamples() -> TestRes {
    let parity = build_parity_spec()?;
    assert_eq!(
        verify_facet_laws(&parity).map_err(|e| format!("{e:?}"))?,
        ProofGrade::Unproved
    );
    let zero = build_zero_spec()?;
    assert_eq!(
        verify_facet_laws(&zero).map_err(|e| format!("{e:?}"))?,
        ProofGrade::Unproved
    );
    let parity_bot = build_parity_with_bottom_spec()?;
    assert_eq!(
        verify_facet_laws(&parity_bot).map_err(|e| format!("{e:?}"))?,
        ProofGrade::Unproved
    );

    // Valid sound + monotone reduction: `parityBot` reduced from `isZero`!
    // rows: e in {0=bottom, 1=even, 2=odd, 3=either}, cols: r in {0=zero, 1=any}.
    let red_ok = make_red(
        "parity_from_zero",
        parity_bot.def.id,
        zero.def.id,
        4,
        2,
        vec![0, 0, 1, 1, 0, 2, 1, 3],
    )?;
    assert_eq!(
        verify_reduction_laws(&red_ok, &parity_bot, &zero).map_err(|e| format!("{e:?}"))?,
        ProofGrade::Unproved
    );

    // Non-evidence hint facet with holds=None (even with empty `values`) passes.
    let mut hint_spec = build_zero_spec()?;
    hint_spec.def = make_hint_facet(
        "hint_zero",
        FiniteLattice::chain(vec!["zero".into(), "any".into()])?,
    )?;
    hint_spec.holds = None;
    hint_spec.values.clear();
    assert_eq!(
        verify_facet_laws(&hint_spec).map_err(|e| format!("{e:?}"))?,
        ProofGrade::CheckedExhaustive
    );

    let assert_law = |spec: &FiniteFacetSpec<i64>, expected: FacetLawKind| {
        assert_eq!(
            verify_facet_laws(spec).expect_err("expected law err").law,
            expected
        );
    };
    // Regression: `#evidence` facet with empty witness `values` must NOT certify vacuously.
    let mut empty_ev = build_parity_spec()?;
    empty_ev.values.clear();
    assert_law(&empty_ev, FacetLawKind::TopSound);

    // Counterexample: holds presence mismatch vs kind.
    let mut bad_holds_kind = build_parity_spec()?;
    bad_holds_kind.holds = None;
    let ce_hk = verify_facet_laws(&bad_holds_kind).expect_err("expected holds mismatch");
    assert_eq!(ce_hk.law, FacetLawKind::TopSound);
    assert_eq!(
        ce_hk.to_diag("parity", Span::synthetic()).code.0,
        E_FACET_LAW_VIOLATION
    );

    // Counterexample: mutated invalid lattice caught by verify_facet_laws.
    let mut bad_lat = build_zero_spec()?;
    bad_lat.def.lattice =
        FiniteLattice::new(vec!["a".into()], 0, vec![false], vec![0], None, None, None)?;
    assert!(matches!(
        verify_facet_laws(&bad_lat).expect_err("lat").law,
        FacetLawKind::Lattice(_)
    ));

    // Counterexamples: TransferMono1/2, ProjectMono1/2, TopSound, TransferSound1/2, ProjectSound1/2, MeetSound, SharesSound.
    let mut bad_tm1 = build_parity_spec()?;
    bad_tm1.transfer_unary = Box::new(|_, a| if a == 0 { 2 } else { 0 });
    assert_law(&bad_tm1, FacetLawKind::TransferMono1);

    let mut bad_tm2 = build_parity_spec()?;
    bad_tm2.transfer_binary = Box::new(|_, a, _| if a == 0 { 2 } else { 0 });
    assert_law(&bad_tm2, FacetLawKind::TransferMono2);

    let mut bad_pm1 = build_zero_spec()?;
    bad_pm1.project1 = Some(Box::new(|_, a, _, _| if a == 0 { 1 } else { 0 }));
    assert_law(&bad_pm1, FacetLawKind::ProjectMono1);

    let mut bad_pm2 = build_zero_spec()?;
    bad_pm2.project2 = Some(Box::new(|_, a, _, _, _| if a == 0 { 1 } else { 0 }));
    assert_law(&bad_pm2, FacetLawKind::ProjectMono2);

    let mut bad_top_s = build_zero_spec()?;
    bad_top_s.holds = Some(Box::new(|_, &x| x == 0));
    assert_law(&bad_top_s, FacetLawKind::TopSound);

    let mut bad_ts1 = build_parity_spec()?;
    bad_ts1.transfer_unary = Box::new(|_, a| a); // !even is odd, claiming even is unsound!
    assert_law(&bad_ts1, FacetLawKind::TransferSound1);

    let mut bad_ts2 = build_parity_spec()?;
    bad_ts2.transfer_binary = Box::new(|op, a, b| match op {
        FacetOpBinary::Add if a == 1 && b == 1 => 1, // unsound: odd + odd = even!
        _ => 2,
    });
    assert_law(&bad_ts2, FacetLawKind::TransferSound2);

    let mut bad_ps1 = build_zero_spec()?;
    bad_ps1.project1 = Some(Box::new(|_, _, _, _| 0));
    assert_law(&bad_ps1, FacetLawKind::ProjectSound1);

    let mut bad_ps2 = build_zero_spec()?;
    bad_ps2.project2 = Some(Box::new(|_, _, _, _, _| 0));
    assert_law(&bad_ps2, FacetLawKind::ProjectSound2);

    let mut bad_ms = build_parity_spec()?;
    bad_ms.holds = Some(Box::new(|e, &x| match e {
        0 => x.rem_euclid(2) == 0,
        1 => x == 0 || x.rem_euclid(2) == 1,
        _ => true,
    }));
    bad_ms.transfer_unary = Box::new(|_, _| 2);
    bad_ms.transfer_binary = Box::new(|_, _, _| 2);
    assert_law(&bad_ms, FacetLawKind::MeetSound);

    let mut bad_sh = build_zero_spec()?;
    bad_sh.shares = Some(Box::new(|e| (e == 0).then_some(1)));
    assert_law(&bad_sh, FacetLawKind::SharesSound);

    // Reduction counterexamples: id mismatch, ReduceMono, ReduceSound, empty/from-only values, malformed table.
    let red_wrong_id = make_red("wrong", zero.def.id, zero.def.id, 2, 2, vec![0, 0, 0, 1])?;
    assert_eq!(
        verify_reduction_laws(&red_wrong_id, &parity_bot, &zero)
            .expect_err("mismatch")
            .law,
        FacetLawKind::ReduceMono
    );
    let red_non_mono = make_red(
        "non_mono",
        parity_bot.def.id,
        zero.def.id,
        4,
        2,
        vec![3, 0, 1, 1, 2, 2, 3, 3],
    )?;
    assert_eq!(
        verify_reduction_laws(&red_non_mono, &parity_bot, &zero)
            .expect_err("reduceMono")
            .law,
        FacetLawKind::ReduceMono
    );
    let red_unsound = make_red(
        "unsound",
        parity_bot.def.id,
        zero.def.id,
        4,
        2,
        vec![0, 0, 0, 1, 0, 2, 0, 3],
    )?;
    assert_eq!(
        verify_reduction_laws(&red_unsound, &parity_bot, &zero)
            .expect_err("reduceSound")
            .law,
        FacetLawKind::ReduceSound
    );
    // Regression: empty witness domains on both `of` and `from` rejected; counterexample ONLY in `from.values` caught.
    let mut of_empty = build_parity_with_bottom_spec()?;
    let mut from_empty = build_zero_spec()?;
    of_empty.values.clear();
    from_empty.values.clear();
    assert_eq!(
        verify_reduction_laws(&red_ok, &of_empty, &from_empty)
            .expect_err("both empty")
            .law,
        FacetLawKind::ReduceSound
    );
    let mut of_only_two = build_parity_with_bottom_spec()?;
    let mut from_only_zero = build_zero_spec()?;
    of_only_two.values = vec![2];
    from_only_zero.values = vec![0];
    assert_eq!(
        verify_reduction_laws(&red_unsound, &of_only_two, &from_only_zero)
            .expect_err("from-only witness")
            .law,
        FacetLawKind::ReduceSound
    );
    // Regression: truncated or out-of-range mutated `ReductionDef.table` fails closed.
    let mut red_trunc = red_ok.clone();
    red_trunc.table.truncate(2);
    assert_eq!(
        verify_reduction_laws(&red_trunc, &parity_bot, &zero)
            .expect_err("truncated")
            .law,
        FacetLawKind::ReduceMono
    );
    let mut red_oob = red_ok;
    red_oob.table[0] = 9;
    assert_eq!(
        verify_reduction_laws(&red_oob, &parity_bot, &zero)
            .expect_err("oob entry")
            .law,
        FacetLawKind::ReduceMono
    );
    Ok(())
}

#[test]
fn attachment_forwarding_derived_conflicts_export_and_without() -> TestRes {
    let reg = FacetRegistry::with_prelude();
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let span = Span::synthetic();

    let units = reg.id_by_name("units").ok_or("units")?;
    let assumed = reg.id_by_name("assumedUnits").ok_or("assumedUnits")?;
    let taint = reg.id_by_name("taint").ok_or("taint")?;
    let cost = reg.id_by_name("cost").ok_or("cost")?;
    let order = reg.id_by_name("order").ok_or("order")?;
    let names = reg.id_by_name("names").ok_or("names")?;
    let bits = reg.id_by_name("bits").ok_or("bits")?;

    // Curried function-result forwarding (§2.3.2):
    // `@units("m")` on `int -> int -> int -> f64` forwards through 3 arrows to `f64`.
    let f1 = arena.func([arena.int_ty], arena.f64_ty);
    let f2 = arena.func([arena.int_ty], f1);
    let f3 = arena.func([arena.int_ty], f2);
    assert_eq!(
        validate_and_resolve_attachment(&reg, &arena, units, FacetTarget::FUNCTION, Some(f3), span)
            .map_err(|d| format!("{d:?}"))?,
        AttachmentResolution::ForwardedToResult {
            curried_depth: 3,
            result_type: arena.f64_ty,
        }
    );
    // Facts accepted by functions (`taint`, `cost`) stay directly on the function!
    assert_eq!(
        validate_and_resolve_attachment(&reg, &arena, taint, FacetTarget::FUNCTION, Some(f3), span)
            .map_err(|d| format!("{d:?}"))?,
        AttachmentResolution::Direct {
            target: FacetTarget::FUNCTION
        }
    );
    assert_eq!(
        validate_and_resolve_attachment(&reg, &arena, cost, FacetTarget::FUNCTION, Some(f1), span)
            .map_err(|d| format!("{d:?}"))?,
        AttachmentResolution::Direct {
            target: FacetTarget::FUNCTION
        }
    );
    // Invalid target diagnostics name facet, allowed targets, and written target.
    let bad_target = validate_and_resolve_attachment(
        &reg,
        &arena,
        assumed,
        FacetTarget::VALUE,
        Some(arena.int_ty),
        span,
    )
    .expect_err("assumedUnits on value must fail");
    assert_eq!(bad_target.code.0, E_FACET_INVALID_TARGET);
    assert!(bad_target.headline.contains("assumedUnits"));
    assert!(bad_target.headline.contains("value"));
    assert!(bad_target.headline.contains("type"));

    let unknown = FacetId(Hasher::with_domain("no_such_facet").finish());
    assert_eq!(
        validate_and_resolve_attachment(&reg, &arena, unknown, FacetTarget::VALUE, None, span)
            .expect_err("unknown")
            .code
            .0,
        E_FACET_INVALID_TARGET
    );
    // Function target whose resolved type is not a `TypeNode::Fn` cannot forward (`depth == 0`).
    assert_eq!(
        validate_and_resolve_attachment(
            &reg,
            &arena,
            units,
            FacetTarget::FUNCTION,
            Some(arena.int_ty),
            span,
        )
        .expect_err("non-fn type cannot forward")
        .code
        .0,
        E_FACET_INVALID_TARGET
    );

    // `typeChange` transform (`@timeout` maps `T` -> `T | #timeout`).
    let int_ty = arena.int_ty;
    assert_eq!(
        apply_type_change(&mut arena, &mut interner, int_ty, &TypeChangeKind::Identity),
        int_ty
    );
    let with_to = apply_type_change(
        &mut arena,
        &mut interner,
        int_ty,
        &TypeChangeKind::UnionAtom("timeout".into()),
    );
    assert_ne!(with_to, int_ty);

    // Derived-fact mismatch protection (§2.3.3): `(d / t) with units("km/h")` rejected with `.to(...)` hint!
    let att_mk = |fid, arg, origin, site| FacetAttachment {
        facet_id: fid,
        arg,
        origin,
        site,
    };
    let attach_val = |set: &mut FacetSet, fid, arg, origin, site| {
        attach_checked(
            &reg,
            &arena,
            set,
            att_mk(fid, arg, origin, site),
            FacetTarget::VALUE,
            None,
            span,
        )
    };
    let mut set = FacetSet::new();
    let (_, out1) = attach_val(
        &mut set,
        units,
        FacetArg::Str("m/s".into()),
        FacetOrigin::Derived,
        Some(10),
    )
    .map_err(|d| format!("{d:?}"))?;
    assert_eq!(out1, AttachOutcome::Added);
    let derived_conflict = attach_val(
        &mut set,
        units,
        FacetArg::Str("km/h".into()),
        FacetOrigin::Written,
        Some(11),
    )
    .expect_err("derived unit conflict must be rejected");
    assert_eq!(derived_conflict.code.0, E_FACET_DUPLICATE_CONFLICT);
    assert!(derived_conflict.notes.iter().any(|n| n.contains(".to(")));

    // Written-vs-written conflict includes first-site note.
    let mut set_w = FacetSet::new();
    attach_val(
        &mut set_w,
        order,
        FacetArg::Atom("asc".into()),
        FacetOrigin::Written,
        Some(4),
    )
    .map_err(|d| format!("{d:?}"))?;
    let w_err = attach_val(
        &mut set_w,
        order,
        FacetArg::Atom("desc".into()),
        FacetOrigin::Written,
        Some(5),
    )
    .expect_err("written order conflict");
    assert!(w_err.notes.iter().any(|n| n.contains("site #4")));
    // Derived non-units conflict (no `.to` hint) and written conflict without site note.
    let mut set_extra = FacetSet::new();
    attach_val(
        &mut set_extra,
        taint,
        FacetArg::Atom("untrusted".into()),
        FacetOrigin::Derived,
        None,
    )
    .map_err(|d| format!("{d:?}"))?;
    let t_err = attach_val(
        &mut set_extra,
        taint,
        FacetArg::Atom("clean".into()),
        FacetOrigin::Written,
        None,
    )
    .expect_err("derived taint conflict");
    assert!(!t_err.notes.iter().any(|n| n.contains(".to(")));
    attach_val(
        &mut set_extra,
        order,
        FacetArg::Atom("asc".into()),
        FacetOrigin::Written,
        None,
    )
    .map_err(|d| format!("{d:?}"))?;
    let w_nosite = attach_val(
        &mut set_extra,
        order,
        FacetArg::Atom("desc".into()),
        FacetOrigin::Written,
        None,
    )
    .expect_err("written no-site conflict");
    assert!(w_nosite.notes.is_empty());
    // Repeatable validator error propagation via `attach_checked_with_validator`.
    let mut reg_rep = FacetRegistry::with_prelude();
    let rep_id = reg_rep.register_facet(FacetDef::new(FacetDefInput {
        name: "export_v".into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: FiniteLattice::trivial("t"),
        has_holds: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: true,
    })?)?;
    let mut set_rep = FacetSet::new();
    let site = AttachmentSite {
        written_target: FacetTarget::FUNCTION,
        target_ty: None,
        span,
    };
    let reject_pair = |_: &FacetArg, _: &FacetArg| Err("duplicate symbol".to_owned());
    let att_rep = |s: &str| att_mk(rep_id, FacetArg::Str(s.into()), FacetOrigin::Written, None);
    attach_checked_with_validator(
        &reg_rep,
        &arena,
        &mut set_rep,
        att_rep("a"),
        site,
        Some(&reject_pair),
    )
    .map_err(|d| format!("{d:?}"))?;
    assert_eq!(
        attach_checked_with_validator(
            &reg_rep,
            &arena,
            &mut set_rep,
            att_rep("b"),
            site,
            Some(&reject_pair)
        )
        .expect_err("repeatable pair rejected")
        .code
        .0,
        E_FACET_DUPLICATE_CONFLICT
    );

    // `without` validation (§2.3.5): units/order/names removable; taint/bits non-removable; type forbidden.
    apply_without_checked(
        &reg,
        &mut set,
        units,
        &FacetArg::Str("m/s".into()),
        false,
        span,
    )
    .map_err(|d| format!("{d:?}"))?;
    apply_without_checked(
        &reg,
        &mut set_w,
        order,
        &FacetArg::Atom("asc".into()),
        false,
        span,
    )
    .map_err(|d| format!("{d:?}"))?;
    attach_checked(
        &reg,
        &arena,
        &mut set_w,
        att_mk(
            names,
            FacetArg::Str("row".into()),
            FacetOrigin::Written,
            None,
        ),
        FacetTarget::VALUE,
        None,
        span,
    )
    .map_err(|d| format!("{d:?}"))?;
    assert_eq!(
        apply_without_checked(
            &reg,
            &mut set_w,
            names,
            &FacetArg::Str("row".into()),
            true,
            span
        )
        .expect_err("without on type")
        .code
        .0,
        E_FACET_INVALID_WITHOUT
    );
    assert_eq!(
        apply_without_checked(&reg, &mut set_w, bits, &FacetArg::Int(32), false, span)
            .expect_err("non-removable bits")
            .code
            .0,
        E_FACET_INVALID_WITHOUT
    );
    apply_without_checked(
        &reg,
        &mut set_w,
        names,
        &FacetArg::Str("row".into()),
        false,
        span,
    )
    .map_err(|d| format!("{d:?}"))?;

    // `@export` repeatable set collapse + conflicting symbol rejection (§2.3.3).
    let exp = |s: &str, a: &str| ExportEntry {
        symbol: s.into(),
        abi: a.into(),
    };
    let exports_ok = validate_export_repeatable_set(
        &[
            exp("zed_add_i64", "c(i64)"),
            exp("zed_add_f64", "c(f64)"),
            exp("zed_add_i64", "c(i64)"),
        ],
        span,
    )
    .map_err(|d| format!("{d:?}"))?;
    assert_eq!(exports_ok.len(), 2);

    let export_clash =
        validate_export_repeatable_set(&[exp("zed_add", "c(i64)"), exp("zed_add", "c(f64)")], span)
            .expect_err("duplicate C symbol must be rejected");
    assert_eq!(export_clash.code.0, E_FACET_DUPLICATE_CONFLICT);
    Ok(())
}

fn make_hint_facet(
    name: &str,
    lattice: FiniteLattice,
) -> Result<FacetDef, Box<dyn std::error::Error>> {
    Ok(FacetDef::new(FacetDefInput {
        name: name.into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice,
        has_holds: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?)
}

fn make_red(
    name: &str,
    of: FacetId,
    from: FacetId,
    of_len: u16,
    from_len: u16,
    table: Vec<u16>,
) -> Result<ReductionDef, Box<dyn std::error::Error>> {
    Ok(ReductionDef::new(ReductionDefInput {
        name: name.into(),
        of,
        from,
        of_len,
        from_len,
        table,
    })?)
}

#[test]
fn apply_reductions_fixpoint_is_deterministic_and_rejects_non_monotone() -> TestRes {
    let span = Span::synthetic();
    let chain3 = FiniteLattice::chain(vec!["bot".into(), "mid".into(), "top".into()])?;
    let f_a = make_hint_facet("fa", chain3.clone())?;
    let f_b = make_hint_facet("fb", chain3.clone())?;
    let f_c = make_hint_facet("fc", chain3.clone())?;

    // Chain of monotone reductive refinements:
    // r_ab: fa := min(fa, fb) [3x3], r_bc: fb := min(fb, fc) [3x3], r_ca: fc := min(fc, fa) [3x3]
    let min_table = vec![0, 0, 0, 0, 1, 1, 0, 1, 2];
    let r_ab = make_red("r_ab", f_a.id, f_b.id, 3, 3, min_table.clone())?;
    let r_bc = make_red("r_bc", f_b.id, f_c.id, 3, 3, min_table.clone())?;
    let r_ca = make_red("r_ca", f_c.id, f_a.id, 3, 3, min_table)?;
    assert!(is_reduction_monotone(&r_ab, &chain3, &chain3));
    assert!(!is_reduction_monotone(
        &r_ab,
        &FiniteLattice::trivial("only"),
        &chain3
    ));

    // All 6 permutations of registering (r_ab, r_bc, r_ca) MUST yield identical traces & final states!
    let perms = [
        [&r_ab, &r_bc, &r_ca],
        [&r_ab, &r_ca, &r_bc],
        [&r_bc, &r_ab, &r_ca],
        [&r_bc, &r_ca, &r_ab],
        [&r_ca, &r_ab, &r_bc],
        [&r_ca, &r_bc, &r_ab],
    ];
    let mut init = FastHashMap::default();
    init.insert(f_a.id, 2u16);
    init.insert(f_b.id, 2u16);
    init.insert(f_c.id, 0u16);

    let mut first_report = None;
    for perm in perms {
        let mut reg = FacetRegistry::empty();
        reg.register_facet(f_a.clone())?;
        reg.register_facet(f_b.clone())?;
        reg.register_facet(f_c.clone())?;
        for r in perm {
            reg.register_reduction((*r).clone())?;
        }
        let rep = apply_reductions(&reg, &init, span).map_err(|d| format!("{d:?}"))?;
        assert_eq!(rep.state.get(&f_a.id), Some(&0));
        assert_eq!(rep.state.get(&f_b.id), Some(&0));
        assert_eq!(rep.state.get(&f_c.id), Some(&0));
        assert!(rep.applied.len() <= rep.max_possible_descents);
        if let Some(ref prev) = first_report {
            assert_eq!(
                &rep, prev,
                "reduction order depended on registration order!"
            );
        } else {
            first_report = Some(rep);
        }
    }

    let flat = FiniteLattice::flat(vec!["left".into(), "right".into()], "top")?;
    let f_flat = make_hint_facet("flat_t", flat)?;
    let f_trig = make_hint_facet("trig", FiniteLattice::trivial("t"))?;
    let r_step1 = make_red("step1", f_a.id, f_trig.id, 3, 1, vec![0, 1, 1])?;
    let r_step0 = make_red("step0", f_a.id, f_trig.id, 3, 1, vec![0, 0, 0])?;
    let mut s_tr = FastHashMap::default();
    s_tr.insert(f_a.id, 2);
    s_tr.insert(f_trig.id, 0);
    let mut reg1 = FacetRegistry::empty();
    reg1.register_facet(f_a.clone())?;
    reg1.register_facet(f_trig.clone())?;
    reg1.register_reduction(r_step1.clone())?;
    reg1.register_reduction(r_step0.clone())?;
    let mut reg2 = FacetRegistry::empty();
    reg2.register_facet(f_a.clone())?;
    reg2.register_facet(f_trig.clone())?;
    reg2.register_reduction(r_step0)?;
    reg2.register_reduction(r_step1)?;
    assert_eq!(
        apply_reductions(&reg1, &s_tr, span).map_err(|d| format!("{d:?}"))?,
        apply_reductions(&reg2, &s_tr, span).map_err(|d| format!("{d:?}"))?
    );

    // Non-monotone reduction refused.
    let mut reg_nm = FacetRegistry::empty();
    reg_nm.register_facet(f_flat.clone())?;
    reg_nm.register_facet(f_trig.clone())?;
    reg_nm.register_reduction(make_red(
        "bad_nm",
        f_flat.id,
        f_trig.id,
        3,
        1,
        vec![0, 1, 0],
    )?)?;
    let mut st_nm = FastHashMap::default();
    st_nm.insert(f_flat.id, 2);
    st_nm.insert(f_trig.id, 0);
    assert_eq!(
        apply_reductions(&reg_nm, &st_nm, span)
            .expect_err("non-monotone")
            .code
            .0,
        E_FACET_REDUCTION_NON_MONOTONE
    );

    // Monotone but non-reductive (climbs upward: 0 -> 1, 1 -> 2, 2 -> 2) refused.
    let mut reg_nr = FacetRegistry::empty();
    reg_nr.register_facet(f_a.clone())?;
    reg_nr.register_facet(f_trig.clone())?;
    reg_nr.register_reduction(make_red(
        "climb_up",
        f_a.id,
        f_trig.id,
        3,
        1,
        vec![1, 2, 2],
    )?)?;
    let mut st_up = FastHashMap::default();
    st_up.insert(f_a.id, 0);
    st_up.insert(f_trig.id, 0);
    assert_eq!(
        apply_reductions(&reg_nr, &st_up, span)
            .expect_err("non-reductive")
            .code
            .0,
        E_FACET_REDUCTION_NON_MONOTONE
    );

    // Unknown facet and out-of-range element errors.
    let mut st_bad = FastHashMap::default();
    st_bad.insert(FacetId(Hasher::with_domain("missing").finish()), 0);
    assert_eq!(
        apply_reductions(&reg_nr, &st_bad, span)
            .expect_err("unknown")
            .code
            .0,
        E_FACET_REDUCTION_NON_MONOTONE
    );
    let mut st_oob = FastHashMap::default();
    st_oob.insert(f_a.id, 9);
    assert_eq!(
        apply_reductions(&reg_nr, &st_oob, span)
            .expect_err("oob")
            .code
            .0,
        E_FACET_REDUCTION_NON_MONOTONE
    );
    Ok(())
}
