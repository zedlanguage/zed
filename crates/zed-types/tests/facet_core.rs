//! Comprehensive unit and property tests for `zed_types::facet`
//! (`design/04-04 §2` & `§3`): finite-lattice 9-law verification, all 24 prelude facets,
//! all 34 language-defined facts, content-addressed `FacetId`/`ReductionId`
//! permutation invariance, and `FacetSet` attachment/repeatability/`without` rules.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_hash::Hasher;
use zed_types::{
    AttachOutcome, FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetError, FacetId,
    FacetKind, FacetOpBinary, FacetOpUnary, FacetOrigin, FacetRegistry, FacetSet, FacetTarget,
    FiniteLattice, LangFactCategory, LatticeLawKind, PRELUDE_FACET_COUNT, PrintedForm,
    ReductionDef, ReductionDefInput, TransferClass, TypeChangeKind, language_defined_facts,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sample_user_facet(
    name: &str,
    kind: FacetKind,
    removable: bool,
    repeatable: bool,
) -> Result<FacetDef, FacetError> {
    let lat = FiniteLattice::flat(vec!["a".to_owned(), "b".to_owned()], "top")?;
    FacetDef::new(FacetDefInput {
        name: name.to_owned(),
        kind,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat,
        has_holds: kind == FacetKind::Evidence,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        type_change: TypeChangeKind::Identity,
        removable,
        repeatable,
    })
}

#[test]
fn prelude_24_facets_and_34_language_facts_match_spec() -> TestRes {
    let reg = FacetRegistry::with_prelude();
    assert_eq!(reg.facet_count(), PRELUDE_FACET_COUNT);
    assert_eq!(PRELUDE_FACET_COUNT, 25);

    let expected_names = [
        "units",
        "assumedUnits",
        "taint",
        "inexact",
        "precision",
        "order",
        "names",
        "reducer",
        "bits",
        "endian",
        "layout",
        "store",
        "mustConsume",
        "associative",
        "commutative",
        "idempotent",
        "idempotentWrite",
        "injective",
        "cost",
        "fused",
        "memoized",
        "memoizationArena",
        "noalloc",
        "preallocated",
        "stack",
    ];
    let removable_expected: BTreeSet<&str> = ["units", "names", "order"].into_iter().collect();
    let evidence_expected: BTreeSet<&str> = [
        "associative",
        "commutative",
        "idempotent",
        "idempotentWrite",
        "injective",
    ]
    .into_iter()
    .collect();

    let mut ids = BTreeSet::new();
    for name in expected_names {
        let def = reg
            .get_by_name(name)
            .ok_or_else(|| format!("missing prelude facet {name}"))?;
        assert!(ids.insert(def.id), "duplicate FacetId for {name}");
        assert_eq!(reg.id_by_name(name), Some(def.id));
        assert_eq!(reg.get_by_id(def.id), Some(def));
        assert_eq!(
            def.removable,
            removable_expected.contains(name),
            "removable mismatch on {name}"
        );
        assert_eq!(
            def.kind == FacetKind::Evidence,
            evidence_expected.contains(name),
            "evidence kind mismatch on {name}"
        );
        assert_eq!(def.has_holds, evidence_expected.contains(name));
        assert!(!def.repeatable);
        assert!(!def.targets.is_empty());
        assert_eq!(def.printed_form.for_type_position(), PrintedForm::With);
        def.lattice.verify_laws()?;
    }

    // `order` is #semantic but never enters value equality (§2.1, §5).
    let order = reg.get_by_name("order").ok_or("missing order")?;
    let units = reg.get_by_name("units").ok_or("missing units")?;
    let taint = reg.get_by_name("taint").ok_or("missing taint")?;
    let assoc = reg
        .get_by_name("associative")
        .ok_or("missing associative")?;
    let cost = reg.get_by_name("cost").ok_or("missing cost")?;
    assert_eq!(order.kind, FacetKind::Semantic);
    assert!(!order.enters_value_equality());
    assert!(units.enters_value_equality());
    assert!(taint.enters_value_equality());
    assert!(!assoc.enters_value_equality());
    assert!(assoc.kind.is_compile_time_only_read());
    assert!(!units.kind.is_compile_time_only_read());
    assert!(!cost.enters_value_equality());
    assert!(!units.targets.contains(FacetTarget::FUNCTION));
    assert!(taint.targets.contains(FacetTarget::FUNCTION));
    assert!(cost.targets.contains(FacetTarget::FUNCTION));

    // Language-defined facts table (§2.4 + §5.9): 35 facts across 5 categories, `@export` sole repeatable.
    let lfs = language_defined_facts();
    assert_eq!(lfs.len(), 35);
    let repeatable_lfs: Vec<&str> = lfs
        .iter()
        .filter(|f| f.repeatable)
        .map(|f| f.name)
        .collect();
    assert_eq!(repeatable_lfs, vec!["export"]);
    for lf in lfs {
        assert_eq!(reg.lookup_lang_fact(lf.name), Some(lf));
    }
    let timeout = reg.lookup_lang_fact("timeout").ok_or("missing timeout")?;
    assert_eq!(timeout.category, LangFactCategory::Effects);
    assert_eq!(timeout.union_result_atom, Some("timeout"));
    assert_eq!(
        reg.lookup_lang_fact("assume").map(|f| f.category),
        Some(LangFactCategory::Trust)
    );
    assert_eq!(
        reg.lookup_lang_fact("measure").map(|f| f.category),
        Some(LangFactCategory::Proof)
    );
    assert_eq!(
        reg.lookup_lang_fact("approx").map(|f| f.category),
        Some(LangFactCategory::Numerics)
    );
    assert_eq!(
        reg.lookup_lang_fact("idempotentWrite").map(|f| f.category),
        Some(LangFactCategory::Effects)
    );
    assert!(reg.lookup_lang_fact("not_a_lang_fact").is_none());
    Ok(())
}

#[test]
fn finite_lattice_all_nine_laws_and_table_errors() -> TestRes {
    // Valid lattices: trivial, chain, flat.
    let triv = FiniteLattice::trivial("only");
    assert_eq!(triv.len(), 1);
    assert!(!triv.is_empty());
    assert_eq!(triv.top(), 0);
    assert_eq!(triv.elem_name(0), Some("only"));
    assert_eq!(triv.elem_index("only"), Some(0));
    assert_eq!(triv.elem_index("missing"), None);
    triv.verify_laws()?;

    let chain = FiniteLattice::chain(vec!["clean".to_owned(), "untrusted".to_owned()])?;
    assert!(chain.has_meet());
    assert_eq!(chain.meet(0, 1), Some(Some(0)));
    assert_eq!(chain.join(0, 1), 1);
    assert_eq!(chain.widen(0, 1), 1);
    assert_eq!(chain.narrow(1, 0), 0);
    chain.verify_laws()?;

    let flat = FiniteLattice::flat(vec!["even".to_owned(), "odd".to_owned()], "either")?;
    assert_eq!(flat.meet(0, 1), Some(None));
    assert_eq!(flat.meet(0, 2), Some(Some(0)));
    assert_eq!(flat.meet(2, 1), Some(Some(1)));
    assert_eq!(flat.join(0, 1), 2);
    flat.verify_laws()?;

    // Malformed lattice construction errors.
    assert!(matches!(
        FiniteLattice::chain(Vec::new()),
        Err(FacetError::EmptyLattice)
    ));
    assert!(matches!(
        FiniteLattice::new(vec![], 0, vec![], vec![], None, None, None),
        Err(FacetError::EmptyLattice)
    ));
    assert!(matches!(
        FiniteLattice::new(vec!["a".into()], 1, vec![true], vec![0], None, None, None),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    assert!(matches!(
        FiniteLattice::new(vec!["a".into()], 0, vec![], vec![0], None, None, None),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    assert!(matches!(
        FiniteLattice::new(vec!["a".into()], 0, vec![true], vec![5], None, None, None),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    assert!(matches!(
        FiniteLattice::new(
            vec!["a".into()],
            0,
            vec![true],
            vec![0],
            Some(vec![]),
            None,
            None
        ),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    assert!(matches!(
        FiniteLattice::new(
            vec!["a".into()],
            0,
            vec![true],
            vec![0],
            Some(vec![Some(2)]),
            None,
            None
        ),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    assert!(matches!(
        FiniteLattice::new(
            vec!["a".into()],
            0,
            vec![true],
            vec![0],
            None,
            Some(vec![]),
            None
        ),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    assert!(matches!(
        FiniteLattice::new(
            vec!["a".into()],
            0,
            vec![true],
            vec![0],
            None,
            None,
            Some(vec![2])
        ),
        Err(FacetError::MalformedLatticeTable { .. })
    ));

    // 1. Reflexive violation.
    let bad_refl = FiniteLattice::new(vec!["a".into()], 0, vec![false], vec![0], None, None, None)?;
    assert!(matches!(
        bad_refl.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::Reflexive,
            ..
        })
    ));

    // 2. TopAbove violation.
    let bad_top = FiniteLattice::new(
        vec!["a".into(), "b".into()],
        1,
        vec![true, false, false, true],
        vec![0, 1, 1, 1],
        None,
        None,
        None,
    )?;
    assert!(matches!(
        bad_top.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::TopAbove,
            ..
        })
    ));

    // 3. Antisymmetric violation.
    let bad_anti = FiniteLattice::new(
        vec!["a".into(), "b".into()],
        1,
        vec![true, true, true, true],
        vec![1, 1, 1, 1],
        None,
        None,
        None,
    )?;
    assert!(matches!(
        bad_anti.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::Antisymmetric,
            ..
        })
    ));

    // 4. Transitive violation: 0 <= 1, 1 <= 2, 0 <= 2 false (with top=2? set top=3!).
    let bad_trans = FiniteLattice::new(
        vec!["a".into(), "b".into(), "c".into(), "top".into()],
        3,
        vec![
            true, true, false, true, // a <= b, a <= top, !a <= c
            false, true, true, true, // b <= c, b <= top
            false, false, true, true, // c <= top
            false, false, false, true, // top
        ],
        vec![3; 16],
        None,
        None,
        None,
    )?;
    assert!(matches!(
        bad_trans.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::Transitive,
            ..
        })
    ));

    // 5. JoinAbove violation.
    let bad_ja = FiniteLattice::new(
        vec!["a".into(), "b".into()],
        1,
        vec![true, true, false, true],
        vec![0, 0, 0, 1],
        None,
        None,
        None,
    )?;
    assert!(matches!(
        bad_ja.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::JoinAbove,
            ..
        })
    ));

    // 6. JoinLeast violation: 3-chain where join(0, 1) = 2 instead of 1.
    let bad_jl = FiniteLattice::new(
        vec!["0".into(), "1".into(), "2".into()],
        2,
        vec![true, true, true, false, true, true, false, false, true],
        vec![0, 2, 2, 2, 1, 2, 2, 2, 2],
        None,
        None,
        None,
    )?;
    assert!(matches!(
        bad_jl.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::JoinLeast,
            ..
        })
    ));

    // 7. WidenAbove violation.
    let bad_w = FiniteLattice::new(
        vec!["0".into(), "1".into()],
        1,
        vec![true, true, false, true],
        vec![0, 1, 1, 1],
        None,
        Some(vec![0, 0, 0, 1]),
        None,
    )?;
    assert!(matches!(
        bad_w.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::WidenAbove,
            ..
        })
    ));

    // 8. NarrowBetween violation: le(0, 1), narrow(1, 0) = 2 not <= 1.
    let bad_nr = FiniteLattice::new(
        vec!["0".into(), "1".into(), "2".into()],
        2,
        vec![true, true, true, false, true, true, false, false, true],
        vec![0, 1, 2, 1, 1, 2, 2, 2, 2],
        None,
        None,
        Some(vec![0, 1, 2, 2, 1, 2, 0, 1, 2]),
    )?;
    assert!(matches!(
        bad_nr.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::NarrowBetween,
            ..
        })
    ));

    // 9. MeetGreatest violations: (#empty when lower bound exists, non-lower-bound, non-greatest).
    let bad_m_empty = FiniteLattice::new(
        vec!["0".into(), "1".into()],
        1,
        vec![true, true, false, true],
        vec![0, 1, 1, 1],
        Some(vec![Some(0), None, None, Some(1)]),
        None,
        None,
    )?;
    assert!(matches!(
        bad_m_empty.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::MeetGreatest,
            ..
        })
    ));
    let bad_m_high = FiniteLattice::new(
        vec!["0".into(), "1".into()],
        1,
        vec![true, true, false, true],
        vec![0, 1, 1, 1],
        Some(vec![Some(0), Some(1), Some(0), Some(1)]),
        None,
        None,
    )?;
    assert!(matches!(
        bad_m_high.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::MeetGreatest,
            ..
        })
    ));
    let bad_m_small = FiniteLattice::new(
        vec!["0".into(), "1".into(), "2".into()],
        2,
        vec![true, true, true, false, true, true, false, false, true],
        vec![0, 1, 2, 1, 1, 2, 2, 2, 2],
        Some(vec![
            Some(0),
            Some(0),
            Some(0),
            Some(0),
            Some(1),
            Some(0), // meet(1, 2) = 0, but 1 <= 1 && 1 <= 2 and !1 <= 0
            Some(0),
            Some(0),
            Some(2),
        ]),
        None,
        None,
    )?;
    assert!(matches!(
        bad_m_small.verify_laws(),
        Err(FacetError::LatticeLawViolation {
            law: LatticeLawKind::MeetGreatest,
            ..
        })
    ));
    Ok(())
}

#[test]
fn facet_def_invariants_display_and_arg_hashing() -> TestRes {
    // `(has_holds) == (kind == Evidence)`
    assert!(matches!(
        FacetDef::new(FacetDefInput {
            name: "bad_ev".into(),
            kind: FacetKind::Evidence,
            transfer_class: TransferClass::EvidenceHint,
            lattice: FiniteLattice::trivial("t"),
            has_holds: false,
            printed_form: PrintedForm::Annotation,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::Identity,
            removable: false,
            repeatable: false,
        }),
        Err(FacetError::InvalidHoldsContract { .. })
    ));
    assert!(matches!(
        FacetDef::new(FacetDefInput {
            name: "bad_sem".into(),
            kind: FacetKind::Semantic,
            transfer_class: TransferClass::Flow,
            lattice: FiniteLattice::trivial("t"),
            has_holds: true,
            printed_form: PrintedForm::With,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::Identity,
            removable: false,
            repeatable: false,
        }),
        Err(FacetError::InvalidHoldsContract { .. })
    ));
    // `!(repeatable && removable)`
    assert!(matches!(
        FacetDef::new(FacetDefInput {
            name: "both".into(),
            kind: FacetKind::Hint,
            transfer_class: TransferClass::EvidenceHint,
            lattice: FiniteLattice::trivial("t"),
            has_holds: false,
            printed_form: PrintedForm::With,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::UnionAtom("timeout".into()),
            removable: true,
            repeatable: true,
        }),
        Err(FacetError::RepeatableAndRemovable { .. })
    ));
    // Empty targets
    assert!(matches!(
        FacetDef::new(FacetDefInput {
            name: "notarget".into(),
            kind: FacetKind::Hint,
            transfer_class: TransferClass::EvidenceHint,
            lattice: FiniteLattice::trivial("t"),
            has_holds: false,
            printed_form: PrintedForm::With,
            targets: FacetTarget::NONE,
            type_change: TypeChangeKind::Identity,
            removable: false,
            repeatable: false,
        }),
        Err(FacetError::EmptyTargets { .. })
    ));

    // TypeChangeKind::UnionAtom affects FacetId content address.
    let f_id = FacetDef::new(FacetDefInput {
        name: "eval_tag".into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: FiniteLattice::trivial("t"),
        has_holds: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::EVAL,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let f_atom = FacetDef::new(FacetDefInput {
        name: "eval_tag".into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: FiniteLattice::trivial("t"),
        has_holds: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::EVAL,
        type_change: TypeChangeKind::UnionAtom("timeout".into()),
        removable: false,
        repeatable: false,
    })?;
    assert_ne!(f_id.id, f_atom.id);
    assert!(f_id.id.to_string().starts_with("facet:"));
    assert_eq!(FacetTarget::NONE.display_list(), "none");
    assert_eq!(
        FacetTarget::ALL.display_list(),
        "value | type | function | eval | port | decl"
    );
    assert!(FacetTarget::VALUE.intersects(FacetTarget::ALL));
    assert_eq!(FacetKind::Semantic.as_str(), "#semantic");
    assert_eq!(FacetKind::Evidence.as_str(), "#evidence");
    assert_eq!(FacetKind::Hint.as_str(), "#hint");
    for op in FacetOpUnary::ALL {
        assert!(op.as_str().starts_with('#'));
    }
    for op in FacetOpBinary::ALL {
        assert!(op.as_str().starts_with('#'));
    }

    // FacetArg Display & injective write_hash across all variants.
    let args = [
        FacetArg::Unit,
        FacetArg::Bool(true),
        FacetArg::Int(-7),
        FacetArg::Atom("clean".into()),
        FacetArg::Str("m/s".into()),
        FacetArg::LatticeElem(2),
        FacetArg::List(vec![FacetArg::Int(1), FacetArg::Int(2)]),
        FacetArg::Named(vec![
            ("a".into(), FacetArg::Bool(false)),
            ("b".into(), FacetArg::Str("x".into())),
        ]),
    ];
    let mut digests = BTreeSet::new();
    for a in &args {
        assert!(!a.to_string().is_empty());
        let mut h = Hasher::with_domain("test.facet.arg");
        a.write_hash(&mut h);
        assert!(digests.insert(h.finish()));
    }
    Ok(())
}

#[test]
fn registry_reduction_order_is_permutation_invariant() -> TestRes {
    let f1 = sample_user_facet("f1", FacetKind::Evidence, false, false)?;
    let f2 = sample_user_facet("f2", FacetKind::Evidence, false, false)?;
    let f3 = sample_user_facet("f3", FacetKind::Evidence, false, false)?;

    // Reduction construction errors.
    assert!(matches!(
        ReductionDef::new(ReductionDefInput {
            name: "z".into(),
            of: f1.id,
            from: f2.id,
            of_len: 0,
            from_len: 3,
            table: vec![],
        }),
        Err(FacetError::ReductionDomainMismatch { .. })
    ));
    assert!(matches!(
        ReductionDef::new(ReductionDefInput {
            name: "len".into(),
            of: f1.id,
            from: f2.id,
            of_len: 3,
            from_len: 3,
            table: vec![0; 4],
        }),
        Err(FacetError::ReductionDomainMismatch { .. })
    ));
    assert!(matches!(
        ReductionDef::new(ReductionDefInput {
            name: "oob".into(),
            of: f1.id,
            from: f2.id,
            of_len: 3,
            from_len: 3,
            table: vec![9; 9],
        }),
        Err(FacetError::ReductionDomainMismatch { .. })
    ));

    let r1 = ReductionDef::new(ReductionDefInput {
        name: "r1".into(),
        of: f1.id,
        from: f2.id,
        of_len: 3,
        from_len: 3,
        table: vec![0, 0, 0, 1, 1, 1, 0, 2, 2],
    })?;
    let r2 = ReductionDef::new(ReductionDefInput {
        name: "r2".into(),
        of: f1.id,
        from: f3.id,
        of_len: 3,
        from_len: 3,
        table: vec![0, 0, 0, 1, 1, 1, 2, 1, 2],
    })?;
    let r3 = ReductionDef::new(ReductionDefInput {
        name: "r3".into(),
        of: f2.id,
        from: f3.id,
        of_len: 3,
        from_len: 3,
        table: vec![0, 0, 0, 1, 1, 1, 2, 2, 2],
    })?;
    assert!(r1.id.to_string().starts_with("reduction:"));
    assert_eq!(r1.id.digest(), r1.id.0);
    assert_eq!(r1.apply(2, 0), Some(0));
    assert_eq!(r1.apply(9, 0), None);

    // Register in two reversed orders -> canonical `ordered_reductions` must match identically.
    let mut reg_a = FacetRegistry::empty();
    let id1 = reg_a.register_facet(f1.clone())?;
    assert_eq!(reg_a.register_facet(f1.clone())?, id1);
    reg_a.register_facet(f2.clone())?;
    reg_a.register_facet(f3.clone())?;
    reg_a.register_reduction(r1.clone())?;
    reg_a.register_reduction(r1.clone())?;
    reg_a.register_reduction(r2.clone())?;
    reg_a.register_reduction(r3.clone())?;

    let mut reg_b = FacetRegistry::empty();
    reg_b.register_facet(f3.clone())?;
    reg_b.register_facet(f2.clone())?;
    reg_b.register_facet(f1.clone())?;
    reg_b.register_reduction(r3.clone())?;
    reg_b.register_reduction(r2.clone())?;
    reg_b.register_reduction(r1.clone())?;

    assert_eq!(reg_a.reduction_count(), 3);
    assert_eq!(reg_a.reduction_by_id(r2.id), Some(&r2));
    let ord_a: Vec<_> = reg_a.ordered_reductions().map(|r| r.id).collect();
    let ord_b: Vec<_> = reg_b.ordered_reductions().map(|r| r.id).collect();
    assert_eq!(ord_a, ord_b);
    assert!(ord_a.windows(2).all(|w| w[0] < w[1]));
    assert_eq!(
        reg_a.ordered_reduction_ids_for(f1.id),
        reg_b.ordered_reduction_ids_for(f1.id)
    );
    assert_eq!(reg_a.ordered_reduction_ids_for(f3.id), Vec::new());

    // Duplicate name with different definition rejected; unknown facet rejected.
    let f1_diff = sample_user_facet("f1", FacetKind::Hint, true, false)?;
    assert!(matches!(
        reg_a.register_facet(f1_diff),
        Err(FacetError::DuplicateFacetName { .. })
    ));
    let bogus = FacetId(Hasher::with_domain("bogus").finish());
    let r_bad_id = ReductionDef::new(ReductionDefInput {
        name: "bad".into(),
        of: bogus,
        from: f2.id,
        of_len: 1,
        from_len: 3,
        table: vec![0, 0, 0],
    })?;
    assert!(matches!(
        reg_a.register_reduction(r_bad_id),
        Err(FacetError::UnknownFacet(_))
    ));
    let r_bad_dim = ReductionDef::new(ReductionDefInput {
        name: "bad_dim".into(),
        of: f1.id,
        from: f2.id,
        of_len: 2,
        from_len: 3,
        table: vec![0; 6],
    })?;
    assert!(matches!(
        reg_a.register_reduction(r_bad_dim),
        Err(FacetError::ReductionDomainMismatch { .. })
    ));
    Ok(())
}

#[test]
fn facet_set_attachment_repeatability_and_without() -> TestRes {
    let mut reg = FacetRegistry::with_prelude();
    let units = reg.id_by_name("units").ok_or("missing units")?;
    let taint = reg.id_by_name("taint").ok_or("missing taint")?;
    let rep_def = sample_user_facet("export_tag", FacetKind::Hint, false, true)?;
    let rep_id = reg.register_facet(rep_def)?;

    let mut set = FacetSet::new();
    assert!(set.is_empty());
    assert_eq!(
        set.attach(
            &reg,
            FacetAttachment {
                facet_id: units,
                arg: FacetArg::Str("m".into()),
                origin: FacetOrigin::Written,
                site: Some(1),
            },
            None,
        )?,
        AttachOutcome::Added
    );
    assert_eq!(set.len(), 1);
    assert!(set.contains_exact(units, &FacetArg::Str("m".into())));
    assert_eq!(
        set.get(units).map(|a| &a.arg),
        Some(&FacetArg::Str("m".into()))
    );

    // Idempotent identical duplicate collapses.
    assert_eq!(
        set.attach(
            &reg,
            FacetAttachment {
                facet_id: units,
                arg: FacetArg::Str("m".into()),
                origin: FacetOrigin::Written,
                site: Some(2),
            },
            None,
        )?,
        AttachOutcome::IdempotentDuplicate
    );
    // Conflicting duplicate rejected.
    assert!(matches!(
        set.attach(
            &reg,
            FacetAttachment {
                facet_id: units,
                arg: FacetArg::Str("s".into()),
                origin: FacetOrigin::Written,
                site: Some(3),
            },
            None,
        ),
        Err(FacetError::ContradictoryAttachment { .. })
    ));

    // `without` rules: reject on type, reject non-removable, reject wrong arg, accept exact arg.
    assert!(matches!(
        set.remove_without(&reg, units, &FacetArg::Str("m".into()), true),
        Err(FacetError::InvalidRemovalOnType { .. })
    ));
    assert!(matches!(
        set.remove_without(&reg, taint, &FacetArg::Atom("clean".into()), false),
        Err(FacetError::NotRemovable { .. })
    ));
    assert!(matches!(
        set.remove_without(&reg, units, &FacetArg::Str("km".into()), false),
        Err(FacetError::MissingForRemoval { .. })
    ));
    set.remove_without(&reg, units, &FacetArg::Str("m".into()), false)?;
    assert!(set.get(units).is_none());

    // Repeatable facet: unordered set semantics, idempotent collapse, pair validator rejection.
    let pair_check = |a: &FacetArg, b: &FacetArg| -> Result<(), String> {
        if let (FacetArg::List(xs), FacetArg::List(ys)) = (a, b)
            && xs.first() == ys.first()
        {
            return Err("duplicate export symbol".to_owned());
        }
        Ok(())
    };
    let e1 = FacetArg::List(vec![
        FacetArg::Str("sym_a".into()),
        FacetArg::Str("c".into()),
    ]);
    let e2 = FacetArg::List(vec![
        FacetArg::Str("sym_b".into()),
        FacetArg::Str("c".into()),
    ]);
    let e1_clash = FacetArg::List(vec![
        FacetArg::Str("sym_a".into()),
        FacetArg::Str("wasm".into()),
    ]);

    let mut set_a = FacetSet::new();
    set_a.attach(
        &reg,
        FacetAttachment {
            facet_id: rep_id,
            arg: e1.clone(),
            origin: FacetOrigin::Written,
            site: None,
        },
        Some(&pair_check),
    )?;
    assert_eq!(
        set_a.attach(
            &reg,
            FacetAttachment {
                facet_id: rep_id,
                arg: e1.clone(),
                origin: FacetOrigin::Written,
                site: None,
            },
            Some(&pair_check),
        )?,
        AttachOutcome::IdempotentDuplicate
    );
    set_a.attach(
        &reg,
        FacetAttachment {
            facet_id: rep_id,
            arg: e2.clone(),
            origin: FacetOrigin::Written,
            site: None,
        },
        Some(&pair_check),
    )?;
    assert!(matches!(
        set_a.attach(
            &reg,
            FacetAttachment {
                facet_id: rep_id,
                arg: e1_clash,
                origin: FacetOrigin::Written,
                site: None,
            },
            Some(&pair_check),
        ),
        Err(FacetError::ContradictoryRepeatablePair { .. })
    ));
    assert!(set_a.contains_exact(rep_id, &e1));
    assert_eq!(set_a.get_repeatable(rep_id).map(|v| v.len()), Some(2));
    assert!(set_a.get(rep_id).is_none());
    assert!(set_a.get_repeatable(units).is_none());

    // Canonical digest is insertion-order invariant across single and multi slots.
    let mut set_b = FacetSet::new();
    set_b.attach(
        &reg,
        FacetAttachment {
            facet_id: rep_id,
            arg: e2,
            origin: FacetOrigin::Written,
            site: None,
        },
        Some(&pair_check),
    )?;
    set_b.attach(
        &reg,
        FacetAttachment {
            facet_id: rep_id,
            arg: e1,
            origin: FacetOrigin::Written,
            site: None,
        },
        Some(&pair_check),
    )?;
    set_a.attach(
        &reg,
        FacetAttachment {
            facet_id: units,
            arg: FacetArg::Str("kg".into()),
            origin: FacetOrigin::Derived,
            site: None,
        },
        None,
    )?;
    set_b.attach(
        &reg,
        FacetAttachment {
            facet_id: units,
            arg: FacetArg::Str("kg".into()),
            origin: FacetOrigin::Derived,
            site: None,
        },
        None,
    )?;
    assert_eq!(set_a.canonical_digest(), set_b.canonical_digest());
    assert!(!set_a.contains_exact(taint, &FacetArg::Atom("clean".into())));

    // Unknown facet errors on attach & remove_without.
    let unknown = FacetId(Hasher::with_domain("unknown").finish());
    assert!(matches!(
        set_a.attach(
            &reg,
            FacetAttachment {
                facet_id: unknown,
                arg: FacetArg::Unit,
                origin: FacetOrigin::Written,
                site: None,
            },
            None,
        ),
        Err(FacetError::UnknownFacet(_))
    ));
    assert!(matches!(
        set_a.remove_without(&reg, unknown, &FacetArg::Unit, false),
        Err(FacetError::UnknownFacet(_))
    ));
    Ok(())
}

#[test]
fn finite_lattice_oob_accessors_and_flat_u16_max_bounds() -> TestRes {
    // Regression: flat 2D matrix accessors must reject `b >= n` without cross-row aliasing.
    let chain = FiniteLattice::chain(vec!["lo".into(), "hi".into()])?;
    assert!(!chain.le(0, 3));
    assert!(!chain.le(2, 0));
    assert_eq!(chain.join(0, 2), chain.top());
    assert_eq!(chain.widen(0, 2), chain.top());
    assert_eq!(chain.narrow(0, 3), 3);

    let flat = FiniteLattice::flat(vec!["even".into(), "odd".into()], "either")?;
    assert_eq!(flat.meet(0, 4), Some(None));
    assert_eq!(flat.meet(3, 0), Some(None));
    assert!(!flat.le(0, 4));
    assert_eq!(flat.join(0, 4), flat.top());

    // Regression: `flat` with `u16::MAX` atoms + top would yield `65536 > u16::MAX` elements.
    let too_many = vec![String::new(); usize::from(u16::MAX)];
    assert!(matches!(
        FiniteLattice::flat(too_many, "top"),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    let too_many_chain = vec![String::new(); usize::from(u16::MAX) + 1];
    assert!(matches!(
        FiniteLattice::chain(too_many_chain),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    let too_many_new = vec![String::new(); usize::from(u16::MAX) + 1];
    assert!(matches!(
        FiniteLattice::new(too_many_new, 0, Vec::new(), Vec::new(), None, None, None),
        Err(FacetError::MalformedLatticeTable { .. })
    ));
    Ok(())
}
