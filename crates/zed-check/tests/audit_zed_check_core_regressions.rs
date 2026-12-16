//! Adversarial soundness, security, and DoS regression tests for core `zed-check` subsystems.

#![forbid(unsafe_code)]

use std::time::Instant;

use zed_check::codec::CodecClass;
use zed_check::facet::{FacetLawKind, FiniteFacetSpec, verify_facet_laws};
use zed_check::facet_wire::scan_facet_use;
use zed_check::ports::{PortCommitStrength, check_port_descriptor};
use zed_check::quant::derive_required_int_bits;
use zed_check::unit_check::{
    BinaryUnitOp, ConstNumericVal, GradedUnit, LogBase, NumericKind, PolyParamSpec, PolyUnitScheme,
    PolyUnitType, QuantityType, RescaleSite, UnaryUnitOp, Unit, UnitCheckEnv, UnitOrigin, UnitTerm,
    UnitVarId, UnitVec, check_arg_rescale, check_binary_op, check_unary_op, instantiate_poly_call,
};
use zed_check::{
    E_UNCONSUMED_RESOURCE, check_unit, parse_must_consume_facet, standard_prelude_with_collections,
};
use zed_diag::Severity;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary, FacetTarget, FiniteLattice,
    PrintedForm, TransferClass, TypeChangeKind,
};

fn error_codes(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors on `{src}`: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

#[test]
fn where_refine_nested_container_and_static_card_dedup() {
    let bad_nested = r#"
        type Pos = (x: int where x > 0);
        type NonNeg = (x: int where x >= 0);
        f(xs: [[NonNeg]]) -> [[Pos]] = xs;
    "#;
    assert!(
        !error_codes(bad_nested).is_empty(),
        "nested [[NonNeg]] -> [[Pos]] must be rejected"
    );

    let bad_dup_set = r#"
        type TwoSet = Set(int)[card == 2];
        f() -> TwoSet = {1, 1};
    "#;
    assert!(
        !error_codes(bad_dup_set).is_empty(),
        "duplicate set literal {{1, 1}} must not satisfy card == 2"
    );

    let bad_var_set = r#"
        type TwoSet = Set(int)[card == 2];
        f(x: int, y: int) -> TwoSet = {x, y};
    "#;
    assert!(
        !error_codes(bad_var_set).is_empty(),
        "dynamic set literal {{x, y}} must not satisfy card == 2"
    );

    let ok_distinct = r#"
        type TwoSet = Set(int)[card == 2];
        type TwoMap = Map(Utf8String, int)[card == 2];
        f() -> TwoSet = {1, 2};
        g() -> TwoMap = {"a" -> 1, "b" -> 2};
    "#;
    let ok_errs = error_codes(ok_distinct);
    assert!(
        ok_errs.is_empty(),
        "distinct literal set/map should satisfy card == 2, got: {ok_errs:?}"
    );
}

#[test]
fn unit_check_folded_const_bounds_poly_compound_kind_and_log_int_div() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude units");
    let sp = Span::synthetic();

    // 1. Constant-folded 1000 mm -> 1 m must update int_bounds to [1, 1], not [1000, 1000].
    let mm = env.resolve_unit_text("mm", &mut interner, sp).expect("mm");
    let m = env.resolve_unit_text("m", &mut interner, sp).expect("m");
    let arg = QuantityType {
        numeric: NumericKind::Int,
        unit: Some(GradedUnit::strict(mm)),
        origin: UnitOrigin::Written,
        written: None,
        const_val: Some(ConstNumericVal::Int(Int::from(1000))),
        int_bounds: Some((Int::from(1000), Int::from(1000))),
    };
    let checked = check_arg_rescale(
        &env,
        &arg,
        Some(&GradedUnit::strict(m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &interner,
        sp,
    )
    .expect("1000 mm -> 1 m");
    assert_eq!(
        checked.result.int_bounds,
        Some((Int::from(1), Int::from(1)))
    );

    // 2. Polymorphic compound unit term (u * s) must reject kinded argument (m #length).
    let s = env.resolve_unit_text("s", &mut interner, sp).expect("s");
    let kind_sym = interner.intern("length");
    let mut m_kinded = m;
    m_kinded.kind = Some(kind_sym);
    let compound_term = UnitTerm {
        known: s.vec,
        vars: vec![(UnitVarId(0), Rat::one())],
    };
    let scheme = PolyUnitScheme {
        name: interner.intern("f"),
        quantified_vars: vec![UnitVarId(0)],
        product_vars: FastHashSet::default(),
        params: vec![PolyParamSpec {
            name: interner.intern("x"),
            numeric: NumericKind::F64,
            unit: PolyUnitType::term(compound_term, None),
            assumed: false,
        }],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::concrete(Unit::one()),
        ret_assumed: false,
    };
    let poly_arg = QuantityType {
        numeric: NumericKind::F64,
        unit: Some(GradedUnit::strict(m_kinded)),
        origin: UnitOrigin::Written,
        written: None,
        const_val: None,
        int_bounds: None,
    };
    let poly_err = instantiate_poly_call(&env, &scheme, &[poly_arg], &interner, sp);
    assert!(
        poly_err.is_err(),
        "compound polymorphic unit parameter must reject kinded unit argument"
    );

    // 3. IntDiv on logarithmic unit (log(m) // 2) must be rejected.
    let m2 = env.resolve_unit_text("m", &mut interner, sp).expect("m");
    let m_qty = QuantityType {
        numeric: NumericKind::F64,
        unit: Some(GradedUnit::strict(m2)),
        origin: UnitOrigin::Written,
        written: None,
        const_val: None,
        int_bounds: None,
    };
    let lhs = check_unary_op(
        &env,
        &UnaryUnitOp::Log(LogBase::Natural),
        &m_qty,
        &interner,
        sp,
    )
    .expect("log(m)");
    let rhs = QuantityType {
        numeric: NumericKind::Int,
        unit: Some(GradedUnit::strict(Unit::one())),
        origin: UnitOrigin::Written,
        written: None,
        const_val: Some(ConstNumericVal::Int(Int::from(2))),
        int_bounds: Some((Int::from(2), Int::from(2))),
    };
    let log_err = check_binary_op(&env, BinaryUnitOp::IntDiv, &lhs, &rhs, &interner, sp);
    assert!(
        log_err.is_err(),
        "BinaryUnitOp::IntDiv on log unit dB must be rejected"
    );
}

#[test]
fn ports_facets_bound_precedence_and_duplicate_must_consume() {
    for bad_bound in [
        "f(p: int) = p with bound(0);",
        "f(p: int) = p with bound(-1);",
        "f(p: int) = p with portKind(#output) with bound(-1);",
    ] {
        let errs = error_codes(bad_bound);
        assert!(
            errs.iter()
                .any(|c| c == "E_PORT_CONTRACT" || c == "E_TYPE_MISMATCH"),
            "expected port/bound error for `{bad_bound}`, got {errs:?}"
        );
    }

    let outer_raw = "f(p: int) = p with commit(#transactional) with commit(#raw) with retry(3);";
    let mut it2 = Interner::new();
    let (_p2, _r2, t2) = zed_check::check_module_source(FileId(0), outer_raw, &mut it2);
    let errs_raw: Vec<String> = t2
        .diags
        .as_slice()
        .iter()
        .map(|d| format!("{}:{}", d.code.as_str(), d.headline))
        .collect();
    assert!(
        errs_raw
            .iter()
            .any(|c| c.contains("retry") && c.contains("#raw")),
        "outer commit(#raw) with retry must be rejected, got {errs_raw:?}"
    );

    let mut interner = Interner::new();
    let src = r#"f() { x = 1 with mustConsume(by: [a], else: "m1") with mustConsume(by: [b], else: "m2"); _ = x; }"#;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let tag = interner.intern("res");
    let mut saw_dup_err = false;
    for i in 0..parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(i as u32);
        if let Err(d) = parse_must_consume_facet(&parsed.arena, eid, tag, &interner)
            && d.code.0 == E_UNCONSUMED_RESOURCE
            && d.headline.contains("duplicate")
        {
            saw_dup_err = true;
        }
    }
    assert!(saw_dup_err, "duplicate mustConsume facet must be rejected");

    let spec = zed_check::ports::PortSpec {
        name: interner.intern("out"),
        direction: zed_check::ports::PortDirection::OutStream,
        kind: zed_check::ports::PortKind::Output,
        commit_strength: PortCommitStrength::Raw,
        commutes: zed_check::ports::Commutes::None,
        overflow: None,
        bound: Some(0),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: false,
        failure_action: zed_check::ports::PortFailureAction::Bubble,
        is_log: false,
        span: Span::synthetic(),
    };
    assert!(!check_port_descriptor(&spec, false, &interner).is_empty());
}

#[test]
fn stream_ops_receiver_bounds_overlap_and_big_negative_literal() {
    let cases = [
        ("non-array delay receiver", "f() = delay(42, 1);"),
        ("non-array filter receiver", "f() = zset_filter(42, 0, 0);"),
        ("non-array window receiver", "f() = window(42, 4);"),
        (
            "non-array sliding_window receiver",
            "f() = sliding_window(42, 4, 2);",
        ),
        (
            "non-array nested_fix receiver",
            "f() = nested_fix(42, [], 1);",
        ),
        (
            "non-array wave_advance receiver",
            "f() = wave_advance(42, 0, 0);",
        ),
        (
            "delay depth > 65536",
            "f(s: [[(int, int, int)]]) = delay(s, 65537);",
        ),
        (
            "sliding_window overlap > 1024",
            "f(s: [[(int, int, int)]]) = sliding_window(s, 2000, 1);",
        ),
        (
            "huge negative delay depth",
            "f(s: [[(int, int, int)]]) = delay(s, -9223372036854775809);",
        ),
        (
            "huge negative window width",
            "f(s: [[(int, int, int)]]) = window(s, -9223372036854775809);",
        ),
        (
            "huge negative nested_fix steps",
            "f(s: [[(int, int, int)]], z: [(int, int, int)]) = nested_fix(s, z, -9223372036854775809);",
        ),
    ];
    for (label, src) in cases {
        assert!(
            !error_codes(src).is_empty(),
            "{label} must emit a type/domain error, got none"
        );
    }
}

#[test]
fn quant_fixed_derive_required_int_bits_no_dos_on_huge_frac_bits() {
    let t0 = Instant::now();
    let lo = Rat::from_int(Int::from(0));
    let hi = Rat::from_int(Int::from(1));
    assert_eq!(derive_required_int_bits(&lo, &hi, u16::MAX, true), None);
    assert_eq!(derive_required_int_bits(&lo, &hi, 129, false), None);
    assert_eq!(derive_required_int_bits(&lo, &hi, 128, true), None);
    assert!(
        t0.elapsed().as_millis() < 200,
        "huge frac_bits must short-circuit without BigInt pow2 allocation"
    );
}

#[test]
fn facet_laws_rejects_non_monotone_holds_and_facet_wire_detects_stateless() {
    let lat = FiniteLattice::chain(vec!["bot".into(), "mid".into(), "top".into()])
        .expect("valid 3-element chain");
    let def = FacetDef::new(FacetDefInput {
        name: "BadMono".into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat,
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })
    .expect("valid FacetDef");
    let spec: FiniteFacetSpec<i64> = FiniteFacetSpec {
        def,
        transfer_unary: Box::new(|_op: FacetOpUnary, _a| 2),
        transfer_binary: Box::new(|_op: FacetOpBinary, _a, _b| 2),
        project1: None,
        project2: None,
        eval_unary: Box::new(|_op, x| *x),
        eval_binary: Box::new(|_op, x, y| x.wrapping_add(*y)),
        holds: Some(Box::new(|e, x| match e {
            0 => *x == 1,
            1 => *x == 0,
            _ => true,
        })),
        shares: None,
        values: vec![0, 1],
        domain_complete: true,
    };
    let ce = verify_facet_laws(&spec).expect_err("non-monotone holds must fail");
    assert_eq!(ce.law, FacetLawKind::HoldsMono);

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "@stateless f(x: int) -> int = x;", &mut interner);
    assert!(parsed.errors.is_empty());
    let used = scan_facet_use(&parsed.arena, &interner);
    assert!(
        used.order,
        "@stateless must enable order/nonblocking checking"
    );
}

#[test]
fn codec_and_grammar_deep_chain_regressions() {
    assert_eq!(CodecClass::LossyCodec.rank(), 0);
    // 4-deep top-down grammar chain must resolve A's field type past `any`.
    let chain_src = r#"
        type D = Utf8String matching grammar { digit+ };
        struct A grammar { b: B }
        struct B grammar { c: C }
        struct C grammar { d: D }
        use_a(a: A) -> Utf8String = a.b.c.d;
    "#;
    let chain_errs = error_codes(chain_src);
    assert!(
        chain_errs.is_empty(),
        "4-deep top-down grammar chain must resolve cleanly, got: {chain_errs:?}"
    );
    let _ = UnitVec::one();
}
