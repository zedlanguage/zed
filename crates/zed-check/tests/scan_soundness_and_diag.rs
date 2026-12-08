//! Adversarial soundness, refusal diagnostic, Unlifted-Carrier Rule, user UFCS
//! preemption, and direct carrier/order-propagation unit tests (`R3-02b2`).

use std::error::Error;

use zed_check::{
    E_SCAN_MISSING_IDENTITY, E_SCAN_NON_ASSOCIATIVE, E_SCAN_UNLIFTED_ATOMS, OrderDir,
    ScanMethodKind, ScanOrderInputs, ScanRefusalReason, SeqOrderFact, check_module_source,
    derive_scan_output_order, finite_state_cardinality, parse_scan_method_name,
    scalar_carrier_of_type,
};
use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ExprId, Stmt};
use zed_types::TypeArena;
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanDirection, ScanExecutionStrategy, ScanMonoidOp,
    ScanScalarCarrier, ScanSemiring,
};

type TestRes = Result<(), Box<dyn Error>>;

fn check(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (parsed, resolved, typed, interner)
}

fn stmt_rhs(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    fn_name: &str,
    bind_name: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(did)
            && interner.resolve(*name) == Some(fn_name)
            && let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body)
        {
            for &sid in stmts {
                if let Some(Stmt::Bind { targets, value, .. }) = parsed.arena.stmt(sid)
                    && let Some(zed_syntax::ast::BindTarget::Name(sym)) = targets.first()
                    && interner.resolve(*sym) == Some(bind_name)
                {
                    return Ok(*value);
                }
            }
        }
    }
    Err(format!("missing binding `{bind_name}` in `{fn_name}`").into())
}

#[test]
fn non_associative_recurrences_refuse_parallel_with_structured_repairs() -> TestRes {
    let cases = [
        (
            "f(fs: [f64]) = { local y = fs.scan(0.0, (a, x) -> a + x, #parallel); y };",
            ScanRefusalReason::FloatNonAssociative,
            2usize, // #canonicalTree + #sequential
        ),
        (
            "f(fs: [f64]) = { local y = fs.scan(0.0, (a, x) -> 0.5 * a + x, #parallel); y };",
            ScanRefusalReason::FloatNonAssociative,
            1usize, // #sequential only (fallback)
        ),
        (
            "f(xs: [int]) = { local y = xs.scan(1, (a, x) -> a * a + x, #parallel); y };",
            ScanRefusalReason::NonLinearRecurrence,
            1usize,
        ),
        (
            "f(xs: [int]) = { local y = xs.scan(1, (a, x) -> (a ^ 2) + x, #parallel); y };",
            ScanRefusalReason::NonLinearRecurrence,
            1usize,
        ),
        (
            "f(xs: [int]) = { local y = xs.scan((1, 1), (st, x) -> (st[0] + x, st[0] * st[1]), #parallel); y };",
            ScanRefusalReason::NonLinearCoupling,
            1usize,
        ),
        (
            "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> (a div 2) + x, #parallel); y };",
            ScanRefusalReason::NonAssociativeOp,
            1usize,
        ),
        (
            "bump(n: int) -> int = n + 1;\nf(xs: [int]) = { local y = xs.scan(0, (a, x) -> bump(a) + x, #parallel); y };",
            ScanRefusalReason::OpaqueAccTransform,
            1usize,
        ),
        (
            "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> { if x == 0 { return a; }; a + x }, #parallel); y };",
            ScanRefusalReason::ControlFlowInStep,
            1usize,
        ),
        (
            "bump(n: int) -> int = n + 1;\nf(xs: [int]) = { local y = xs.scan(0, (a, x) -> bump(a) + x, #canonicalTree); y };",
            ScanRefusalReason::OpaqueAccTransform,
            1usize,
        ),
    ];

    for (src, expected_reason, expected_repairs) in cases {
        let (parsed, resolved, typed, interner) = check(src);
        assert!(resolved.errors.is_empty(), "{src}: {:?}", resolved.errors);
        let id = stmt_rhs(&parsed, &interner, "f", "y")?;
        let plan = typed.scan_plan(id).ok_or("missing plan")?;
        assert_eq!(plan.refusal, Some(expected_reason), "{src}");
        assert_ne!(
            plan.plan.strategy,
            ScanExecutionStrategy::BlellochParallel,
            "{src}"
        );
        let diags: Vec<_> = typed
            .diags
            .as_slice()
            .iter()
            .filter(|d| d.code == E_SCAN_NON_ASSOCIATIVE)
            .collect();
        assert_eq!(diags.len(), 1, "{src}: {:?}", typed.diags);
        assert_eq!(diags[0].repairs.len(), expected_repairs, "{src}");
        assert!(!diags[0].derivation.is_empty());
    }
    Ok(())
}

#[test]
fn unlifted_carrier_rule_blocks_parallel_and_order_on_any_failure_atoms() -> TestRes {
    let cases = [
        "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> a + (100 div x), #parallel); y };",
        "f(xs: [int | #missing]) = { local y = xs.scan(0, (a, x) -> a + (x else _ -> 0), #parallel); y };",
        "f(xs: [int], seed: int | #empty) = { local y = xs.scan(seed, (a, x) -> a + x, #parallel); y };",
    ];
    for src in cases {
        let (parsed, resolved, typed, interner) = check(src);
        assert!(resolved.errors.is_empty(), "{src}: {:?}", resolved.errors);
        let id = stmt_rhs(&parsed, &interner, "f", "y")?;
        let plan = typed.scan_plan(id).ok_or("missing plan")?;
        assert_eq!(
            plan.refusal,
            Some(ScanRefusalReason::UnliftedAtoms),
            "{src}"
        );
        assert_eq!(
            plan.plan.strategy,
            ScanExecutionStrategy::SequentialLeftToRight,
            "{src}"
        );
        assert_eq!(plan.output_order, SeqOrderFact::Unknown, "{src}");
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_SCAN_UNLIFTED_ATOMS),
            "{src}: {:?}",
            typed.diags
        );
    }
    Ok(())
}

#[test]
fn one_arg_missing_identity_and_bad_args_emit_clean_diagnostics() -> TestRes {
    let (p1, r1, t1, i1) = check("f(xs: [int]) = { local y = xs.scan(min); y };");
    assert!(r1.errors.is_empty());
    let _ = stmt_rhs(&p1, &i1, "f", "y")?;
    assert!(
        t1.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_SCAN_MISSING_IDENTITY),
        "{:?}",
        t1.diags
    );

    let bad_sources = [
        "f(xs: [int]) = xs.scan();",
        "f(xs: [int]) = xs.scan(0, (+), #parallel, 1);",
        "f(xs: [int]) = xs.scan(0, (+), #unknownStrat);",
        "f(xs: [int]) = xs.scan(0, (+), 42);",
        "f(xs: [int]) = xs.scan(0, 42);",
        "f(xs: [int]) = xs.scan(0, (==));",
        "f(xs: [Utf8String]) = xs.scan(0, (a: int, x: int) -> a + x);",
        "f(xs: [int]) = xs.scan(0, (a: Utf8String, x: int) -> a ++ \"!\");",
        "f(xs: [int]) = xs.scan(0, (a: int[0..=5], x: int) -> a + x);",
    ];
    for src in bad_sources {
        let (_, _, typed, _) = check(src);
        assert!(typed.has_errors(), "expected diagnostic for: {src}");
    }
    Ok(())
}

#[test]
fn user_defined_scan_ufcs_is_not_hijacked_and_float_extremum_claims_no_order() -> TestRes {
    let ufcs_src = "\
        struct Meter { total: int }\n\
        Meter.scan(delta: int) -> int = this.total + delta;\n\
        use_meter(m: Meter) = { local r = m.scan(5); r };\n";
    let (up, ur, ut, ui) = check(ufcs_src);
    assert!(ur.errors.is_empty(), "{:?}", ur.errors);
    assert!(!ut.has_errors(), "{:?}", ut.diags);
    let r_id = stmt_rhs(&up, &ui, "use_meter", "r")?;
    assert!(ut.scan_plan(r_id).is_none());
    assert!(ut.selected_call(r_id).is_some());

    let src = "\
        float_max(fs: [f64]) = { local y = fs.scan(0.0, (a, x) -> if a > x { a } else { x }); y };\n\
        signed_sum(xs: [int]) = { local y = xs.scan(0, (a, x) -> a + x); y };\n\
        neg_rhs(xs: [int[1..=5]]) = { local y = xs.scan(0, (a, x) -> a + (-x)); y };\n\
        neg_shift(xs: [int[1..=5]]) = { local y = xs.scan(1, (a, x) -> (2 * a - 100) + x); y };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let fm_id = stmt_rhs(&parsed, &interner, "float_max", "y")?;
    let fm_plan = typed.scan_plan(fm_id).ok_or("float_max")?;
    assert_eq!(fm_plan.output_order, SeqOrderFact::Unknown);

    let ss_id = stmt_rhs(&parsed, &interner, "signed_sum", "y")?;
    let ss_plan = typed.scan_plan(ss_id).ok_or("signed_sum")?;
    assert_eq!(ss_plan.output_order, SeqOrderFact::Unknown);

    let nr_id = stmt_rhs(&parsed, &interner, "neg_rhs", "y")?;
    let nr_plan = typed.scan_plan(nr_id).ok_or("neg_rhs")?;
    assert!(!matches!(
        &nr_plan.output_order,
        SeqOrderFact::Ordered(r) if r.dir == OrderDir::Asc
    ));

    let ns_id = stmt_rhs(&parsed, &interner, "neg_shift", "y")?;
    let ns_plan = typed.scan_plan(ns_id).ok_or("neg_shift")?;
    assert_eq!(ns_plan.output_order, SeqOrderFact::Unknown);
    Ok(())
}

#[test]
fn direct_helpers_carrier_fsm_cardinality_and_order_bounds_coverage() {
    assert_eq!(parse_scan_method_name("scan"), Some(ScanMethodKind::Scan));
    assert_eq!(
        parse_scan_method_name("scanLeft"),
        Some(ScanMethodKind::ScanLeft)
    );
    assert_eq!(
        parse_scan_method_name("scanInclusive"),
        Some(ScanMethodKind::ScanInclusive)
    );
    assert_eq!(
        parse_scan_method_name("scanExclusive"),
        Some(ScanMethodKind::ScanExclusive)
    );
    assert_eq!(parse_scan_method_name("map"), None);
    assert_eq!(ScanMethodKind::Scan.direction(), ScanDirection::Inclusive);
    assert_eq!(
        ScanMethodKind::ScanExclusive.direction(),
        ScanDirection::Exclusive
    );
    assert_eq!(ScanMethodKind::ScanLeft.as_str(), "scanLeft");
    assert_eq!(ScanMethodKind::ScanInclusive.as_str(), "scanInclusive");

    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.int_ty),
        Some(ScanScalarCarrier::Int)
    );
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.rat_ty),
        Some(ScanScalarCarrier::Rat)
    );
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.bool_ty),
        Some(ScanScalarCarrier::Bool)
    );
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.f64_ty),
        Some(ScanScalarCarrier::F64)
    );
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.f32_ty),
        Some(ScanScalarCarrier::F32)
    );
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.str_ty),
        Some(ScanScalarCarrier::Str)
    );
    assert_eq!(
        scalar_carrier_of_type(&arena, arena.bytes_ty),
        Some(ScanScalarCarrier::Bytes)
    );
    let arr_i = arena.array(arena.int_ty);
    assert_eq!(
        scalar_carrier_of_type(&arena, arr_i),
        Some(ScanScalarCarrier::Array)
    );
    let mixed = arena.union([arena.int_ty, arena.bool_ty]);
    assert_eq!(scalar_carrier_of_type(&arena, mixed), None);

    assert_eq!(finite_state_cardinality(&arena, arena.unit), Some(1));
    assert_eq!(finite_state_cardinality(&arena, arena.bool_ty), Some(2));
    assert_eq!(finite_state_cardinality(&arena, arena.bool_true), Some(1));
    let pair_bb = arena.tuple([arena.bool_ty, arena.bool_ty]);
    assert_eq!(finite_state_cardinality(&arena, pair_bb), Some(4));
    let rec_closed = arena.closed_record([(a, arena.bool_ty), (b, arena.bool_ty)]);
    assert_eq!(finite_state_cardinality(&arena, rec_closed), Some(4));
    let rec_open = arena.record([(a, arena.bool_ty)]);
    assert_eq!(finite_state_cardinality(&arena, rec_open), None);
    let even_0_6 = IntDomain::reduce(
        Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(6))),
        Congruence::new(Int::from(2), Int::from(0)),
        None,
    );
    if let Some(dom) = even_0_6 {
        let ty = arena.int_domain(dom);
        assert_eq!(finite_state_cardinality(&arena, ty), Some(4));
    }
    let big = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(0)),
        Bound::Finite(Int::from(100)),
    ));
    assert_eq!(finite_state_cardinality(&arena, big), None);
    assert_eq!(finite_state_cardinality(&arena, arena.int_ty), None);

    // Direct order_prop boundary tests.
    let add_comb = AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
        op: ScanMonoidOp::Add,
        carrier: ScanScalarCarrier::Int,
    });
    assert_eq!(
        derive_scan_output_order(
            &add_comb,
            &ScanOrderInputs {
                output_trivial: true,
                ..ScanOrderInputs::default()
            }
        ),
        SeqOrderFact::Trivial
    );
    let mul_comb = AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
        op: ScanMonoidOp::Mul,
        carrier: ScanScalarCarrier::Int,
    });
    let mul_strict = derive_scan_output_order(
        &mul_comb,
        &ScanOrderInputs {
            rhs_bounds: Some((Bound::Finite(Int::from(2)), Bound::PosInf)),
            seed_bounds: Some((Bound::Finite(Int::from(1)), Bound::Finite(Int::from(1)))),
            ..ScanOrderInputs::default()
        },
    );
    assert!(matches!(mul_strict, SeqOrderFact::Ordered(r) if r.dir == OrderDir::Asc && r.strict));

    let aff_comb = AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
        semiring: ScanSemiring::AddMul,
        carrier: ScanScalarCarrier::Int,
    });
    let aff_stable = derive_scan_output_order(
        &aff_comb,
        &ScanOrderInputs {
            rhs_bounds: Some((Bound::Finite(Int::from(0)), Bound::PosInf)),
            seed_bounds: Some((Bound::Finite(Int::from(0)), Bound::Finite(Int::from(0)))),
            affine_const_a: Some(Int::from(1)),
            ..ScanOrderInputs::default()
        },
    );
    assert!(matches!(aff_stable, SeqOrderFact::Ordered(r) if r.dir == OrderDir::Asc && !r.strict));
}

#[test]
fn shadowing_narrowed_int_array_concat_and_one_arg_lifted_identity_regressions() {
    // 1. Local/param shadowing must terminate cleanly AND never alias outer `acc`.
    let shadow_ok = "\
        f(xs: [int]) = {\n\
            local s1 = xs.scan(0, (a, x) -> { local x = x + 1; a + x }, #parallel);\n\
            local s2 = xs.scan((0, 0), (st, x) -> { local x = x + 1; (st[0] + x, st[1] + 1) }, #parallel);\n\
            (s1, s2)\n\
        };\n";
    let (_, res, typed, _) = check(shadow_ok);
    assert!(res.errors.is_empty(), "{:?}", res.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    for shadow_bad in [
        "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> { local b = a * a; { local a = x; b + a } }, #parallel); y };",
        "f(xs: [int]) = { local y = xs.scan((0, 0), (st, x) -> { local s0 = st[0]; { local st = (x, x); (s0 * s0, st[1] + 1) } }, #parallel); y };",
    ] {
        let (_, r, t, _) = check(shadow_bad);
        assert!(r.errors.is_empty(), "{shadow_bad}: {:?}", r.errors);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_SCAN_NON_ASSOCIATIVE),
            "expected E_SCAN_NON_ASSOCIATIVE for {shadow_bad}, got {:?}",
            t.diags
        );
    }

    // 2. Narrowed int `scan((+))` / `(*)` / `(a,x)->a+x` must widen return type to `[int]`,
    //    and `Array` `(++)` must typecheck cleanly.
    let wide_src = "\
        f(xs: [int[1..=5]], xss: [[int]]) = {\n\
            local a1: [int] = xs.scan((+));\n\
            local a2: [int] = xs.scan((*));\n\
            local init: int[0..=5] = 0;\n\
            local a3: [int] = xs.scan(init, (+));\n\
            local a4: [int] = xs.scan((a, x) -> a + x);\n\
            local c1: [[int]] = xss.scan((++));\n\
            local c2: [[int]] = xss.scan([], (++));\n\
            local c3: [[int]] = xss.scan([], (a, x) -> a ++ x);\n\
            local c4: [[int]] = xss.scan([0], (a, x) -> a ++ x);\n\
            (a1, a2, a3, a4, c1, c2, c3, c4)\n\
        };\n";
    let (_, res2, typed2, _) = check(wide_src);
    assert!(res2.errors.is_empty(), "{:?}", res2.errors);
    assert!(!typed2.has_errors(), "{:?}", typed2.diags);

    // Narrowed `[int[1..=5]]` annotation on `xs.scan((+))` MUST be rejected (cannot stay int[1..=5]).
    let (_, _, bad_narrow, _) = check("f(xs: [int[1..=5]]) -> [int[1..=5]] = xs.scan((+));");
    assert!(
        bad_narrow.has_errors(),
        "xs.scan((+)) on [int[1..=5]] must not remain [int[1..=5]]"
    );

    // 3. 1-argument scan must emit E_SCAN_MISSING_IDENTITY for lifted-monoid combiners
    //    (AffineIdentity, MatrixIdentity, FsmIdentity, and Tuple containing them).
    for lifted_1arg in [
        "f(xs: [int]) = xs.scan((a, x) -> 2 * a + x);",
        "f(xs: [int]) = xs.scan((a, x) -> max(a + x, x));",
        "f(xs: [int[0..=3]]) = xs.scan((s, _x) -> (s + 1) mod 4);",
        "f(ps: [(int, int)]) = ps.scan((st, _x) -> (st[1], st[0] + st[1]));",
        "f(ps: [(int, int)]) = ps.scan((st, x) -> (st[0] + x[0], 2 * st[1] + x[1]));",
    ] {
        let (_, r, t, _) = check(lifted_1arg);
        assert!(r.errors.is_empty(), "{lifted_1arg}: {:?}", r.errors);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_SCAN_MISSING_IDENTITY),
            "expected E_SCAN_MISSING_IDENTITY for {lifted_1arg}, got {:?}",
            t.diags
        );
    }
}
