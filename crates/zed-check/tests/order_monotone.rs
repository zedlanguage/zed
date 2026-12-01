//! Iterative `KeyExpr` & `InjectivityWitness` monotonicity classification,
//! piecewise injective-vs-monotone adversarial trap tests, and
//! interner-independent canonicalization tests (`R3-02b2`).

use std::error::Error;

use zed_check::{
    Monotonicity, OrderKeyId, canonicalize_key_expr, classify_key_expr_monotonicity,
    classify_piecewise_monotonicity, classify_witness_monotonicity,
};
use zed_domains::{
    Bound, CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityWitness, IntDomain, Interval,
    KeyDomain, KeyExpr, PieceBranch, WitnessDetail, check_injective,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

fn int_dom(iv: Interval) -> KeyDomain {
    KeyDomain::Int(IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top))
}

fn mk_witness(
    entry: CatalogEntry,
    detail: WitnessDetail,
    sub_witnesses: Vec<InjectivityWitness>,
) -> InjectivityWitness {
    InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses,
        detail,
    }
}

#[test]
fn classify_key_expr_and_witness_monotonicity_all_catalog_forms() {
    let all_int = int_dom(Interval::top());
    let non_neg = int_dom(Interval::at_least(Int::zero()));
    let non_pos = int_dom(Interval::at_most(Int::zero()));
    let crossing = int_dom(Interval::from_i64(-5, 5));
    let rat_dom = KeyDomain::Rat { singleton: None };

    let lin_pos = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(3)), (1, Int::zero())],
        offset: Int::from(1),
    };
    let lin_neg = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(-2))],
        offset: Int::zero(),
    };
    let lin_zero = KeyExpr::IntLinear {
        terms: vec![(0, Int::zero())],
        offset: Int::from(7),
    };
    let lin_multi = KeyExpr::IntLinear {
        terms: vec![(0, Int::one()), (1, Int::one())],
        offset: Int::zero(),
    };
    assert_eq!(
        classify_key_expr_monotonicity(&lin_pos, &all_int, None),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&lin_neg, &all_int, None),
        Monotonicity::StrictDecreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&lin_zero, &all_int, None),
        Monotonicity::Constant
    );
    assert_eq!(
        classify_key_expr_monotonicity(&lin_multi, &all_int, None),
        Monotonicity::NonMonotone
    );

    let rat_pos = KeyExpr::RatLinear {
        terms: vec![(0, Rat::from_int(Int::from(2))), (1, Rat::zero())],
        offset: Rat::zero(),
    };
    let rat_neg = KeyExpr::RatLinear {
        terms: vec![(0, Rat::from_int(Int::from(-1)))],
        offset: Rat::zero(),
    };
    let rat_zero = KeyExpr::RatLinear {
        terms: vec![],
        offset: Rat::one(),
    };
    let rat_multi = KeyExpr::RatLinear {
        terms: vec![(1, Rat::one())],
        offset: Rat::zero(),
    };
    assert_eq!(
        classify_key_expr_monotonicity(&rat_pos, &rat_dom, None),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&rat_neg, &rat_dom, None),
        Monotonicity::StrictDecreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&rat_zero, &rat_dom, None),
        Monotonicity::Constant
    );
    assert_eq!(
        classify_key_expr_monotonicity(&rat_multi, &rat_dom, None),
        Monotonicity::NonMonotone
    );

    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::IntPow { coord: 0, exp: 0 }, &all_int, None),
        Monotonicity::Constant
    );
    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::IntPow { coord: 0, exp: 3 }, &all_int, None),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::IntPow { coord: 0, exp: 2 }, &non_neg, None),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::IntPow { coord: 0, exp: 2 }, &non_pos, None),
        Monotonicity::StrictDecreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::IntPow { coord: 0, exp: 2 }, &crossing, None),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::IntPow { coord: 0, exp: 3 }, &rat_dom, None),
        Monotonicity::NonMonotone
    );

    let div_pos = KeyExpr::Div {
        inner: Box::new(KeyExpr::Coord(0)),
        divisor: Int::from(60),
    };
    let div_neg = KeyExpr::Div {
        inner: Box::new(lin_neg),
        divisor: Int::from(60),
    };
    let div_bad = KeyExpr::Div {
        inner: Box::new(KeyExpr::Coord(0)),
        divisor: Int::zero(),
    };
    assert_eq!(
        classify_key_expr_monotonicity(&div_pos, &all_int, None),
        Monotonicity::WeakIncreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&div_neg, &all_int, None),
        Monotonicity::WeakDecreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&div_bad, &all_int, None),
        Monotonicity::NonMonotone
    );

    let tagged = KeyExpr::Tag {
        tag_id: 1,
        inner: Box::new(lin_pos),
    };
    assert_eq!(
        classify_key_expr_monotonicity(&tagged, &all_int, None),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_key_expr_monotonicity(&KeyExpr::ConstInt(Int::from(5)), &all_int, None),
        Monotonicity::Constant
    );

    let w_id = mk_witness(CatalogEntry::Identity, WitnessDetail::Identity, vec![]);
    let w_tag = mk_witness(
        CatalogEntry::Identity,
        WitnessDetail::Tagged { tag_id: 1 },
        vec![w_id],
    );
    let w_tag_empty = mk_witness(
        CatalogEntry::Identity,
        WitnessDetail::Tagged { tag_id: 1 },
        vec![],
    );
    let w_aff = mk_witness(
        CatalogEntry::StrictMonotone,
        WitnessDetail::MonotoneIntAffine {
            slope: Int::from(-3),
            offset: Int::zero(),
        },
        vec![],
    );
    let w_rat = mk_witness(
        CatalogEntry::StrictMonotone,
        WitnessDetail::MonotoneRatAffine {
            slope: Rat::one(),
            offset: Rat::zero(),
        },
        vec![],
    );
    let w_pow = mk_witness(
        CatalogEntry::StrictMonotone,
        WitnessDetail::MonotonePower { exp: 2 },
        vec![],
    );
    let w_mod = mk_witness(
        CatalogEntry::ContiguousMod,
        WitnessDetail::ContiguousMod {
            modulus: Int::from(8),
        },
        vec![],
    );
    let w_call = mk_witness(
        CatalogEntry::VerifiedFacet,
        WitnessDetail::VerifiedCall {
            target_id: 1,
            grade: FacetProofGrade::Proved,
        },
        vec![],
    );

    assert_eq!(
        classify_witness_monotonicity(&w_tag, &all_int),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_witness_monotonicity(&w_tag_empty, &all_int),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_witness_monotonicity(&w_aff, &all_int),
        Monotonicity::StrictDecreasing
    );
    assert_eq!(
        classify_witness_monotonicity(&w_rat, &rat_dom),
        Monotonicity::StrictIncreasing
    );
    assert_eq!(
        classify_witness_monotonicity(&w_pow, &non_pos),
        Monotonicity::StrictDecreasing
    );
    assert_eq!(
        classify_witness_monotonicity(&w_mod, &all_int),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_witness_monotonicity(&w_call, &all_int),
        Monotonicity::NonMonotone
    );

    let opaque = KeyExpr::Opaque {
        depends_on_value: false,
        depends_on_coords: vec![0],
    };
    assert_eq!(
        classify_key_expr_monotonicity(&opaque, &all_int, Some(&w_aff)),
        Monotonicity::StrictDecreasing
    );
}

#[test]
fn piecewise_monotonicity_catches_injective_non_monotone_trap() -> TestRes {
    let all_int = int_dom(Interval::top());
    let bounded = int_dom(Interval::from_i64(-5, 5));

    let strict_inc = vec![
        PieceBranch {
            domain: Interval::at_most(Int::from(-1)),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::from(2))],
                offset: Int::zero(),
            },
        },
        PieceBranch {
            domain: Interval::at_least(Int::zero()),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::from(3))],
                offset: Int::one(),
            },
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&strict_inc, &all_int),
        Monotonicity::StrictIncreasing
    );

    let strict_dec = vec![
        PieceBranch {
            domain: Interval::at_most(Int::from(-1)),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::from(-2))],
                offset: Int::from(10),
            },
        },
        PieceBranch {
            domain: Interval::at_least(Int::zero()),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::from(-3))],
                offset: Int::zero(),
            },
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&strict_dec, &all_int),
        Monotonicity::StrictDecreasing
    );

    let relu = vec![
        PieceBranch {
            domain: Interval::at_most(Int::from(-1)),
            expr: KeyExpr::ConstInt(Int::zero()),
        },
        PieceBranch {
            domain: Interval::at_least(Int::zero()),
            expr: KeyExpr::Coord(0),
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&relu, &all_int),
        Monotonicity::WeakIncreasing
    );

    let neg_relu = vec![
        PieceBranch {
            domain: Interval::at_most(Int::from(-1)),
            expr: KeyExpr::ConstInt(Int::zero()),
        },
        PieceBranch {
            domain: Interval::at_least(Int::zero()),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::from(-1))],
                offset: Int::zero(),
            },
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&neg_relu, &all_int),
        Monotonicity::WeakDecreasing
    );

    let all_const = vec![
        PieceBranch {
            domain: Interval::at_most(Int::from(-1)),
            expr: KeyExpr::ConstInt(Int::from(4)),
        },
        PieceBranch {
            domain: Interval::at_least(Int::zero()),
            expr: KeyExpr::ConstInt(Int::from(4)),
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&all_const, &all_int),
        Monotonicity::Constant
    );

    // ADVERSARIAL SOUNDNESS TRAP: injective disjoint images `[95..=99]` vs `[-100..=-95]`,
    // yet NOT globally monotone (`f(-1)=99 > -100=f(0)`).
    let trap_branches = vec![
        PieceBranch {
            domain: Interval::closed(Bound::Finite(Int::from(-5)), Bound::Finite(Int::from(-1))),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::one())],
                offset: Int::from(100),
            },
        },
        PieceBranch {
            domain: Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(Int::from(5))),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::one())],
                offset: Int::from(-100),
            },
        },
    ];
    let trap_expr = KeyExpr::Piecewise {
        coord: 0,
        branches: trap_branches,
    };
    let InjectivityOutcome::Proven(witness) =
        check_injective(&trap_expr, std::slice::from_ref(&bounded))
    else {
        return Err(
            "expected PiecewiseMonotone injectivity witness for disjoint-image trap".into(),
        );
    };
    assert_eq!(
        classify_key_expr_monotonicity(&trap_expr, &bounded, Some(&witness)),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_witness_monotonicity(&witness, &bounded),
        Monotonicity::NonMonotone
    );

    let gap = vec![
        PieceBranch {
            domain: Interval::from_i64(-5, -2),
            expr: KeyExpr::Coord(0),
        },
        PieceBranch {
            domain: Interval::from_i64(1, 5),
            expr: KeyExpr::Coord(0),
        },
    ];
    let overlap = vec![
        PieceBranch {
            domain: Interval::from_i64(-5, 0),
            expr: KeyExpr::Coord(0),
        },
        PieceBranch {
            domain: Interval::from_i64(0, 5),
            expr: KeyExpr::Coord(0),
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&gap, &bounded),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_piecewise_monotonicity(&overlap, &bounded),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_piecewise_monotonicity(&[], &bounded),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_piecewise_monotonicity(&relu, &KeyDomain::Unbounded),
        Monotonicity::NonMonotone
    );
    Ok(())
}

#[test]
fn canonicalize_key_expr_is_interner_independent() -> TestRes {
    let mut i1 = Interner::new();
    let tag1 = i1.intern("ok");

    let mut i2 = Interner::new();
    let _ = i2.intern("filler_a");
    let _ = i2.intern("filler_b");
    let tag2 = i2.intern("ok");
    assert_ne!(tag1, tag2);

    let build_expr = |tag: u32| {
        KeyExpr::Tuple(vec![
            KeyExpr::Tag {
                tag_id: tag,
                inner: Box::new(KeyExpr::Div {
                    inner: Box::new(KeyExpr::IntLinear {
                        terms: vec![(0, Int::from(2)), (1, Int::from(3))],
                        offset: Int::one(),
                    }),
                    divisor: Int::from(10),
                }),
            },
            KeyExpr::Mod {
                inner: Box::new(KeyExpr::IntPow { coord: 0, exp: 3 }),
                modulus: Int::from(7),
            },
            KeyExpr::RatLinear {
                terms: vec![(0, Rat::one()), (2, Rat::one())],
                offset: Rat::zero(),
            },
            KeyExpr::ConstRat(Rat::one()),
            KeyExpr::ConstTag(tag),
            KeyExpr::IntPow { coord: 1, exp: 2 },
            KeyExpr::Coord(2),
            KeyExpr::Piecewise {
                coord: 0,
                branches: vec![PieceBranch {
                    domain: Interval::at_least(Int::zero()),
                    expr: KeyExpr::Coord(0),
                }],
            },
        ])
    };

    let c1 = canonicalize_key_expr(&build_expr(tag1.0), "field:ts", &i1)
        .ok_or("expected canonical key expr 1")?;
    let c2 = canonicalize_key_expr(&build_expr(tag2.0), "field:ts", &i2)
        .ok_or("expected canonical key expr 2")?;
    assert_eq!(c1, c2);
    let k1 = OrderKeyId::from_canonical(c1);
    let k2 = OrderKeyId::from_canonical(c2);
    assert_eq!(k1.digest, k2.digest);
    assert!(k1.verify_digest());

    let opaque = KeyExpr::Opaque {
        depends_on_value: true,
        depends_on_coords: vec![0],
    };
    assert!(canonicalize_key_expr(&opaque, "id", &i1).is_none());
    Ok(())
}
