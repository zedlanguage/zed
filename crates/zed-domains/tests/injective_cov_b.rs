//! Targeted tuple, affine, piecewise, and eval edge-case coverage suite
//! (Part B, split cleanly `<= 500 LOC`).

use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, FiniteSet, InjectivityOutcome,
    IntDomain, Interval, KeyDomain, KeyExpr, PieceBranch, check_injective,
};
use zed_num::{Int, Rat};

fn int_top() -> KeyDomain {
    KeyDomain::Int(IntDomain::top())
}

fn int_iv(iv: Interval) -> KeyDomain {
    KeyDomain::Int(IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top))
}

fn int_finite(vals: &[i64]) -> KeyDomain {
    KeyDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(FiniteSet::from_elements(
                vals.iter().copied().map(Int::from),
            )),
        )
        .unwrap_or_else(IntDomain::top),
    )
}

#[test]
fn tuple_affine_and_piecewise_remaining_edges() {
    let dom2 = [int_top(), int_top()];
    let prod_widen = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2))],
            offset: Int::one(),
        },
        KeyExpr::IntLinear {
            terms: vec![(1, Int::from(3))],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&prod_widen, &dom2),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::WideningResidue
    ));

    let call2 = KeyExpr::VerifiedCall {
        target_id: 22,
        args: vec![KeyExpr::Coord(0), KeyExpr::Coord(1)],
        grade: FacetProofGrade::Proved,
        bijective: false,
    };
    assert!(matches!(
        check_injective(&call2, &dom2),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::VerifiedFacet
    ));

    let uf_drop = KeyExpr::UniqueField {
        field_id: 3,
        receiver_coord: 0,
        grade: FacetProofGrade::Proved,
        transactional: false,
    };
    assert!(matches!(
        check_injective(&uf_drop, &dom2),
        InjectivityOutcome::Refused(_)
    ));

    let unpack_multi = KeyExpr::Tuple(vec![
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(3),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::from(5),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::from(8),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(8),
        },
    ]);
    assert!(matches!(
        check_injective(&unpack_multi, &[int_top()]),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::WideningResidue
    ));

    let overdet = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::from(-1))],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2)), (1, Int::from(3))],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&overdet, &dom2),
        InjectivityOutcome::Proven(w)
            if w.entry == CatalogEntry::FullColumnRankAffine
                && w.invertibility == EdgeInvertibility::Injective
    ));

    let tight_sing = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2)), (1, Int::from(3))],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(4)), (1, Int::from(6))],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(
            &tight_sing,
            &[
                int_iv(Interval::from_i64(0, 2)),
                int_iv(Interval::from_i64(0, 1)),
            ]
        ),
        InjectivityOutcome::Refused(_)
    ));

    let pw_dead_and_sing = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(-10, -1),
                expr: KeyExpr::Coord(0),
            },
            PieceBranch {
                domain: Interval::from_i64(0, 0),
                expr: KeyExpr::ConstInt(Int::from(99)),
            },
            PieceBranch {
                domain: Interval::from_i64(1, 10),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    assert!(matches!(
        check_injective(&pw_dead_and_sing, &[int_iv(Interval::from_i64(0, 10))]),
        InjectivityOutcome::Proven(_)
    ));

    let pw_neg = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 5),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-2))],
                    offset: Int::from(20),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(6, 10),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-3))],
                    offset: Int::from(30),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&pw_neg, &[int_top()]),
        InjectivityOutcome::Collision(_)
    ));

    let pw_const_fs = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::top(),
            expr: KeyExpr::ConstInt(Int::from(7)),
        }],
    };
    assert!(matches!(
        check_injective(&pw_const_fs, &[int_finite(&[1, 5])]),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(&pw_const_fs, &[int_iv(Interval::at_most(Int::from(5)))]),
        InjectivityOutcome::Collision(_)
    ));
    let non_iso_pw = KeyExpr::Tuple(vec![
        pw_const_fs,
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&non_iso_pw, &dom2),
        InjectivityOutcome::Refused(_)
    ));
    let pw_foreign = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::top(),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::one()), (1, Int::one())],
                offset: Int::zero(),
            },
        }],
    };
    assert!(matches!(
        check_injective(&pw_foreign, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));
    let pw_no_hit = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 10),
                expr: KeyExpr::Coord(0),
            },
            PieceBranch {
                domain: Interval::from_i64(11, 20),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::one())],
                    offset: Int::from(-9),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&pw_no_hit, &[int_finite(&[0, 1, 10, 11, 12, 20])]),
        InjectivityOutcome::Refused(_)
    ));

    let pw_unb_neg = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::at_most(Int::from(10)),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-1))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::at_least(Int::from(11)),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::one())],
                    offset: Int::from(-10),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&pw_unb_neg, &[int_top()]),
        InjectivityOutcome::Collision(_)
    ));
}

#[test]
fn packing_div_and_eval_mismatch_edges() {
    let dom2 = [int_top(), int_top()];
    assert!(matches!(
        check_injective(
            &KeyExpr::Div {
                inner: Box::new(KeyExpr::Coord(0)),
                divisor: Int::zero(),
            },
            &[int_top()]
        ),
        InjectivityOutcome::Refused(_)
    ));
    assert!(matches!(
        check_injective(
            &KeyExpr::Div {
                inner: Box::new(KeyExpr::Coord(0)),
                divisor: Int::from(2),
            },
            &dom2
        ),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(
            &KeyExpr::IntLinear {
                terms: vec![(0, Int::from(4)), (1, Int::zero())],
                offset: Int::zero(),
            },
            &dom2
        ),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(
            &KeyExpr::IntLinear {
                terms: vec![(0, Int::from(16)), (1, Int::one())],
                offset: Int::zero(),
            },
            &dom2
        ),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(
            &KeyExpr::IntLinear {
                terms: vec![(0, Int::from(16)), (1, Int::one())],
                offset: Int::zero(),
            },
            &[int_top(), KeyDomain::Unbounded]
        ),
        InjectivityOutcome::Refused(_)
    ));
    let call_and_uf_drop = KeyExpr::Tuple(vec![
        KeyExpr::VerifiedCall {
            target_id: 5,
            args: vec![KeyExpr::Coord(0)],
            grade: FacetProofGrade::Unknown,
            bijective: false,
        },
        KeyExpr::UniqueField {
            field_id: 7,
            receiver_coord: 0,
            grade: FacetProofGrade::Unknown,
            transactional: false,
        },
    ]);
    assert!(matches!(
        check_injective(&call_and_uf_drop, &dom2),
        InjectivityOutcome::Collision(_)
    ));
    let const_prove_only = KeyExpr::Tuple(vec![
        KeyExpr::IntPow { coord: 0, exp: 0 },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&const_prove_only, &dom2),
        InjectivityOutcome::Refused(_)
    ));
    let unb_pair = [KeyDomain::Unbounded, int_top()];
    let bad_evals = [
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::RatLinear {
            terms: vec![(0, Rat::one())],
            offset: Rat::zero(),
        },
        KeyExpr::Tag {
            tag_id: 1,
            inner: Box::new(KeyExpr::IntPow { coord: 0, exp: 2 }),
        },
        KeyExpr::Tuple(vec![KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(5),
        }]),
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::from(2),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::ConstInt(Int::one())),
            modulus: Int::zero(),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::ConstInt(Int::one())),
            divisor: Int::zero(),
        },
        KeyExpr::Piecewise {
            coord: 0,
            branches: vec![PieceBranch {
                domain: Interval::from_i64(10, 20),
                expr: KeyExpr::Coord(0),
            }],
        },
    ];
    for expr in &bad_evals {
        assert!(matches!(
            check_injective(expr, &unb_pair),
            InjectivityOutcome::Refused(_)
        ));
    }
    assert!(matches!(
        check_injective(
            &KeyExpr::Piecewise {
                coord: 0,
                branches: vec![PieceBranch {
                    domain: Interval::from_i64(10, 20),
                    expr: KeyExpr::Coord(0),
                }],
            },
            &dom2
        ),
        InjectivityOutcome::Refused(_)
    ));
}
