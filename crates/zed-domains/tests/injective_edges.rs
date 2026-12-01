//! Edge-case, regression, and adversarial soundness tests for
//! `zed_domains::injective` (`R3-02a`).

use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, FiniteSet, InjectivityOutcome,
    IntDomain, Interval, KeyDomain, KeyExpr, PieceBranch, RefusalKind, WitnessDetail,
    check_injective,
};
use zed_num::{Int, Rat};

fn int_top() -> KeyDomain {
    KeyDomain::Int(IntDomain::top())
}

fn int_range(lo: i64, hi: i64) -> KeyDomain {
    KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
            .unwrap_or_else(IntDomain::top),
    )
}

#[test]
fn enum_helpers_and_domain_predicates() {
    let entries = [
        CatalogEntry::Identity,
        CatalogEntry::TuplePermute,
        CatalogEntry::ComponentProduct,
        CatalogEntry::WideningResidue,
        CatalogEntry::StrictMonotone,
        CatalogEntry::ContiguousMod,
        CatalogEntry::EuclideanPackUnpack,
        CatalogEntry::FullColumnRankAffine,
        CatalogEntry::VerifiedFacet,
    ];
    for (idx, e) in entries.iter().enumerate() {
        assert_eq!(usize::from(e.number()), idx + 1);
    }

    assert_eq!(
        EdgeInvertibility::Bijective.meet(EdgeInvertibility::Bijective),
        EdgeInvertibility::Bijective
    );
    assert_eq!(
        EdgeInvertibility::Bijective.meet(EdgeInvertibility::Injective),
        EdgeInvertibility::Injective
    );
    assert_eq!(
        EdgeInvertibility::Injective.meet(EdgeInvertibility::FinitelyInvertible),
        EdgeInvertibility::FinitelyInvertible
    );
    assert_eq!(
        EdgeInvertibility::FinitelyInvertible.meet(EdgeInvertibility::Backlinked),
        EdgeInvertibility::Backlinked
    );

    assert!(FacetProofGrade::Axiom.is_proof_grade());
    assert!(FacetProofGrade::CheckedExhaustive.is_proof_grade());
    assert!(FacetProofGrade::Proved.is_proof_grade());
    assert!(!FacetProofGrade::Bounded.is_proof_grade());
    assert!(!FacetProofGrade::Obligated.is_proof_grade());
    assert!(!FacetProofGrade::Assumed.is_proof_grade());
    assert!(!FacetProofGrade::Unknown.is_proof_grade());

    let nested_empty = KeyDomain::Tuple(vec![int_top(), KeyDomain::Finite(0)]);
    assert!(nested_empty.is_empty());
    let nested_sing = KeyDomain::Tuple(vec![
        KeyDomain::Finite(1),
        KeyDomain::Rat {
            singleton: Some(Rat::one()),
        },
    ]);
    assert!(nested_sing.is_singleton());
    assert!(!nested_sing.is_empty());
    assert!(!KeyDomain::Unbounded.is_singleton());
}

#[test]
fn piecewise_three_branch_congruence_collision_and_expiry_regression() {
    // Regression: [0..=100] even (2Z+0), [1..=101] odd (2Z+1), [2..=102] even (2Z+0).
    // Branches 0 and 2 BOTH hit even outputs 2..=100 -> MUST emit verified Collision!
    let colliding = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 50),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(51, 101),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::from(-101),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(102, 152),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::from(-202),
                },
            },
        ],
    };
    let out = check_injective(&colliding, &[int_top()]);
    assert!(
        matches!(out, InjectivityOutcome::Collision(ref col) if col.first_key != col.second_key),
        "3-branch interleaved parity overlap MUST emit Collision, got {out:?}"
    );

    // Same parity after first even branch expires ([0..=10] even, [1..=101] odd, [12..=102] even) -> Proven!
    let disjoint_after_expiry = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 5),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(6, 56),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::from(-11),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(57, 102),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::from(-102),
                },
            },
        ],
    };
    let cov_dom = KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(0, 102), Congruence::top(), None).unwrap(),
    );
    assert!(matches!(
        check_injective(&disjoint_after_expiry, &[cov_dom]),
        InjectivityOutcome::Proven(w) if w.detail == WitnessDetail::PiecewiseMonotone { branch_count: 3 }
    ));

    // Heterogeneous moduli: 2k ([0..=20]) vs 4k+2 ([2..=42]) -> Collision!
    let hetero_col = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 10),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(20, 30),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(4))],
                    offset: Int::from(-78),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&hetero_col, &[int_top()]),
        InjectivityOutcome::Collision(_)
    ));

    // Heterogeneous disjoint moduli: 2k ([0..=20]) vs 4k+1 ([1..=41]) -> Refused cleanly.
    let hetero_disjoint = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 10),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::from_i64(20, 30),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(4))],
                    offset: Int::from(-79),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&hetero_disjoint, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));
}

#[test]
fn piecewise_edge_cases_empty_constant_overlapping_inputs_and_non_linear() {
    // Empty branches -> Refused.
    assert!(matches!(
        check_injective(
            &KeyExpr::Piecewise {
                coord: 0,
                branches: Vec::new()
            },
            &[int_top()]
        ),
        InjectivityOutcome::Refused(_)
    ));
    // Non-int domain -> Refused.
    assert!(matches!(
        check_injective(
            &KeyExpr::Piecewise {
                coord: 0,
                branches: vec![PieceBranch {
                    domain: Interval::top(),
                    expr: KeyExpr::Coord(0),
                }]
            },
            &[KeyDomain::Unbounded]
        ),
        InjectivityOutcome::Refused(_)
    ));
    // Overlapping input intervals -> Refused.
    assert!(matches!(
        check_injective(
            &KeyExpr::Piecewise {
                coord: 0,
                branches: vec![
                    PieceBranch {
                        domain: Interval::from_i64(0, 10),
                        expr: KeyExpr::Coord(0),
                    },
                    PieceBranch {
                        domain: Interval::from_i64(5, 15),
                        expr: KeyExpr::IntLinear {
                            terms: vec![(0, Int::one())],
                            offset: Int::from(100),
                        },
                    },
                ]
            },
            &[int_top()]
        ),
        InjectivityOutcome::Refused(_)
    ));
    // Constant branch over multiple keys -> Collision.
    assert!(matches!(
        check_injective(
            &KeyExpr::Piecewise {
                coord: 0,
                branches: vec![
                    PieceBranch {
                        domain: Interval::from_i64(0, 5),
                        expr: KeyExpr::ConstInt(Int::from(42)),
                    },
                    PieceBranch {
                        domain: Interval::from_i64(6, 10),
                        expr: KeyExpr::Coord(0),
                    },
                ]
            },
            &[int_top()]
        ),
        InjectivityOutcome::Collision(_)
    ));
    // Non-linear branch -> Refused.
    assert!(matches!(
        check_injective(
            &KeyExpr::Piecewise {
                coord: 0,
                branches: vec![PieceBranch {
                    domain: Interval::top(),
                    expr: KeyExpr::IntPow { coord: 0, exp: 3 },
                }]
            },
            &[int_top()]
        ),
        InjectivityOutcome::Refused(_)
    ));
}

#[test]
fn adversarial_opaque_and_unproved_call_never_false_collide() {
    let dom2 = [int_top(), int_top()];
    // Unproved @injective call over k0, dropping k1: k0 does NOT vary, k1 DOES vary -> valid Collision!
    let call_drop_k1 = KeyExpr::VerifiedCall {
        target_id: 1,
        args: vec![KeyExpr::Coord(0)],
        grade: FacetProofGrade::Proved,
        bijective: false,
    };
    let out = check_injective(&call_drop_k1, &dom2);
    assert!(
        matches!(out, InjectivityOutcome::Collision(ref col) if col.first_key != col.second_key),
        "dropping k1 with fixed k0 IS a genuine collision, got {out:?}"
    );

    // Value-dependent opaque map |k, v| v -> MUST NOT emit false collision (returns Refused).
    let val_only = KeyExpr::Opaque {
        depends_on_value: true,
        depends_on_coords: Vec::new(),
    };
    assert!(matches!(
        check_injective(&val_only, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));

    // Opaque depending on k0 -> MUST NOT emit false collision (returns Refused).
    let opaque_k0 = KeyExpr::Opaque {
        depends_on_value: false,
        depends_on_coords: vec![0],
    };
    assert!(matches!(
        check_injective(&opaque_k0, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));

    // (unproved_fn(k0), 0) on single active k0 -> MUST return Refused, NOT bogus Collision!
    let unproved_in_tuple = KeyExpr::Tuple(vec![
        KeyExpr::VerifiedCall {
            target_id: 99,
            args: vec![KeyExpr::Coord(0)],
            grade: FacetProofGrade::Unknown,
            bijective: false,
        },
        KeyExpr::ConstInt(Int::zero()),
    ]);
    assert!(matches!(
        check_injective(&unproved_in_tuple, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));
}

#[test]
fn powers_div_mod_and_linear_edge_cases() {
    let doms = [int_top()];
    // k^0 -> Collision; k^1 -> Identity Bijective.
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 0 }, &doms),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 1 }, &doms),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::Identity
    ));
    // k^2 on FiniteSet {-3, 3} -> Collision; on FiniteSet {-2, 1, 3} (no symmetric pair) -> Refused.
    let fs_sym = KeyDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(FiniteSet::from_elements([Int::from(-3), Int::from(3)])),
        )
        .unwrap(),
    );
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 2 }, &[fs_sym]),
        InjectivityOutcome::Collision(_)
    ));
    let fs_asym = KeyDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(FiniteSet::from_elements([
                Int::from(-2),
                Int::from(1),
                Int::from(3),
            ])),
        )
        .unwrap(),
    );
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 2 }, &[fs_asym]),
        InjectivityOutcome::Refused(_)
    ));

    // Zero linear slope (int & rat) -> Collision.
    let zero_int = KeyExpr::IntLinear {
        terms: vec![(0, Int::zero())],
        offset: Int::from(5),
    };
    assert!(matches!(
        check_injective(&zero_int, &doms),
        InjectivityOutcome::Collision(_)
    ));
    let zero_rat = KeyExpr::RatLinear {
        terms: vec![(0, Rat::zero())],
        offset: Rat::from_int(Int::from(2)),
    };
    assert!(matches!(
        check_injective(&zero_rat, &[KeyDomain::Rat { singleton: None }]),
        InjectivityOutcome::Collision(_)
    ));

    // Bare div: k div 1 -> Bijective, k div 4 -> Collision, k mod 0 -> invalid constraint refusal.
    assert!(matches!(
        check_injective(
            &KeyExpr::Div {
                inner: Box::new(KeyExpr::Coord(0)),
                divisor: Int::one(),
            },
            &doms
        ),
        InjectivityOutcome::Proven(_)
    ));
    assert!(matches!(
        check_injective(
            &KeyExpr::Div {
                inner: Box::new(KeyExpr::Coord(0)),
                divisor: Int::from(4),
            },
            &[int_range(0, 10)]
        ),
        InjectivityOutcome::Collision(_)
    ));
    let bad_mod_out = check_injective(
        &KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::zero(),
        },
        &doms,
    );
    assert!(matches!(
        bad_mod_out,
        InjectivityOutcome::Refused(ref r)
            if r.domain_refusal.as_ref().map(|d| d.kind) == Some(RefusalKind::InvalidConstraint)
    ));
}
