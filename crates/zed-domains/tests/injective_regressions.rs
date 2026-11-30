//! Verifier Round-2 soundness regressions and affine/tuple edge tests for
//! `zed_domains::injective` (`R3-02a`).

use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, FiniteSet, InjectivityOutcome,
    IntDomain, Interval, KeyDomain, KeyExpr, PieceBranch, RefusalKind, WitnessDetail, WitnessVal,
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
fn defect1_non_numeric_carriers_never_falsely_certified() {
    let f64_dom = [KeyDomain::Unbounded];
    // k -> k + 1, 2 * k, k ^ 3, (1/2) * k on non-integer/non-rational carrier MUST refuse!
    let k_plus_1 = KeyExpr::IntLinear {
        terms: vec![(0, Int::one())],
        offset: Int::one(),
    };
    assert!(matches!(
        check_injective(&k_plus_1, &f64_dom),
        InjectivityOutcome::Refused(_)
    ));
    let rat_half = KeyExpr::RatLinear {
        terms: vec![(0, Rat::new(Int::one(), Int::from(2)).unwrap())],
        offset: Rat::zero(),
    };
    assert!(matches!(
        check_injective(&rat_half, &f64_dom),
        InjectivityOutcome::Refused(_)
    ));
    // RatLinear on Int domain IS Injective (not Bijective onto Rat).
    assert!(matches!(
        check_injective(&rat_half, &[int_top()]),
        InjectivityOutcome::Proven(w) if w.invertibility == EdgeInvertibility::Injective
    ));
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 3 }, &f64_dom),
        InjectivityOutcome::Refused(_)
    ));
    // Packing where outermost coordinate is Unbounded (f64) MUST refuse!
    let pack = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(16)), (1, Int::one())],
        offset: Int::zero(),
    };
    assert!(matches!(
        check_injective(&pack, &[KeyDomain::Unbounded, int_range(0, 15)]),
        InjectivityOutcome::Refused(_)
    ));
    // Unpacking on non-Int domain MUST refuse!
    let unpack = KeyExpr::Tuple(vec![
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
        check_injective(&unpack, &f64_dom),
        InjectivityOutcome::Refused(_)
    ));
}

#[test]
fn defect2_singleton_constant_piecewise_branches_checked_for_collisions() {
    let dom = [int_range(0, 10)];
    // [0..=0] -> 5, [1..=10] -> k collides at (0, 5) -> 5!
    let hit_lin = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 0),
                expr: KeyExpr::ConstInt(Int::from(5)),
            },
            PieceBranch {
                domain: Interval::from_i64(1, 10),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    assert!(matches!(
        check_injective(&hit_lin, &dom),
        InjectivityOutcome::Collision(ref col)
            if col.first_key != col.second_key && col.shared_output == WitnessVal::Int(Int::from(5))
    ));

    // Singleton ordered BEFORE non-singleton with same lo: [0..=0] -> 1, [1..=10] -> k -> Collision (0, 1) -> 1!
    let hit_lo = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 0),
                expr: KeyExpr::ConstInt(Int::one()),
            },
            PieceBranch {
                domain: Interval::from_i64(1, 10),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    assert!(matches!(
        check_injective(&hit_lo, &dom),
        InjectivityOutcome::Collision(ref col)
            if col.shared_output == WitnessVal::Int(Int::one())
    ));

    // [0..=0] -> 5, [1..=1] -> 5 collides at (0, 1) -> 5!
    let two_sings = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 0),
                expr: KeyExpr::ConstInt(Int::from(5)),
            },
            PieceBranch {
                domain: Interval::from_i64(1, 1),
                expr: KeyExpr::ConstInt(Int::from(5)),
            },
        ],
    };
    assert!(matches!(
        check_injective(&two_sings, &dom),
        InjectivityOutcome::Collision(ref col)
            if col.first_key != col.second_key && col.shared_output == WitnessVal::Int(Int::from(5))
    ));

    // [0..=0] -> 5 (odd), [1..=10] -> 2 * k (even) IS disjoint -> Proven(branch_count: 2)!
    let sing_disjoint = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 0),
                expr: KeyExpr::ConstInt(Int::from(5)),
            },
            PieceBranch {
                domain: Interval::from_i64(1, 10),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::zero(),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&sing_disjoint, &dom),
        InjectivityOutcome::Proven(ref w)
            if w.detail == WitnessDetail::PiecewiseMonotone { branch_count: 2 }
    ));

    // Singleton constant branch colliding with linear branch on non-aligned residue (no collision in finite dom) -> Refused.
    let sing_before_even = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 0),
                expr: KeyExpr::ConstInt(Int::from(2)),
            },
            PieceBranch {
                domain: Interval::from_i64(2, 10),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::from(-2),
                },
            },
        ],
    };
    assert!(matches!(
        check_injective(&sing_before_even, &dom),
        InjectivityOutcome::Collision(ref col)
            if col.shared_output == WitnessVal::Int(Int::from(2))
    ));
}

#[test]
fn defect4_and_defect5_nested_value_dep_unimodular_and_verified_call_collision() {
    // Defect 4: (#tag(v), k) must be Backlinked (nested depends_on_value inside Tag!).
    let nested_val = KeyExpr::Tuple(vec![
        KeyExpr::Tag {
            tag_id: 7,
            inner: Box::new(KeyExpr::Opaque {
                depends_on_value: true,
                depends_on_coords: Vec::new(),
            }),
        },
        KeyExpr::Coord(0),
    ]);
    assert!(matches!(
        check_injective(&nested_val, &[int_top()]),
        InjectivityOutcome::Proven(ref w)
            if w.entry == CatalogEntry::WideningResidue
                && w.invertibility == EdgeInvertibility::Backlinked
    ));

    // Defect 5a: unimodular triangular (k0, k0 + k1) -> Bijective; non-unimodular (2*k0 + k1, 3*k1) -> Injective!
    let unimod = KeyExpr::Tuple(vec![
        KeyExpr::Coord(0),
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&unimod, &[int_top(), int_top()]),
        InjectivityOutcome::Proven(ref w)
            if w.entry == CatalogEntry::FullColumnRankAffine
                && w.invertibility == EdgeInvertibility::Bijective
    ));

    let non_unimod = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2)), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(1, Int::from(3))],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&non_unimod, &[int_top(), int_top()]),
        InjectivityOutcome::Proven(ref w)
            if w.entry == CatalogEntry::FullColumnRankAffine
                && w.invertibility == EdgeInvertibility::Injective
    ));

    // Defect 5b: VerifiedCall on colliding arg f(k mod 2) -> shared_output MUST be OpaqueVal (not Int(0))!
    let call_col = KeyExpr::VerifiedCall {
        target_id: 42,
        args: vec![KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(2),
        }],
        grade: FacetProofGrade::Proved,
        bijective: false,
    };
    assert!(matches!(
        check_injective(&call_col, &[int_range(0, 5)]),
        InjectivityOutcome::Collision(ref col) if col.shared_output == WitnessVal::OpaqueVal
    ));
}

#[test]
fn affine_peeling_zero_col_rank_deficiency_and_gain_overflow() {
    let dom3 = [int_top(), int_top(), int_top()];
    let tri = KeyExpr::Tuple(vec![
        KeyExpr::Coord(0),
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one()), (2, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&tri, &dom3),
        InjectivityOutcome::Proven(w)
            if w.entry == CatalogEntry::FullColumnRankAffine
                && w.invertibility == EdgeInvertibility::Bijective
    ));

    let zero_col = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::from(-1))],
            offset: Int::zero(),
        },
        KeyExpr::ConstInt(Int::zero()),
    ]);
    assert!(matches!(
        check_injective(&zero_col, &dom3),
        InjectivityOutcome::Collision(_)
    ));

    let underdet = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one()), (2, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2)), (1, Int::from(3)), (2, Int::from(5))],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&underdet, &dom3),
        InjectivityOutcome::Refused(r) if r.nearest_entry == CatalogEntry::FullColumnRankAffine
    ));

    let affine_widen = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::from(-1))],
            offset: Int::zero(),
        },
        KeyExpr::Opaque {
            depends_on_value: true,
            depends_on_coords: Vec::new(),
        },
    ]);
    assert!(matches!(
        check_injective(&affine_widen, &[int_top(), int_top()]),
        InjectivityOutcome::Proven(ref aw)
            if aw.entry == CatalogEntry::WideningResidue
                && aw.invertibility == EdgeInvertibility::Backlinked
    ));

    let unpack_widen = KeyExpr::Tuple(vec![
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::from(4),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(4),
        },
        KeyExpr::Opaque {
            depends_on_value: true,
            depends_on_coords: Vec::new(),
        },
    ]);
    assert!(matches!(
        check_injective(&unpack_widen, &[int_top()]),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::WideningResidue
    ));

    let n = 300usize;
    let factor = Int::from(1i64 << 40);
    let mut rows = Vec::with_capacity(n);
    for i in 0..n {
        let next = (i + 1) % n;
        rows.push(KeyExpr::IntLinear {
            terms: vec![(i as u32, factor.clone()), (next as u32, Int::from(-1))],
            offset: Int::zero(),
        });
    }
    let dom_n = vec![int_top(); n];
    assert!(matches!(
        check_injective(&KeyExpr::Tuple(rows), &dom_n),
        InjectivityOutcome::Refused(ref ov)
            if ov.domain_refusal.as_ref().map(|d| d.kind) == Some(RefusalKind::ModulusOverflow)
    ));
}

#[test]
fn tuple_domain_witness_picking_and_eval_edges() {
    let nested = [KeyDomain::Tuple(vec![
        KeyDomain::Finite(1),
        KeyDomain::Finite(2),
    ])];
    assert!(matches!(
        check_injective(&KeyExpr::ConstRat(Rat::one()), &nested),
        InjectivityOutcome::Collision(ref col)
            if matches!(col.first_key, WitnessVal::Tuple(_))
                && col.shared_output == WitnessVal::Rat(Rat::one())
    ));

    // Value-dependence nested inside Tuple, VerifiedCall, and Piecewise must still be Backlinked.
    let val_dep = KeyExpr::Opaque {
        depends_on_value: true,
        depends_on_coords: Vec::new(),
    };
    let in_nested_tup = KeyExpr::Tuple(vec![
        KeyExpr::Tuple(vec![val_dep.clone()]),
        KeyExpr::Coord(0),
    ]);
    let in_vcall = KeyExpr::Tuple(vec![
        KeyExpr::VerifiedCall {
            target_id: 1,
            bijective: false,
            grade: FacetProofGrade::Proved,
            args: vec![val_dep.clone()],
        },
        KeyExpr::Coord(0),
    ]);
    let in_pw = KeyExpr::Tuple(vec![
        KeyExpr::Piecewise {
            coord: 0,
            branches: vec![PieceBranch {
                domain: Interval::from_i64(0, 5),
                expr: val_dep,
            }],
        },
        KeyExpr::Coord(0),
    ]);
    for e in [&in_nested_tup, &in_vcall, &in_pw] {
        assert!(matches!(
            check_injective(e, &[int_top()]),
            InjectivityOutcome::Proven(ref w)
                if w.entry == CatalogEntry::WideningResidue
                    && w.invertibility == EdgeInvertibility::Backlinked
        ));
    }

    // Lifted IntPow collision MUST be suppressed by opaque_is_invariant when a sibling
    // UniqueField or unproved VerifiedCall varies on the colliding coordinate.
    let uf_pair = KeyExpr::Tuple(vec![
        KeyExpr::UniqueField {
            receiver_coord: 0,
            field_id: 1,
            grade: FacetProofGrade::Assumed,
            transactional: false,
        },
        KeyExpr::IntPow { coord: 0, exp: 2 },
    ]);
    assert!(matches!(
        check_injective(&uf_pair, &[int_range(-2, 2)]),
        InjectivityOutcome::Refused(_)
    ));
    let vc_pair = KeyExpr::Tuple(vec![
        KeyExpr::VerifiedCall {
            target_id: 9,
            bijective: false,
            grade: FacetProofGrade::Assumed,
            args: vec![KeyExpr::Coord(0)],
        },
        KeyExpr::IntPow { coord: 0, exp: 2 },
    ]);
    assert!(matches!(
        check_injective(&vc_pair, &[int_range(-2, 2)]),
        InjectivityOutcome::Refused(_)
    ));

    // Constant collision across [singleton FiniteSet, int_top] skips singleton FiniteSet cleanly.
    let single_fs = KeyDomain::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(FiniteSet::singleton(Int::from(7))),
        )
        .unwrap_or_else(IntDomain::top),
    );
    assert!(matches!(
        check_injective(&KeyExpr::ConstInt(Int::zero()), &[single_fs, int_top()]),
        InjectivityOutcome::Collision(_)
    ));
}
