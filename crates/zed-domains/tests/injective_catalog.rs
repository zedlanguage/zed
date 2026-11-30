//! Comprehensive tests for all 9 entries of Zed's fixed spec-versioned
//! algebraic injectivity witness catalog (`R3-02a`).

use zed_domains::{
    CatalogEntry, CollisionCounterexample, Congruence, EdgeInvertibility,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityWitness, IntDomain, Interval,
    KeyDomain, KeyExpr, PieceBranch, WitnessDetail, WitnessVal, check_injective,
};
use zed_num::{Int, Rat};

type TestRes = Result<(), String>;

fn int_top() -> KeyDomain {
    KeyDomain::Int(IntDomain::top())
}

fn int_iv(iv: Interval) -> KeyDomain {
    KeyDomain::Int(IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top))
}

fn int_range(lo: i64, hi: i64) -> KeyDomain {
    int_iv(Interval::from_i64(lo, hi))
}

fn int_at_least(lo: i64) -> KeyDomain {
    int_iv(Interval::at_least(Int::from(lo)))
}

fn int_at_most(hi: i64) -> KeyDomain {
    int_iv(Interval::at_most(Int::from(hi)))
}

fn int_singleton(v: i64) -> KeyDomain {
    KeyDomain::Int(IntDomain::singleton(Int::from(v)))
}

fn expect_proven(out: InjectivityOutcome) -> Result<InjectivityWitness, String> {
    match out {
        InjectivityOutcome::Proven(w) => Ok(w),
        other => Err(format!("expected Proven, got {other:?}")),
    }
}

fn expect_collision(out: InjectivityOutcome) -> Result<CollisionCounterexample, String> {
    match out {
        InjectivityOutcome::Collision(c) => Ok(c),
        other => Err(format!("expected Collision, got {other:?}")),
    }
}

#[test]
fn entry1_identity_tagged_and_constants() -> TestRes {
    let doms = [int_top()];
    let w = expect_proven(check_injective(&KeyExpr::Coord(0), &doms))?;
    assert_eq!(w.catalog_version, INJECTIVITY_CATALOG_VERSION);
    assert_eq!(w.entry, CatalogEntry::Identity);
    assert_eq!(w.invertibility, EdgeInvertibility::Bijective);
    assert_eq!(w.detail, WitnessDetail::Identity);

    let tagged = KeyExpr::Tag {
        tag_id: 42,
        inner: Box::new(KeyExpr::Coord(0)),
    };
    let tw = expect_proven(check_injective(&tagged, &doms))?;
    assert_eq!(tw.entry, CatalogEntry::Identity);
    assert_eq!(tw.invertibility, EdgeInvertibility::Injective);
    assert_eq!(tw.detail, WitnessDetail::Tagged { tag_id: 42 });
    assert_eq!(tw.sub_witnesses.len(), 1);

    assert!(matches!(
        check_injective(&KeyExpr::ConstInt(Int::from(7)), &[KeyDomain::Finite(0)]),
        InjectivityOutcome::Proven(_)
    ));
    assert!(matches!(
        check_injective(&KeyExpr::ConstInt(Int::from(7)), &[int_singleton(5)]),
        InjectivityOutcome::Proven(_)
    ));

    let col = expect_collision(check_injective(&KeyExpr::ConstInt(Int::from(9)), &doms))?;
    assert_ne!(col.first_key, col.second_key);
    assert_eq!(col.shared_output, WitnessVal::Int(Int::from(9)));
    assert_eq!(col.nearest_entry, CatalogEntry::Identity);

    let tagged_const = KeyExpr::Tag {
        tag_id: 7,
        inner: Box::new(KeyExpr::ConstTag(3)),
    };
    let tcol = expect_collision(check_injective(&tagged_const, &doms))?;
    assert!(matches!(
        tcol.shared_output,
        WitnessVal::Tag { tag_id: 7, .. }
    ));
    Ok(())
}

#[test]
fn entry2_tuple_permutation_reassociation_and_dropped_coord() -> TestRes {
    let doms = [int_top(), KeyDomain::Unbounded, KeyDomain::Finite(2)];

    let perm = KeyExpr::Tuple(vec![
        KeyExpr::Coord(2),
        KeyExpr::Coord(0),
        KeyExpr::Coord(1),
    ]);
    let w = expect_proven(check_injective(&perm, &doms))?;
    assert_eq!(w.entry, CatalogEntry::TuplePermute);
    assert_eq!(w.invertibility, EdgeInvertibility::Bijective);
    assert_eq!(
        w.detail,
        WitnessDetail::Permutation {
            order: vec![2, 0, 1]
        }
    );

    let re_assoc = KeyExpr::Tuple(vec![
        KeyExpr::Tuple(vec![KeyExpr::Coord(2), KeyExpr::Coord(0)]),
        KeyExpr::Tuple(vec![KeyExpr::Coord(1), KeyExpr::Coord(0)]),
    ]);
    let rw = expect_proven(check_injective(&re_assoc, &doms))?;
    assert_eq!(rw.entry, CatalogEntry::TuplePermute);
    assert_eq!(rw.invertibility, EdgeInvertibility::Injective);

    let dropped = KeyExpr::Tuple(vec![KeyExpr::Coord(0), KeyExpr::Coord(2)]);
    let col = expect_collision(check_injective(&dropped, &doms))?;
    assert_ne!(col.first_key, col.second_key);

    let doms_sing = [int_top(), int_singleton(99)];
    let sw = expect_proven(check_injective(&KeyExpr::Coord(0), &doms_sing))?;
    assert_eq!(sw.invertibility, EdgeInvertibility::Bijective);
    Ok(())
}

#[test]
fn entry3_component_product_and_lifted_collision() -> TestRes {
    let doms = [int_range(0, 9), int_top()];
    let prod = KeyExpr::Tuple(vec![
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(10),
        },
        KeyExpr::IntLinear {
            terms: vec![(1, Int::from(2))],
            offset: Int::one(),
        },
    ]);
    let w = expect_proven(check_injective(&prod, &doms))?;
    assert_eq!(w.entry, CatalogEntry::ComponentProduct);
    assert_eq!(w.detail, WitnessDetail::ComponentProduct { groups: 2 });
    assert_eq!(w.sub_witnesses.len(), 2);

    let bad_prod = KeyExpr::Tuple(vec![
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(5),
        },
        KeyExpr::IntLinear {
            terms: vec![(1, Int::one())],
            offset: Int::one(),
        },
    ]);
    let col = expect_collision(check_injective(&bad_prod, &doms))?;
    assert_ne!(col.first_key, col.second_key);
    assert_eq!(col.nearest_entry, CatalogEntry::ContiguousMod);
    Ok(())
}

#[test]
fn entry4_widening_residue_backlinked_vs_injective() -> TestRes {
    let doms = [int_top()];
    let with_val = KeyExpr::Tuple(vec![
        KeyExpr::Opaque {
            depends_on_value: true,
            depends_on_coords: vec![0],
        },
        KeyExpr::Coord(0),
    ]);
    let w = expect_proven(check_injective(&with_val, &doms))?;
    assert_eq!(w.entry, CatalogEntry::WideningResidue);
    assert_eq!(w.invertibility, EdgeInvertibility::Backlinked);
    assert_eq!(w.detail, WitnessDetail::Residue { output_arity: 2 });

    let pure_widen = KeyExpr::Tuple(vec![
        KeyExpr::Opaque {
            depends_on_value: false,
            depends_on_coords: vec![0],
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one())],
            offset: Int::one(),
        },
    ]);
    let pw = expect_proven(check_injective(&pure_widen, &doms))?;
    assert_eq!(pw.entry, CatalogEntry::WideningResidue);
    assert_eq!(pw.invertibility, EdgeInvertibility::Injective);
    Ok(())
}

#[test]
fn entry5_monotone_linear_powers_and_piecewise() -> TestRes {
    let doms = [int_top()];
    let neg_shift = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(-1))],
        offset: Int::from(5),
    };
    let w1 = expect_proven(check_injective(&neg_shift, &doms))?;
    assert_eq!(w1.entry, CatalogEntry::StrictMonotone);
    assert_eq!(w1.invertibility, EdgeInvertibility::Bijective);

    let scaled = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(3))],
        offset: Int::one(),
    };
    let w2 = expect_proven(check_injective(&scaled, &doms))?;
    assert_eq!(w2.invertibility, EdgeInvertibility::Injective);

    let rat_dom = [KeyDomain::Rat { singleton: None }];
    let rat_lin = KeyExpr::RatLinear {
        terms: vec![(0, Rat::new(Int::one(), Int::from(2)).unwrap())],
        offset: Rat::from_int(Int::from(3)),
    };
    let rw = expect_proven(check_injective(&rat_lin, &rat_dom))?;
    assert_eq!(rw.invertibility, EdgeInvertibility::Bijective);

    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 3 }, &doms),
        InjectivityOutcome::Proven(w) if w.detail == WitnessDetail::MonotonePower { exp: 3 }
    ));
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 2 }, &[int_at_least(0)]),
        InjectivityOutcome::Proven(_)
    ));
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 2 }, &[int_at_most(0)]),
        InjectivityOutcome::Proven(_)
    ));
    let sq_col = expect_collision(check_injective(
        &KeyExpr::IntPow { coord: 0, exp: 2 },
        &[int_range(-5, 5)],
    ))?;
    assert_eq!(sq_col.first_key, WitnessVal::Int(Int::from(-1)));
    assert_eq!(sq_col.second_key, WitnessVal::Int(Int::from(1)));
    assert_eq!(sq_col.shared_output, WitnessVal::Int(Int::from(1)));

    let pw_ok = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::at_most(Int::from(-1)),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-2))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::at_least(Int::zero()),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(2))],
                    offset: Int::one(),
                },
            },
        ],
    };
    let pw_w = expect_proven(check_injective(&pw_ok, &doms))?;
    assert_eq!(
        pw_w.detail,
        WitnessDetail::PiecewiseMonotone { branch_count: 2 }
    );

    let pw_bad = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::at_most(Int::from(-1)),
                expr: KeyExpr::IntLinear {
                    terms: vec![(0, Int::from(-1))],
                    offset: Int::zero(),
                },
            },
            PieceBranch {
                domain: Interval::at_least(Int::zero()),
                expr: KeyExpr::Coord(0),
            },
        ],
    };
    let pw_col = expect_collision(check_injective(&pw_bad, &doms))?;
    assert_ne!(pw_col.first_key, pw_col.second_key);
    Ok(())
}
