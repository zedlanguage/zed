//! Catalog Entries 6–9 tests for Zed's fixed spec-versioned algebraic
//! injectivity witness catalog (`R3-02a`).

use zed_domains::{
    CatalogEntry, CollisionCounterexample, Congruence, EdgeInvertibility, FacetProofGrade,
    FiniteSet, InjectivityOutcome, InjectivityRefusal, InjectivityWitness, IntDomain, Interval,
    KeyDomain, KeyExpr, RefusalKind, WitnessDetail, WitnessVal, check_injective,
};
use zed_num::Int;

type TestRes = Result<(), String>;

fn int_top() -> KeyDomain {
    KeyDomain::Int(IntDomain::top())
}

fn int_range(lo: i64, hi: i64) -> KeyDomain {
    KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
            .unwrap_or_else(IntDomain::top),
    )
}

fn int_cong(lo: i64, hi: i64, m: i64, r: i64) -> KeyDomain {
    let dom = IntDomain::reduce(
        Interval::from_i64(lo, hi),
        Congruence::new(Int::from(m), Int::from(r)),
        None,
    )
    .unwrap_or_else(IntDomain::top);
    KeyDomain::Int(dom)
}

fn int_finite(vals: &[i64]) -> KeyDomain {
    let set = FiniteSet::from_elements(vals.iter().copied().map(Int::from));
    let dom = IntDomain::reduce(Interval::top(), Congruence::top(), Some(set))
        .unwrap_or_else(IntDomain::top);
    KeyDomain::Int(dom)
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

fn expect_refused(out: InjectivityOutcome) -> Result<InjectivityRefusal, String> {
    match out {
        InjectivityOutcome::Refused(r) => Ok(r),
        other => Err(format!("expected Refused, got {other:?}")),
    }
}

#[test]
fn entry6_contiguous_mod_interval_congruence_and_finite_set() -> TestRes {
    let expr_mod10 = KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(10),
    };
    assert!(matches!(
        check_injective(&expr_mod10, &[int_range(10, 19)]),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::ContiguousMod
    ));

    let col = expect_collision(check_injective(&expr_mod10, &[int_range(10, 20)]))?;
    assert_eq!(col.first_key, WitnessVal::Int(Int::from(10)));
    assert_eq!(col.second_key, WitnessVal::Int(Int::from(20)));
    assert_eq!(col.shared_output, WitnessVal::Int(Int::zero()));

    let affine_mod = KeyExpr::Mod {
        inner: Box::new(KeyExpr::IntLinear {
            terms: vec![(0, Int::from(3))],
            offset: Int::one(),
        }),
        modulus: Int::from(7),
    };
    assert!(matches!(
        check_injective(&affine_mod, &[int_range(0, 6)]),
        InjectivityOutcome::Proven(_)
    ));

    let mod8 = KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(8),
    };
    assert!(matches!(
        check_injective(&mod8, &[int_cong(0, 6, 2, 0)]),
        InjectivityOutcome::Proven(_)
    ));

    let mod5 = KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(5),
    };
    assert!(matches!(
        check_injective(&mod5, &[int_finite(&[0, 6, 12, 18])]),
        InjectivityOutcome::Proven(_)
    ));
    let fcol = expect_collision(check_injective(&mod5, &[int_finite(&[1, 6, 12])]))?;
    assert_eq!(fcol.shared_output, WitnessVal::Int(Int::one()));
    Ok(())
}

#[test]
fn entry7_euclidean_pack_and_unpack() -> TestRes {
    let pack2 = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(16)), (1, Int::one())],
        offset: Int::zero(),
    };
    let w = expect_proven(check_injective(&pack2, &[int_top(), int_range(0, 15)]))?;
    assert_eq!(w.entry, CatalogEntry::EuclideanPackUnpack);
    assert_eq!(
        w.detail,
        WitnessDetail::EuclideanStride {
            stride: Int::from(16)
        }
    );

    let col = expect_collision(check_injective(
        &pack2,
        &[int_range(0, 10), int_range(0, 16)],
    ))?;
    assert_ne!(col.first_key, col.second_key);

    let pack3 = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(24)), (1, Int::from(4)), (2, Int::one())],
        offset: Int::zero(),
    };
    assert!(matches!(
        check_injective(&pack3, &[int_top(), int_range(0, 5), int_range(0, 3)]),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::EuclideanPackUnpack
    ));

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
    let uw = expect_proven(check_injective(&unpack, &[int_top()]))?;
    assert_eq!(uw.entry, CatalogEntry::EuclideanPackUnpack);
    assert_eq!(uw.invertibility, EdgeInvertibility::Bijective);
    assert_eq!(
        uw.detail,
        WitnessDetail::EuclideanUnpack {
            divisor: Int::from(8)
        }
    );
    Ok(())
}

#[test]
fn entry8_full_rank_affine_cycles_singular_and_dense_refusal() -> TestRes {
    let dom2 = [int_top(), int_top()];
    // Hadamard (x + y, x - y) has det = -2: full-rank Injective over Z^2 (not Bijective!).
    let hadamard = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::from(-1))],
            offset: Int::zero(),
        },
    ]);
    let hw = expect_proven(check_injective(&hadamard, &dom2))?;
    assert_eq!(hw.entry, CatalogEntry::FullColumnRankAffine);
    assert_eq!(hw.invertibility, EdgeInvertibility::Injective);
    assert_eq!(hw.detail, WitnessDetail::AffineRank { rank: 2, rows: 2 });

    let dom3 = [int_top(), int_top(), int_top()];
    let cyclic3 = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(1, Int::one()), (2, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(2, Int::one()), (0, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&cyclic3, &dom3),
        InjectivityOutcome::Proven(w)
            if w.detail == WitnessDetail::AffineRank { rank: 3, rows: 3 }
                && w.invertibility == EdgeInvertibility::Injective
    ));

    let singular = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2)), (1, Int::from(2))],
            offset: Int::zero(),
        },
    ]);
    let scol = expect_collision(check_injective(&singular, &dom2))?;
    assert_ne!(scol.first_key, scol.second_key);

    let dense3 = KeyExpr::Tuple(vec![
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one()), (2, Int::one())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(2)), (1, Int::from(3)), (2, Int::from(5))],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(7)), (1, Int::from(11)), (2, Int::from(13))],
            offset: Int::zero(),
        },
    ]);
    let dr = expect_refused(check_injective(&dense3, &dom3))?;
    assert_eq!(dr.nearest_entry, CatalogEntry::FullColumnRankAffine);
    assert_eq!(
        dr.domain_refusal.as_ref().map(|d| d.kind),
        Some(RefusalKind::CoupledDenseSystem)
    );
    Ok(())
}

#[test]
fn entry9_verified_call_and_unique_field() -> TestRes {
    let doms = [int_top()];
    let call_ok = KeyExpr::VerifiedCall {
        target_id: 11,
        args: vec![KeyExpr::Coord(0)],
        grade: FacetProofGrade::Proved,
        bijective: true,
    };
    let w = expect_proven(check_injective(&call_ok, &doms))?;
    assert_eq!(w.entry, CatalogEntry::VerifiedFacet);
    assert_eq!(w.invertibility, EdgeInvertibility::Bijective);

    let call_assumed = KeyExpr::VerifiedCall {
        target_id: 12,
        args: vec![KeyExpr::Coord(0)],
        grade: FacetProofGrade::Assumed,
        bijective: false,
    };
    assert!(matches!(
        check_injective(&call_assumed, &doms),
        InjectivityOutcome::Refused(r) if r.nearest_entry == CatalogEntry::VerifiedFacet
    ));

    let uniq_proved = KeyExpr::UniqueField {
        field_id: 5,
        receiver_coord: 0,
        grade: FacetProofGrade::Proved,
        transactional: false,
    };
    let up = expect_proven(check_injective(&uniq_proved, &[KeyDomain::Unbounded]))?;
    assert!(!up.requires_collision_atom);
    assert_eq!(up.invertibility, EdgeInvertibility::Injective);

    let uniq_tx = KeyExpr::UniqueField {
        field_id: 6,
        receiver_coord: 0,
        grade: FacetProofGrade::Unknown,
        transactional: true,
    };
    let ut = expect_proven(check_injective(&uniq_tx, &[KeyDomain::Unbounded]))?;
    assert!(ut.requires_collision_atom);
    assert_eq!(ut.invertibility, EdgeInvertibility::Backlinked);

    let uniq_unproved = KeyExpr::UniqueField {
        field_id: 7,
        receiver_coord: 0,
        grade: FacetProofGrade::Bounded,
        transactional: false,
    };
    assert!(matches!(
        check_injective(&uniq_unproved, &[KeyDomain::Unbounded]),
        InjectivityOutcome::Refused(_)
    ));
    Ok(())
}
