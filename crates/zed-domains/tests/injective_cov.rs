//! Targeted edge-case coverage suite for `zed_domains::injective` (`R3-02a`),
//! exercising every remaining domain, arithmetic, packing, affine, piecewise,
//! and tuple fallback branch.

use zed_domains::{
    Congruence, FacetProofGrade, FiniteSet, InjectivityOutcome, IntDomain, Interval, KeyDomain,
    KeyExpr, PieceBranch, check_injective,
};
use zed_num::{Int, Rat};

fn int_top() -> KeyDomain {
    KeyDomain::Int(IntDomain::top())
}

fn int_iv(iv: Interval) -> KeyDomain {
    KeyDomain::Int(IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top))
}

fn int_cong(iv: Interval, m: i64, r: i64) -> KeyDomain {
    KeyDomain::Int(
        IntDomain::reduce(iv, Congruence::new(Int::from(m), Int::from(r)), None)
            .unwrap_or_else(IntDomain::top),
    )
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
fn dispatcher_multi_coord_and_tagged_refusal() {
    let dom2 = [int_top(), int_top()];
    // IntPow, Piecewise, RatLinear with 2 active coords -> dropped_or_refuse Collision.
    assert!(matches!(
        check_injective(&KeyExpr::IntPow { coord: 0, exp: 3 }, &dom2),
        InjectivityOutcome::Collision(_)
    ));
    let pw = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::top(),
            expr: KeyExpr::Coord(0),
        }],
    };
    assert!(matches!(
        check_injective(&pw, &dom2),
        InjectivityOutcome::Collision(_)
    ));
    let rat2 = KeyExpr::RatLinear {
        terms: vec![(0, Rat::one())],
        offset: Rat::zero(),
    };
    assert!(matches!(
        check_injective(&rat2, &dom2),
        InjectivityOutcome::Collision(_)
    ));
    // Tag wrapping a Refused opaque -> Refused propagated.
    let tagged_opaque = KeyExpr::Tag {
        tag_id: 5,
        inner: Box::new(KeyExpr::Opaque {
            depends_on_value: false,
            depends_on_coords: vec![0],
        }),
    };
    assert!(matches!(
        check_injective(&tagged_opaque, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));
}

#[test]
fn packing_and_mod_edge_branches() {
    // Mod on 2 active coords -> Collision (drops coord 1).
    let mod5 = KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(5),
    };
    assert!(matches!(
        check_injective(&mod5, &[int_top(), int_top()]),
        InjectivityOutcome::Collision(_)
    ));
    // Mod on non-Int domain -> Refused.
    assert!(matches!(
        check_injective(&mod5, &[KeyDomain::Unbounded]),
        InjectivityOutcome::Refused(_)
    ));
    // Mod on non-affine inner -> Refused.
    let mod_pow = KeyExpr::Mod {
        inner: Box::new(KeyExpr::IntPow { coord: 0, exp: 3 }),
        modulus: Int::from(5),
    };
    assert!(matches!(
        check_injective(&mod_pow, &[int_top()]),
        InjectivityOutcome::Refused(_)
    ));
    // Mod on zero-slope linear -> Collision.
    let mod_const = KeyExpr::Mod {
        inner: Box::new(KeyExpr::IntLinear {
            terms: vec![(0, Int::zero())],
            offset: Int::from(3),
        }),
        modulus: Int::from(5),
    };
    assert!(matches!(
        check_injective(&mod_const, &[int_top()]),
        InjectivityOutcome::Collision(_)
    ));
    // Non-isolated tuple with FiniteSet mod collision + interval mod failure exercises ProveOnly Refused paths.
    let non_iso_fs = KeyExpr::Tuple(vec![
        mod5.clone(),
        KeyExpr::IntLinear {
            terms: vec![(0, Int::one()), (1, Int::one())],
            offset: Int::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&non_iso_fs, &[int_finite(&[1, 6]), int_top()]),
        InjectivityOutcome::Refused(_)
    ));
    assert!(matches!(
        check_injective(&non_iso_fs, &[int_top(), int_top()]),
        InjectivityOutcome::Refused(_)
    ));
    // Upper-bounded only (-inf, 5] with mod 3 -> exercises pick_int_in_domain NegInf/Finite and base.sub(diff).
    let mod3 = KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(3),
    };
    assert!(matches!(
        check_injective(&mod3, &[int_iv(Interval::at_most(Int::from(5)))]),
        InjectivityOutcome::Collision(_)
    ));
}

#[test]
fn power_congruence_symmetric_and_asymmetric() {
    let sq = KeyExpr::IntPow { coord: 0, exp: 2 };
    // 2Z (r == 0, 1 not in domain) -> picks cand = m = 2, collides (-2, 2).
    assert!(matches!(
        check_injective(&sq, &[int_cong(Interval::from_i64(-10, 10), 2, 0)]),
        InjectivityOutcome::Collision(_)
    ));
    // 4Z + 2 (2*r mod 4 == 0, 1 not in domain) -> picks cand = r = 2, collides (-2, 2).
    assert!(matches!(
        check_injective(&sq, &[int_cong(Interval::from_i64(-10, 10), 4, 2)]),
        InjectivityOutcome::Collision(_)
    ));
    // 4Z + 1 (no symmetric pair -c, +c) -> Refused.
    assert!(matches!(
        check_injective(&sq, &[int_cong(Interval::from_i64(-10, 10), 4, 1)]),
        InjectivityOutcome::Refused(_)
    ));
}

#[test]
fn eval_and_witness_picking_comprehensive() {
    // FiniteSet two-distinct picking & Rat { singleton: None / Some } & congruence offset rem != 0.
    assert!(matches!(
        check_injective(&KeyExpr::ConstInt(Int::from(7)), &[int_finite(&[10, 20])]),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(
            &KeyExpr::ConstRat(Rat::one()),
            &[
                KeyDomain::Rat {
                    singleton: Some(Rat::zero()),
                },
                KeyDomain::Rat { singleton: None },
            ]
        ),
        InjectivityOutcome::Collision(_)
    ));
    // Lower-bounded congruence where lo is not aligned (lo=1, 3Z+0 -> picks 3).
    assert!(matches!(
        check_injective(
            &KeyExpr::ConstInt(Int::zero()),
            &[int_cong(Interval::from_i64(1, 10), 3, 0)]
        ),
        InjectivityOutcome::Collision(_)
    ));

    // Eval Tag, Mod, Div, IntPow, RatLinear(Int) inside dropped-coord collision.
    let rich_drop = KeyExpr::Tuple(vec![
        KeyExpr::Tag {
            tag_id: 9,
            inner: Box::new(KeyExpr::Coord(0)),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(5),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::from(2),
        },
        KeyExpr::IntPow { coord: 0, exp: 2 },
        KeyExpr::RatLinear {
            terms: vec![(0, Rat::one())],
            offset: Rat::zero(),
        },
    ]);
    assert!(matches!(
        check_injective(&rich_drop, &[int_top(), int_top()]),
        InjectivityOutcome::Collision(_)
    ));

    // UniqueField with varying receiver -> opaque_is_invariant returns false -> Refused (no false collision!).
    let uf_tuple = KeyExpr::Tuple(vec![
        KeyExpr::UniqueField {
            field_id: 1,
            receiver_coord: 0,
            grade: FacetProofGrade::Unknown,
            transactional: false,
        },
        KeyExpr::ConstInt(Int::zero()),
    ]);
    assert!(matches!(
        check_injective(&uf_tuple, &[KeyDomain::Unbounded]),
        InjectivityOutcome::Refused(_)
    ));

    // Opaque depending on coord 0 while coord 1 is dropped -> invariant on coord 0, valid collision on coord 1!
    let opaque_ok_drop = KeyExpr::Tuple(vec![
        KeyExpr::Opaque {
            depends_on_value: false,
            depends_on_coords: vec![0],
        },
        KeyExpr::ConstInt(Int::zero()),
    ]);
    assert!(matches!(
        check_injective(&opaque_ok_drop, &[int_top(), int_top()]),
        InjectivityOutcome::Collision(_)
    ));

    // FiniteSet pick_two_ints_with_diff hit and miss (packing collision on FiniteSet {0, 4, 8} vs {0, 3}).
    let pack = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(4)), (1, Int::one())],
        offset: Int::zero(),
    };
    assert!(matches!(
        check_injective(&pack, &[int_finite(&[0, 1]), int_finite(&[0, 4, 8])]),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(&pack, &[int_finite(&[0, 1]), int_finite(&[0, 3, 5])]),
        InjectivityOutcome::Refused(_)
    ));
}
