//! Soundness and precision tests for Z3 Pass 4 `Congruence` tightening
//! (`bit_and` zero-bit alignment + `{0}` annihilation, `bit_or` one-bit
//! alignment + `{-1}` annihilation, and `min` / `max`).

#![forbid(unsafe_code)]

use zed_domains::Congruence;
use zed_num::Int;

fn cong(m: i64, r: i64) -> Congruence {
    Congruence::new(Int::from(m), Int::from(r))
}

#[test]
fn bit_and_preserves_zero_singleton_and_onesided_zero_alignment() {
    let top = Congruence::top();
    let zero = Congruence::singleton(Int::zero());
    // Singleton {0} annihilates Top in both operand orders.
    assert_eq!(zero.bit_and(&top), zero);
    assert_eq!(top.bit_and(&zero), zero);

    // One-sided `0 (mod 8) & Top` stays `0 (mod 8)`.
    let mod8_zero = cong(8, 0);
    assert_eq!(mod8_zero.bit_and(&top), cong(8, 0));
    assert_eq!(top.bit_and(&mod8_zero), cong(8, 0));

    // One-sided `4 (mod 8) & Top` has 2 guaranteed trailing zero bits -> `0 (mod 4)`.
    let mod8_four = cong(8, 4);
    assert_eq!(mod8_four.bit_and(&top), cong(4, 0));
    assert_eq!(top.bit_and(&mod8_four), cong(4, 0));

    // Singleton `{12} & Top` has 2 guaranteed trailing zero bits -> `0 (mod 4)`.
    let s12 = Congruence::singleton(Int::from(12i64));
    assert_eq!(s12.bit_and(&top), cong(4, 0));
    assert_eq!(top.bit_and(&s12), cong(4, 0));

    // Exact singleton & singleton.
    let s7 = Congruence::singleton(Int::from(7i64));
    assert_eq!(s12.bit_and(&s7), Congruence::singleton(Int::from(4i64)));

    // Two-sided congruence where gcd(p1, p2) dominates.
    let a = cong(8, 5);
    let b = cong(8, 3);
    assert_eq!(a.bit_and(&b), cong(8, 1));
}

#[test]
fn bit_or_preserves_neg_one_singleton_and_onesided_ones_alignment() {
    let top = Congruence::top();
    let neg_one = Congruence::singleton(Int::from(-1i64));
    // Singleton {-1} annihilates Top in both operand orders.
    assert_eq!(neg_one.bit_or(&top), neg_one);
    assert_eq!(top.bit_or(&neg_one), neg_one);

    // One-sided `7 (mod 8) | Top` stays `7 (mod 8)`.
    let mod8_seven = cong(8, 7);
    assert_eq!(mod8_seven.bit_or(&top), cong(8, 7));
    assert_eq!(top.bit_or(&mod8_seven), cong(8, 7));

    // One-sided `3 (mod 8) | Top` has 2 guaranteed trailing one bits -> `3 (mod 4)`.
    let mod8_three = cong(8, 3);
    assert_eq!(mod8_three.bit_or(&top), cong(4, 3));
    assert_eq!(top.bit_or(&mod8_three), cong(4, 3));

    // Singleton `{3} | Top` -> `3 (mod 4)`.
    let s3 = Congruence::singleton(Int::from(3i64));
    assert_eq!(s3.bit_or(&top), cong(4, 3));

    // Exact singleton | singleton.
    let s8 = Congruence::singleton(Int::from(8i64));
    assert_eq!(s3.bit_or(&s8), Congruence::singleton(Int::from(11i64)));

    // Two-sided congruence where gcd(p1, p2) dominates.
    let a = cong(8, 2);
    let b = cong(8, 4);
    assert_eq!(a.bit_or(&b), cong(8, 6));
}

#[test]
fn min_and_max_exact_on_singletons_and_sound_join_otherwise() {
    let s3 = Congruence::singleton(Int::from(3i64));
    let s9 = Congruence::singleton(Int::from(9i64));
    assert_eq!(s3.min(&s9), s3);
    assert_eq!(s9.min(&s3), s3);
    assert_eq!(s3.max(&s9), s9);
    assert_eq!(s9.max(&s3), s9);

    // Non-singletons join soundly: `1 (mod 4)` and `3 (mod 4)` -> `1 (mod 2)`.
    let c1 = cong(4, 1);
    let c3 = cong(4, 3);
    assert_eq!(c1.min(&c3), cong(2, 1));
    assert_eq!(c1.max(&c3), cong(2, 1));

    // Same congruence is preserved.
    let c0 = cong(6, 0);
    assert_eq!(c0.min(&c0), c0);
    assert_eq!(c0.max(&c0), c0);
}

#[test]
fn exhaustive_concrete_soundness_grid_for_pass4_congruence_ops() {
    let cases = [
        Congruence::top(),
        Congruence::singleton(Int::zero()),
        Congruence::singleton(Int::from(-1i64)),
        Congruence::singleton(Int::from(12i64)),
        Congruence::singleton(Int::from(3i64)),
        cong(8, 0),
        cong(8, 4),
        cong(8, 3),
        cong(8, 7),
        cong(6, 2),
    ];
    for a in &cases {
        for b in &cases {
            let r_and = a.bit_and(b);
            let r_or = a.bit_or(b);
            let r_min = a.min(b);
            let r_max = a.max(b);
            for x in -16i64..=16 {
                let ix = Int::from(x);
                if !a.contains(&ix) {
                    continue;
                }
                for y in -16i64..=16 {
                    let iy = Int::from(y);
                    if !b.contains(&iy) {
                        continue;
                    }
                    assert!(
                        r_and.contains(&Int::from(x & y)),
                        "bit_and unsound: ({a}) & ({b}) -> {r_and} missed {} & {} = {}",
                        x,
                        y,
                        x & y
                    );
                    assert!(
                        r_or.contains(&Int::from(x | y)),
                        "bit_or unsound: ({a}) | ({b}) -> {r_or} missed {} | {} = {}",
                        x,
                        y,
                        x | y
                    );
                    assert!(
                        r_min.contains(&Int::from(x.min(y))),
                        "min unsound: min({a}, {b}) -> {r_min}"
                    );
                    assert!(
                        r_max.contains(&Int::from(x.max(y))),
                        "max unsound: max({a}, {b}) -> {r_max}"
                    );
                }
            }
        }
    }
}
