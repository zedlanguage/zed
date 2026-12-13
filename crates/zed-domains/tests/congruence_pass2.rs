//! Soundness, precision, and Z3-counterexample tests for Pass 2 `Congruence`
//! transfer functions (`rem_positive`, `div_floor`, `abs`, `bit_and`, `bit_or`,
//! `bit_xor`).

#![forbid(unsafe_code)]

use zed_domains::Congruence;
use zed_num::Int;

fn c(m: i64, r: i64) -> Congruence {
    Congruence::new(Int::from(m), Int::from(r))
}

fn s(v: i64) -> Congruence {
    Congruence::singleton(Int::from(v))
}

#[test]
fn rem_positive_sound_and_precise() {
    // 1 (mod 12) mod 4 => 1 (mod 4)
    assert_eq!(c(12, 1).rem_positive(&Int::from(4i64)), c(4, 1));
    // 5 (mod 6) mod 4 => 1 (mod 2)
    assert_eq!(c(6, 5).rem_positive(&Int::from(4i64)), c(2, 1));
    // Singleton exactness including negative dividend
    assert_eq!(s(-7).rem_positive(&Int::from(4i64)), s(1));
    // Non-positive divisor falls back conservatively to Z
    assert_eq!(c(6, 2).rem_positive(&Int::zero()), Congruence::top());
    assert_eq!(c(6, 2).rem_positive(&Int::from(-3i64)), Congruence::top());
    // Exhaustive concrete soundness check
    for m in [2i64, 3, 4, 6, 8, 12] {
        for r in 0..m {
            let cg = c(m, r);
            for d in [1i64, 2, 3, 4, 6, 9] {
                let out = cg.rem_positive(&Int::from(d));
                for k in -4..=4 {
                    let x = k * m + r;
                    let rem = x.rem_euclid(d);
                    assert!(
                        out.contains(&Int::from(rem)),
                        "rem_positive unsound for x={x} in {cg}, d={d}: out={out}, rem={rem}"
                    );
                }
            }
        }
    }
}

#[test]
fn div_floor_sound_and_rejects_non_dividing_modulus() {
    // 3 (mod 12) / 3 => 1 (mod 4)
    assert_eq!(c(12, 3).div_floor(&Int::from(3i64)), c(4, 1));
    // Singleton exactness including negative dividend
    assert_eq!(s(-7).div_floor(&Int::from(3i64)), s(-3));
    // Z3 counterexample: m=3, r=1, d=2 (2 does not divide 3): x=-2 => floor(-2/2)=-1 != 0 (mod 1)
    assert_eq!(c(3, 1).div_floor(&Int::from(2i64)), Congruence::top());
    // Non-positive divisor falls back conservatively to Z
    assert_eq!(c(12, 3).div_floor(&Int::zero()), Congruence::top());
    assert_eq!(c(12, 3).div_floor(&Int::from(-2i64)), Congruence::top());
    // Concrete soundness check
    for m in [2i64, 3, 4, 6, 8, 12] {
        for r in 0..m {
            let cg = c(m, r);
            for d in [1i64, 2, 3, 4, 6] {
                let out = cg.div_floor(&Int::from(d));
                for k in -4..=4 {
                    let x = k * m + r;
                    let q = x.div_euclid(d);
                    assert!(
                        out.contains(&Int::from(q)),
                        "div_floor unsound for x={x} in {cg}, d={d}: out={out}, q={q}"
                    );
                }
            }
        }
    }
}

#[test]
fn abs_sound_and_rejects_naive_modulus_preservation() {
    // Multiple of 6 stays multiple of 6 under abs
    assert_eq!(c(6, 0).abs(), c(6, 0));
    // Half-period: 3 (mod 6) => |-3| = 3 ≡ 3 (mod 6)
    assert_eq!(c(6, 3).abs(), c(6, 3));
    // Odd numbers 1 (mod 2) stay odd 1 (mod 2)
    assert_eq!(c(2, 1).abs(), c(2, 1));
    // Z3 counterexample: 1 (mod 3) contains -2, |-2| = 2 != 1 (mod 3) -> gcd(3, 2) = 1 (top)
    assert_eq!(c(3, 1).abs(), Congruence::top());
    // Singleton exactness
    assert_eq!(s(-42).abs(), s(42));
    // Exhaustive soundness check
    for m in [2i64, 3, 4, 5, 6, 8, 12] {
        for r in 0..m {
            let cg = c(m, r);
            let out = cg.abs();
            for k in -4..=4 {
                let x = k * m + r;
                assert!(
                    out.contains(&Int::from(x.abs())),
                    "abs unsound for x={x} in {cg}: out={out}"
                );
            }
        }
    }
}

#[test]
fn bitwise_transfers_preserve_pow2_residue_and_reject_odd_moduli() {
    // 12 = 4 * 3, 8 = 8 * 1 => pow2 gcd = 4
    assert_eq!(c(12, 5).bit_and(&c(8, 3)), c(4, 1));
    assert_eq!(c(12, 5).bit_or(&c(8, 2)), c(4, 3));
    assert_eq!(c(12, 5).bit_xor(&c(8, 3)), c(4, 2));
    // Singleton & congruence preserves congruence's pow2 factor
    assert_eq!(s(7).bit_and(&c(8, 5)), c(8, 5));
    assert_eq!(s(7).bit_and(&s(5)), s(5));
    assert_eq!(s(5).bit_or(&s(2)), s(7));
    assert_eq!(s(5).bit_xor(&s(3)), s(6));
    // Z3 counterexample: odd modulus 3 cannot be preserved by XOR/AND/OR -> top
    assert_eq!(c(3, 1).bit_xor(&c(3, 0)), Congruence::top());
    assert_eq!(c(3, 1).bit_and(&c(3, 2)), Congruence::top());
    assert_eq!(c(3, 1).bit_or(&c(3, 2)), Congruence::top());
    // Exhaustive concrete soundness check including negative values
    for (m1, r1) in [(4i64, 1), (6, 3), (8, 5), (12, 7), (3, 2)] {
        for (m2, r2) in [(4i64, 3), (8, 6), (6, 2), (3, 1)] {
            let a = c(m1, r1);
            let b = c(m2, r2);
            let oa = a.bit_and(&b);
            let oo = a.bit_or(&b);
            let ox = a.bit_xor(&b);
            for k1 in -3..=3 {
                for k2 in -3..=3 {
                    let x = k1 * m1 + r1;
                    let y = k2 * m2 + r2;
                    assert!(oa.contains(&Int::from(x & y)));
                    assert!(oo.contains(&Int::from(x | y)));
                    assert!(ox.contains(&Int::from(x ^ y)));
                }
            }
        }
    }
}
