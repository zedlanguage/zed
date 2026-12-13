//! Soundness and precision tests for bitwise transfer functions on `Congruence`
//! (`bit_not`, `shl`, `shr`, `bit_and_pow2_mask`).

use zed_domains::Congruence;
use zed_num::Int;

#[test]
fn congruence_bit_not_and_shl_are_exact_for_all_classes() {
    let classes = [
        Congruence::top(),
        Congruence::singleton(Int::from(0)),
        Congruence::singleton(Int::from(-1)),
        Congruence::singleton(Int::from(42)),
        Congruence::new(Int::from(4), Int::from(1)),
        Congruence::new(Int::from(8), Int::from(5)),
        Congruence::new(Int::from(12), Int::from(7)),
    ];
    for c in &classes {
        let c_not = c.bit_not();
        for x in -32..=32i64 {
            let xi = Int::from(x);
            if c.contains(&xi) {
                assert!(
                    c_not.contains(&Int::from(!x)),
                    "!({x}) must be in {c_not} for {c}"
                );
            }
        }
        for k in [0u16, 1, 2, 3, 4] {
            let c_shl = c.shl(k);
            for x in -32..=32i64 {
                let xi = Int::from(x);
                if c.contains(&xi) {
                    assert!(
                        c_shl.contains(&Int::from(x << k)),
                        "({x} << {k}) must be in {c_shl} for {c}"
                    );
                }
            }
        }
    }
    // Precision checks:
    assert_eq!(
        Congruence::new(Int::from(4), Int::from(1)).bit_not(),
        Congruence::new(Int::from(4), Int::from(2))
    );
    assert_eq!(
        Congruence::new(Int::from(4), Int::from(3)).shl(2),
        Congruence::new(Int::from(16), Int::from(12))
    );
}

#[test]
fn congruence_shr_and_bit_and_pow2_mask_are_sound_and_precise() {
    let classes = [
        Congruence::top(),
        Congruence::singleton(Int::from(-17)),
        Congruence::singleton(Int::from(29)),
        Congruence::new(Int::from(8), Int::from(5)),
        Congruence::new(Int::from(12), Int::from(6)),
        Congruence::new(Int::from(16), Int::from(11)),
    ];
    for c in &classes {
        for k in [0u16, 1, 2, 3, 4] {
            let c_shr = c.shr(k);
            let c_and = c.bit_and_pow2_mask(k);
            let mask = (1i64 << k) - 1;
            for x in -48..=48i64 {
                let xi = Int::from(x);
                if c.contains(&xi) {
                    assert!(
                        c_shr.contains(&Int::from(x >> k)),
                        "({x} >> {k}) must be in {c_shr} for {c}"
                    );
                    assert!(
                        c_and.contains(&Int::from(x & mask)),
                        "({x} & {mask}) must be in {c_and} for {c}"
                    );
                }
            }
        }
    }
    // Exact precision checks:
    // 11 (mod 16) >> 2 => 2 (mod 4)
    assert_eq!(
        Congruence::new(Int::from(16), Int::from(11)).shr(2),
        Congruence::new(Int::from(4), Int::from(2))
    );
    // Non-divisible modulus (12 not divisible by 8) falls back soundly to Z:
    assert!(Congruence::new(Int::from(12), Int::from(6)).shr(3).is_top());
    // 6 (mod 12) & 7 => 2 (mod gcd(12, 8) = 4)
    assert_eq!(
        Congruence::new(Int::from(12), Int::from(6)).bit_and_pow2_mask(3),
        Congruence::new(Int::from(4), Int::from(2))
    );
    // k = 0 mask yields singleton {0}
    assert_eq!(
        Congruence::top().bit_and_pow2_mask(0),
        Congruence::singleton(Int::zero())
    );
}
