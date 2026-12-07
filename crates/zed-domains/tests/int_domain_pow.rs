//! Unit tests for `Congruence::pow` and `IntDomain::pow` verifying modular
//! precision preservation, singleton exactness, zero exponents, and bit-bound
//! overflow fallback.

#![forbid(unsafe_code)]

use zed_domains::{Congruence, IntDomain, Interval};
use zed_num::Int;

#[test]
fn int_domain_pow_preserves_congruence_and_interval() {
    // x in [1, 9] with x ≡ 1 (mod 4) => x^2 in [1, 81] with x^2 ≡ 1 (mod 4).
    let reduced = IntDomain::reduce(
        Interval::from_i64(1, 9),
        Congruence::new(Int::from(4), Int::one()),
        None,
    );
    assert!(reduced.is_some());
    if let Some(x) = reduced {
        let sq = x.pow(2);
        assert_eq!(sq.interval(), &Interval::from_i64(1, 81));
        assert_eq!(sq.congruence(), &Congruence::new(Int::from(4), Int::one()));
        // x^3 also stays ≡ 1 (mod 4) in [1, 729].
        let cube = x.pow(3);
        assert_eq!(cube.interval(), &Interval::from_i64(1, 729));
        assert_eq!(
            cube.congruence(),
            &Congruence::new(Int::from(4), Int::one())
        );
    }

    // Odd integers in [-3, 3] squared => [1, 9] with ≡ 1 (mod 2) reduced lower bound 1!
    let odd = IntDomain::reduce(
        Interval::from_i64(-3, 3),
        Congruence::new(Int::from(2), Int::one()),
        None,
    );
    assert!(odd.is_some());
    if let Some(o) = odd {
        let sq = o.pow(2);
        assert_eq!(sq.interval(), &Interval::from_i64(1, 9));
        assert_eq!(sq.congruence(), &Congruence::new(Int::from(2), Int::one()));
    }
}

#[test]
fn congruence_pow_covers_singletons_top_zero_and_overflow() {
    assert_eq!(
        Congruence::singleton(Int::from(3)).pow(4),
        Congruence::singleton(Int::from(81))
    );
    assert_eq!(
        Congruence::singleton(Int::from(0)).pow(0),
        Congruence::singleton(Int::one())
    );
    assert_eq!(
        Congruence::new(Int::from(5), Int::from(2)).pow(0),
        Congruence::singleton(Int::one())
    );
    // 2^3 = 8 ≡ 3 (mod 5); 2^5 = 32 ≡ 2 (mod 5).
    assert_eq!(
        Congruence::new(Int::from(5), Int::from(2)).pow(3),
        Congruence::new(Int::from(5), Int::from(3))
    );
    assert_eq!(
        Congruence::new(Int::from(5), Int::from(2)).pow(5),
        Congruence::new(Int::from(5), Int::from(2))
    );
    assert_eq!(Congruence::top().pow(7), Congruence::top());
    // Overflow beyond DEFAULT_POW_MAX_BITS falls back soundly to Z.
    assert_eq!(
        Congruence::singleton(Int::from(2)).pow(u32::MAX),
        Congruence::top()
    );
}
