//! Step 9C offline-SMT rule mining regressions for `zed-domains`:
//! exhaustive soundness + exactness of the new two's-complement bitwise
//! interval transfer functions (`interval_bits.rs`), and the refined
//! Euclidean quotient / remainder congruence rules (`product_ops.rs`).
//!
//! Each rule mirrors a machine-checked theorem in `verify/lean/ZedVerify.lean`
//! (`ival_*_sound`, `cong_div_euclid_sound`, `cong_rem_euclid_sound`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_num::Int;

const R: i64 = 6;

fn iv(lo: i64, hi: i64) -> Interval {
    Interval::from_i64(lo, hi)
}

fn fin(v: i64) -> Bound {
    Bound::Finite(Int::from(v))
}

fn all_intervals() -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    for lo in -R..=R {
        for hi in lo..=R {
            out.push((lo, hi));
        }
    }
    out
}

/// Brute-force convex hull of `{ f(x, y) : x ∈ a, y ∈ b }`.
fn hull2(a: (i64, i64), b: (i64, i64), f: impl Fn(i64, i64) -> i64) -> (i64, i64) {
    let (mut lo, mut hi) = (i64::MAX, i64::MIN);
    for x in a.0..=a.1 {
        for y in b.0..=b.1 {
            let v = f(x, y);
            lo = lo.min(v);
            hi = hi.max(v);
        }
    }
    (lo, hi)
}

fn assert_superset(tag: &str, got: &Interval, exact: (i64, i64)) {
    assert!(
        iv(exact.0, exact.1).is_subset_of(got),
        "{tag}: {got} does not contain exact hull [{}, {}]",
        exact.0,
        exact.1
    );
}

#[test]
fn bitwise_binary_transfers_are_sound_on_every_small_interval_pair() {
    let ivs = all_intervals();
    let mut tight_and = 0usize;
    for &a in &ivs {
        for &b in &ivs {
            let (ia, ib) = (iv(a.0, a.1), iv(b.0, b.1));
            let and_h = hull2(a, b, |x, y| x & y);
            let or_h = hull2(a, b, |x, y| x | y);
            let xor_h = hull2(a, b, |x, y| x ^ y);
            let got_and = ia.bit_and(&ib);
            assert_superset("and", &got_and, and_h);
            assert_superset("or", &ia.bit_or(&ib), or_h);
            assert_superset("xor", &ia.bit_xor(&ib), xor_h);
            if got_and == iv(and_h.0, and_h.1) {
                tight_and += 1;
            }
        }
    }
    // Non-vacuity: the closed-form rule is exact on a large share of pairs.
    assert!(
        tight_and * 4 > ivs.len() * ivs.len(),
        "and too loose: {tight_and}"
    );
}

#[test]
fn bit_not_shl_shr_are_exact_hulls() {
    for (lo, hi) in all_intervals() {
        let a = iv(lo, hi);
        assert_eq!(a.bit_not(), iv(!hi, !lo));
        for k in 0u16..5 {
            let (s_lo, s_hi) = (lo << k, hi << k);
            assert_eq!(a.shl(k), iv(s_lo, s_hi), "shl {lo}..{hi} by {k}");
            assert_eq!(a.shr(k), iv(lo >> k, hi >> k), "shr {lo}..{hi} by {k}");
        }
    }
}

#[test]
fn bitwise_transfers_handle_unbounded_and_empty_operands() {
    let top = Interval::top();
    let nonneg = Interval::at_least(Int::zero());
    let neg = Interval::at_most(Int::from(-1));
    let e = Interval::empty();
    assert_eq!(top.bit_not(), top);
    assert_eq!(nonneg.bit_not(), neg);
    assert_eq!(top.shl(3), top);
    assert_eq!(nonneg.shr(2), nonneg);
    assert_eq!(e.bit_not(), e);
    assert_eq!(e.shl(1), e);
    assert_eq!(e.shr(1), e);
    for f in [Interval::bit_and, Interval::bit_or, Interval::bit_xor] {
        assert!(f(&e, &top).is_empty() && f(&top, &e).is_empty());
    }
    // `x & [0, 9]` stays in `[0, 9]` even when `x` is unbounded.
    assert_eq!(top.bit_and(&iv(0, 9)), iv(0, 9));
    assert_eq!(iv(0, 9).bit_and(&top), iv(0, 9));
    assert_eq!(neg.bit_and(&neg), neg);
    assert_eq!(top.bit_and(&top), top);
    assert_eq!(neg.bit_or(&top), Interval::closed(Bound::NegInf, fin(-1)));
    assert_eq!(nonneg.bit_or(&nonneg), nonneg);
    assert_eq!(nonneg.bit_xor(&neg), neg);
    assert_eq!(neg.bit_xor(&neg), nonneg);
    assert_eq!(top.bit_xor(&iv(0, 3)), top);
}

#[test]
fn bitwise_transfers_report_precise_closed_forms() {
    assert_eq!(iv(0, 5).bit_and(&iv(-100, 100)), iv(0, 5));
    assert_eq!(iv(-8, -1).bit_and(&iv(-3, -2)), iv(-8, -2));
    assert_eq!(iv(-3, 4).bit_and(&iv(-5, 6)), iv(-8, 6));
    assert_eq!(iv(-3, -1).bit_and(&iv(-2, 7)), iv(-4, 7));
    assert_eq!(iv(1, 5).bit_or(&iv(2, 9)), iv(2, 15));
    assert_eq!(iv(-9, -4).bit_or(&iv(-6, -2)), iv(-6, -1));
    assert_eq!(iv(-3, 4).bit_or(&iv(0, 2)), iv(-3, 7));
    assert_eq!(iv(0, 5).bit_xor(&iv(0, 2)), iv(0, 7));
    assert_eq!(iv(0, 5).bit_xor(&iv(-3, -1)), iv(-8, -1));
    assert_eq!(iv(-4, -1).bit_xor(&iv(-2, -1)), iv(0, 3));
    assert_eq!(iv(-4, 3).bit_xor(&iv(1, 1)), iv(-4, 3));
}

#[test]
fn bitwise_widths_beyond_pow2_budget_fall_back_to_infinite_endpoints() {
    let huge = Int::pow2(u16::MAX).mul(&Int::from(8));
    let big = Interval::closed(Bound::Finite(huge.neg()), Bound::Finite(huge.clone()));
    let wide = big.bit_xor(&iv(0, 1));
    assert!(wide.is_top(), "expected top, got {wide}");
    let or_hi = Interval::closed(fin(0), Bound::Finite(huge)).bit_or(&iv(0, 1));
    assert_eq!(or_hi, Interval::at_least(Int::zero()));
}

fn brute_rem_cong_sound(xc: &Congruence, dc: &Congruence, got: &Congruence) {
    for x in -40i64..=40 {
        for d in -12i64..=12 {
            let (xi, di) = (Int::from(x), Int::from(d));
            if d == 0 || !xc.contains(&xi) || !dc.contains(&di) {
                continue;
            }
            let r = xi.rem_euclid(&di).unwrap_or_default();
            assert!(got.contains(&r), "{x} rem {d} = {r} escapes {got}");
        }
    }
}

fn int_dom(c: &Congruence) -> Option<IntDomain> {
    IntDomain::reduce(Interval::top(), c.clone(), None)
}

#[test]
fn rem_euclid_congruence_uses_divisor_residue_step() -> Result<(), String> {
    let x = Congruence::new(Int::from(6), Int::from(1));
    let d = Congruence::new(Int::from(4), Int::from(2));
    let xd = int_dom(&x).ok_or("xd")?;
    let dd = int_dom(&d).ok_or("dd")?;
    let r = xd.rem_euclid(&dd).ok_or("rem")?;
    // Previously `ℤ`; every divisor `≡ 2 (mod 4)` is even, so `r ≡ x ≡ 1 (mod 2)`.
    assert_eq!(r.congruence(), &Congruence::new(Int::from(2), Int::from(1)));
    for m in 1i64..=6 {
        for rx in 0..m {
            for md in 0i64..=6 {
                for rd in -6i64..=6 {
                    let xc = Congruence::new(Int::from(m), Int::from(rx));
                    let dc = Congruence::new(Int::from(md), Int::from(rd));
                    if let (Some(a), Some(b)) = (int_dom(&xc), int_dom(&dc))
                        && let Some(out) = a.rem_euclid(&b)
                    {
                        brute_rem_cong_sound(&xc, &dc, out.congruence());
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn div_euclid_congruence_refines_quotient_for_dividing_singletons() -> Result<(), String> {
    let x = int_dom(&Congruence::new(Int::from(6), Int::from(1))).ok_or("x")?;
    for (d, want) in [
        (3, (2, 0)),
        (-3, (2, 0)),
        (2, (3, 0)),
        (6, (1, 0)),
        (4, (1, 0)),
    ] {
        let dd = IntDomain::singleton(Int::from(d));
        let q = x.div_euclid(&dd).ok_or("q")?;
        let w = Congruence::new(Int::from(want.0), Int::from(want.1));
        assert_eq!(q.congruence(), &w, "x ≡ 1 (mod 6) div {d}");
    }
    let one = IntDomain::singleton(Int::from(7));
    let q = one
        .div_euclid(&IntDomain::singleton(Int::from(-2)))
        .ok_or("q1")?;
    assert_eq!(q.congruence(), &Congruence::singleton(Int::from(-3)));
    let range_d = IntDomain::reduce(iv(1, 3), Congruence::top(), None).ok_or("rd")?;
    assert!(x.div_euclid(&range_d).ok_or("qr")?.congruence().is_top());
    assert!(x.div_euclid(&IntDomain::singleton(Int::zero())).is_none());
    for m in 1i64..=8 {
        for r in 0..m {
            for d in (-8i64..=8).filter(|&d| d != 0) {
                let xc = Congruence::new(Int::from(m), Int::from(r));
                let xd = int_dom(&xc).ok_or("xd")?;
                let q = xd
                    .div_euclid(&IntDomain::singleton(Int::from(d)))
                    .ok_or("qd")?;
                for v in (-48i64..=48).filter(|v| xc.contains(&Int::from(*v))) {
                    let got = Int::from(v.div_euclid(d));
                    assert!(q.congruence().contains(&got), "{v} div {d} escapes");
                }
            }
        }
    }
    Ok(())
}
