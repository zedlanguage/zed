//! Wave 7d regression and coverage tests for scalar domains & preimage
//! (`C3-07`, `C3-08`, `A3-24`, `A3-07`, `C3-16(1)`, `C3-16(2)`).

use zed_ds::{DiGraph, NodeId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};

use zed_domains::{
    Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
    IntDomain, Interval, ScalarDomain, WtoConfig, solve_wto,
};

#[test]
fn c3_07_int_domain_narrow_finite_chain_and_float_wto_narrowing() {
    // 1. Carbon 3-node monotone WTO reproducer: doubling loop must stabilize narrowing
    //    in <= 2 rounds instead of 4096 CRT bit-doubling steps!
    let g = DiGraph::from_edges(
        3,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(1)),
        ],
    );
    let report = solve_wto(
        &g,
        NodeId(0),
        WtoConfig::default(),
        |node, _preds, state: &[ScalarDomain]| match node.index() {
            0 => ScalarDomain::Int(IntDomain::top()),
            1 => {
                let entry = &state[0];
                let back = &state[2];
                match back {
                    ScalarDomain::Bottom => entry.clone(),
                    ScalarDomain::Int(b) => {
                        let two = IntDomain::singleton(Int::from(2));
                        let doubled = ScalarDomain::Int(b.mul(&two));
                        if matches!(entry, ScalarDomain::Int(_)) {
                            doubled
                        } else {
                            entry.join(&doubled)
                        }
                    }
                    _ => entry.join(back),
                }
            }
            _ => state[1].clone(),
        },
    )
    .unwrap();
    assert!(
        report.narrowings <= 4,
        "expected O(1) narrowings, got {}",
        report.narrowings
    );

    // 2. Direct IntDomain::narrow axioms: Top -> 2Z -> stays 2Z on 4Z (no LCM chain!),
    //    empty interval -> None, finite set refines only from None.
    let top = IntDomain::top();
    let even = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let mult4 = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(4), Int::zero()),
        None,
    )
    .unwrap();
    let step1 = top.narrow(&even).unwrap();
    assert_eq!(step1, even);
    let step2 = step1.narrow(&mult4).unwrap();
    assert_eq!(step2, even);

    let pos = IntDomain::reduce(Interval::at_least(Int::zero()), Congruence::top(), None).unwrap();
    let neg = IntDomain::reduce(Interval::at_most(Int::from(-1)), Congruence::top(), None).unwrap();
    assert_eq!(pos.narrow(&neg), None);

    let fs = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(2), Int::from(4)])),
    )
    .unwrap();
    let fs_sub = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(2)])),
    )
    .unwrap();
    let from_none = top.narrow(&fs).unwrap();
    assert_eq!(from_none, fs);
    assert_eq!(from_none.narrow(&fs_sub).unwrap(), fs);

    // 3. FloatInterval::narrow & ScalarDomain::narrow across all 4 float precisions + WTO!
    let f64_top = FloatInterval64::top();
    let f64_unit = FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(1.0), false);
    assert_eq!(f64_top.narrow(f64_unit), f64_unit);
    assert_eq!(
        f64_unit.narrow(FloatInterval64::closed(
            CanonF64::new(0.25),
            CanonF64::new(0.75),
            false
        )),
        f64_unit
    );
    assert_eq!(
        FloatInterval64::empty().narrow(f64_unit),
        FloatInterval64::empty()
    );
    assert_eq!(
        f64_top.narrow(FloatInterval64::empty()),
        FloatInterval64::empty()
    );
    assert_eq!(
        FloatInterval64::nan_only().narrow(f64_unit),
        FloatInterval64::empty()
    );
    assert_eq!(
        FloatInterval64::closed(CanonF64::new(f64::NEG_INFINITY), CanonF64::new(1.0), false)
            .narrow(FloatInterval64::closed(
                CanonF64::new(2.0),
                CanonF64::new(3.0),
                false
            )),
        FloatInterval64::empty()
    );

    assert_eq!(
        ScalarDomain::float64(f64_top).narrow(&ScalarDomain::float64(f64_unit)),
        ScalarDomain::float64(f64_unit)
    );
    let f32_u = FloatInterval32::closed(CanonF32::new(0.0), CanonF32::new(1.0), false);
    assert_eq!(
        ScalarDomain::float32(FloatInterval32::top()).narrow(&ScalarDomain::float32(f32_u)),
        ScalarDomain::float32(f32_u)
    );
    let f16_u = FloatInterval16::closed(CanonF16::from_f64(0.0), CanonF16::from_f64(1.0), false);
    assert_eq!(
        ScalarDomain::float16(FloatInterval16::top()).narrow(&ScalarDomain::float16(f16_u)),
        ScalarDomain::float16(f16_u)
    );
    let bf16_u =
        FloatIntervalBf16::closed(CanonBf16::from_f64(0.0), CanonBf16::from_f64(1.0), false);
    assert_eq!(
        ScalarDomain::bf16(FloatIntervalBf16::top()).narrow(&ScalarDomain::bf16(bf16_u)),
        ScalarDomain::bf16(bf16_u)
    );

    // WTO narrowing directly on FloatInterval64 recovers finite upper bound [0, 10].
    let fg = DiGraph::from_edges(2, &[(NodeId(0), NodeId(1)), (NodeId(1), NodeId(1))]);
    let frep = solve_wto(
        &fg,
        NodeId(0),
        WtoConfig::default(),
        |node, _preds, state: &[FloatInterval64]| match node.index() {
            0 => FloatInterval64::singleton(CanonF64::new(0.0)),
            _ => {
                let stepped =
                    state[0].join(state[1].add(&FloatInterval64::singleton(CanonF64::new(1.0))));
                stepped.meet(FloatInterval64::closed(
                    CanonF64::new(0.0),
                    CanonF64::new(10.0),
                    false,
                ))
            }
        },
    )
    .unwrap();
    assert_eq!(
        frep.states[1],
        FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(10.0), false)
    );
}

#[test]
fn a3_24_and_c3_08_float_outward_subnormal_overflow_and_div() {
    // A3-24: subnormal 2^-1074 * 1.5 rounds outward to [u, 2u] (and negative [-2u, -u]).
    let u = f64::from_bits(1);
    let two_u = f64::from_bits(2);
    let prod_pos = FloatInterval64::singleton(CanonF64::new(u))
        .mul(&FloatInterval64::singleton(CanonF64::new(1.5)));
    assert_eq!(
        prod_pos,
        FloatInterval64::closed(CanonF64::new(u), CanonF64::new(two_u), false)
    );
    let prod_neg = FloatInterval64::singleton(CanonF64::new(-u))
        .mul(&FloatInterval64::singleton(CanonF64::new(1.5)));
    assert_eq!(
        prod_neg,
        FloatInterval64::closed(CanonF64::new(-two_u), CanonF64::new(-u), false)
    );
    // Underflow to zero: u * 0.5 -> [+0.0, u]; -u * 0.5 -> [-u, -0.0].
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(u))
            .mul(&FloatInterval64::singleton(CanonF64::new(0.5))),
        FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(u), false)
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-u))
            .mul(&FloatInterval64::singleton(CanonF64::new(0.5))),
        FloatInterval64::closed(CanonF64::new(-u), CanonF64::new(-0.0), false)
    );
    // Finite overflow produces [MAX, +Inf] / [-Inf, -MAX], while infinite operands stay [±Inf, ±Inf].
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::MAX))
            .mul(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::closed(CanonF64::new(f64::MAX), CanonF64::new(f64::INFINITY), false)
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-f64::MAX))
            .mul(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::closed(
            CanonF64::new(f64::NEG_INFINITY),
            CanonF64::new(-f64::MAX),
            false
        )
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::INFINITY))
            .mul(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::singleton(CanonF64::new(f64::INFINITY))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY))
            .mul(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY))
    );
    // Finite addition overflow: [MAX, MAX] + [MAX, MAX] -> [MAX, +Inf]; neg -> [-Inf, -MAX].
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::MAX))
            .add(&FloatInterval64::singleton(CanonF64::new(f64::MAX))),
        FloatInterval64::closed(CanonF64::new(f64::MAX), CanonF64::new(f64::INFINITY), false)
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-f64::MAX))
            .add(&FloatInterval64::singleton(CanonF64::new(-f64::MAX))),
        FloatInterval64::closed(
            CanonF64::new(f64::NEG_INFINITY),
            CanonF64::new(-f64::MAX),
            false
        )
    );
    // Near ±f64::MAX addition uses overflow-free FastTwoSum (no intermediate v = ±Inf -> NaN).
    let s64 = |v| FloatInterval64::singleton(CanonF64::new(v));
    let neg_1_5_2_971 = f64::from_bits(0xfca8_0000_0000_0000);
    let pos_1_5_2_971 = f64::from_bits(0x7ca8_0000_0000_0000);
    let s_hi = neg_1_5_2_971 + f64::MAX;
    let exp_hi =
        FloatInterval64::closed(CanonF64::new(s_hi.next_down()), CanonF64::new(s_hi), false);
    assert_eq!(s64(neg_1_5_2_971).add(&s64(f64::MAX)), exp_hi);
    assert_eq!(s64(f64::MAX).add(&s64(neg_1_5_2_971)), exp_hi);
    let s_lo = pos_1_5_2_971 + (-f64::MAX);
    let exp_lo = FloatInterval64::closed(CanonF64::new(s_lo), CanonF64::new(s_lo.next_up()), false);
    assert_eq!(s64(pos_1_5_2_971).add(&s64(-f64::MAX)), exp_lo);
    assert_eq!(s64(-f64::MAX).add(&s64(pos_1_5_2_971)), exp_lo);

    // C3-08: FloatInterval::div outward rounding, edge cases, and all 4 widths.
    let one = FloatInterval64::singleton(CanonF64::new(1.0));
    let three = FloatInterval64::singleton(CanonF64::new(3.0));
    let third = one.div(&three);
    let q = 1.0_f64 / 3.0_f64;
    assert_eq!(
        third,
        FloatInterval64::closed(CanonF64::new(q), CanonF64::new(q.next_up()), false)
    );
    let neg_third = FloatInterval64::singleton(CanonF64::new(-1.0)).div(&three);
    assert_eq!(
        neg_third,
        FloatInterval64::closed(CanonF64::new((-q).next_down()), CanonF64::new(-q), false)
    );
    // Subnormal division u / 1.5 -> [+0.0, u]; underflow u / 2.0 -> [+0.0, u], -u / 2.0 -> [-u, -0.0].
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(u))
            .div(&FloatInterval64::singleton(CanonF64::new(1.5))),
        FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(u), false)
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(u))
            .div(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::closed(CanonF64::new(0.0), CanonF64::new(u), false)
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-u))
            .div(&FloatInterval64::singleton(CanonF64::new(2.0))),
        FloatInterval64::closed(CanonF64::new(-u), CanonF64::new(-0.0), false)
    );
    // Division finite overflow & infinite / zero divisions.
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(f64::MAX))
            .div(&FloatInterval64::singleton(CanonF64::new(0.5))),
        FloatInterval64::closed(CanonF64::new(f64::MAX), CanonF64::new(f64::INFINITY), false)
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(-f64::MAX))
            .div(&FloatInterval64::singleton(CanonF64::new(0.5))),
        FloatInterval64::closed(
            CanonF64::new(f64::NEG_INFINITY),
            CanonF64::new(-f64::MAX),
            false
        )
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(0.0))
            .div(&FloatInterval64::singleton(CanonF64::new(0.0))),
        FloatInterval64::nan_only()
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(1.0))
            .div(&FloatInterval64::singleton(CanonF64::new(0.0))),
        FloatInterval64::singleton(CanonF64::new(f64::INFINITY))
    );
    assert_eq!(
        FloatInterval64::singleton(CanonF64::new(1.0))
            .div(&FloatInterval64::singleton(CanonF64::new(-0.0))),
        FloatInterval64::singleton(CanonF64::new(f64::NEG_INFINITY))
    );
    assert_eq!(
        FloatInterval64::closed(CanonF64::new(1.0), CanonF64::new(2.0), false).div(
            &FloatInterval64::closed(CanonF64::new(-1.0), CanonF64::new(1.0), false)
        ),
        FloatInterval64::closed(
            CanonF64::new(f64::NEG_INFINITY),
            CanonF64::new(f64::INFINITY),
            false
        )
    );
    // [-Inf, +Inf] / [+Inf, +Inf] includes both -0.0 and +0.0 (from finite numerators) plus NaN!
    assert_eq!(
        FloatInterval64::closed(
            CanonF64::new(f64::NEG_INFINITY),
            CanonF64::new(f64::INFINITY),
            false
        )
        .div(&FloatInterval64::singleton(CanonF64::new(f64::INFINITY))),
        FloatInterval64::closed(CanonF64::new(-0.0), CanonF64::new(0.0), true)
    );
    assert_eq!(FloatInterval64::empty().div(&one), FloatInterval64::empty());
    assert_eq!(
        FloatInterval64::nan_only().div(&one),
        FloatInterval64::nan_only()
    );

    // Exact & edge-case div across f32, f16, bf16 (overflow, zero, Inf, NaN).
    assert_eq!(
        FloatInterval32::singleton(CanonF32::new(6.0))
            .div(&FloatInterval32::singleton(CanonF32::new(2.0))),
        FloatInterval32::singleton(CanonF32::new(3.0))
    );
    assert!(
        FloatInterval32::singleton(CanonF32::new(f32::MAX))
            .div(&FloatInterval32::singleton(CanonF32::new(0.5)))
            .may_pos_inf()
    );
    assert_eq!(
        FloatInterval32::singleton(CanonF32::new(0.0))
            .div(&FloatInterval32::singleton(CanonF32::new(0.0))),
        FloatInterval32::nan_only()
    );
    assert_eq!(
        FloatInterval16::singleton(CanonF16::from_f64(6.0))
            .div(&FloatInterval16::singleton(CanonF16::from_f64(2.0))),
        FloatInterval16::singleton(CanonF16::from_f64(3.0))
    );
    assert_eq!(
        FloatInterval16::singleton(CanonF16::from_f64(0.0))
            .div(&FloatInterval16::singleton(CanonF16::from_f64(0.0))),
        FloatInterval16::nan_only()
    );
    assert_eq!(
        FloatIntervalBf16::singleton(CanonBf16::from_f64(6.0))
            .div(&FloatIntervalBf16::singleton(CanonBf16::from_f64(2.0))),
        FloatIntervalBf16::singleton(CanonBf16::from_f64(3.0))
    );
    assert_eq!(
        FloatIntervalBf16::singleton(CanonBf16::from_f64(0.0))
            .div(&FloatIntervalBf16::singleton(CanonBf16::from_f64(0.0))),
        FloatIntervalBf16::nan_only()
    );
}

#[test]
fn c3_08_int_domain_neg_rem_euclid_and_interval_pow() {
    // IntDomain::neg preserves interval, congruence, and finite set.
    let fs_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(1), Int::from(5)])),
    )
    .unwrap();
    let neg_fs = fs_dom.neg();
    assert_eq!(*neg_fs.interval(), Interval::from_i64(-5, -1));
    assert_eq!(
        *neg_fs.congruence(),
        Congruence::new(Int::from(4), Int::from(3))
    );
    assert_eq!(
        neg_fs.finite_set(),
        Some(&FiniteSet::from_elements([Int::from(-5), Int::from(-1)]))
    );

    // IntDomain::rem_euclid preserves gcd(m_x, m_d) congruence and rejects 0 divisor.
    let mod4_1 = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(4), Int::one()),
        None,
    )
    .unwrap();
    let two = IntDomain::singleton(Int::from(2));
    assert_eq!(
        mod4_1.rem_euclid(&two),
        Some(IntDomain::singleton(Int::one()))
    );
    assert_eq!(mod4_1.rem_euclid(&IntDomain::singleton(Int::zero())), None);

    let mod6_3 = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(6), Int::from(3)),
        None,
    )
    .unwrap();
    let four = IntDomain::singleton(Int::from(4));
    let rem_6_4 = mod6_3.rem_euclid(&four).unwrap();
    assert_eq!(*rem_6_4.interval(), Interval::from_i64(1, 3));
    assert_eq!(
        *rem_6_4.congruence(),
        Congruence::new(Int::from(2), Int::one())
    );

    let even_divs = IntDomain::reduce(
        Interval::from_i64(4, 6),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let rem_sing = IntDomain::singleton(Int::from(7))
        .rem_euclid(&even_divs)
        .unwrap();
    assert_eq!(
        *rem_sing.congruence(),
        Congruence::new(Int::from(2), Int::one())
    );

    let odd_divs = IntDomain::reduce(
        Interval::from_i64(3, 5),
        Congruence::new(Int::from(2), Int::one()),
        None,
    )
    .unwrap();
    assert_eq!(
        *mod6_3.rem_euclid(&odd_divs).unwrap().congruence(),
        Congruence::top()
    );

    // Interval::pow across empty, 0, 1, even/odd, signed, unbounded, and pow-bit-budget overflow.
    assert_eq!(Interval::empty().pow(2), Interval::empty());
    assert_eq!(
        Interval::from_i64(-3, 2).pow(0),
        Interval::singleton(Int::one())
    );
    assert_eq!(Interval::from_i64(-3, 2).pow(1), Interval::from_i64(-3, 2));
    assert_eq!(Interval::from_i64(-3, 2).pow(2), Interval::from_i64(0, 9));
    assert_eq!(Interval::from_i64(2, 3).pow(2), Interval::from_i64(4, 9));
    assert_eq!(Interval::from_i64(-3, -2).pow(2), Interval::from_i64(4, 9));
    assert_eq!(Interval::from_i64(-3, 2).pow(3), Interval::from_i64(-27, 8));
    assert_eq!(
        Interval::at_most(Int::from(2)).pow(2),
        Interval::at_least(Int::zero())
    );
    assert_eq!(
        Interval::at_most(Int::from(2)).pow(3),
        Interval::at_most(Int::from(8))
    );
    assert_eq!(
        Interval::at_least(Int::from(2)).pow(2),
        Interval::at_least(Int::from(4))
    );
    // Overflow beyond DEFAULT_POW_MAX_BITS falls back conservatively.
    let huge_odd = Interval::from_i64(-10, -2).pow(2_000_001);
    assert_eq!(huge_odd, Interval::at_most(Int::from(-1)));
    let huge_even = Interval::from_i64(2, 10).pow(2_000_000);
    assert_eq!(huge_even, Interval::at_least(Int::zero()));
}
