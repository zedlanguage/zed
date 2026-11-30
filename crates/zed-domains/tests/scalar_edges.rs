//! Targeted edge-case tests for `CanonFloat`, `IntDomain`, `ScalarDomain`,
//! `WtoSolver` nested loops, and `UtvpiSolver` rounding/refusal.

use zed_ds::{DiGraphBuilder, NodeId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};

use zed_domains::{
    CanonFloat, Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, IntDomain, Interval, ScalarDomain, UtvpiConstraint, UtvpiSolution,
    UtvpiSolver, VarId, WtoConfig, WtoLattice, solve_wto,
};

fn check_carrier<F: CanonFloat>(unrepresentable: f64) {
    let nan = F::canon_nan();
    assert!(nan.is_nan());
    assert!(nan.neg().is_nan());
    assert!(nan.abs().is_nan());
    assert!(F::from_f64_down(f64::NAN).is_nan());
    assert!(F::from_f64_up(f64::NAN).is_nan());
    assert!(F::pos_inf().is_infinite());
    assert!(F::neg_inf().is_infinite());
    assert!(!F::pos_zero().is_infinite());

    let lo_p = F::from_f64_down(unrepresentable);
    let hi_p = F::from_f64_up(unrepresentable);
    assert!(lo_p.to_f64() <= unrepresentable);
    assert!(hi_p.to_f64() >= unrepresentable);

    let neg_u = -unrepresentable;
    let lo_n = F::from_f64_down(neg_u);
    let hi_n = F::from_f64_up(neg_u);
    assert!(lo_n.to_f64() <= neg_u);
    assert!(hi_n.to_f64() >= neg_u);

    assert_eq!(F::from_f64_down(1.0).to_f64(), 1.0);
    assert_eq!(F::from_f64_up(1.0).to_f64(), 1.0);
}

#[test]
fn canon_float_carriers_and_scalar_product_matrix() {
    check_carrier::<CanonF64>(1.0 + 2.0_f64.powi(-52));
    check_carrier::<CanonF32>(1.0 + 2.0_f64.powi(-25));
    check_carrier::<CanonF32>(1.0 - 2.0_f64.powi(-25));
    check_carrier::<CanonF16>(1.0 + 2.0_f64.powi(-12));
    check_carrier::<CanonF16>(1.0 - 2.0_f64.powi(-12));
    check_carrier::<CanonBf16>(1.0 + 2.0_f64.powi(-9));
    check_carrier::<CanonBf16>(1.0 - 2.0_f64.powi(-9));

    assert!(
        IntDomain::reduce(Interval::top(), Congruence::top(), Some(FiniteSet::empty())).is_none()
    );
    let even_iv = IntDomain::reduce(
        Interval::from_i64(0, 10),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    assert!(even_iv.contains(&Int::from(4)) && !even_iv.contains(&Int::from(3)));
    let mult4 = IntDomain::reduce(
        Interval::from_i64(0, 8),
        Congruence::new(Int::from(4), Int::zero()),
        None,
    )
    .unwrap();
    assert!(mult4.is_subset_of(&even_iv) && !even_iv.is_subset_of(&mult4));
    let fs_a = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(2), Int::from(4)])),
    )
    .unwrap();
    let fs_b = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(4), Int::from(6)])),
    )
    .unwrap();
    assert_eq!(
        fs_a.meet(&fs_b, 64).unwrap(),
        Some(IntDomain::singleton(Int::from(4)))
    );
    assert_eq!(fs_a.meet(&even_iv, 64).unwrap(), Some(fs_a.clone()));
    assert_eq!(
        even_iv
            .meet(
                &IntDomain::reduce(
                    Interval::from_i64(0, 10),
                    Congruence::new(Int::from(2), Int::one()),
                    None
                )
                .unwrap(),
                64
            )
            .unwrap(),
        None
    );
    assert_eq!(IntDomain::top().narrow(&even_iv), Some(even_iv.clone()));

    // IntDomain::is_subset_of extensionality for (None, Some(s2)) + narrow Ok(None)/Err(_).
    let even_0_4 = IntDomain::reduce(
        Interval::from_i64(0, 4),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let set_0_2_4 = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([
            Int::zero(),
            Int::from(2),
            Int::from(4),
        ])),
    )
    .unwrap();
    assert!(even_0_4.is_subset_of(&set_0_2_4));
    assert!(set_0_2_4.is_subset_of(&even_0_4));
    assert_eq!(set_0_2_4.widen(&even_0_4), set_0_2_4);
    let iv_1_2 = IntDomain::reduce(Interval::from_i64(1, 2), Congruence::top(), None).unwrap();
    let set_1_2_3 = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([
            Int::one(),
            Int::from(2),
            Int::from(3),
        ])),
    )
    .unwrap();
    assert!(iv_1_2.is_subset_of(&set_1_2_3));
    let set_0_1_4 = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([
            Int::zero(),
            Int::one(),
            Int::from(4),
        ])),
    )
    .unwrap();
    assert!(!even_0_4.is_subset_of(&set_0_1_4));
    let big_iv = IntDomain::reduce(Interval::from_i64(0, 1000), Congruence::top(), None).unwrap();
    let small_set = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::zero(), Int::one()])),
    )
    .unwrap();
    assert!(!big_iv.is_subset_of(&small_set));
    assert!(!IntDomain::top().is_subset_of(&small_set));
    // narrow: disjoint congruences -> None; modulus overflow -> soundly preserves self.congruence.
    let odd_iv = IntDomain::reduce(
        Interval::from_i64(0, 10),
        Congruence::new(Int::from(2), Int::one()),
        None,
    )
    .unwrap();
    assert_eq!(even_iv.narrow(&odd_iv), None);
    let mut huge_p1 = Int::from(2);
    for _ in 0..12 {
        huge_p1 = huge_p1.mul(&huge_p1);
    }
    let mut huge_p2 = Int::from(3);
    for _ in 0..11 {
        huge_p2 = huge_p2.mul(&huge_p2);
    }
    let c1 = IntDomain::reduce(
        Interval::top(),
        Congruence::new(huge_p1.clone(), Int::zero()),
        None,
    )
    .unwrap();
    let c2 =
        IntDomain::reduce(Interval::top(), Congruence::new(huge_p2, Int::one()), None).unwrap();
    assert_eq!(
        c1.narrow(&c2).unwrap().congruence(),
        &Congruence::new(huge_p1, Int::zero())
    );

    let f64_a = ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(1.0)));
    let f64_b = ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(2.0)));
    let f32_a = ScalarDomain::float32(FloatInterval32::singleton(CanonF32::new(1.0)));
    let f32_b = ScalarDomain::float32(FloatInterval32::singleton(CanonF32::new(2.0)));
    let f16_a = ScalarDomain::float16(FloatInterval16::singleton(CanonF16::from_f32(1.0)));
    let f16_b = ScalarDomain::float16(FloatInterval16::singleton(CanonF16::from_f32(2.0)));
    let bf_a = ScalarDomain::bf16(FloatIntervalBf16::singleton(CanonBf16::from_f32(1.0)));
    let bf_b = ScalarDomain::bf16(FloatIntervalBf16::singleton(CanonBf16::from_f32(2.0)));

    for (a, b) in [
        (&f64_a, &f64_b),
        (&f32_a, &f32_b),
        (&f16_a, &f16_b),
        (&bf_a, &bf_b),
    ] {
        let j = a.join(b);
        assert!(a.is_subset_of(&j));
        assert!(!a.is_subset_of(b));
        assert_eq!(a.meet(b, 64).unwrap(), ScalarDomain::Bottom);
        assert_eq!(a.meet(&j, 64).unwrap(), a.clone());
        assert_eq!(a.join(&ScalarDomain::Top), ScalarDomain::Top);
        assert_eq!(ScalarDomain::Top.meet(a, 64).unwrap(), a.clone());
        assert_eq!(
            ScalarDomain::Bottom.meet(a, 64).unwrap(),
            ScalarDomain::Bottom
        );
        assert_eq!(ScalarDomain::Bottom.widen(a), a.clone());
        assert_eq!(a.widen(&ScalarDomain::Bottom), a.clone());
        assert_eq!(a.widen(&ScalarDomain::Top), ScalarDomain::Top);
        let _ = a.widen(b);
        assert_eq!(a.narrow(b), a.clone());
    }
    assert!(!f64_a.is_subset_of(&f32_a));
    assert_eq!(f64_a.widen(&f32_a), ScalarDomain::Top);
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FlatLat(u32);

impl WtoLattice for FlatLat {
    fn bottom() -> Self {
        Self(0)
    }
    fn is_leq(&self, other: &Self) -> bool {
        self.0 <= other.0
    }
    fn join(&self, other: &Self) -> Self {
        Self(self.0.max(other.0))
    }
    fn widen(&self, next: &Self) -> Self {
        Self(if next.0 > self.0 { 10 } else { self.0 })
    }
}

#[test]
fn wto_nested_loops_and_default_narrow() {
    assert_eq!(FlatLat(3).narrow(&FlatLat(2)), FlatLat(3));
    let mut b = DiGraphBuilder::with_nodes(6);
    b.add_edge(NodeId(0), NodeId(1));
    b.add_edge(NodeId(1), NodeId(2));
    b.add_edge(NodeId(2), NodeId(3));
    b.add_edge(NodeId(3), NodeId(2));
    b.add_edge(NodeId(2), NodeId(4));
    b.add_edge(NodeId(4), NodeId(1));
    b.add_edge(NodeId(1), NodeId(5));
    let g = b.build();

    let rep = solve_wto(
        &g,
        NodeId(0),
        WtoConfig::default(),
        |node, preds, states: &[Interval]| match node.0 {
            0 => Interval::singleton(Int::zero()),
            1 | 2 => {
                let mut acc = Interval::empty();
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                acc
            }
            3 => states[2]
                .meet(&Interval::at_most(Int::from(4)))
                .add(&Interval::singleton(Int::one())),
            4 => states[2].meet(&Interval::at_most(Int::from(8))),
            5 => states[1].meet(&Interval::at_most(Int::from(8))),
            _ => Interval::empty(),
        },
    )
    .unwrap();
    assert_eq!(rep.states[0], Interval::singleton(Int::zero()));
    assert_eq!(rep.states[1], Interval::from_i64(0, 8));
    assert!(rep.narrowings >= 2);
}

#[test]
fn utvpi_diff_unsat_ceil_model_and_unbounded_split() {
    let mut u_neg = UtvpiSolver::new(2);
    u_neg
        .add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::from(1)))
        .unwrap();
    u_neg
        .add(UtvpiConstraint::diff(VarId(1), VarId(0), Int::from(-2)))
        .unwrap();
    assert_eq!(u_neg.solve(), Ok(UtvpiSolution::Unsat));

    let mut u_ceil = UtvpiSolver::new(2);
    u_ceil
        .add(UtvpiConstraint::upper(VarId(0), Int::one()))
        .unwrap();
    u_ceil
        .add(UtvpiConstraint::upper(VarId(1), Int::one()))
        .unwrap();
    u_ceil
        .add(UtvpiConstraint::neg_sum(VarId(0), VarId(1), Int::from(-1)))
        .unwrap();
    let sol = u_ceil.solve().unwrap();
    assert!(matches!(sol, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { model, .. } = sol {
        assert_eq!(model, vec![Int::one(), Int::one()]);
    }

    let mut u_split = UtvpiSolver::new(2);
    u_split
        .add(UtvpiConstraint::upper(VarId(0), Int::one()))
        .unwrap();
    u_split
        .add(UtvpiConstraint::upper(VarId(1), Int::one()))
        .unwrap();
    u_split
        .add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::one()))
        .unwrap();
    u_split
        .add(UtvpiConstraint::neg_sum(VarId(0), VarId(1), Int::from(-1)))
        .unwrap();
    let split_sol = u_split.solve().unwrap();
    assert!(matches!(split_sol, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { bounds, model } = split_sol {
        assert_eq!(bounds[0], Interval::from_i64(0, 1));
        assert_eq!(bounds[1], Interval::from_i64(0, 1));
        assert_eq!(model[0].add(&model[1]), Int::one());
        assert!(model[0] >= Int::zero() && model[0] <= Int::one());
        assert!(model[1] >= Int::zero() && model[1] <= Int::one());
    }
}
