//! Comprehensive unit tests for R1-02a `Congruence`, `FiniteSet`,
//! `DomainProduct`, `IntDomain`, `ScalarDomain`, and Bourdoncle WTO solving.

use zed_ds::{DiGraphBuilder, NodeId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};

use zed_domains::{
    Bound, Congruence, DomainProduct, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, IntDomain, Interval, RefusalKind, ScalarDomain, WtoConfig, WtoLattice,
    solve_wto, solve_wto_all,
};

#[test]
fn congruence_finite_set_and_reduced_product_domains() {
    // Congruence lattice + refusal-safe CRT meet.
    let c_top = Congruence::default();
    assert!(c_top.is_top());
    assert_eq!(c_top.to_string(), "Z");
    let even = Congruence::new(Int::from(-2), Int::zero());
    let mod4_2 = Congruence::new(Int::from(4), Int::from(2));
    let mod6_4 = Congruence::new(Int::from(6), Int::from(4));
    let s4 = Congruence::singleton(Int::from(4));
    assert!(mod4_2.is_subset_of(&even));
    assert!(s4.is_subset_of(&even));
    assert!(!even.is_subset_of(&s4));
    assert!(s4.is_subset_of(&s4));
    assert!(even.is_subset_of(&c_top));
    assert_eq!(s4.to_string(), "{4}");
    assert_eq!(even.to_string(), "0 (mod 2)");
    assert_eq!(
        Congruence::singleton(Int::from(3)).join(&Congruence::singleton(Int::from(7))),
        Congruence::new(Int::from(4), Int::from(3))
    );
    assert_eq!(
        mod4_2.meet_default(&mod6_4),
        Ok(Some(Congruence::new(Int::from(12), Int::from(10))))
    );
    assert_eq!(
        even.meet_default(&Congruence::new(Int::from(2), Int::one())),
        Ok(None)
    );
    assert_eq!(s4.meet_default(&even), Ok(Some(s4.clone())));
    assert_eq!(even.meet_default(&s4), Ok(Some(s4.clone())));
    assert_eq!(
        s4.meet_default(&Congruence::new(Int::from(2), Int::one())),
        Ok(None)
    );
    let big_m1 = Congruence::new(Int::from(1_000_003), Int::from(5));
    let big_m2 = Congruence::new(Int::from(1_000_033), Int::from(9));
    assert_eq!(
        big_m1.meet(&big_m2, 32).unwrap_err().kind,
        RefusalKind::ModulusOverflow
    );
    assert_eq!(
        even.add(&Congruence::new(Int::from(4), Int::one())),
        Congruence::new(Int::from(2), Int::one())
    );
    assert_eq!(
        even.sub(&Congruence::singleton(Int::one())),
        Congruence::new(Int::from(2), Int::one())
    );
    assert_eq!(even.scale(&Int::zero()), Congruence::singleton(Int::zero()));
    assert_eq!(
        even.scale(&Int::from(3)),
        Congruence::new(Int::from(6), Int::zero())
    );
    assert_eq!(
        even.mul(&Congruence::new(Int::from(3), Int::zero())),
        Congruence::new(Int::from(6), Int::zero())
    );

    // FiniteSet algebra.
    let fs_empty: FiniteSet<Int> = FiniteSet::default();
    assert!(fs_empty.is_empty() && fs_empty.min().is_none() && fs_empty.max().is_none());
    let fs1 = FiniteSet::from_elements([Int::from(5), Int::from(1), Int::from(3), Int::from(1)]);
    let fs2 = FiniteSet::from_vec(vec![Int::from(3), Int::from(7), Int::from(1)]);
    assert_eq!(fs1.as_slice(), &[Int::from(1), Int::from(3), Int::from(5)]);
    assert!(fs1.contains(&Int::from(3)) && !fs1.contains(&Int::from(4)));
    assert!(FiniteSet::singleton(Int::from(3)).is_subset_of(&fs1));
    assert!(!fs1.is_subset_of(&FiniteSet::singleton(Int::from(3))));
    assert!(!fs1.is_subset_of(&fs2));
    assert_eq!(
        fs1.union(&fs2).as_slice(),
        &[Int::from(1), Int::from(3), Int::from(5), Int::from(7)]
    );
    assert_eq!(
        fs1.intersect(&fs2).as_slice(),
        &[Int::from(1), Int::from(3)]
    );
    assert_eq!(fs1.diff(&fs2).as_slice(), &[Int::from(5)]);
    assert_eq!(
        fs1.without(&Int::from(3)).as_slice(),
        &[Int::from(1), Int::from(5)]
    );
    assert_eq!(fs1.without(&Int::from(99)), fs1);
    assert_eq!(fs1.clone().into_vec().len(), 3);

    // Granger reduced product: DomainProduct, IntDomain, ScalarDomain.
    let dp = DomainProduct::reduce(Interval::from_i64(1, 5), even.clone());
    assert_eq!(dp.interval, Interval::from_i64(2, 4));
    assert!(
        DomainProduct::reduce(Interval::empty(), even.clone())
            .interval
            .is_empty()
    );
    assert_eq!(
        DomainProduct::reduce(Interval::from_i64(1, 5), s4.clone()).interval,
        Interval::singleton(Int::from(4))
    );
    assert_eq!(
        DomainProduct::reduce(Interval::from_i64(2, 3), even.clone()).congruence,
        Congruence::singleton(Int::from(2))
    );

    let id_set = IntDomain::reduce(
        Interval::from_i64(1, 10),
        even.clone(),
        Some(FiniteSet::from_elements([
            Int::from(1),
            Int::from(2),
            Int::from(6),
            Int::from(12),
        ])),
    )
    .unwrap();
    assert_eq!(id_set.interval(), &Interval::from_i64(2, 6));
    assert_eq!(
        id_set.congruence(),
        &Congruence::new(Int::from(4), Int::from(2))
    );
    assert!(id_set.contains(&Int::from(6)) && !id_set.contains(&Int::from(4)));
    assert!(id_set.is_subset_of(&IntDomain::top()));
    assert!(!IntDomain::top().is_subset_of(&id_set));
    assert!(IntDomain::singleton(Int::from(2)).is_subset_of(&id_set));
    assert_eq!(
        IntDomain::singleton(Int::from(2)).add(&IntDomain::singleton(Int::from(3))),
        IntDomain::singleton(Int::from(5))
    );
    assert_eq!(
        IntDomain::singleton(Int::from(5)).sub(&IntDomain::singleton(Int::from(3))),
        IntDomain::singleton(Int::from(2))
    );
    assert_eq!(
        IntDomain::singleton(Int::from(5)).mul(&IntDomain::singleton(Int::from(3))),
        IntDomain::singleton(Int::from(15))
    );

    let sd_a = ScalarDomain::int_interval(Interval::from_i64(0, 5));
    let sd_b = ScalarDomain::int_set(FiniteSet::from_elements([Int::from(4), Int::from(6)]));
    let sd_met = sd_a.meet(&sd_b, 64).unwrap();
    assert_eq!(
        sd_met,
        ScalarDomain::Int(IntDomain::singleton(Int::from(4)))
    );
    assert_eq!(
        sd_a.join(&ScalarDomain::float64(FloatInterval64::singleton(
            CanonF64::new(1.0)
        ))),
        ScalarDomain::Top
    );
    assert_eq!(
        sd_a.meet(
            &ScalarDomain::float64(FloatInterval64::singleton(CanonF64::new(1.0))),
            64
        )
        .unwrap(),
        ScalarDomain::Bottom
    );
    assert_eq!(
        ScalarDomain::float64(FloatInterval64::empty()),
        ScalarDomain::Bottom
    );
    assert_eq!(
        ScalarDomain::float32(FloatInterval32::empty()),
        ScalarDomain::Bottom
    );
    assert_eq!(
        ScalarDomain::float16(FloatInterval16::empty()),
        ScalarDomain::Bottom
    );
    assert_eq!(
        ScalarDomain::bf16(FloatIntervalBf16::empty()),
        ScalarDomain::Bottom
    );
    assert!(ScalarDomain::Bottom.is_subset_of(&sd_a));
    assert!(sd_a.is_subset_of(&ScalarDomain::Top));
    assert_eq!(ScalarDomain::Top.narrow(&sd_a), sd_a);
    assert_eq!(ScalarDomain::Bottom.narrow(&sd_a), ScalarDomain::Bottom);
    assert_eq!(
        sd_a.widen(&ScalarDomain::int_interval(Interval::from_i64(0, 6))),
        ScalarDomain::int_interval(Interval::at_least(Int::zero()))
    );
    assert_eq!(
        ScalarDomain::float32(FloatInterval32::singleton(CanonF32::new(1.0)))
            .join(&ScalarDomain::float32(FloatInterval32::singleton(
                CanonF32::new(2.0)
            )))
            .widen(&ScalarDomain::float32(FloatInterval32::singleton(
                CanonF32::new(3.0)
            ))),
        ScalarDomain::float32(FloatInterval32::closed(
            CanonF32::new(1.0),
            CanonF32::new(f32::INFINITY),
            false
        ))
    );
    assert!(
        ScalarDomain::float16(FloatInterval16::singleton(CanonF16::from_f32(1.0)))
            .is_subset_of(&ScalarDomain::float16(FloatInterval16::top()))
    );
    assert!(
        ScalarDomain::bf16(FloatIntervalBf16::singleton(CanonBf16::from_f32(1.0)))
            .is_subset_of(&ScalarDomain::bf16(FloatIntervalBf16::top()))
    );
}

#[test]
fn wto_solver_converges_on_dag_and_nested_loops_with_narrowing() {
    // CFG: 0 (entry: i=0) -> 1 (loop head) -> 2 (body: if i < 10 then i+1) -> 1, 1 -> 3 (exit: i >= 10)
    let mut b = DiGraphBuilder::with_nodes(4);
    b.add_edge(NodeId(0), NodeId(1));
    b.add_edge(NodeId(1), NodeId(2));
    b.add_edge(NodeId(2), NodeId(1));
    b.add_edge(NodeId(1), NodeId(3));
    let g = b.build();

    let report = solve_wto(
        &g,
        NodeId(0),
        WtoConfig::default(),
        |node, preds, states: &[Interval]| match node.0 {
            0 => Interval::singleton(Int::zero()),
            1 => {
                let mut acc = Interval::empty();
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                acc
            }
            2 => {
                let guard = states[1].meet(&Interval::at_most(Int::from(9)));
                guard.add(&Interval::singleton(Int::one()))
            }
            3 => states[1].meet(&Interval::at_least(Int::from(10))),
            _ => Interval::empty(),
        },
    )
    .unwrap();

    // Widen lifts head to [0, +inf], then narrowing recovers exact [0, 10]!
    assert_eq!(report.states[0], Interval::singleton(Int::zero()));
    assert_eq!(report.states[1], Interval::from_i64(0, 10));
    assert_eq!(report.states[2], Interval::from_i64(1, 10));
    assert_eq!(report.states[3], Interval::singleton(Int::from(10)));
    assert!(report.widenings >= 1);
    assert!(report.narrowings >= 1);

    // Out-of-bounds entry returns DsError.
    assert!(
        solve_wto(
            &g,
            NodeId(99),
            WtoConfig::default(),
            |_, _, _: &[Interval]| Interval::empty()
        )
        .is_err()
    );

    // solve_wto_all with FloatInterval64 and ScalarDomain lattices.
    let f_rep = solve_wto_all(
        &g,
        WtoConfig::default(),
        |node, preds, states: &[FloatInterval64]| {
            if node.0 == 0 {
                FloatInterval64::singleton(CanonF64::new(0.0))
            } else {
                let mut acc = FloatInterval64::empty();
                for &p in preds {
                    acc = acc.join(states[p.index()]);
                }
                if node.0 == 2 {
                    acc.add(&FloatInterval64::singleton(CanonF64::new(1.0)))
                } else {
                    acc
                }
            }
        },
    );
    assert!(f_rep.states[1].may_pos_inf());
    assert!(FloatInterval64::bottom().is_leq(&f_rep.states[1]));

    let s_rep = solve_wto_all(
        &g,
        WtoConfig::default(),
        |node, preds, states: &[ScalarDomain]| {
            if node.0 == 0 {
                ScalarDomain::Int(IntDomain::singleton(Int::zero()))
            } else {
                let mut acc = ScalarDomain::Bottom;
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                acc
            }
        },
    );
    assert_eq!(
        s_rep.states[3],
        ScalarDomain::Int(IntDomain::singleton(Int::zero()))
    );
}

#[test]
fn wto_narrowing_uses_synchronous_start_of_round_snapshot() {
    // 2-node loop 0 -> 1 -> 2 -> 1 with monotone Interval transfer:
    //   0: [0, 0]
    //   1: join(s[0], s[2])
    //   2: Empty if s[1] empty; [0, 10] if s[1].hi == +inf; [0, 5] if s[1] finite.
    // Phase 1 converges to s[1] = [0, +inf], s[2] = [0, 10].
    // In Phase 2 Round 1 (synchronous against start-of-round snapshot):
    //   - node 1 narrows [0, +inf] Δ [0, 10] = [0, 10]
    //   - node 2 evaluates against start-of-round s[1] = [0, +inf] -> [0, 10]
    // In Phase 2 Round 2:
    //   - node 2 evaluates against s[1] = [0, 10] -> [0, 5], and [0, 10] Δ [0, 5] = [0, 10].
    // In-place Gauss-Seidel instead mutates s[1] = [0, 10] mid-round and overwrites
    // s[2] = [0, 5], failing both assertions below.
    let mut b = DiGraphBuilder::with_nodes(3);
    b.add_edge(NodeId(0), NodeId(1));
    b.add_edge(NodeId(1), NodeId(2));
    b.add_edge(NodeId(2), NodeId(1));
    let g = b.build();

    let mut observed_s1_at_node2: Vec<Interval> = Vec::new();
    let rep = solve_wto(
        &g,
        NodeId(0),
        WtoConfig::default(),
        |node, preds, states: &[Interval]| match node.0 {
            0 => Interval::singleton(Int::zero()),
            1 => {
                let mut acc = Interval::empty();
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                acc
            }
            2 => {
                let s1 = &states[1];
                observed_s1_at_node2.push(s1.clone());
                if s1.is_empty() {
                    Interval::empty()
                } else if s1.hi() == Some(&Bound::PosInf) {
                    Interval::from_i64(0, 10)
                } else {
                    Interval::from_i64(0, 5)
                }
            }
            _ => Interval::empty(),
        },
    );
    assert!(rep.is_ok(), "expected valid WTO solve, got {rep:?}");
    if let Ok(report) = rep {
        assert_eq!(report.states[0], Interval::singleton(Int::zero()));
        assert_eq!(report.states[1], Interval::from_i64(0, 10));
        assert_eq!(report.states[2], Interval::from_i64(0, 10));
        // Evaluation trace at node 2:
        //   [0]: Phase 1 visit 1 sees [0, 0]
        //   [1]: Phase 1 visit 2 sees widened [0, +inf]
        //   [2]: Phase 2 Round 1 MUST still see start-of-round [0, +inf] (not mutated [0, 10]!)
        //   [3]: Phase 2 Round 2 sees committed [0, 10]
        assert!(
            observed_s1_at_node2.len() >= 4,
            "expected >= 4 node-2 evaluations across Phase 1 + 2 synchronous narrowing rounds, got {observed_s1_at_node2:?}"
        );
        assert_eq!(observed_s1_at_node2[0], Interval::singleton(Int::zero()));
        assert_eq!(observed_s1_at_node2[1], Interval::at_least(Int::zero()));
        assert_eq!(observed_s1_at_node2[2], Interval::at_least(Int::zero()));
        assert_eq!(observed_s1_at_node2[3], Interval::from_i64(0, 10));
    }
}
