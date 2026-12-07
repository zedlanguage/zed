//! Audit remediation regressions (`S3-02`, `S3-08`, `S3-14`, `S3-15`, `S3-19`, `S3-24`)
//! covering UTVPI diagonal closure & 2-SAT rounding, DiffGraph Bellman–Ford SCCs &
//! witnesses, injective catalog collision soundness, and robustness guards.

use zed_domains::{
    AcyclicLinearSolver, Bound, CmpOp, Congruence, DiffConstraint, DiffGraph, DiffSolution,
    DiffUnsatWitness, FacetProofGrade, FiniteSet, InjectivityOutcome, IntDomain, Interval,
    KeyDomain, KeyExpr, LinearConstraint, LinearTerm, PieceBranch, RefusalKind, ScalarDomain,
    UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId, WitnessVal, WtoConfig, check_injective,
    solve_wto, solve_wto_all,
};
use zed_ds::{DiGraphBuilder, NodeId};
use zed_num::{Int, Rat};

#[test]
fn s3_02_s3_08_s3_15_utvpi_diagonal_2sat_and_diff_scc_witnesses() {
    // S3-15: {x - y <= 0, x + y <= 9, x + y <= 5} => duplicate same-pair min => x <= 2.
    let mut u_pair = UtvpiSolver::new(2);
    u_pair
        .add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::zero()))
        .unwrap();
    u_pair
        .add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::from(9)))
        .unwrap();
    u_pair
        .add(UtvpiConstraint::sum(VarId(0), VarId(1), Int::from(5)))
        .unwrap();
    let sol_pair = u_pair.solve().unwrap();
    assert!(matches!(sol_pair, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat { bounds, model } = sol_pair {
        assert_eq!(bounds[0], Interval::at_most(Int::from(2)));
        assert!(model[0] <= Int::from(2));
    }

    // Multi-hop DAG: x - y <= 0, y - z <= 0, x + z <= 5 (and negative side).
    // Decidable in O((V + E) log V) without multi-hop Dijkstra diagonal closure:
    // the solver returns an exact verified integer model and sound over-approximating bounds.
    let mut u_hop = UtvpiSolver::new(6);
    let hop_cs = [
        UtvpiConstraint::diff(VarId(0), VarId(1), Int::zero()),
        UtvpiConstraint::diff(VarId(1), VarId(2), Int::zero()),
        UtvpiConstraint::sum(VarId(0), VarId(2), Int::from(5)),
        UtvpiConstraint::diff(VarId(4), VarId(3), Int::zero()),
        UtvpiConstraint::diff(VarId(5), VarId(4), Int::zero()),
        UtvpiConstraint::neg_sum(VarId(3), VarId(5), Int::from(-5)),
    ];
    for c in &hop_cs {
        u_hop.add(c.clone()).unwrap();
    }
    let sol_hop = u_hop.solve().unwrap();
    assert!(matches!(sol_hop, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat {
        bounds: bh,
        model: mh,
    } = sol_hop
    {
        assert!(hop_cs.iter().all(|c| c.satisfied_by(&mh)));
        assert!(mh[0] <= Int::from(2) && mh[3] >= Int::from(3));
        for (b, m) in bh.iter().zip(&mh) {
            assert!(b.contains(m));
        }
    }

    // 6-var chain + single crossing Sum / NegSum: exact integer model + sound bounds.
    let mut u_chain = UtvpiSolver::new(6);
    let mut chain_cs = Vec::new();
    for i in 0..5u32 {
        let c = UtvpiConstraint::diff(VarId(i), VarId(i + 1), Int::zero());
        u_chain.add(c.clone()).unwrap();
        chain_cs.push(c);
    }
    let c_sum = UtvpiConstraint::sum(VarId(3), VarId(5), Int::from(7));
    u_chain.add(c_sum.clone()).unwrap();
    chain_cs.push(c_sum);
    let sol_chain = u_chain.solve().unwrap();
    assert!(matches!(sol_chain, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat {
        bounds: bc,
        model: mc,
    } = sol_chain
    {
        assert!(chain_cs.iter().all(|c| c.satisfied_by(&mc)));
        for (b, m) in bc.iter().zip(&mc) {
            assert!(b.contains(m));
        }
    }
    let mut u_neg_chain = UtvpiSolver::new(6);
    let mut nchain_cs = Vec::new();
    for i in 0..5u32 {
        let c = UtvpiConstraint::diff(VarId(i + 1), VarId(i), Int::zero());
        u_neg_chain.add(c.clone()).unwrap();
        nchain_cs.push(c);
    }
    let c_nsum = UtvpiConstraint::neg_sum(VarId(3), VarId(5), Int::from(-7));
    u_neg_chain.add(c_nsum.clone()).unwrap();
    nchain_cs.push(c_nsum);
    let sol_nchain = u_neg_chain.solve().unwrap();
    assert!(matches!(sol_nchain, UtvpiSolution::Sat { .. }));
    if let UtvpiSolution::Sat {
        bounds: bnc,
        model: mnc,
    } = sol_nchain
    {
        assert!(nchain_cs.iter().all(|c| c.satisfied_by(&mnc)));
        for (b, m) in bnc.iter().zip(&mnc) {
            assert!(b.contains(m));
        }
    }

    // Finite loose bounds with non-tightening cap hit + indirect diff2 Unsat.
    let mut u_cap = UtvpiSolver::new(3);
    u_cap
        .add(UtvpiConstraint::upper(VarId(0), Int::from(2)))
        .unwrap();
    u_cap
        .add(UtvpiConstraint::upper(VarId(1), Int::from(10)))
        .unwrap();
    u_cap
        .add(UtvpiConstraint::upper(VarId(2), Int::from(10)))
        .unwrap();
    u_cap
        .add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::zero()))
        .unwrap();
    u_cap
        .add(UtvpiConstraint::diff(VarId(1), VarId(2), Int::zero()))
        .unwrap();
    u_cap
        .add(UtvpiConstraint::sum(VarId(0), VarId(2), Int::from(10)))
        .unwrap();
    assert!(matches!(u_cap.solve(), Ok(UtvpiSolution::Sat { .. })));

    let mut u_ind = UtvpiSolver::new(4);
    u_ind
        .add(UtvpiConstraint::diff(VarId(0), VarId(1), Int::zero()))
        .unwrap();
    u_ind
        .add(UtvpiConstraint::diff(VarId(1), VarId(2), Int::zero()))
        .unwrap();
    u_ind
        .add(UtvpiConstraint::sum(VarId(0), VarId(2), Int::from(5)))
        .unwrap();
    u_ind
        .add(UtvpiConstraint::diff(VarId(3), VarId(0), Int::zero()))
        .unwrap();
    u_ind
        .add(UtvpiConstraint::lower(VarId(3), Int::from(3)))
        .unwrap();
    assert_eq!(u_ind.solve(), Ok(UtvpiSolution::Unsat));

    // S3-11: growing ScalarDomain WTO loop exercises canonical ScalarDomain::widen + narrow.
    let mut b = DiGraphBuilder::with_nodes(3);
    b.add_edge(NodeId(0), NodeId(1));
    b.add_edge(NodeId(1), NodeId(2));
    b.add_edge(NodeId(2), NodeId(1));
    let wg = b.build();
    let s_rep = solve_wto_all(
        &wg,
        WtoConfig::default(),
        |node, preds, states: &[ScalarDomain]| {
            if node.0 == 0 {
                ScalarDomain::Int(IntDomain::singleton(Int::zero()))
            } else {
                let mut acc = ScalarDomain::Bottom;
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                if node.0 == 2
                    && let ScalarDomain::Int(d) = acc
                {
                    let capped = d.interval().meet(&Interval::at_most(Int::from(5)));
                    ScalarDomain::int_interval(capped.add(&Interval::singleton(Int::one())))
                } else {
                    acc
                }
            }
        },
    );
    assert!(s_rep.widenings >= 1 && s_rep.narrowings >= 1);
    assert_eq!(
        s_rep.states[1],
        ScalarDomain::int_interval(Interval::from_i64(0, 6))
    );

    // IntDomain::narrow monotonicity & termination regressions (Round 2):
    let fs_013 = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_vec(vec![
            Int::zero(),
            Int::one(),
            Int::from(3),
        ])),
    )
    .unwrap();
    let fs_123 = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_vec(vec![
            Int::one(),
            Int::from(2),
            Int::from(3),
        ])),
    )
    .unwrap();
    let iv_03 = IntDomain::reduce(Interval::from_i64(0, 3), Congruence::top(), None).unwrap();
    // (a) self.finite is preserved once Some (O(1) height <= 2) and adopted None->Some.
    assert_eq!(fs_013.narrow(&iv_03), Some(fs_013.clone()));
    assert_eq!(fs_013.narrow(&fs_123), Some(fs_013.clone()));
    assert!(
        fs_013
            .meet(&fs_123, 64)
            .unwrap()
            .unwrap()
            .is_subset_of(&fs_013.narrow(&fs_123).unwrap())
    );
    assert_eq!(iv_03.narrow(&fs_013), Some(fs_013.clone()));
    // (b) CRT overflow preserves self.congruence so (self Δ next) ⊑ self.
    let mut big2 = Int::from(2);
    for _ in 0..12 {
        big2 = big2.mul(&big2);
    }
    let mut big3 = Int::from(3);
    for _ in 0..11 {
        big3 = big3.mul(&big3);
    }
    let d_big2 =
        IntDomain::reduce(Interval::top(), Congruence::new(big2, Int::zero()), None).unwrap();
    let d_big3 =
        IntDomain::reduce(Interval::top(), Congruence::new(big3, Int::one()), None).unwrap();
    let d_nar = d_big2.narrow(&d_big3).unwrap();
    assert_eq!(d_nar, d_big2);
    assert!(d_nar.is_subset_of(&d_big2));
    // (c) solve_wto over ScalarDomain mixing FiniteSet and IntDomain::add terminates without oscillation!
    let mix_rep = solve_wto(
        &wg,
        NodeId(0),
        WtoConfig::default(),
        |node, preds, states: &[ScalarDomain]| {
            if node.0 == 0 {
                ScalarDomain::Int(fs_013.clone())
            } else {
                let mut acc = ScalarDomain::Bottom;
                for &p in preds {
                    acc = acc.join(&states[p.index()]);
                }
                if node.0 == 2
                    && let ScalarDomain::Int(d) = acc
                {
                    let capped = IntDomain::reduce(
                        d.interval().meet(&Interval::at_most(Int::from(2))),
                        Congruence::top(),
                        None,
                    );
                    capped.map_or(ScalarDomain::Bottom, |c| {
                        ScalarDomain::Int(c.add(&IntDomain::singleton(Int::one())))
                    })
                } else {
                    acc
                }
            }
        },
    )
    .unwrap();
    assert_eq!(
        mix_rep.states[1],
        ScalarDomain::int_interval(Interval::from_i64(0, 3))
    );

    // S3-02: 3-variable odd-parity contradiction x+y=1, y+z=1, x+z=1 => exact Unsat!
    let mut u_tri = UtvpiSolver::new(3);
    for (a, b) in [(0, 1), (1, 2), (0, 2)] {
        u_tri
            .add(UtvpiConstraint::sum(VarId(a), VarId(b), Int::one()))
            .unwrap();
        u_tri
            .add(UtvpiConstraint::neg_sum(VarId(a), VarId(b), Int::from(-1)))
            .unwrap();
    }
    assert_eq!(u_tri.solve(), Ok(UtvpiSolution::Unsat));

    // Mixed-sign multi-cycle SCC not resolved by the O(|C|+|E_C|) non-positive pass
    // refuses deterministically with CoupledDenseSystem (never enters Θ(|C|·|E_C|) SPFA).
    let mut g_neg = DiffGraph::new(3);
    g_neg
        .add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(-1)))
        .unwrap();
    g_neg
        .add(DiffConstraint::diff(VarId(2), VarId(1), Int::from(2)))
        .unwrap();
    g_neg
        .add(DiffConstraint::diff(VarId(0), VarId(2), Int::from(-2)))
        .unwrap();
    g_neg
        .add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(3)))
        .unwrap();
    assert!(matches!(
        g_neg.solve(),
        Err(ref refusal) if refusal.kind == RefusalKind::CoupledDenseSystem
    ));

    // Non-positive-subgraph multi-cycle negative SCC still returns verified NegativeCycle witness.
    let mut g_le0_neg = DiffGraph::new(3);
    g_le0_neg
        .add(DiffConstraint::diff(VarId(1), VarId(0), Int::from(-1)))
        .unwrap();
    g_le0_neg
        .add(DiffConstraint::diff(VarId(2), VarId(1), Int::zero()))
        .unwrap();
    g_le0_neg
        .add(DiffConstraint::diff(VarId(0), VarId(2), Int::from(-1)))
        .unwrap();
    g_le0_neg
        .add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(3)))
        .unwrap();
    assert!(matches!(
        g_le0_neg.solve(),
        Ok(DiffSolution::Unsat(DiffUnsatWitness::NegativeCycle { ref cycle, ref total_weight }))
            if !cycle.is_empty() && total_weight.is_negative()
    ));

    // S3-08: BoundConflict witness when unary bounds conflict through binary edge.
    let mut g_bc = DiffGraph::new(2);
    g_bc.add(DiffConstraint::lower(VarId(0), Int::from(10)))
        .unwrap();
    g_bc.add(DiffConstraint::upper(VarId(1), Int::from(5)))
        .unwrap();
    g_bc.add(DiffConstraint::diff(VarId(0), VarId(1), Int::from(2)))
        .unwrap();
    assert!(matches!(
        g_bc.solve(),
        Ok(DiffSolution::Unsat(DiffUnsatWitness::BoundConflict {
            var: VarId(0),
            ..
        }))
    ));
}

#[test]
fn s3_14_s3_19_s3_24_injective_and_robustness_regressions() {
    // S3-14: unevaluable VerifiedCall + IntPow(exp=0) must NOT emit false Collision!
    let expr_uneval = KeyExpr::Tuple(vec![
        KeyExpr::VerifiedCall {
            target_id: 7,
            args: vec![KeyExpr::IntPow {
                coord: 0,
                exp: 2_000_000,
            }],
            grade: FacetProofGrade::Assumed,
            bijective: false,
        },
        KeyExpr::IntPow { coord: 1, exp: 0 },
    ]);
    let doms = [
        KeyDomain::Int(
            IntDomain::reduce(Interval::at_least(Int::from(2)), Congruence::top(), None).unwrap(),
        ),
        KeyDomain::Int(IntDomain::top()),
    ];
    assert!(matches!(
        check_injective(&expr_uneval, &doms),
        InjectivityOutcome::Refused(_)
    ));

    // S3-14: evaluable VerifiedCall(Coord(0)) + IntPow(coord=1, exp=0) collides ONLY on coord 1!
    let expr_eval = KeyExpr::Tuple(vec![
        KeyExpr::VerifiedCall {
            target_id: 7,
            args: vec![KeyExpr::Coord(0)],
            grade: FacetProofGrade::Assumed,
            bijective: false,
        },
        KeyExpr::IntPow { coord: 1, exp: 0 },
    ]);
    assert!(matches!(
        check_injective(&expr_eval, &doms),
        InjectivityOutcome::Collision(ref col)
            if matches!((&col.first_key, &col.second_key),
                (WitnessVal::Tuple(a), WitnessVal::Tuple(b)) if a[0] == b[0] && a[1] != b[1])
    ));

    // S3-19: >4096-bit modulus in piecewise base domain propagates Refused(ModulusOverflow).
    let mut huge_mod = Int::from(2);
    for _ in 0..13 {
        huge_mod = huge_mod.mul(&huge_mod);
    }
    let huge_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(huge_mod, Int::zero()),
        None,
    )
    .unwrap();
    let pw = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::from_i64(0, 10),
            expr: KeyExpr::Coord(0),
        }],
    };
    assert!(matches!(
        check_injective(&pw, &[KeyDomain::Int(huge_dom)]),
        InjectivityOutcome::Refused(ref r)
            if r.domain_refusal.as_ref().map(|d| d.kind) == Some(RefusalKind::ModulusOverflow)
    ));

    // S3-24: Interval::closed(PosInf, PosInf) & (NegInf, NegInf) normalize to Empty.
    assert!(Interval::closed(Bound::PosInf, Bound::PosInf).is_empty());
    assert!(Interval::closed(Bound::NegInf, Bound::NegInf).is_empty());

    // S3-24: AcyclicLinearSolver rejects zero-coefficient struct-literal term with InvalidConstraint.
    let mut lin = AcyclicLinearSolver::new(1);
    let bad_lc = LinearConstraint {
        terms: vec![LinearTerm {
            var: VarId(0),
            coeff: Rat::zero(),
        }],
        op: CmpOp::Le,
        rhs: Rat::from_int(Int::from(5)),
    };
    assert_eq!(
        lin.add(bad_lc).unwrap_err().kind,
        RefusalKind::InvalidConstraint
    );

    // S3-24: UtvpiSolver refuses u32 overflow var ids and var_count > u32::MAX / 2 cleanly.
    let mut u_big = UtvpiSolver::new((1usize << 31) + 2);
    assert_eq!(
        u_big
            .add(UtvpiConstraint::upper(VarId(1u32 << 31), Int::zero()))
            .unwrap_err()
            .kind,
        RefusalKind::InvalidConstraint
    );
    assert_eq!(
        u_big.solve().unwrap_err().kind,
        RefusalKind::InvalidConstraint
    );
}

#[test]
fn s2_07_interval_and_int_domain_div_euclid_exactness() {
    for al in -7..=7i64 {
        for ah in al..=7i64 {
            let ia = Interval::from_i64(al, ah);
            for bl in -4..=4i64 {
                for bh in bl..=4i64 {
                    let ib = Interval::from_i64(bl, bh);
                    let got = ia.div_euclid(&ib);
                    let mut lo: Option<Int> = None;
                    let mut hi: Option<Int> = None;
                    for a in al..=ah {
                        for b in bl..=bh {
                            if b == 0 {
                                continue;
                            }
                            let q = Int::from(a).div_euclid(&Int::from(b)).unwrap();
                            lo = Some(lo.map_or_else(|| q.clone(), |c| c.min(q.clone())));
                            hi = Some(hi.map_or_else(|| q.clone(), |c| c.max(q.clone())));
                        }
                    }
                    let expected = match (lo, hi) {
                        (Some(l), Some(h)) => Interval::closed(Bound::Finite(l), Bound::Finite(h)),
                        _ => Interval::empty(),
                    };
                    assert_eq!(got, expected);
                }
            }
        }
    }

    assert!(
        Interval::empty()
            .div_euclid(&Interval::from_i64(1, 2))
            .is_empty()
    );
    assert!(
        Interval::from_i64(1, 2)
            .div_euclid(&Interval::empty())
            .is_empty()
    );
    assert_eq!(
        Interval::singleton(Int::from(-1)).div_euclid(&Interval::at_most(Int::from(-1))),
        Interval::singleton(Int::one())
    );
    assert_eq!(
        Interval::singleton(Int::from(1)).div_euclid(&Interval::at_most(Int::from(-1))),
        Interval::from_i64(-1, 0)
    );
    assert_eq!(
        Interval::at_most(Int::from(-1)).div_euclid(&Interval::at_most(Int::from(-2))),
        Interval::at_least(Int::one())
    );
    let d_num = IntDomain::reduce(Interval::from_i64(-7, -3), Congruence::top(), None).unwrap();
    let d_neg = IntDomain::reduce(Interval::from_i64(-3, -2), Congruence::top(), None).unwrap();
    let d_zero = IntDomain::singleton(Int::zero());
    assert_eq!(
        d_num.div_euclid(&d_neg).unwrap().interval(),
        &Interval::from_i64(1, 4)
    );
    assert!(d_num.div_euclid(&d_zero).is_none());
}
