//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-domains` using
//! `zed_benchkit` (verifying `<= 9.0x` on BOTH `RetiredInstructions` and
//! `CountingAllocator` heap bytes across all 6 core domain workloads).

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_ds::{DiGraphBuilder, NodeId};
use zed_num::{CanonF16, CanonF64, Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CmpOp, Congruence, DiffConstraint, DiffGraph, DiffSolution,
    FloatInterval16, FloatInterval64, Guard, IntDomain, Interval, LinearConstraint, LinearTerm,
    ScalarDomain, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId, WtoConfig, narrow_guards,
    solve_wto,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn lcg(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed
}

fn assert_scaling(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below linear minimum 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn zed_domains_o_n_log_n_scaling_suite() {
    // 1. Scalar reduced-product meet + join batch.
    let scalar_rep = check_scaling_allocating(
        "scalar_product_meet_join",
        2_048,
        3,
        |n| {
            let mut seed = 0x1111_2222_3333_4444u64;
            let mut pairs = Vec::with_capacity(n);
            for _ in 0..n {
                let lo1 = (lcg(&mut seed) % 100) as i64;
                let hi1 = lo1 + 50 + (lcg(&mut seed) % 100) as i64;
                let lo2 = (lcg(&mut seed) % 120) as i64;
                let hi2 = lo2 + 60 + (lcg(&mut seed) % 100) as i64;
                let a = ScalarDomain::int_reduced(
                    Interval::from_i64(lo1, hi1),
                    Congruence::new(Int::from(6), Int::from(2)),
                    None,
                );
                let b = ScalarDomain::int_reduced(
                    Interval::from_i64(lo2, hi2),
                    Congruence::new(Int::from(4), Int::from(0)),
                    None,
                );
                pairs.push((a, b));
            }
            pairs
        },
        |pairs| {
            let mut out = Vec::with_capacity(pairs.len());
            for (a, b) in pairs {
                let joined = a.join(b);
                let met = a.meet(b, 256).unwrap();
                out.push((joined, met));
            }
            out
        },
    )
    .unwrap();
    assert_scaling(&scalar_rep);

    // 2. FloatInterval batch ops (f64 + f16).
    let float_rep = check_scaling_allocating(
        "float_interval_batch_ops",
        4_096,
        3,
        |n| {
            let mut seed = 0x5555_6666_7777_8888u64;
            let mut items = Vec::with_capacity(n);
            for _ in 0..n {
                let x = ((lcg(&mut seed) % 1000) as f64) * 0.125 - 50.0;
                let y = x + ((lcg(&mut seed) % 200) as f64) * 0.25;
                let a64 = FloatInterval64::closed(CanonF64::new(x), CanonF64::new(y), false);
                let b64 = FloatInterval64::closed(CanonF64::new(-2.0), CanonF64::new(3.5), false);
                let a16 =
                    FloatInterval16::closed(CanonF16::from_f64(x), CanonF16::from_f64(y), false);
                items.push((a64, b64, a16));
            }
            items
        },
        |items| {
            let mut out = Vec::with_capacity(items.len());
            for &(a64, b64, a16) in items {
                let s = a64.add(&b64).mul(&a64.join(b64));
                let m = a16.add(&a16.neg()).abs();
                out.push((s, m));
            }
            out
        },
    )
    .unwrap();
    assert_scaling(&float_rep);

    // 3. Bourdoncle WTO fixpoint over cascading nested loops (outer + inner loops carrying
    //    monotonically propagating intervals across the entire CFG without resetting to 0).
    let wto_rep = check_scaling_allocating(
        "wto_fixpoint_cfg",
        512,
        3,
        |n| {
            let gadgets = n / 6;
            let nodes = gadgets * 6 + 1;
            let mut b = DiGraphBuilder::with_nodes(nodes);
            for k in 0..gadgets {
                let base = (k * 6) as u32;
                let entry = NodeId(base);
                let outer_h = NodeId(base + 1);
                let inner_h = NodeId(base + 2);
                let inner_body = NodeId(base + 3);
                let outer_latch = NodeId(base + 4);
                let exit = NodeId(base + 5);
                let next = NodeId(base + 6);
                b.add_edge(entry, outer_h);
                b.add_edge(outer_h, inner_h);
                b.add_edge(inner_h, inner_body);
                b.add_edge(inner_body, inner_h);
                b.add_edge(inner_h, outer_latch);
                b.add_edge(outer_latch, outer_h);
                b.add_edge(outer_h, exit);
                b.add_edge(exit, next);
            }
            b.build()
        },
        |g| {
            let rep = solve_wto(
                g,
                NodeId(0),
                WtoConfig::default(),
                |node, preds, states: &[Interval]| {
                    if node.0 == 0 {
                        return Interval::singleton(Int::zero());
                    }
                    let mut acc = Interval::empty();
                    for &p in preds {
                        acc = acc.join(&states[p.index()]);
                    }
                    let stage_cap = Int::from(i64::from(node.0 / 6 + 1) * 12);
                    match node.0 % 6 {
                        3 => acc
                            .meet(&Interval::at_most(stage_cap.clone()))
                            .add(&Interval::singleton(Int::one())),
                        4 => acc
                            .meet(&Interval::at_most(stage_cap))
                            .add(&Interval::singleton(Int::from(2))),
                        5 => acc.meet(&Interval::at_least(Int::from(i64::from(node.0 / 6)))),
                        _ => acc,
                    }
                },
            )
            .unwrap();
            assert!(!rep.states.is_empty());
            rep
        },
    )
    .unwrap();
    assert_scaling(&wto_rep);

    // 4. UTVPI genuine depth-n chain + simple feasible cycles + sum bounds over n variables.
    let utvpi_rep = check_scaling_allocating(
        "utvpi_chain_tree_solve",
        512,
        3,
        |n| {
            let mut solver = UtvpiSolver::new(n);
            solver
                .add(UtvpiConstraint::lower(VarId(0), Int::zero()))
                .unwrap();
            solver
                .add(UtvpiConstraint::upper(VarId(0), Int::from(10)))
                .unwrap();
            // Depth-n chain of vertex-disjoint feasible 4-node simple cycles (`|E_C| == |C|`)
            // connected by forward chain edges, with alternating negative/positive weights
            // and sum bounds — exercising BOTH depth-n chain propagation AND Tarjan SCC
            // simple-cycle solving within the tractable O((V + E) log V) fragment.
            for i in 1..n {
                let prev = VarId((i - 1) as u32);
                let cur = VarId(i as u32);
                let weight = if (i & 1) == 0 { -1 } else { 3 };
                solver
                    .add(UtvpiConstraint::diff(cur, prev, Int::from(weight)))
                    .unwrap();
                if i % 4 == 3 {
                    // Close a vertex-disjoint 4-node simple cycle `{i-3, i-2, i-1, i}`
                    // with strictly non-negative cycle weight sum.
                    let anchor = VarId((i - 3) as u32);
                    solver
                        .add(UtvpiConstraint::diff(anchor, cur, Int::from(8)))
                        .unwrap();
                } else {
                    solver
                        .add(UtvpiConstraint::sum(cur, prev, Int::from(10_000)))
                        .unwrap();
                }
            }
            solver
        },
        |solver| {
            let sol = solver.solve().unwrap();
            assert!(matches!(sol, UtvpiSolution::Sat { .. }));
            sol
        },
    )
    .unwrap();
    assert_scaling(&utvpi_rep);

    // 5. Acyclic linear equality + inequality propagation over n variables.
    let lin_rep = check_scaling_allocating(
        "acyclic_linear_prop",
        512,
        3,
        |n| {
            let mut solver = AcyclicLinearSolver::new(n);
            solver
                .add(LinearConstraint::new(
                    vec![LinearTerm {
                        var: VarId(0),
                        coeff: Rat::one(),
                    }],
                    CmpOp::Eq,
                    Rat::from_int(Int::from(5)),
                ))
                .unwrap();
            for i in 1..n {
                let prev = VarId((i - 1) as u32);
                let cur = VarId(i as u32);
                if i % 2 == 1 {
                    solver
                        .add(LinearConstraint::new(
                            vec![
                                LinearTerm {
                                    var: cur,
                                    coeff: Rat::one(),
                                },
                                LinearTerm {
                                    var: prev,
                                    coeff: Rat::from_int(Int::from(-1)),
                                },
                            ],
                            CmpOp::Eq,
                            Rat::one(),
                        ))
                        .unwrap();
                } else {
                    solver
                        .add(LinearConstraint::new(
                            vec![
                                LinearTerm {
                                    var: cur,
                                    coeff: Rat::one(),
                                },
                                LinearTerm {
                                    var: prev,
                                    coeff: Rat::one(),
                                },
                            ],
                            CmpOp::Le,
                            Rat::from_int(Int::from(10_000)),
                        ))
                        .unwrap();
                }
            }
            solver
        },
        |solver| solver.solve().unwrap(),
    )
    .unwrap();
    assert_scaling(&lin_rep);

    // 6. Preimage guard narrowing batch over n variables.
    let preimage_rep = check_scaling_allocating(
        "preimage_guard_narrowing",
        1_024,
        3,
        |n| {
            let env = vec![
                ScalarDomain::Int(
                    IntDomain::reduce(Interval::from_i64(0, 1_000), Congruence::top(), None,)
                        .unwrap()
                );
                n
            ];
            let mut guards = Vec::with_capacity(n * 2);
            for i in 0..n {
                let v = VarId(i as u32);
                guards.push(Guard::ModEq {
                    x: v,
                    modulus: Int::from(4),
                    rem: Int::from(1),
                });
                guards.push(Guard::ScaleCmpConst {
                    coeff: Int::from(3),
                    x: v,
                    op: CmpOp::Le,
                    rhs: Int::from(600),
                });
            }
            (env, guards)
        },
        |(env, guards)| narrow_guards(env, guards).unwrap(),
    )
    .unwrap();
    assert_scaling(&preimage_rep);

    // 7. UTVPI diagonal 2x <= c tightening + O(V + E) 2-SAT half-integral rounding (S3-02/S3-15/S3-18).
    let utvpi_tight_rep = check_scaling_allocating(
        "utvpi_diagonal_tightening_2sat",
        512,
        3,
        |n| {
            let blocks = n / 4;
            let mut solver = UtvpiSolver::new(blocks * 4);
            for b in 0..blocks {
                let v0 = VarId((b * 4) as u32);
                let v1 = VarId((b * 4 + 1) as u32);
                let v2 = VarId((b * 4 + 2) as u32);
                let v3 = VarId((b * 4 + 3) as u32);
                // Multi-hop derived 2*v0 <= 5 => v0 <= 2 via v0 - v1 <= 0, v1 - v2 <= 0, v0 + v2 <= 5.
                solver
                    .add(UtvpiConstraint::diff(v0, v1, Int::zero()))
                    .unwrap();
                solver
                    .add(UtvpiConstraint::diff(v1, v2, Int::zero()))
                    .unwrap();
                solver
                    .add(UtvpiConstraint::sum(v0, v2, Int::from(5)))
                    .unwrap();
                // Tight half-integral pair v2 + v3 == 1 with v2, v3 <= 1 => 2-SAT rounds to (0, 1).
                solver.add(UtvpiConstraint::upper(v2, Int::one())).unwrap();
                solver.add(UtvpiConstraint::upper(v3, Int::one())).unwrap();
                solver
                    .add(UtvpiConstraint::sum(v2, v3, Int::one()))
                    .unwrap();
                solver
                    .add(UtvpiConstraint::neg_sum(v2, v3, Int::from(-1)))
                    .unwrap();
            }
            solver
        },
        |solver| {
            let sol = solver.solve().unwrap();
            assert!(matches!(sol, UtvpiSolution::Sat { .. }));
            sol
        },
    )
    .unwrap();
    assert_scaling(&utvpi_tight_rep);

    // 8. DiffGraph multi-cycle negative-edge SCCs via per-SCC Bellman-Ford + Johnson Dijkstra (S3-08/S3-18).
    let diff_scc_rep = check_scaling_allocating(
        "diff_graph_negative_edge_sccs",
        512,
        3,
        |n| {
            let blocks = n / 3;
            let mut g = DiffGraph::new(blocks * 3);
            g.add(DiffConstraint::lower(VarId(0), Int::zero())).unwrap();
            g.add(DiffConstraint::upper(VarId(0), Int::from(10)))
                .unwrap();
            for b in 0..blocks {
                let v0 = VarId((b * 3) as u32);
                let v1 = VarId((b * 3 + 1) as u32);
                let v2 = VarId((b * 3 + 2) as u32);
                g.add(DiffConstraint::diff(v1, v0, Int::from(-1))).unwrap();
                g.add(DiffConstraint::diff(v2, v1, Int::from(2))).unwrap();
                g.add(DiffConstraint::diff(v0, v2, Int::from(1))).unwrap();
                g.add(DiffConstraint::diff(v0, v1, Int::from(3))).unwrap();
                if b + 1 < blocks {
                    let next = VarId(((b + 1) * 3) as u32);
                    g.add(DiffConstraint::diff(next, v2, Int::from(4))).unwrap();
                }
            }
            g
        },
        |g| {
            let sol = g.solve().unwrap();
            assert!(matches!(sol, DiffSolution::Sat { .. }));
            sol
        },
    )
    .unwrap();
    assert_scaling(&diff_scc_rep);

    eprintln!(
        "ZED-DOMAINS SCALING SUMMARY:\n  scalar_product_meet_join:      work={:.2}x ({:?}) bytes={:.2}x\n  float_interval_batch_ops:      work={:.2}x ({:?}) bytes={:.2}x\n  wto_fixpoint_cfg:              work={:.2}x ({:?}) bytes={:.2}x\n  utvpi_chain_tree_solve:        work={:.2}x ({:?}) bytes={:.2}x\n  acyclic_linear_prop:           work={:.2}x ({:?}) bytes={:.2}x\n  preimage_guard_narrowing:      work={:.2}x ({:?}) bytes={:.2}x\n  utvpi_diagonal_tightening_2sat: work={:.2}x ({:?}) bytes={:.2}x\n  diff_graph_negative_edge_sccs: work={:.2}x ({:?}) bytes={:.2}x",
        scalar_rep.work_ratio,
        scalar_rep.metric,
        scalar_rep.bytes_ratio.unwrap_or(0.0),
        float_rep.work_ratio,
        float_rep.metric,
        float_rep.bytes_ratio.unwrap_or(0.0),
        wto_rep.work_ratio,
        wto_rep.metric,
        wto_rep.bytes_ratio.unwrap_or(0.0),
        utvpi_rep.work_ratio,
        utvpi_rep.metric,
        utvpi_rep.bytes_ratio.unwrap_or(0.0),
        lin_rep.work_ratio,
        lin_rep.metric,
        lin_rep.bytes_ratio.unwrap_or(0.0),
        preimage_rep.work_ratio,
        preimage_rep.metric,
        preimage_rep.bytes_ratio.unwrap_or(0.0),
        utvpi_tight_rep.work_ratio,
        utvpi_tight_rep.metric,
        utvpi_tight_rep.bytes_ratio.unwrap_or(0.0),
        diff_scc_rep.work_ratio,
        diff_scc_rep.metric,
        diff_scc_rep.bytes_ratio.unwrap_or(0.0),
    );

    assert_quadratic_negative_control();
}

fn assert_quadratic_negative_control() {
    let res = check_scaling(
        "quadratic_negative_control",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got {res:?}"
    );
}
