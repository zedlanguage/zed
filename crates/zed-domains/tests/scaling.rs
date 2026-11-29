//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-domains` using
//! `zed_benchkit` (verifying `<= 9.0x` on BOTH `RetiredInstructions` and
//! `CountingAllocator` heap bytes across all 6 core domain workloads).

use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_ds::{DiGraphBuilder, NodeId};
use zed_num::{CanonF16, CanonF64, Int, Rat};

use zed_domains::{
    AcyclicLinearSolver, CmpOp, Congruence, FloatInterval16, FloatInterval64, Guard, IntDomain,
    Interval, LinearConstraint, LinearTerm, ScalarDomain, UtvpiConstraint, UtvpiSolver, VarId,
    WtoConfig, narrow_guards, solve_wto,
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
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some(),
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
    let scalar_rep = check_scaling(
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
            black_box(out);
        },
    )
    .unwrap();
    assert_scaling(&scalar_rep);

    // 2. FloatInterval batch ops (f64 + f16).
    let float_rep = check_scaling(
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
            black_box(out);
        },
    )
    .unwrap();
    assert_scaling(&float_rep);

    // 3. Bourdoncle WTO fixpoint over DAG + loop CFG (n/4 sequential loops of 4 nodes).
    let wto_rep = check_scaling(
        "wto_fixpoint_cfg",
        512,
        3,
        |n| {
            let loops = n / 4;
            let nodes = loops * 4 + 1;
            let mut b = DiGraphBuilder::with_nodes(nodes);
            for k in 0..loops {
                let base = (k * 4) as u32;
                b.add_edge(NodeId(base), NodeId(base + 1));
                b.add_edge(NodeId(base + 1), NodeId(base + 2));
                b.add_edge(NodeId(base + 2), NodeId(base + 1));
                b.add_edge(NodeId(base + 1), NodeId(base + 3));
                b.add_edge(NodeId(base + 3), NodeId(base + 4));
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
                    match node.0 % 4 {
                        2 => acc
                            .meet(&Interval::at_most(Int::from(9)))
                            .add(&Interval::singleton(Int::one())),
                        3 => acc.meet(&Interval::at_least(Int::from(10))),
                        0 => Interval::singleton(Int::zero()),
                        _ => acc,
                    }
                },
            )
            .unwrap();
            black_box(rep);
        },
    )
    .unwrap();
    assert_scaling(&wto_rep);

    // 4. UTVPI chain + binary tree solve over n variables.
    let utvpi_rep = check_scaling(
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
            for i in 1..n {
                let parent = VarId(((i - 1) / 2) as u32);
                let cur = VarId(i as u32);
                solver
                    .add(UtvpiConstraint::diff(cur, parent, Int::from(3)))
                    .unwrap();
                solver
                    .add(UtvpiConstraint::sum(cur, parent, Int::from(1000)))
                    .unwrap();
            }
            solver
        },
        |solver| {
            let sol = solver.solve().unwrap();
            black_box(sol);
        },
    )
    .unwrap();
    assert_scaling(&utvpi_rep);

    // 5. Acyclic linear equality + inequality propagation over n variables.
    let lin_rep = check_scaling(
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
        |solver| {
            let sol = solver.solve().unwrap();
            black_box(sol);
        },
    )
    .unwrap();
    assert_scaling(&lin_rep);

    // 6. Preimage guard narrowing batch over n variables.
    let preimage_rep = check_scaling(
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
        |(env, guards)| {
            let res = narrow_guards(env, guards).unwrap();
            black_box(res);
        },
    )
    .unwrap();
    assert_scaling(&preimage_rep);

    eprintln!(
        "ZED-DOMAINS SCALING SUMMARY:\n  scalar_product_meet_join: work={:.2}x ({:?}) bytes={:.2}x\n  float_interval_batch_ops: work={:.2}x ({:?}) bytes={:.2}x\n  wto_fixpoint_cfg:         work={:.2}x ({:?}) bytes={:.2}x\n  utvpi_chain_tree_solve:   work={:.2}x ({:?}) bytes={:.2}x\n  acyclic_linear_prop:      work={:.2}x ({:?}) bytes={:.2}x\n  preimage_guard_narrowing: work={:.2}x ({:?}) bytes={:.2}x",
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
    );
}
