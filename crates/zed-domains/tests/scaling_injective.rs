//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for the 9-entry injectivity
//! witness catalog (`zed_domains::injective`, `R3-02a`), verifying `<= 9.0x` on
//! BOTH `RetiredInstructions` and `CountingAllocator` heap bytes.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_domains::{
    CatalogEntry, Congruence, InjectivityOutcome, IntDomain, Interval, KeyDomain, KeyExpr,
    PieceBranch, check_injective,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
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
fn injective_catalog_o_n_log_n_scaling_suite() {
    // 1. Entry 8 sparse affine rank: half Kahn-peeled triangular chain + half
    //    disconnected 2-variable Hadamard shear cycles (256 -> 2048 coords).
    let affine_rep = check_scaling(
        "injective_entry8_sparse_affine_rank",
        256,
        3,
        |d| {
            let half = d / 2;
            let mut rows = Vec::with_capacity(d);
            // Triangular peeled block: k0, k0 + k1, k1 + k2, ...
            rows.push(KeyExpr::Coord(0));
            for i in 1..half {
                rows.push(KeyExpr::IntLinear {
                    terms: vec![((i - 1) as u32, Int::one()), (i as u32, Int::one())],
                    offset: Int::zero(),
                });
            }
            // Disconnected 2-var Hadamard shear pairs: (x + y, x - y).
            let mut c = half;
            while c + 1 < d {
                rows.push(KeyExpr::IntLinear {
                    terms: vec![(c as u32, Int::one()), ((c + 1) as u32, Int::one())],
                    offset: Int::zero(),
                });
                rows.push(KeyExpr::IntLinear {
                    terms: vec![(c as u32, Int::one()), ((c + 1) as u32, Int::from(-1))],
                    offset: Int::zero(),
                });
                c += 2;
            }
            let doms = vec![KeyDomain::Int(IntDomain::top()); d];
            (KeyExpr::Tuple(rows), doms)
        },
        |(expr, doms)| {
            let out = check_injective(expr, doms);
            assert!(matches!(
                out,
                InjectivityOutcome::Proven(ref w) if w.entry == CatalogEntry::FullColumnRankAffine
            ));
            black_box(out)
        },
    )
    .unwrap();
    assert_scaling(&affine_rep);

    // 2. Entry 5 piecewise disjoint intervals + parity-interleaved images (512 -> 4096 branches).
    let piecewise_rep = check_scaling(
        "injective_entry5_piecewise_monotone",
        512,
        3,
        |m| {
            let mut branches = Vec::with_capacity(m);
            for i in 0..m {
                let lo = (i as i64) * 10;
                let hi = lo + 9;
                let pair_block = (i / 2) as i64 * 40;
                let parity = (i % 2) as i64;
                // Even/odd pairs share overlapping output interval [pair_block..pair_block+20]
                // with disjoint residues (2Z+0 vs 2Z+1).
                let offset = pair_block + parity - 2 * lo;
                branches.push(PieceBranch {
                    domain: Interval::from_i64(lo, hi),
                    expr: KeyExpr::IntLinear {
                        terms: vec![(0, Int::from(2))],
                        offset: Int::from(offset),
                    },
                });
            }
            let expr = KeyExpr::Piecewise { coord: 0, branches };
            let covered = IntDomain::reduce(
                Interval::from_i64(0, (m as i64) * 10 - 1),
                Congruence::top(),
                None,
            )
            .unwrap();
            let doms = vec![KeyDomain::Int(covered)];
            (expr, doms)
        },
        |(expr, doms)| {
            let out = check_injective(expr, doms);
            assert!(matches!(
                out,
                InjectivityOutcome::Proven(ref w) if w.entry == CatalogEntry::StrictMonotone
            ));
            black_box(out)
        },
    )
    .unwrap();
    assert_scaling(&piecewise_rep);

    // 3. Entry 2 & 3 large d-tuple permutation + d-way componentwise product (256 -> 2048).
    let tuple_rep = check_scaling(
        "injective_entry2_entry3_large_tuples",
        256,
        3,
        |d| {
            let perm = KeyExpr::Tuple((0..d).rev().map(|i| KeyExpr::Coord(i as u32)).collect());
            let prod = KeyExpr::Tuple(
                (0..d)
                    .map(|i| KeyExpr::IntLinear {
                        terms: vec![(i as u32, Int::from(2))],
                        offset: Int::from(i as i64),
                    })
                    .collect(),
            );
            let doms = vec![KeyDomain::Int(IntDomain::top()); d];
            (perm, prod, doms)
        },
        |(perm, prod, doms)| {
            let o1 = check_injective(perm, doms);
            let o2 = check_injective(prod, doms);
            assert!(matches!(
                o1,
                InjectivityOutcome::Proven(ref w) if w.entry == CatalogEntry::TuplePermute
            ));
            assert!(matches!(
                o2,
                InjectivityOutcome::Proven(ref w) if w.entry == CatalogEntry::ComponentProduct
            ));
            black_box((o1, o2))
        },
    )
    .unwrap();
    assert_scaling(&tuple_rep);

    // 4. A3-30: Entry 7 Euclidean unpack indexing with n disjoint Div/Mod operands sharing divisor 2.
    let unpack_rep = check_scaling(
        "injective_entry7_unpack_shared_divisor_index",
        256,
        3,
        |n| {
            let mut elems = Vec::with_capacity(2 * n + 2);
            for i in 0..n {
                elems.push(KeyExpr::Div {
                    inner: Box::new(KeyExpr::IntLinear {
                        terms: vec![(0, Int::from(2))],
                        offset: Int::from(i as i64 * 2),
                    }),
                    divisor: Int::from(2),
                });
                elems.push(KeyExpr::Mod {
                    inner: Box::new(KeyExpr::IntLinear {
                        terms: vec![(0, Int::from(2))],
                        offset: Int::from(i as i64 * 2 + 1),
                    }),
                    modulus: Int::from(2),
                });
            }
            elems.push(KeyExpr::Div {
                inner: Box::new(KeyExpr::Coord(0)),
                divisor: Int::from(2),
            });
            elems.push(KeyExpr::Mod {
                inner: Box::new(KeyExpr::Coord(0)),
                modulus: Int::from(2),
            });
            let expr = KeyExpr::Tuple(elems);
            let doms = vec![KeyDomain::Int(IntDomain::top())];
            (expr, doms)
        },
        |(expr, doms)| {
            let out = check_injective(expr, doms);
            assert!(matches!(
                out,
                InjectivityOutcome::Proven(ref w) if w.entry == CatalogEntry::WideningResidue
            ));
            black_box(out)
        },
    )
    .unwrap();
    assert_scaling(&unpack_rep);

    // 5. Collision synthesis over growing d-coordinate tuples (component mod collision +
    //    dropped-coordinate collision), verifying O(d) counterexample synthesis & verification.
    let col_rep = check_scaling(
        "injective_collision_synthesis_d_coords",
        256,
        3,
        |d| {
            let mut mod_elems = Vec::with_capacity(d);
            for i in 0..(d - 1) {
                mod_elems.push(KeyExpr::IntLinear {
                    terms: vec![(i as u32, Int::from(2))],
                    offset: Int::zero(),
                });
            }
            mod_elems.push(KeyExpr::Mod {
                inner: Box::new(KeyExpr::Coord((d - 1) as u32)),
                modulus: Int::from(2),
            });
            let mut drop_elems = Vec::with_capacity(d);
            for i in 0..(d - 1) {
                drop_elems.push(KeyExpr::Coord(i as u32));
            }
            drop_elems.push(KeyExpr::ConstInt(Int::zero()));
            let bounded =
                IntDomain::reduce(Interval::from_i64(0, 100), Congruence::top(), None).unwrap();
            let doms = vec![KeyDomain::Int(bounded); d];
            (KeyExpr::Tuple(mod_elems), KeyExpr::Tuple(drop_elems), doms)
        },
        |(mod_expr, drop_expr, doms)| {
            let c1 = check_injective(mod_expr, doms);
            let c2 = check_injective(drop_expr, doms);
            assert!(matches!(
                c1,
                InjectivityOutcome::Collision(ref col) if col.first_key != col.second_key
            ));
            assert!(matches!(
                c2,
                InjectivityOutcome::Collision(ref col) if col.first_key != col.second_key
            ));
            black_box((c1, c2))
        },
    )
    .unwrap();
    assert_scaling(&col_rep);
    assert_quadratic_negative_control();
}

fn assert_quadratic_negative_control() {
    let res = check_scaling(
        "injective_quadratic_negative_control",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_add(b));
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
