//! Core-0 Hardware-PMU scaling & zero-alloc hot-path audit for `zed-ds`.

use std::fmt::Debug;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Dominators, NodeId, UnionFind};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const RUNS: usize = 5;

#[expect(clippy::panic, reason = "integration test assertion helper")]
fn must<T, E: Debug>(res: Result<T, E>, ctx: &str) -> T {
    match res {
        Ok(v) => v,
        Err(e) => panic!("{ctx}: {e:?}"),
    }
}

fn report_and_assert(r: &ScalingReport, expect_bytes: BytesExpectation) {
    println!(
        "PMU_METRIC {} | metric={:?} | work_1x={} | work_8x={} | work_ratio={:.2}x | bytes_1x={} | bytes_8x={} | bytes_ratio={:?}",
        r.name,
        r.metric,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
    assert!(
        !r.above_preferred && r.work_ratio <= PREFERRED_RATIO,
        "{}: {r:?}",
        r.name
    );
    assert!(
        r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{}: {r:?}",
        r.name
    );
    assert!(r.assert_bytes(expect_bytes).is_ok(), "{}: {r:?}", r.name);
    if matches!(expect_bytes, BytesExpectation::MustAllocate) {
        assert!(
            r.bytes_ratio.is_some_and(|x| x <= PREFERRED_RATIO),
            "{}: {r:?}",
            r.name
        );
    }
}

#[test]
fn zed_ds_hot_path_pmu_scaling_and_negative_controls() {
    let bitset_report = must(
        check_scaling_fresh(
            "bitset_intersect_subset_union",
            8_192,
            RUNS,
            |bits| {
                let mut a = BitSet::with_capacity(bits);
                let mut b = BitSet::with_capacity(bits);
                for i in (0..bits).step_by(3) {
                    a.insert(i);
                }
                for i in (0..bits).step_by(2) {
                    b.insert(i);
                }
                (a.clone(), a, b)
            },
            |(mut work, orig, other)| {
                let mut acc = 0usize;
                for _ in 0..8 {
                    let sub = work.is_subset(&other);
                    work.intersect_with(&other);
                    acc += work.count_ones() + usize::from(sub);
                    work.union_with(&orig);
                }
                black_box((acc, work.count_ones()))
            },
        ),
        "bitset_intersect_subset_union",
    );
    report_and_assert(&bitset_report, BytesExpectation::ExpectZero);

    let dom_report = must(
        check_scaling_allocating(
            "domtree_compute_and_query",
            256,
            RUNS,
            |blocks| {
                let n = blocks * 4;
                let mut g = DiGraphBuilder::with_nodes(n).with_edge_capacity(blocks * 6);
                for k in 0..blocks {
                    let base = (k * 4) as u32;
                    g.add_edge(NodeId(base), NodeId(base + 1));
                    g.add_edge(NodeId(base), NodeId(base + 2));
                    g.add_edge(NodeId(base + 1), NodeId(base + 3));
                    g.add_edge(NodeId(base + 2), NodeId(base + 3));
                    if k + 1 < blocks {
                        g.add_edge(NodeId(base + 3), NodeId(base + 4));
                    }
                }
                g.build()
            },
            |g| {
                let dom = must(Dominators::compute(g, NodeId(0)), "dom");
                let mut dm: DenseMap<NodeId, u32> = DenseMap::with_capacity(g.node_count());
                let mut hits = 0usize;
                for u in g.nodes() {
                    if dom.dominates(NodeId(0), u) {
                        dm.insert(u, u.0);
                        hits += 1;
                    }
                }
                black_box((hits, dm.len()))
            },
        ),
        "domtree_compute_and_query",
    );
    report_and_assert(&dom_report, BytesExpectation::MustAllocate);

    let uf_report = must(
        check_scaling_fresh(
            "union_find_queries",
            2_048,
            RUNS,
            |n| {
                let mut uf = UnionFind::with_len(n);
                for i in (0..(n as u32 - 1)).step_by(2) {
                    uf.union(i, i + 1);
                }
                (n as u32, uf)
            },
            |(n, mut uf)| {
                let mut acc = 0u32;
                for i in 0..n {
                    acc = acc.wrapping_add(uf.find(i));
                }
                black_box(acc)
            },
        ),
        "union_find_queries",
    );
    report_and_assert(&uf_report, BytesExpectation::ExpectZero);

    // BitSet intersect truncation + is_subset edge cases.
    let mut long_bs = BitSet::with_capacity(256);
    long_bs.insert(5);
    long_bs.insert(200);
    let mut short_bs = BitSet::with_capacity(64);
    short_bs.insert(5);
    assert!(!long_bs.is_subset(&short_bs));
    assert!(long_bs.intersect_with(&short_bs));
    assert!(long_bs.is_subset(&short_bs));
    assert!(long_bs.contains(5) && !long_bs.contains(200));

    // All 3 fail-closed negative controls.
    let quad = check_scaling(
        "ds_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO
    ));

    let alloc_rep = must(
        check_scaling(
            "ds_neg_ctrl_unexpected_alloc",
            128,
            3,
            |n| n,
            |&n| black_box((0..(n as u64)).collect::<Vec<u64>>()),
        ),
        "allocating linear closure",
    );
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = must(
        check_scaling(
            "ds_neg_ctrl_missing_alloc",
            512,
            3,
            |n| n,
            |&n| {
                let mut s = 0u64;
                for i in 0..(n as u64) {
                    s = s.wrapping_add(i);
                }
                black_box(s)
            },
        ),
        "zero-alloc linear closure",
    );
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
}
