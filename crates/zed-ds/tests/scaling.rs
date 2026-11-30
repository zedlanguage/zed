//! 1x-vs-8x scaling benchmarks for all 7 `zed-ds` core primitives and algorithms.
//!
//! All benchmarks execute sequentially in one test entrypoint so the global
//! [`CountingAllocator`] records exact heap-byte ratios with zero cross-thread noise,
//! asserting `!report.above_preferred` (`<= 9.0x`) on both `RetiredInstructions` and bytes.

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating,
};
use zed_ds::{
    Arena, BitSet, DenseMap, DiGraph, DiGraphBuilder, Dominators, NodeId, UnionFind,
    bourdoncle_wto, radix_sort_by_u64, tarjan_scc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_preferred(report: &ScalingReport, expect_bytes: bool) {
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        report.name, report.metric, report.work_ratio, report.bytes_ratio
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} exceeded 9.0x preferred work ratio: {report:?}",
        report.name
    );
    if expect_bytes {
        assert!(
            report.assert_bytes(BytesExpectation::MustAllocate).is_ok()
                && report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{} exceeded 9.0x preferred bytes ratio: {report:?}",
            report.name
        );
    }
}

/// Builds a structured CFG of `8 * blocks` nodes consisting of chained
/// depth-3 nested-loop + diamond-join towers (`O(n)` vertices and edges).
///
/// Each 8-node tower contains an outer loop (`0..=7`), a mid loop (`1..=6`),
/// and an inner diamond (`2 -> {3, 4} -> 5 -> 2`) chained sequentially so
/// Tarjan SCC, Bourdoncle WTO, and Cooper-Harvey-Kennedy dominators are
/// exercised on genuine multi-level nested loop hierarchies rather than flat
/// depth-1 gadgets.
fn build_structured_cfg(blocks: usize) -> DiGraph {
    let n = blocks * 8;
    let mut b = DiGraphBuilder::with_nodes(n).with_edge_capacity(blocks * 12);
    for g in 0..blocks {
        let base = (g * 8) as u32;
        let outer_h = NodeId(base);
        let mid_h = NodeId(base + 1);
        let inner_h = NodeId(base + 2);
        let left = NodeId(base + 3);
        let right = NodeId(base + 4);
        let inner_j = NodeId(base + 5);
        let mid_exit = NodeId(base + 6);
        let outer_exit = NodeId(base + 7);

        b.add_edge(outer_h, mid_h);
        b.add_edge(mid_h, inner_h);
        b.add_edge(inner_h, left);
        b.add_edge(inner_h, right);
        b.add_edge(left, inner_j);
        b.add_edge(right, inner_j);
        // Inner loop back-edge + exit to mid level.
        b.add_edge(inner_j, inner_h);
        b.add_edge(inner_j, mid_exit);
        // Mid loop back-edge + exit to outer level.
        b.add_edge(mid_exit, mid_h);
        b.add_edge(mid_exit, outer_exit);
        // Outer loop back-edge on every second tower.
        if (g & 1) == 0 {
            b.add_edge(outer_exit, outer_h);
        }
        if g + 1 < blocks {
            b.add_edge(outer_exit, NodeId(base + 8));
        }
    }
    b.build()
}

#[test]
fn zed_ds_scaling_suite() {
    // 1. Arena + DenseMap (O(n) work and bytes).
    let arena_rep = check_scaling_allocating(
        "arena_and_dense_map",
        4_096,
        3,
        |n| n,
        |&n| {
            let mut arena: Arena<NodeId, u64> = Arena::with_capacity(n);
            let mut map: DenseMap<NodeId, u64> = DenseMap::with_capacity(n);
            for i in 0..n as u64 {
                let id = arena.push(i.wrapping_mul(31));
                map.insert(id, i.wrapping_add(7));
            }
            let mut acc = 0u64;
            for (id, &v) in arena.iter_enumerated() {
                acc = acc.wrapping_add(v ^ map.get(id).copied().unwrap_or(0));
            }
            acc
        },
    )
    .expect("arena_and_dense_map scaling");
    assert_preferred(&arena_rep, true);

    // 2. BitSet insert + word-parallel union/intersect/difference/subset/ones (O(n)).
    let bitset_rep = check_scaling_allocating(
        "bitset_bulk_ops",
        8_192,
        3,
        |n| {
            let mut a = BitSet::with_capacity(n);
            let mut b = BitSet::with_capacity(n);
            for i in (0..n).step_by(3) {
                a.insert(i);
            }
            for i in (0..n).step_by(5) {
                b.insert(i);
            }
            (a, b)
        },
        |(a, b)| {
            let mut u = a.clone();
            u.union_with(b);
            let mut d = u.clone();
            d.difference_with(b);
            let mut inter = a.clone();
            inter.intersect_with(b);
            let sub = inter.is_subset(&u);
            let sum: usize = inter.ones().sum();
            (sub, sum, d.count_ones())
        },
    )
    .expect("bitset_bulk_ops scaling");
    assert_preferred(&bitset_rep, true);

    // 3. UnionFind path-halving + union-by-rank (O(n alpha(n))) with genuine O(n) component growth.
    //    Merges forward chain [0..half) and reverse chain [half..n) into a single O(n) component,
    //    then runs adversarial alternating endpoint finds and full sweep.
    let uf_rep = check_scaling_allocating(
        "union_find_batch",
        8_192,
        3,
        |n| n,
        |&n| {
            let mut uf = UnionFind::with_len(n);
            let half = (n / 2) as u32;
            let last = (n as u32).saturating_sub(1);
            for i in 0..half.saturating_sub(1) {
                uf.union(i, i + 1);
            }
            for i in (half..last).rev() {
                uf.union(i + 1, i);
            }
            uf.union(0, last);
            let root = uf.find(0);
            let mut acc = 0u64;
            for i in 0..n as u32 {
                let probe = if (i & 1) == 0 { i } else { last - i };
                let r = uf.find(probe);
                assert_eq!(r, root);
                acc = acc.wrapping_add(u64::from(r));
            }
            acc
        },
    )
    .expect("union_find_batch scaling");
    assert_preferred(&uf_rep, true);

    // 4. Iterative Tarjan SCC on nested-loop structured CFG (O(V + E)).
    let scc_rep = check_scaling_allocating("tarjan_scc", 512, 3, build_structured_cfg, |g| {
        let res = tarjan_scc(g);
        res.components.len()
    })
    .expect("tarjan_scc scaling");
    assert_preferred(&scc_rep, true);

    // 5. Iterative Bourdoncle WTO on nested-loop structured CFG (O(V + E)).
    let wto_rep = check_scaling_allocating("bourdoncle_wto", 512, 3, build_structured_cfg, |g| {
        let wto = bourdoncle_wto(g, NodeId(0)).expect("valid entry");
        wto.len()
    })
    .expect("bourdoncle_wto scaling");
    assert_preferred(&wto_rep, true);

    // 6. Iterative Cooper-Harvey-Kennedy Dominators + O(1) queries + frontiers (O(V + E)).
    let dom_rep = check_scaling_allocating(
        "dominators_and_frontiers",
        512,
        3,
        build_structured_cfg,
        |g| {
            let dom = Dominators::compute(g, NodeId(0)).expect("valid entry");
            let df = dom.dom_frontiers(g);
            let mut count = 0usize;
            for u in g.nodes() {
                if dom.dominates(NodeId(0), u) {
                    count += 1;
                }
                count += df[u.index()].len();
            }
            count
        },
    )
    .expect("dominators_and_frontiers scaling");
    assert_preferred(&dom_rep, true);

    // 7. Stable O(n) LSD radix sort on full 64-bit keys.
    let radix_rep = check_scaling(
        "radix_sort_by_u64",
        4_096,
        3,
        |n| {
            let mut state = 0x9E37_79B9_7F4A_7C15u64;
            (0..n as u32)
                .map(|i| {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (state, i)
                })
                .collect::<Vec<_>>()
        },
        |input| {
            let mut work = input.clone();
            radix_sort_by_u64(&mut work, |&(k, _)| k);
            black_box(work[0].0 ^ work[work.len() - 1].0)
        },
    )
    .expect("radix_sort_by_u64 scaling");
    assert_preferred(&radix_rep, true);
}
