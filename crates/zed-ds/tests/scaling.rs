//! 1x-vs-8x scaling benchmarks for all 7 `zed-ds` core primitives and algorithms.
//!
//! All benchmarks execute sequentially in one test entrypoint so the global
//! [`CountingAllocator`] records exact heap-byte ratios with zero cross-thread noise,
//! asserting `!report.above_preferred` (`<= 9.0x`) on both `RetiredInstructions` and bytes.

use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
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
            report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{} exceeded 9.0x preferred bytes ratio: {report:?}",
            report.name
        );
    }
}

/// Builds a structured CFG of `4 * k` nodes consisting of `k` chained diamond/loop gadgets:
/// bounded loop nesting depth (1), rich joins & back-edges, `O(n)` vertices and edges.
fn build_structured_cfg(blocks: usize) -> DiGraph {
    let n = blocks * 4;
    let mut b = DiGraphBuilder::with_nodes(n).with_edge_capacity(blocks * 6);
    for g in 0..blocks {
        let base = (g * 4) as u32;
        let h = NodeId(base);
        let l = NodeId(base + 1);
        let r = NodeId(base + 2);
        let j = NodeId(base + 3);
        b.add_edge(h, l);
        b.add_edge(h, r);
        b.add_edge(l, j);
        b.add_edge(r, j);
        // Local loop back-edge inside every second gadget.
        if (g & 1) == 0 {
            b.add_edge(j, h);
        }
        if g + 1 < blocks {
            b.add_edge(j, NodeId(base + 4));
        }
    }
    b.build()
}

#[test]
fn zed_ds_scaling_suite() {
    // 1. Arena + DenseMap (O(n) work and bytes).
    let arena_rep = check_scaling(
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
            black_box(acc);
        },
    )
    .expect("arena_and_dense_map scaling");
    assert_preferred(&arena_rep, true);

    // 2. BitSet insert + word-parallel union/intersect/difference/subset/ones (O(n)).
    let bitset_rep = check_scaling(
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
            black_box((sub, sum, d.count_ones()));
        },
    )
    .expect("bitset_bulk_ops scaling");
    assert_preferred(&bitset_rep, true);

    // 3. UnionFind path-halving + union-by-rank (O(n alpha(n))).
    let uf_rep = check_scaling(
        "union_find_batch",
        8_192,
        3,
        |n| n,
        |&n| {
            let mut uf = UnionFind::with_len(n);
            for i in 0..(n as u32).saturating_sub(1) {
                if (i & 7) != 7 {
                    uf.union(i, i + 1);
                }
            }
            let mut acc = 0u64;
            for i in 0..n as u32 {
                acc = acc.wrapping_add(u64::from(uf.find(i)));
            }
            black_box(acc);
        },
    )
    .expect("union_find_batch scaling");
    assert_preferred(&uf_rep, true);

    // 4. Iterative Tarjan SCC on structured CFG (O(V + E)).
    let scc_rep = check_scaling("tarjan_scc", 1_024, 3, build_structured_cfg, |g| {
        let res = tarjan_scc(g);
        black_box(res.components.len());
    })
    .expect("tarjan_scc scaling");
    assert_preferred(&scc_rep, true);

    // 5. Iterative Bourdoncle WTO on structured CFG (O(V + E)).
    let wto_rep = check_scaling("bourdoncle_wto", 1_024, 3, build_structured_cfg, |g| {
        let wto = bourdoncle_wto(g, NodeId(0)).expect("valid entry");
        black_box(wto.len());
    })
    .expect("bourdoncle_wto scaling");
    assert_preferred(&wto_rep, true);

    // 6. Iterative Cooper-Harvey-Kennedy Dominators + O(1) queries + frontiers (O(V + E)).
    let dom_rep = check_scaling(
        "dominators_and_frontiers",
        1_024,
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
            black_box(count);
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
            black_box(work[0].0 ^ work[work.len() - 1].0);
        },
    )
    .expect("radix_sort_by_u64 scaling");
    assert_preferred(&radix_rep, true);
}
