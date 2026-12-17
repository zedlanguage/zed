//! 1x-vs-8x scaling benchmarks for all `zed-ds` core primitives and algorithms.
//!
//! All benchmarks execute sequentially in one test entrypoint so the global
//! [`CountingAllocator`] records exact heap-byte ratios with zero cross-thread noise,
//! asserting `!report.above_preferred` (`<= 9.0x`) on both `RetiredInstructions` and bytes.

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
    nlogn_ratio_limit,
};
use zed_ds::{
    Arena, BitSet, DenseMap, DiGraph, DiGraphBuilder, Dominators, NodeId, UnionFind,
    bourdoncle_wto, radix_sort_by_u64, tarjan_scc, topo_sort,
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
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work did not scale linearly: {report:?}",
        report.name
    );
    if expect_bytes {
        assert!(
            report.assert_bytes(BytesExpectation::MustAllocate).is_ok()
                && report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{} exceeded 9.0x preferred bytes ratio: {report:?}",
            report.name
        );
    } else {
        assert!(
            report.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
            "{} unexpectedly allocated heap bytes: {report:?}",
            report.name
        );
    }
}

/// Builds a structured CFG of `8 * blocks` nodes consisting of chained
/// depth-3 nested-loop + diamond-join towers (`O(n)` vertices and edges).
///
/// Each 8-node tower contains an outer loop (`0..=7`), a mid loop (`1..=6`),
/// and an inner diamond (`2 -> {3, 4} -> 5 -> 2`) chained sequentially so
/// Tarjan SCC, loop-nesting-forest WTO, and Lengauer-Tarjan dominators are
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

/// Builds the `S1-01` adversarial chain-with-joins graph (`V = 2m + 1, E = 3m`):
/// chain `0 -> 1 -> ... -> m` plus `m` join nodes `J_k` each with predecessors
/// `{0, m}`. Cooper-Harvey-Kennedy takes `Theta(m^2)` steps; Lengauer-Tarjan is
/// `O(m alpha(m))`.
fn build_chain_with_joins(m: usize) -> DiGraph {
    let mut b = DiGraphBuilder::with_nodes(2 * m + 1).with_edge_capacity(3 * m);
    for i in 0..m {
        b.add_edge(NodeId(i as u32), NodeId((i + 1) as u32));
    }
    for k in 0..m {
        let j = NodeId((m + 1 + k) as u32);
        b.add_edge(NodeId(0), j);
        b.add_edge(NodeId(m as u32), j);
    }
    b.build()
}

/// Builds the `S1-02` adversarial deeply-nested dispatcher graph (`V = n, E = 2n - 1`):
/// chain `0 -> 1 -> ... -> n-1` plus back-edges `(n-1) -> i` for all `i < n`.
/// Classical Bourdoncle WTO takes `Theta(n^2)`; loop-nesting-forest WTO is
/// `O(n alpha(n))`.
fn build_deep_dispatcher(n: usize) -> DiGraph {
    let mut b = DiGraphBuilder::with_nodes(n).with_edge_capacity(2 * n);
    for i in 0..n.saturating_sub(1) {
        b.add_edge(NodeId(i as u32), NodeId((i + 1) as u32));
    }
    let last = NodeId(n.saturating_sub(1) as u32);
    for i in 0..n {
        b.add_edge(last, NodeId(i as u32));
    }
    b.build()
}

/// Builds the `A1-03` / `C1-04` single-shared-join frontier graph (`V = 2m + 2, E = 3m + 1`):
/// chain `0 -> 1 -> ... -> m`, arms `m -> L_i -> J`, plus `0 -> J` (`idom(J) = 0`).
/// True frontier size is `2m = O(V)`; unpruned walks take `Theta(m^2)` time & memory.
fn build_single_shared_join(m: usize) -> DiGraph {
    let join = NodeId((2 * m + 1) as u32);
    let mut b = DiGraphBuilder::with_nodes(2 * m + 2).with_edge_capacity(3 * m + 1);
    for i in 0..m {
        b.add_edge(NodeId(i as u32), NodeId((i + 1) as u32));
    }
    b.add_edge(NodeId(0), join);
    for i in 0..m {
        let arm = NodeId((m + 1 + i) as u32);
        b.add_edge(NodeId(m as u32), arm);
        b.add_edge(arm, join);
    }
    b.build()
}

/// Builds a wide 4-layer DAG of `n` nodes (width `n / 4` per layer) so Kahn's
/// `topo_sort` ready min-heap genuinely holds `O(n)` vertices simultaneously (`A1-23`).
fn build_wide_layered_dag(n: usize) -> DiGraph {
    let width = (n / 4).max(1);
    let total = width * 4;
    let mut b = DiGraphBuilder::with_nodes(total).with_edge_capacity(total * 2);
    for layer in 0..3 {
        let src_base = layer * width;
        let dst_base = (layer + 1) * width;
        for i in 0..width {
            let u = NodeId((src_base + i) as u32);
            let v1 = NodeId((dst_base + ((i * 3 + 1) % width)) as u32);
            let v2 = NodeId((dst_base + ((i * 5 + 2) % width)) as u32);
            b.add_edge(u, v1);
            if v2 != v1 {
                b.add_edge(u, v2);
            }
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
            (arena, map, acc)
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
            let d_ones = d.count_ones();
            (u, d, inter, sub, sum, d_ones)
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
            (uf, acc)
        },
    )
    .expect("union_find_batch scaling");
    assert_preferred(&uf_rep, true);

    // 4. Iterative Tarjan SCC on nested-loop structured CFG (O(V + E)).
    let scc_rep = check_scaling_allocating("tarjan_scc", 512, 3, build_structured_cfg, |g| {
        let res = tarjan_scc(g);
        assert!(!res.components.is_empty());
        res
    })
    .expect("tarjan_scc scaling");
    assert_preferred(&scc_rep, true);

    // 5. Iterative Bourdoncle WTO on nested-loop structured CFG (O(V + E)).
    let wto_rep = check_scaling_allocating("bourdoncle_wto", 512, 3, build_structured_cfg, |g| {
        let wto = bourdoncle_wto(g, NodeId(0)).expect("valid entry");
        assert!(!wto.is_empty());
        wto
    })
    .expect("bourdoncle_wto scaling");
    assert_preferred(&wto_rep, true);

    // 6. Iterative Lengauer-Tarjan Dominators + O(1) queries + frontiers (O((V + E) alpha(V, E))).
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
            (dom, df, count)
        },
    )
    .expect("dominators_and_frontiers scaling");
    assert_preferred(&dom_rep, true);

    // 7. S1-01 adversarial chain-with-joins dominators (O(m alpha(m)), beats Theta(m^2) CHK).
    let dom_join_rep = check_scaling_allocating(
        "dominators_chain_with_joins",
        1_024,
        3,
        build_chain_with_joins,
        |g| {
            let dom = Dominators::compute(g, NodeId(0)).expect("valid entry");
            let mut sum = 0usize;
            for u in g.nodes() {
                if let Some(p) = dom.idom(u) {
                    sum = sum.wrapping_add(p.index());
                }
            }
            black_box((dom, sum))
        },
    )
    .expect("dominators_chain_with_joins scaling");
    assert_preferred(&dom_join_rep, true);

    // 7b. A1-03 / C1-04 single-shared-join dominance frontiers (O(m) time & heap bytes).
    let df_join_rep = check_scaling_allocating(
        "dom_frontiers_single_shared_join",
        1_024,
        3,
        |m| {
            let g = build_single_shared_join(m);
            let dom = Dominators::compute(&g, NodeId(0)).expect("valid entry");
            (g, dom)
        },
        |(g, dom)| {
            let df = dom.dom_frontiers(g);
            let total: usize = df.iter().map(Vec::len).sum();
            assert_eq!(total, g.node_count() - 2);
            black_box((df, total))
        },
    )
    .expect("dom_frontiers_single_shared_join scaling");
    assert_preferred(&df_join_rep, true);

    // 8. S1-02 adversarial deeply-nested dispatcher WTO (O(n alpha(n)), beats Theta(n^2) Bourdoncle).
    let wto_deep_rep = check_scaling_allocating(
        "wto_deep_nested_dispatcher",
        1_024,
        3,
        build_deep_dispatcher,
        |g| {
            let wto = bourdoncle_wto(g, NodeId(0)).expect("valid entry");
            let mut flat = Vec::with_capacity(g.node_count());
            for elem in &wto {
                elem.flatten_into(&mut flat);
            }
            assert_eq!(flat.len(), g.node_count());
            black_box((wto, flat))
        },
    )
    .expect("wto_deep_nested_dispatcher scaling");
    assert_preferred(&wto_deep_rep, true);

    // 9. S1-22 / A1-23 Kahn topological sort with genuine O(n)-wide ready min-heap (`O((V + E) log V)`).
    let topo_rep = check_scaling_allocating(
        "topo_sort_wide_dag",
        4_096,
        3,
        build_wide_layered_dag,
        |g| {
            let order = topo_sort(g).expect("acyclic DAG");
            assert_eq!(order.len(), g.node_count());
            black_box(order)
        },
    )
    .expect("topo_sort_wide_dag scaling");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        topo_rep.name, topo_rep.metric, topo_rep.work_ratio, topo_rep.bytes_ratio
    );
    let nlogn_cap = nlogn_ratio_limit(topo_rep.small_n, 0.05).min(HARD_LIMIT_RATIO);
    assert!(
        topo_rep.work_ratio <= nlogn_cap,
        "topo_sort_wide_dag exceeded O(n log n) limit {nlogn_cap:.2}x: {topo_rep:?}"
    );
    assert!(
        topo_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "topo_sort_wide_dag work did not scale: {topo_rep:?}"
    );
    assert!(
        topo_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_ok()
            && topo_rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "topo_sort_wide_dag exceeded 9.0x preferred bytes ratio: {topo_rep:?}"
    );

    // 10. Stable O(n) LSD radix sort on full 64-bit keys (`check_scaling_fresh`, zero in-window clone).
    let radix_rep = check_scaling_fresh(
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
        |mut work| {
            radix_sort_by_u64(&mut work, |&(k, _)| k);
            let out = work[0].0 ^ work[work.len() - 1].0;
            (work, out)
        },
    )
    .expect("radix_sort_by_u64 scaling");
    assert_preferred(&radix_rep, true);

    // 11. A1-32: `BitSet::clear()` after setting a high bit `64*m - 1` must shrink `words`
    //     so `m` repeated `clear()` calls run in `O(m)` (`~8x`) with 0 heap allocations
    //     rather than `Theta(m^2)` (`~64x`) if reverted to `words.fill(0)`.
    let clear_rep = check_scaling_fresh(
        "bitset_repeated_clear_after_high_bit",
        1_024,
        3,
        |m| {
            let mut bs = BitSet::new();
            bs.insert(64 * m - 1);
            (bs, m)
        },
        |(mut bs, m)| {
            let mut cleared = 0usize;
            for _ in 0..m {
                bs.insert(0);
                bs.clear();
                cleared += usize::from(bs.is_empty());
            }
            assert_eq!(cleared, m);
            (bs, cleared)
        },
    )
    .expect("bitset_repeated_clear_after_high_bit scaling");
    assert_preferred(&clear_rep, false);

    // 12. Negative control: deliberate O(n^2) work must be rejected by `zed-benchkit`.
    let quad_ctrl = check_scaling(
        "zed_ds_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_ctrl, Err(BenchError::WorkLimitExceeded { .. })),
        "zed-ds quadratic negative control must fail with WorkLimitExceeded, got {quad_ctrl:?}"
    );

    // 13. Negative control: ExpectZero must reject unexpected heap allocation.
    let alloc_ctrl = check_scaling(
        "zed_ds_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )
    .expect("zed_ds_expect_zero_negative_control scaling");
    assert!(
        matches!(
            alloc_ctrl.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "zed-ds ExpectZero negative control must fail closed, got {alloc_ctrl:?}"
    );
}
