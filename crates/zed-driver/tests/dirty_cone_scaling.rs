//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `R5-02b/dirty-cone` (`DirtyConeGraph`, `DirtyConeEngine`, rank-order checks).
//!
//! Enforces:
//! - `dirty_cone_localized_edit_o1_vs_graph_size`: **`O(1)` (`<= 1.5x` work)**
//!   as total graph size scales `512 -> 4,096` nodes while the active dirty cone
//!   stays constant (`k = 8` nodes), proving ZERO `O(N)` full-graph scans!
//! - `dirty_cone_early_cutoff_o1_vs_downstream_fanout`: **`O(1)` (`<= 1.5x` work)**
//!   as downstream fanout scales `128 -> 1,024` behind a depth-1 early-cutoff node!
//! - `dirty_cone_linear_propagation_128_to_1024`: `O(c log c)` (`<= 9.0x` work &
//!   bytes, `MustAllocate`, deferred cleanup outside measured closure)!
//! - `dirty_cone_version_rank_query_zero_alloc`: `O(n)` (`<= 9.0x` work,
//!   **`BytesExpectation::ExpectZero` `0 -> 0` B**)!
//! - Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`)
//!   negative controls proving every check can fail cleanly!

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_driver::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    NodeMode, check_all_ranks_consistent,
};
use zed_rt::{FactAddr, FactDomain, FactHasher, OwnedWord, RtHeap};
use zed_zir::VersionRank;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn addr_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

fn assert_o1_work(rep: &ScalingReport) -> TestResult {
    eprintln!(
        "[dirty_cone_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 1.5,
        "{} expected O(1) <= 1.5x work, got {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= 1.5,
            "{} expected O(1) <= 1.5x bytes, got {:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[dirty_cone_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_disjoint_chains(total_nodes: usize, chain_len: usize) -> Option<DirtyConeGraph> {
    let mut nodes = Vec::with_capacity(total_nodes);
    let mut edges = Vec::with_capacity(total_nodes);
    let num_chains = total_nodes / chain_len;
    for c in 0..num_chains {
        let base = c * chain_len;
        for j in 0..chain_len {
            let id = (base + j) as u32;
            nodes.push(ConeNodeSpec {
                id: ConeNodeId(id),
                fact_addr: addr_for(u64::from(id) + 1),
                rank: VersionRank::new(j as u64, c as u64),
                mode: if j + 1 == chain_len {
                    NodeMode::CalmBarrier
                } else {
                    NodeMode::Monotone
                },
                zir_value: None,
            });
            if j > 0 {
                edges.push(ConeEdgeSpec {
                    src: ConeNodeId(id - 1),
                    dst: ConeNodeId(id),
                });
            }
        }
    }
    DirtyConeGraph::new(nodes, edges).ok()
}

fn build_fanout_cutoff_graph(fanout: usize) -> Option<DirtyConeGraph> {
    let total = fanout + 2;
    let mut nodes = Vec::with_capacity(total);
    let mut edges = Vec::with_capacity(fanout + 1);
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(0),
        fact_addr: addr_for(1),
        rank: VersionRank::new(0, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(1),
        fact_addr: addr_for(2),
        rank: VersionRank::new(1, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(0),
        dst: ConeNodeId(1),
    });
    for i in 0..fanout {
        let id = (i + 2) as u32;
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(id),
            fact_addr: addr_for(u64::from(id) + 1),
            rank: VersionRank::new(2, i as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(1),
            dst: ConeNodeId(id),
        });
    }
    DirtyConeGraph::new(nodes, edges).ok()
}

fn build_fanout_with_unrelated_branch(fanout: usize) -> Option<DirtyConeGraph> {
    let total = fanout + 4;
    let mut nodes = Vec::with_capacity(total);
    let mut edges = Vec::with_capacity(fanout + 2);
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(0),
        fact_addr: addr_for(1),
        rank: VersionRank::new(0, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(1),
        fact_addr: addr_for(2),
        rank: VersionRank::new(1, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(0),
        dst: ConeNodeId(1),
    });
    for i in 0..fanout {
        let id = (i + 2) as u32;
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(id),
            fact_addr: addr_for(u64::from(id) + 1),
            rank: VersionRank::new(2, i as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(1),
            dst: ConeNodeId(id),
        });
    }
    let b_id = (fanout + 2) as u32;
    let c_id = (fanout + 3) as u32;
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(b_id),
        fact_addr: addr_for(u64::from(b_id) + 1),
        rank: VersionRank::new(0, 1),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(c_id),
        fact_addr: addr_for(u64::from(c_id) + 1),
        rank: VersionRank::new(1, 1),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(b_id),
        dst: ConeNodeId(c_id),
    });
    DirtyConeGraph::new(nodes, edges).ok()
}

fn build_fanout_with_touch_root(fanout: usize) -> Option<DirtyConeGraph> {
    let total = fanout + 3;
    let touch_id = (fanout + 2) as u32;
    let mut nodes = Vec::with_capacity(total);
    let mut edges = Vec::with_capacity(fanout * 2);
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(0),
        fact_addr: addr_for(1),
        rank: VersionRank::new(0, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(1),
        fact_addr: addr_for(2),
        rank: VersionRank::new(1, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(0),
        dst: ConeNodeId(1),
    });
    for i in 0..fanout {
        let id = (i + 2) as u32;
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(id),
            fact_addr: addr_for(u64::from(id) + 1),
            rank: VersionRank::new(2, i as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(1),
            dst: ConeNodeId(id),
        });
    }
    nodes.push(ConeNodeSpec {
        id: ConeNodeId(touch_id),
        fact_addr: addr_for(u64::from(touch_id) + 1),
        rank: VersionRank::new(0, 1),
        mode: NodeMode::Monotone,
        zir_value: None,
    });
    for i in 1..fanout {
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(touch_id),
            dst: ConeNodeId((i + 2) as u32),
        });
    }
    DirtyConeGraph::new(nodes, edges).ok()
}

fn eval_inc(
    _id: ConeNodeId,
    preds: &[OwnedWord],
    _h: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let v = preds.first().and_then(OwnedWord::as_int).unwrap_or(0);
    Ok(OwnedWord::int(v.wrapping_add(1)))
}

fn eval_clamp_fanout(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _h: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let v = preds.first().and_then(OwnedWord::as_int).unwrap_or(0);
    if id == ConeNodeId(1) {
        Ok(OwnedWord::int(v.clamp(0, 10)))
    } else {
        Ok(OwnedWord::int(v.wrapping_add(i64::from(id.0))))
    }
}

/// `k` independent components `root_i(3i) -> mid_i(3i+1, clamp) -> leaf_i(3i+2)`.
fn build_clamp_components(k: usize) -> Option<DirtyConeGraph> {
    let mut nodes = Vec::with_capacity(3 * k);
    let mut edges = Vec::with_capacity(2 * k);
    for i in 0..k {
        let base = 3 * i as u32;
        for off in 0..3u32 {
            nodes.push(ConeNodeSpec {
                id: ConeNodeId(base + off),
                fact_addr: addr_for(u64::from(base + off) + 1),
                rank: VersionRank::new(u64::from(off), i as u64),
                mode: NodeMode::Monotone,
                zir_value: None,
            });
        }
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(base),
            dst: ConeNodeId(base + 1),
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(base + 1),
            dst: ConeNodeId(base + 2),
        });
    }
    DirtyConeGraph::new(nodes, edges).ok()
}

fn eval_clamp_components(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _h: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let v = preds.first().and_then(OwnedWord::as_int).unwrap_or(0);
    if id.0 % 3 == 1 {
        Ok(OwnedWord::int(v.clamp(0, 10)))
    } else {
        Ok(OwnedWord::int(v.wrapping_add(i64::from(id.0))))
    }
}

/// `#1077` (`R5-R4-U1`): with `k` evicted leaves in `k` independent components
/// (`256 -> 2,048`), 32 waves that each restore one evicted leaf must cost O(1)
/// work and bytes without rebuilding eviction bookkeeping for the other `k - 1`.
fn restore_one_evicted_leaf_per_wave_report() -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        "dirty_cone_restore_one_evicted_leaf_per_wave_o1",
        256,
        3,
        |k| {
            let mut heap = RtHeap::new();
            let mut eng = build_clamp_components(k).map(DirtyConeEngine::new);
            if let Some(e) = eng.as_mut() {
                let all_roots = |v: i64| -> Vec<(ConeNodeId, OwnedWord)> {
                    (0..k)
                        .map(|i| (ConeNodeId(3 * i as u32), OwnedWord::int(v)))
                        .collect()
                };
                let _ = e.commit_wave(&mut heap, 1, all_roots(15), eval_clamp_components);
                let _ = e.commit_wave(&mut heap, 60, all_roots(16), eval_clamp_components);
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, k);
                // First wave after eviction pays the one-off rebuild.
                let _ = e.commit_wave(
                    &mut heap,
                    61,
                    vec![(ConeNodeId(0), OwnedWord::int(17))],
                    eval_clamp_components,
                );
            }
            (heap, eng)
        },
        |(mut heap, mut eng)| {
            let mut evaluated = 0usize;
            if let Some(e) = eng.as_mut() {
                for j in 1..=32u32 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        61 + u64::from(j),
                        vec![(ConeNodeId(3 * j), OwnedWord::int(17))],
                        eval_clamp_components,
                    ) {
                        evaluated += rep.evaluated_nodes.len();
                    }
                }
            }
            assert_eq!(
                evaluated, 64,
                "each wave evaluates mid_j and restores leaf_j"
            );
            black_box((evaluated, heap, eng))
        },
    )?;
    Ok(rep)
}

/// Graph for Case 2e: `0 -> 1(clamp) -> 2(derived m) -> leaf_i -> sink_i`,
/// plus `touch_id -> sink_i` (to touch `leaf_i` via `retain_cached_pred`
/// without touching `m`) and unrelated `u_root -> u_leaf`.
fn build_derived_fanout_prune_graph(fanout: usize) -> Option<DirtyConeGraph> {
    let total = 3 + 2 * fanout + 3;
    let touch_id = (3 + 2 * fanout) as u32;
    let u_root = touch_id + 1;
    let u_leaf = touch_id + 2;
    let mut nodes = Vec::with_capacity(total);
    let mut edges = Vec::with_capacity(3 * fanout + 3);
    for (id, ep, st) in [(0u32, 0u64, 0u64), (1, 1, 0), (2, 2, 0)] {
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(id),
            fact_addr: addr_for(u64::from(id) + 1),
            rank: VersionRank::new(ep, st),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
    }
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(0),
        dst: ConeNodeId(1),
    });
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(1),
        dst: ConeNodeId(2),
    });
    for i in 0..fanout {
        let leaf = (3 + i) as u32;
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(leaf),
            fact_addr: addr_for(u64::from(leaf) + 1),
            rank: VersionRank::new(3, i as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(2),
            dst: ConeNodeId(leaf),
        });
    }
    for i in 0..fanout {
        let leaf = (3 + i) as u32;
        let sink = (3 + fanout + i) as u32;
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(sink),
            fact_addr: addr_for(u64::from(sink) + 1),
            rank: VersionRank::new(4, i as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(leaf),
            dst: ConeNodeId(sink),
        });
    }
    for (id, ep, st) in [(touch_id, 0u64, 1u64), (u_root, 0, 2), (u_leaf, 1, 2)] {
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(id),
            fact_addr: addr_for(u64::from(id) + 1),
            rank: VersionRank::new(ep, st),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
    }
    for i in 0..fanout {
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(touch_id),
            dst: ConeNodeId((3 + fanout + i) as u32),
        });
    }
    edges.push(ConeEdgeSpec {
        src: ConeNodeId(u_root),
        dst: ConeNodeId(u_leaf),
    });
    DirtyConeGraph::new(nodes, edges).ok()
}

/// `#1077` (`R5-R4-U1`): evict derived `m` with `N -> 8N` cached successors
/// plus unrelated `u_root -> u_leaf`, restore `m` in one wave, then verify
/// subsequent early-cutoff waves through root `0` are `O(1)` (killing any
/// lazy-no-prune variant that leaves stale fan-out entries in `evicted_succs`).
fn restored_derived_fanout_pruned_report() -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        "dirty_cone_restored_derived_fanout_pruned_o1",
        256,
        3,
        |fanout| {
            let mut heap = RtHeap::new();
            let mut eng = build_derived_fanout_prune_graph(fanout).map(DirtyConeEngine::new);
            let touch_id = ConeNodeId((3 + 2 * fanout) as u32);
            let u_root = ConeNodeId((4 + 2 * fanout) as u32);
            if let Some(e) = eng.as_mut() {
                let _ = e.commit_wave(
                    &mut heap,
                    1,
                    vec![
                        (ConeNodeId(0), OwnedWord::int(15)),
                        (touch_id, OwnedWord::int(0)),
                        (u_root, OwnedWord::int(7)),
                    ],
                    eval_clamp_fanout,
                );
                // Touch 0, 1, leaf_i (via retain_cached_pred from sink_i), and sink_i at epoch 60,
                // leaving derived `m` (id 2) and unrelated `u_root -> u_leaf` at epoch 1.
                let _ = e.commit_wave(
                    &mut heap,
                    60,
                    vec![
                        (ConeNodeId(0), OwnedWord::int(16)),
                        (touch_id, OwnedWord::int(1)),
                    ],
                    eval_clamp_fanout,
                );
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, 3);
                // Restore `m`; incremental pruning must strip `0 -> 1 -> m -> leaf_i` while
                // `u_root -> u_leaf` stays evicted.
                let restored = e.commit_wave(
                    &mut heap,
                    61,
                    vec![(ConeNodeId(0), OwnedWord::int(17))],
                    eval_clamp_fanout,
                );
                assert!(restored.is_ok());
            }
            (heap, eng)
        },
        |(mut heap, mut eng)| {
            let mut cutoffs = 0usize;
            if let Some(e) = eng.as_mut() {
                for step in 62..=189u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(ConeNodeId(0), OwnedWord::int(15 + step as i64))],
                        eval_clamp_fanout,
                    ) {
                        cutoffs += rep.cutoff_nodes.len();
                    }
                }
            }
            assert_eq!(cutoffs, 128);
            black_box((cutoffs, heap, eng))
        },
    )?;
    Ok(rep)
}

#[test]
fn dirty_cone_hardware_pmu_scaling_suite() -> TestResult {
    assert!(build_disjoint_chains(512, 8).is_some());
    assert!(build_fanout_cutoff_graph(128).is_some());

    // 1. O(1) localized edit (k = 8 dirty nodes) across 8x graph size (512 -> 4,096 nodes).
    let r_local = check_scaling_fresh(
        "dirty_cone_localized_edit_o1_vs_graph_size",
        512,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let mut eng = build_disjoint_chains(n, 8).map(DirtyConeEngine::new);
            let mut init = Vec::with_capacity(n / 8);
            for c in 0..(n / 8) {
                init.push((ConeNodeId((c * 8) as u32), OwnedWord::int(c as i64)));
            }
            if let Some(e) = eng.as_mut() {
                let _ = e.commit_wave(&mut heap, 1, init, eval_inc);
            }
            (heap, eng)
        },
        |(mut heap, mut eng)| {
            let mut evals = 0usize;
            if let Some(e) = eng.as_mut() {
                for step in 2..=65u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(ConeNodeId(0), OwnedWord::int(step as i64))],
                        eval_inc,
                    ) {
                        evals += rep.evaluated_nodes.len();
                    }
                }
            }
            black_box((evals, eng, heap))
        },
    )?;
    assert_o1_work(&r_local)?;

    // 2. O(1) early cutoff at depth 1 across 8x downstream fanout (128 -> 1,024 sinks).
    let r_cutoff = check_scaling_fresh(
        "dirty_cone_early_cutoff_o1_vs_downstream_fanout",
        128,
        3,
        |fanout| {
            let mut heap = RtHeap::new();
            let mut eng = build_fanout_cutoff_graph(fanout).map(DirtyConeEngine::new);
            if let Some(e) = eng.as_mut() {
                let _ = e.commit_wave(
                    &mut heap,
                    1,
                    vec![(ConeNodeId(0), OwnedWord::int(15))],
                    eval_clamp_fanout,
                );
            }
            (heap, eng)
        },
        |(mut heap, mut eng)| {
            let mut cutoffs = 0usize;
            if let Some(e) = eng.as_mut() {
                for step in 2..=129u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(ConeNodeId(0), OwnedWord::int(15 + step as i64))],
                        eval_clamp_fanout,
                    ) {
                        cutoffs += rep.cutoff_nodes.len();
                    }
                }
            }
            black_box((cutoffs, eng, heap))
        },
    )?;
    assert_o1_work(&r_cutoff)?;

    // 2b. `#1077` (`R5-R3-U3` / `R5-R3-C2`): O(1) early cutoff across 8x downstream fan-out
    // (`256 -> 2,048` cached leaves) while unrelated entries (`b -> c`) remain evicted!
    let r_cutoff_unrelated_evict = check_scaling_fresh(
        "dirty_cone_early_cutoff_o1_with_unrelated_evicted",
        256,
        3,
        |fanout| {
            let mut heap = RtHeap::new();
            let mut eng = build_fanout_with_unrelated_branch(fanout).map(DirtyConeEngine::new);
            let b_id = ConeNodeId((fanout + 2) as u32);
            if let Some(e) = eng.as_mut() {
                let _ = e.commit_wave(
                    &mut heap,
                    1,
                    vec![
                        (ConeNodeId(0), OwnedWord::int(15)),
                        (b_id, OwnedWord::int(7)),
                    ],
                    eval_clamp_fanout,
                );
                let _ = e.commit_wave(
                    &mut heap,
                    60,
                    vec![(ConeNodeId(0), OwnedWord::int(5))],
                    eval_clamp_fanout,
                );
                let _ = e.commit_wave(
                    &mut heap,
                    61,
                    vec![(ConeNodeId(0), OwnedWord::int(15))],
                    eval_clamp_fanout,
                );
                // Evict `b` and `c` (last touched at epoch 1) while `0 -> 1 -> fanout` stay cached.
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, 2);
            }
            (heap, eng)
        },
        |(mut heap, mut eng)| {
            let mut cutoffs = 0usize;
            if let Some(e) = eng.as_mut() {
                for step in 62..=189u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(ConeNodeId(0), OwnedWord::int(15 + step as i64))],
                        eval_clamp_fanout,
                    ) {
                        cutoffs += rep.cutoff_nodes.len();
                    }
                }
            }
            black_box((cutoffs, eng, heap))
        },
    )?;
    assert_o1_work(&r_cutoff_unrelated_evict)?;

    // 2c. `#1077` (`R5-R3-U3`): O(1) early cutoff across 8x downstream fan-out (`128 -> 1,024`)
    // when 1 leaf (`leaf_0`) among `N` cached leaves under `1(clamp)` is actively evicted!
    let r_cutoff_one_evicted_leaf = check_scaling_fresh(
        "dirty_cone_early_cutoff_o1_with_one_evicted_leaf",
        128,
        3,
        |fanout| {
            let mut instances = Vec::with_capacity(16);
            let touch_id = ConeNodeId((fanout + 2) as u32);
            for _ in 0..16 {
                let mut heap = RtHeap::new();
                let mut eng = build_fanout_with_touch_root(fanout).map(DirtyConeEngine::new);
                if let Some(e) = eng.as_mut() {
                    let _ = e.commit_wave(
                        &mut heap,
                        1,
                        vec![
                            (ConeNodeId(0), OwnedWord::int(15)),
                            (touch_id, OwnedWord::int(0)),
                        ],
                        eval_clamp_fanout,
                    );
                    let _ = e.commit_wave(
                        &mut heap,
                        60,
                        vec![
                            (ConeNodeId(0), OwnedWord::int(16)),
                            (touch_id, OwnedWord::int(1)),
                        ],
                        eval_clamp_fanout,
                    );
                    // Only `leaf_0` (`id = 2`) stayed at epoch 1 -> evicts exactly 1 leaf!
                    let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                    assert_eq!(evicted, 1);
                }
                instances.push((heap, eng));
            }
            instances
        },
        |mut instances| {
            let mut restored = 0usize;
            for (heap, eng) in &mut instances {
                if let Some(e) = eng.as_mut()
                    && let Ok(rep) = e.commit_wave(
                        heap,
                        61,
                        vec![(ConeNodeId(0), OwnedWord::int(17))],
                        eval_clamp_fanout,
                    )
                {
                    restored += rep.evaluated_nodes.len();
                }
            }
            black_box((restored, instances))
        },
    )?;
    assert_o1_work(&r_cutoff_one_evicted_leaf)?;

    // 2d. `#1077` (`R5-R4-U1`): O(1) per-wave restore of one evicted leaf while
    // `k - 1` unrelated entries (`256 -> 2,048`) stay evicted.
    assert_o1_work(&restore_one_evicted_leaf_per_wave_report()?)?;

    // 2e. `#1077` (`R5-R4-U1`): O(1) early cutoff after restoring an evicted derived
    // node with `N -> 8N` cached successors while an unrelated branch stays evicted.
    assert_o1_work(&restored_derived_fanout_pruned_report()?)?;

    // 3. O(c log c) linear propagation across 128 -> 1,024 active nodes (MustAllocate).
    let r_prop = check_scaling_fresh(
        "dirty_cone_linear_propagation_128_to_1024",
        128,
        3,
        |n| {
            let heap = RtHeap::new();
            let eng = build_disjoint_chains(n, 8).map(DirtyConeEngine::new);
            let mut deltas = Vec::with_capacity(n / 8);
            for c in 0..(n / 8) {
                deltas.push((ConeNodeId((c * 8) as u32), OwnedWord::int(c as i64)));
            }
            (heap, eng, deltas)
        },
        |(mut heap, mut eng, deltas)| {
            let evals = eng
                .as_mut()
                .and_then(|e| e.commit_wave(&mut heap, 1, deltas, eval_inc).ok())
                .map_or(0, |r| r.evaluated_nodes.len());
            black_box((evals, eng, heap))
        },
    )?;
    assert_linear(
        &r_prop,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Zero-allocation VersionRank consistency query across 1,024 -> 8,192 edges (ExpectZero).
    let r_rank = check_scaling(
        "dirty_cone_version_rank_query_zero_alloc",
        1_024,
        3,
        |n| {
            let mut nodes = Vec::with_capacity(n + 1);
            let mut edges = Vec::with_capacity(n);
            for i in 0..=n {
                nodes.push(ConeNodeSpec {
                    id: ConeNodeId(i as u32),
                    fact_addr: addr_for(i as u64 + 1),
                    rank: VersionRank::new(0, i as u64),
                    mode: NodeMode::Monotone,
                    zir_value: None,
                });
                if i > 0 {
                    edges.push(ConeEdgeSpec {
                        src: ConeNodeId((i - 1) as u32),
                        dst: ConeNodeId(i as u32),
                    });
                }
            }
            let graph = DirtyConeGraph::new(nodes.clone(), edges.clone()).ok();
            (nodes, edges, graph)
        },
        |(nodes, edges, graph)| {
            let mut ok_count = 0u64;
            if let Some(g) = graph {
                for _ in 0..16 {
                    if g.verify_all_edge_ranks() && check_all_ranks_consistent(nodes, edges) {
                        ok_count += 1;
                    }
                }
            }
            black_box(ok_count)
        },
    )?;
    assert_linear(
        &r_rank,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Negative controls: prove quadratic work and unexpected heap allocation are rejected.
    let neg_quad = check_scaling(
        "dirty_cone_negative_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x3c3c);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "dirty_cone_negative_control_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    let alloc_err = neg_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must fail with UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
