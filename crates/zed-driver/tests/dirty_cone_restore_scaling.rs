//! Hardware-PMU `1x -> 8x` scaling checks (`#1077`) for the restore and
//! early-cutoff paths of `DirtyConeEngine`, complementing `dirty_cone_scaling.rs`:
//!
//! - `2f` `dirty_cone_restore_evicted_fanin_one_wave_linear`: one wave restores
//!   `D` evicted derived predecessors of one cached node (`<= 9.0x` work and
//!   bytes, `MustAllocate`). Kills reverting `O(1)` `evicted_derived_preds`
//!   seed tracking (quadratic predecessor scan).
//! - `2g` `dirty_cone_restore_one_of_evicted_fanin_per_wave_o1`: 32 waves each
//!   restore one of `D` evicted derived predecessors of a cached node after
//!   `D / 2` were restored in setup (`<= 1.5x`, `MustAllocate`).
//! - `2h` `dirty_cone_cutoff_after_hub_leaves_restored_o1`: early-cutoff waves
//!   through a hub whose `H` evicted leaves were restored while one cached
//!   successor stays in the ancestor set (`<= 1.5x`, `MustAllocate`). Kills
//!   removing `evicted_succs` compaction.
//! - `2i` `dirty_cone_cutoff_skips_stale_high_indeg_entry_o1`: early-cutoff
//!   waves through a hub retaining one uncompacted restored `N`-predecessor
//!   entry beside one live sibling (`<= 1.5x`, `MustAllocate`).
//! - `2j` `dirty_cone_cutoff_skips_live_ancestor_high_indeg_o1`: early-cutoff
//!   waves through a hub into a live `N`-predecessor ancestor node with zero
//!   evicted derived predecessors (`<= 1.5x`, `MustAllocate`).
//! - Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`)
//!   negative controls proving every check can fail cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    NodeMode,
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

struct G {
    nodes: Vec<ConeNodeSpec>,
    edges: Vec<ConeEdgeSpec>,
}

impl G {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    fn node(&mut self, id: usize, epoch: u64, step: usize) {
        assert_eq!(self.nodes.len(), id, "nodes must be added in id order");
        self.nodes.push(ConeNodeSpec {
            id: ConeNodeId(id as u32),
            fact_addr: addr_for(id as u64 + 1),
            rank: VersionRank::new(epoch, step as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
    }

    fn edge(&mut self, src: usize, dst: usize) {
        self.edges.push(ConeEdgeSpec {
            src: ConeNodeId(src as u32),
            dst: ConeNodeId(dst as u32),
        });
    }

    fn build(self) -> Option<DirtyConeEngine> {
        DirtyConeGraph::new(self.nodes, self.edges)
            .ok()
            .map(DirtyConeEngine::new)
    }
}

fn built<T>(state: Option<T>) -> Option<T> {
    assert!(state.is_some(), "benchmark graph invalid");
    state
}

fn id(i: usize) -> ConeNodeId {
    ConeNodeId(i as u32)
}

fn eval_sum(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _h: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let sum = preds
        .iter()
        .filter_map(OwnedWord::as_int)
        .fold(0i64, i64::wrapping_add);
    Ok(OwnedWord::int(sum.wrapping_add(i64::from(id.0))))
}

fn eval_hub_clamp(
    id: ConeNodeId,
    preds: &[OwnedWord],
    h: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    if id == ConeNodeId(1) {
        let v = preds.first().and_then(OwnedWord::as_int).unwrap_or(0);
        Ok(OwnedWord::int(v.clamp(0, 10)))
    } else {
        eval_sum(id, preds, h)
    }
}

fn assert_ratio(rep: &ScalingReport, max_ratio: f64) -> TestResult {
    eprintln!(
        "[dirty_cone_restore_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        rep.work_ratio <= max_ratio,
        "{} expected <= {max_ratio}x work, got {:.2}x",
        rep.name,
        rep.work_ratio
    );
    let bytes_ratio = rep.bytes_ratio.unwrap_or(f64::INFINITY);
    assert!(
        bytes_ratio <= max_ratio,
        "{} expected <= {max_ratio}x bytes, got {bytes_ratio:.2}x",
        rep.name
    );
    Ok(())
}

/// `r(0) -> p_j(1+j) -> s(D+1) -> t(D+3)`, `r3(D+2) -> t`; evicts the `D` `p_j`
/// while `s` stays cached (read by `t` at epoch 60).
fn fanin_engine(d: usize) -> Option<(RtHeap, DirtyConeEngine)> {
    let mut g = G::new();
    g.node(0, 0, 0);
    for j in 0..d {
        g.node(1 + j, 1, j);
        g.edge(0, 1 + j);
        g.edge(1 + j, d + 1);
    }
    g.node(d + 1, 2, 0);
    g.node(d + 2, 0, 1);
    g.node(d + 3, 3, 0);
    g.edge(d + 1, d + 3);
    g.edge(d + 2, d + 3);
    let mut heap = RtHeap::new();
    let mut e = g.build()?;
    let w1 = e.commit_wave(
        &mut heap,
        1,
        vec![(id(0), OwnedWord::int(1)), (id(d + 2), OwnedWord::int(1))],
        eval_sum,
    );
    assert!(w1.is_ok());
    let w2 = e.commit_wave(
        &mut heap,
        60,
        vec![(id(0), OwnedWord::int(1)), (id(d + 2), OwnedWord::int(2))],
        eval_sum,
    );
    assert!(w2.is_ok());
    let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
    assert_eq!(evicted, d);
    Some((heap, e))
}

fn fanin_single_wave() -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        "dirty_cone_restore_evicted_fanin_one_wave_linear",
        256,
        3,
        |d| (d, built(fanin_engine(d))),
        |(d, state)| {
            state.map(|(mut heap, mut e)| {
                let rep = e.commit_wave(&mut heap, 61, vec![(id(0), OwnedWord::int(2))], eval_sum);
                let evaluated = rep.map(|r| r.evaluated_nodes.len()).unwrap_or(0);
                assert_eq!(evaluated, d + 2);
                black_box((evaluated, heap, e))
            })
        },
    )
}

/// `a(0) -> p_j(1+j) -> s(1+D)`; `p_j -> c_j(2+D+j) <- x_j(2+2D+j)`;
/// `c_j -> d_j(2+3D+j) <- y(2+4D)`; `s -> t(3+4D) <- y`.
fn fanin_one_per_wave() -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        "dirty_cone_restore_one_of_evicted_fanin_per_wave_o1",
        256,
        3,
        |d| {
            built((|| {
                let (s, y, t) = (1 + d, 2 + 4 * d, 3 + 4 * d);
                let mut g = G::new();
                g.node(0, 0, 0);
                for j in 0..d {
                    g.node(1 + j, 1, j);
                    g.edge(0, 1 + j);
                    g.edge(1 + j, s);
                    g.edge(1 + j, 2 + d + j);
                }
                g.node(s, 2, 0);
                for j in 0..d {
                    g.node(2 + d + j, 2, 1 + j);
                    g.edge(2 + 2 * d + j, 2 + d + j);
                    g.edge(2 + d + j, 2 + 3 * d + j);
                }
                for j in 0..d {
                    g.node(2 + 2 * d + j, 0, 1 + j);
                }
                for j in 0..d {
                    g.node(2 + 3 * d + j, 3, j);
                    g.edge(y, 2 + 3 * d + j);
                }
                g.node(y, 0, 1 + d);
                g.node(t, 3, d);
                g.edge(s, t);
                g.edge(y, t);
                let mut heap = RtHeap::new();
                let mut e = g.build()?;
                let all = |yv: i64| -> Vec<(ConeNodeId, OwnedWord)> {
                    let mut v = vec![(id(0), OwnedWord::int(1)), (id(y), OwnedWord::int(yv))];
                    v.extend((0..d).map(|j| (id(2 + 2 * d + j), OwnedWord::int(1))));
                    v
                };
                assert!(e.commit_wave(&mut heap, 1, all(1), eval_sum).is_ok());
                assert!(e.commit_wave(&mut heap, 60, all(2), eval_sum).is_ok());
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, d);
                let half: Vec<(ConeNodeId, OwnedWord)> = (0..d / 2)
                    .map(|j| (id(2 + 2 * d + j), OwnedWord::int(2)))
                    .collect();
                let rep = e.commit_wave(&mut heap, 61, half, eval_sum);
                assert_eq!(
                    rep.map(|r| r.evaluated_nodes.len()).unwrap_or(0),
                    3 * (d / 2)
                );
                Some((d, heap, e))
            })())
        },
        |state| {
            state.map(|(d, mut heap, mut e)| {
                let mut evaluated = 0usize;
                for k in 0..32usize {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        62 + k as u64,
                        vec![(id(2 + 2 * d + d / 2 + k), OwnedWord::int(2))],
                        eval_sum,
                    ) {
                        evaluated += rep.evaluated_nodes.len();
                    }
                }
                assert_eq!(evaluated, 96, "each wave evaluates p_j, c_j and d_j");
                black_box((evaluated, heap, e))
            })
        },
    )
}

/// `0 -> hub(1, clamp) -> L_i(2+i) <- q_i(2+H+i)`; `hub -> v(2+2H) <- e(3+2H) <- z(4+2H)`;
/// `v -> t(6+2H) <- y(5+2H)`.
fn hub_stale_list_cutoff() -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        "dirty_cone_cutoff_after_hub_leaves_restored_o1",
        256,
        3,
        |h| {
            built((|| {
                let (v, ev, z, y, t) = (2 + 2 * h, 3 + 2 * h, 4 + 2 * h, 5 + 2 * h, 6 + 2 * h);
                let mut g = G::new();
                g.node(0, 0, 0);
                g.node(1, 1, 0);
                g.edge(0, 1);
                for i in 0..h {
                    g.node(2 + i, 2, i);
                    g.edge(1, 2 + i);
                    g.edge(2 + h + i, 2 + i);
                }
                for i in 0..h {
                    g.node(2 + h + i, 0, 1 + i);
                }
                g.node(v, 2, h);
                g.node(ev, 1, 1);
                g.node(z, 0, h + 1);
                g.node(y, 0, h + 2);
                g.node(t, 3, 0);
                g.edge(1, v);
                g.edge(ev, v);
                g.edge(z, ev);
                g.edge(v, t);
                g.edge(y, t);
                let mut heap = RtHeap::new();
                let mut e = g.build()?;
                let mut w1 = vec![
                    (id(0), OwnedWord::int(15)),
                    (id(z), OwnedWord::int(1)),
                    (id(y), OwnedWord::int(1)),
                ];
                w1.extend((0..h).map(|i| (id(2 + h + i), OwnedWord::int(1))));
                assert!(e.commit_wave(&mut heap, 1, w1, eval_hub_clamp).is_ok());
                let mut w2 = vec![(id(0), OwnedWord::int(16)), (id(y), OwnedWord::int(2))];
                w2.extend((0..h).map(|i| (id(2 + h + i), OwnedWord::int(1))));
                assert!(e.commit_wave(&mut heap, 60, w2, eval_hub_clamp).is_ok());
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, h + 2, "evicts L_i, e and z");
                let w3: Vec<(ConeNodeId, OwnedWord)> =
                    (0..h).map(|i| (id(2 + h + i), OwnedWord::int(2))).collect();
                let rep = e.commit_wave(&mut heap, 61, w3, eval_hub_clamp);
                assert_eq!(rep.map(|r| r.evaluated_nodes.len()).unwrap_or(0), h);
                Some((heap, e))
            })())
        },
        |state| {
            state.map(|(mut heap, mut e)| {
                let mut cutoffs = 0usize;
                for step in 62..=189u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(id(0), OwnedWord::int(15 + step as i64))],
                        eval_hub_clamp,
                    ) {
                        cutoffs += rep.cutoff_nodes.len();
                    }
                }
                assert_eq!(cutoffs, 128);
                black_box((cutoffs, heap, e))
            })
        },
    )
}

/// `2i` (`R5-R5-U2`): `r_0(0) -> mid(1, clamp) -> { c_cached(mid, e_other),
/// v_dead(mid, r_trig, p_0..p_{N-1}) }`, `r_other(2) -> e_other(3)`,
/// `c_cached -> t_c <- y(5)`. Evicts `{r_other, e_other, v_dead}`, restores
/// `v_dead` alone via `r_trig` (leaving `v_dead` uncompacted beside live
/// `c_cached` in `evicted_succs[mid]`), then measures 128 early-cutoff waves.
fn stale_high_indeg_cutoff() -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        "dirty_cone_cutoff_skips_stale_high_indeg_entry_o1",
        256,
        3,
        |n| {
            built((|| {
                let (c_cached, v_dead, t_c) = (6 + n, 7 + n, 8 + n);
                let mut g = G::new();
                g.node(0, 0, 0);
                g.node(1, 1, 0);
                g.edge(0, 1);
                g.node(2, 0, 1);
                g.node(3, 1, 1);
                g.edge(2, 3);
                g.node(4, 0, 2);
                g.node(5, 0, 3);
                for j in 0..n {
                    g.node(6 + j, 0, 4 + j);
                }
                g.node(c_cached, 2, 0);
                g.edge(1, c_cached);
                g.edge(3, c_cached);
                g.node(v_dead, 2, 1);
                g.edge(1, v_dead);
                g.edge(4, v_dead);
                for j in 0..n {
                    g.edge(6 + j, v_dead);
                }
                g.node(t_c, 3, 0);
                g.edge(c_cached, t_c);
                g.edge(5, t_c);
                let mut heap = RtHeap::new();
                let mut e = g.build()?;
                let mut w1 = vec![
                    (id(0), OwnedWord::int(15)),
                    (id(2), OwnedWord::int(1)),
                    (id(4), OwnedWord::int(1)),
                    (id(5), OwnedWord::int(1)),
                ];
                w1.extend((0..n).map(|j| (id(6 + j), OwnedWord::int(1))));
                assert!(e.commit_wave(&mut heap, 1, w1, eval_hub_clamp).is_ok());
                let mut w2 = vec![
                    (id(0), OwnedWord::int(16)),
                    (id(4), OwnedWord::int(1)),
                    (id(5), OwnedWord::int(2)),
                ];
                w2.extend((0..n).map(|j| (id(6 + j), OwnedWord::int(1))));
                assert!(e.commit_wave(&mut heap, 60, w2, eval_hub_clamp).is_ok());
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, 3, "evicts r_other, e_other and v_dead");
                let rep = e.commit_wave(
                    &mut heap,
                    61,
                    vec![(id(4), OwnedWord::int(2))],
                    eval_hub_clamp,
                );
                assert_eq!(rep.map(|r| r.evaluated_nodes.len()).unwrap_or(0), 1);
                Some((heap, e))
            })())
        },
        |state| {
            state.map(|(mut heap, mut e)| {
                let mut cutoffs = 0usize;
                for step in 62..=189u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(id(0), OwnedWord::int(15 + step as i64))],
                        eval_hub_clamp,
                    ) {
                        cutoffs += rep.cutoff_nodes.len();
                    }
                }
                assert_eq!(cutoffs, 128);
                black_box((cutoffs, heap, e))
            })
        },
    )
}

/// `2j` (`R5-R5-U2`): `r_0(0) -> mid(1, clamp) -> hub(mid, p_0..p_{N-1}) -> c(hub, e_other)`,
/// `r_other(2) -> e_other(3)`, `y(4) -> {t_h <- hub, t_c <- c}`.
/// `hub` stays LIVE in `evicted_ancestors` (ancestor of seed `c`) with `N + 1`
/// cached predecessors and `evicted_derived_preds[hub] == 0`; 128 early-cutoff
/// waves must skip scanning `hub`'s predecessors in `O(1)`.
fn live_ancestor_high_indeg_cutoff() -> Result<ScalingReport, BenchError> {
    check_scaling_fresh(
        "dirty_cone_cutoff_skips_live_ancestor_high_indeg_o1",
        256,
        3,
        |n| {
            built((|| {
                let (hub, c, t_h, t_c) = (5 + n, 6 + n, 7 + n, 8 + n);
                let mut g = G::new();
                g.node(0, 0, 0);
                g.node(1, 1, 0);
                g.edge(0, 1);
                g.node(2, 0, 1);
                g.node(3, 1, 1);
                g.edge(2, 3);
                g.node(4, 0, 2);
                for j in 0..n {
                    g.node(5 + j, 0, 3 + j);
                }
                g.node(hub, 2, 0);
                g.edge(1, hub);
                for j in 0..n {
                    g.edge(5 + j, hub);
                }
                g.node(c, 3, 0);
                g.edge(hub, c);
                g.edge(3, c);
                g.node(t_h, 4, 0);
                g.edge(hub, t_h);
                g.edge(4, t_h);
                g.node(t_c, 4, 1);
                g.edge(c, t_c);
                g.edge(4, t_c);
                let mut heap = RtHeap::new();
                let mut e = g.build()?;
                let mut w1 = vec![
                    (id(0), OwnedWord::int(15)),
                    (id(2), OwnedWord::int(1)),
                    (id(4), OwnedWord::int(1)),
                ];
                w1.extend((0..n).map(|j| (id(5 + j), OwnedWord::int(1))));
                assert!(e.commit_wave(&mut heap, 1, w1, eval_hub_clamp).is_ok());
                let mut w2 = vec![(id(0), OwnedWord::int(16)), (id(4), OwnedWord::int(2))];
                w2.extend((0..n).map(|j| (id(5 + j), OwnedWord::int(1))));
                assert!(e.commit_wave(&mut heap, 60, w2, eval_hub_clamp).is_ok());
                let evicted = e.evict_older_than(&mut heap, 50).unwrap_or(0);
                assert_eq!(evicted, 2, "evicts r_other and e_other only");
                // Warm the one-off eviction rebuild outside measurement.
                let w3 = e.commit_wave(
                    &mut heap,
                    61,
                    vec![(id(0), OwnedWord::int(17))],
                    eval_hub_clamp,
                );
                assert_eq!(w3.map(|r| r.cutoff_nodes.len()).unwrap_or(0), 1);
                Some((heap, e))
            })())
        },
        |state| {
            state.map(|(mut heap, mut e)| {
                let mut cutoffs = 0usize;
                for step in 62..=189u64 {
                    if let Ok(rep) = e.commit_wave(
                        &mut heap,
                        step,
                        vec![(id(0), OwnedWord::int(15 + step as i64))],
                        eval_hub_clamp,
                    ) {
                        cutoffs += rep.cutoff_nodes.len();
                    }
                }
                assert_eq!(cutoffs, 128);
                black_box((cutoffs, heap, e))
            })
        },
    )
}

fn assert_negative_controls() -> TestResult {
    let neg_quad = check_scaling(
        "dirty_cone_restore_neg_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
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
        "dirty_cone_restore_neg_unexpected_alloc",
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

#[test]
fn dirty_cone_restore_path_hardware_pmu_scaling_suite() -> TestResult {
    assert_ratio(&fanin_single_wave()?, PREFERRED_RATIO)?;
    assert_ratio(&fanin_one_per_wave()?, 1.5)?;
    assert_ratio(&hub_stale_list_cutoff()?, 1.5)?;
    assert_ratio(&stale_high_indeg_cutoff()?, 1.5)?;
    assert_ratio(&live_ancestor_high_indeg_cutoff()?, 1.5)?;
    assert_negative_controls()?;
    Ok(())
}
