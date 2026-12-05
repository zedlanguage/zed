//! Regression tests (`#1077`, `R5-U12`) for `DirtyConeEngine` epoch eviction
//! interacting with early cutoff, multi-hop evicted predecessors, evicted nodes
//! behind cached intermediates, and hash-chained eviction replay verification.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::dirty_cone::DirtyConeEvictionRecord;
use zed_driver::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    DirtyConeReplayLog, NodeMode,
};
use zed_rt::{FactAddr, FactDomain, FactHasher, OwnedWord, RtHeap};
use zed_zir::VersionRank;

type TestResult = Result<(), Box<dyn Error>>;

fn addr_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

fn spec(id: u32, epoch: u64, step: u64) -> ConeNodeSpec {
    ConeNodeSpec {
        id: ConeNodeId(id),
        fact_addr: addr_for(u64::from(id) + 1),
        rank: VersionRank::new(epoch, step),
        mode: NodeMode::Monotone,
        zir_value: None,
    }
}

fn edge(src: u32, dst: u32) -> ConeEdgeSpec {
    ConeEdgeSpec {
        src: ConeNodeId(src),
        dst: ConeNodeId(dst),
    }
}

fn eval_sum_plus_id(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _heap: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let sum: i64 = preds.iter().filter_map(OwnedWord::as_int).sum();
    Ok(OwnedWord::int(sum + i64::from(id.0)))
}

fn eval_clamp_node1(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _heap: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let sum: i64 = preds.iter().filter_map(OwnedWord::as_int).sum();
    if id == ConeNodeId(1) || id == ConeNodeId(5) {
        Ok(OwnedWord::int(sum.clamp(0, 10)))
    } else {
        Ok(OwnedWord::int(sum + i64::from(id.0)))
    }
}

fn cached_int(e: &DirtyConeEngine, h: &RtHeap, id: u32) -> Result<Option<i64>, DirtyConeError> {
    Ok(e.get_value(h, ConeNodeId(id))?
        .and_then(|(r, _)| r.as_word().as_int()))
}

/// Inputs `0`, `1`; `2 = f(0)`; `3 = g(1, 2)`. After node `2` is evicted while
/// its input `0` stays cached, a wave that changes only input `1` must still
/// succeed by recomputing node `2` on demand before evaluating node `3`.
#[test]
fn wave_after_evicting_a_derived_predecessor_recomputes_it() -> TestResult {
    let graph = DirtyConeGraph::new(
        vec![spec(0, 0, 0), spec(1, 0, 1), spec(2, 1, 0), spec(3, 2, 0)],
        vec![edge(0, 2), edge(1, 3), edge(2, 3)],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph);
    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
        ],
        eval_sum_plus_id,
    )?;
    assert_eq!(cached_int(&eng, &heap, 2)?, Some(12));
    assert_eq!(cached_int(&eng, &heap, 3)?, Some(35));

    // Same value for input 0 at epoch 100: early cutoff, only node 0 is touched.
    eng.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(10))],
        eval_sum_plus_id,
    )?;
    // Evicts nodes 1, 2, 3 (last accessed at epoch 1); node 0 stays.
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 3);
    assert_eq!(cached_int(&eng, &heap, 0)?, Some(10));

    // Input 1 changes; node 3 needs node 2, which must be recomputed from node 0.
    let report = eng.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(1), OwnedWord::int(21))],
        eval_sum_plus_id,
    )?;
    assert_eq!(cached_int(&eng, &heap, 2)?, Some(12));
    assert_eq!(cached_int(&eng, &heap, 3)?, Some(36));
    assert_eq!(report.evaluated_nodes, vec![ConeNodeId(2), ConeNodeId(3)]);
    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Chain `0 -> 1`. After the sink `1` is evicted, re-sending the unchanged
/// input must restore the sink instead of cutting off with the sink missing.
#[test]
fn unchanged_input_after_evicting_its_sink_restores_the_sink() -> TestResult {
    let graph = DirtyConeGraph::new(vec![spec(0, 0, 0), spec(1, 1, 0)], vec![edge(0, 1)])?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph);
    let five = || vec![(ConeNodeId(0), OwnedWord::int(5))];
    eng.commit_wave(&mut heap, 1, five(), eval_sum_plus_id)?;
    assert_eq!(eng.snapshot_all_outputs(&heap)?.len(), 1);
    eng.commit_wave(&mut heap, 100, five(), eval_sum_plus_id)?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 1);
    assert_eq!(eng.snapshot_all_outputs(&heap)?.len(), 0);

    let rep = eng.commit_wave(&mut heap, 101, five(), eval_sum_plus_id)?;
    assert_eq!(rep.evaluated_nodes, vec![ConeNodeId(1)]);
    assert_eq!(cached_int(&eng, &heap, 1)?, Some(6));
    assert_eq!(eng.snapshot_all_outputs(&heap)?.len(), 1);

    // Once all evicted nodes are restored, subsequent unchanged waves cut off with 0 evals.
    let rep2 = eng.commit_wave(&mut heap, 102, five(), eval_sum_plus_id)?;
    assert!(rep2.evaluated_nodes.is_empty());
    assert_eq!(rep2.cutoff_nodes, vec![ConeNodeId(0)]);

    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Multi-hop eviction chains:
/// 1. 3-hop evicted predecessor chain (`0 -> 2 -> 4 -> 5`, `1 -> 5`) recomputed
///    transitively in ascending `(VersionRank, ConeNodeId)` order.
/// 2. Evicted nodes (`2`, `3`) sitting BEHIND a still-cached intermediate node (`1`)
///    restored on unchanged input `0` without redundantly re-evaluating cached `1`.
/// 3. Diamond behind cached nodes deduplicates scan visits cleanly.
/// 4. Evicted *input* node still fails closed with `MissingInputValue` until re-sent.
#[test]
fn multi_hop_eviction_behind_cached_node_and_evicted_input_rejection() -> TestResult {
    let mut heap = RtHeap::new();

    // Part 1: 3-hop evicted derived predecessor chain (0 -> 2 -> 4 -> 5, 1 -> 5).
    let g_chain = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 0, 1),
            spec(2, 1, 0),
            spec(3, 1, 1),
            spec(4, 2, 0),
            spec(5, 3, 0),
        ],
        vec![
            edge(0, 2),
            edge(2, 4),
            edge(4, 5),
            edge(1, 5),
            edge(0, 3),
            edge(3, 4),
        ],
    )?;
    let mut eng = DirtyConeEngine::new(g_chain);
    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
        ],
        eval_sum_plus_id,
    )?;
    // Touch only input 0 at epoch 100 so 1, 2, 3, 4, 5 are evicted at threshold 50.
    eng.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(10))],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 5);

    // Changing input 1 triggers transitive recomputation of diamond predecessors 2, 3 -> 4 -> 5.
    let rep = eng.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(1), OwnedWord::int(21))],
        eval_sum_plus_id,
    )?;
    assert_eq!(
        rep.evaluated_nodes,
        vec![ConeNodeId(2), ConeNodeId(3), ConeNodeId(4), ConeNodeId(5)]
    );
    // 2 = 10+2=12, 3 = 10+3=13, 4 = 12+13+4=29, 5 = 21+29+5=55.
    assert_eq!(cached_int(&eng, &heap, 4)?, Some(29));
    assert_eq!(cached_int(&eng, &heap, 5)?, Some(55));
    eng.release_all(&mut heap)?;

    // Part 2: Evicted nodes (2, 4, 3) sitting BEHIND still-cached diamond intermediates (1, 5).
    let g_behind = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 1, 0),
            spec(2, 2, 0),
            spec(3, 3, 0),
            spec(4, 2, 1),
            spec(5, 1, 1),
        ],
        vec![
            edge(0, 1),
            edge(0, 5),
            edge(1, 2),
            edge(5, 2),
            edge(1, 4),
            edge(2, 3),
            edge(4, 3),
        ],
    )?;
    let mut eng2 = DirtyConeEngine::new(g_behind);
    eng2.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), OwnedWord::int(15))],
        eval_clamp_node1,
    )?;
    // Wave at epoch 60 changes input 0 to 16 -> nodes 1 & 5 both clamp to 10 (early cutoff!).
    // Nodes 0, 1, 5 now have last_accessed_epoch = 60, while 2, 4, 3 remain at epoch 1.
    let w2 = eng2.commit_wave(
        &mut heap,
        60,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp_node1,
    )?;
    assert_eq!(w2.cutoff_nodes, vec![ConeNodeId(1), ConeNodeId(5)]);

    // Evict older than 50: nodes 2, 4, 3 evicted; 0, 1, and 5 stay CACHED!
    assert_eq!(eng2.evict_older_than(&mut heap, 50)?, 3);
    assert_eq!(cached_int(&eng2, &heap, 0)?, Some(16));
    assert_eq!(cached_int(&eng2, &heap, 1)?, Some(10));
    assert_eq!(cached_int(&eng2, &heap, 5)?, Some(10));
    assert_eq!(cached_int(&eng2, &heap, 2)?, None);
    assert_eq!(cached_int(&eng2, &heap, 3)?, None);

    // Wave at epoch 100 re-sends input 0 = 16 UNCHANGED (cutoff at 0!).
    // Must scan through cached nodes 1 & 5 WITHOUT re-evaluating them, and restore 2, 4, 3!
    let w3 = eng2.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp_node1,
    )?;
    assert_eq!(w3.cutoff_nodes, vec![ConeNodeId(0)]);
    assert_eq!(
        w3.evaluated_nodes,
        vec![ConeNodeId(2), ConeNodeId(4), ConeNodeId(3)]
    );
    // 2 = 10 + 10 + 2 = 22, 4 = 10 + 4 = 14, 3 = 22 + 14 + 3 = 39.
    assert_eq!(cached_int(&eng2, &heap, 2)?, Some(22));
    assert_eq!(cached_int(&eng2, &heap, 4)?, Some(14));
    assert_eq!(cached_int(&eng2, &heap, 3)?, Some(39));
    assert_eq!(eng2.snapshot_all_outputs(&heap)?.len(), 1);

    // Wave at epoch 101 re-sends 0 = 16 unchanged: evicted_any is now cleared -> 0 evals.
    let w4 = eng2.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp_node1,
    )?;
    assert!(w4.evaluated_nodes.is_empty());
    assert_eq!(w4.cutoff_nodes, vec![ConeNodeId(0)]);

    // Part 3: Cutoff at derived nodes 1 & 5 with evicted descendants restores them via propagate_dirty_cone.
    let w4b = eng2.commit_wave(
        &mut heap,
        102,
        vec![(ConeNodeId(0), OwnedWord::int(18))],
        eval_clamp_node1,
    )?;
    assert_eq!(w4b.cutoff_nodes, vec![ConeNodeId(1), ConeNodeId(5)]);
    // 0, 1, 5 now at epoch 102; 2, 4, 3 still at epoch 100 -> evict 2, 4, 3!
    assert_eq!(eng2.evict_older_than(&mut heap, 102)?, 3);
    // Changing input 0 to 19 evaluates 1 & 5 which cut off at 10, then restores evicted 2, 4, 3!
    let w5 = eng2.commit_wave(
        &mut heap,
        103,
        vec![(ConeNodeId(0), OwnedWord::int(19))],
        eval_clamp_node1,
    )?;
    assert_eq!(w5.cutoff_nodes, vec![ConeNodeId(1), ConeNodeId(5)]);
    assert_eq!(
        w5.evaluated_nodes,
        vec![
            ConeNodeId(1),
            ConeNodeId(5),
            ConeNodeId(2),
            ConeNodeId(4),
            ConeNodeId(3),
        ]
    );
    assert_eq!(eng2.snapshot_all_outputs(&heap)?.len(), 1);
    eng2.release_all(&mut heap)?;

    // Part 4: Evicted input cannot be fabricated and returns MissingInputValue cleanly.
    let g_two = DirtyConeGraph::new(
        vec![spec(0, 0, 0), spec(1, 0, 1), spec(2, 1, 0)],
        vec![edge(0, 2), edge(1, 2)],
    )?;
    let mut eng3 = DirtyConeEngine::new(g_two);
    eng3.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(1)),
            (ConeNodeId(1), OwnedWord::int(2)),
        ],
        eval_sum_plus_id,
    )?;
    eng3.commit_wave(
        &mut heap,
        50,
        vec![(ConeNodeId(0), OwnedWord::int(1))],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng3.evict_older_than(&mut heap, 25)?, 2); // evicts input 1 and derived 2.
    let err = eng3.commit_wave(
        &mut heap,
        51,
        vec![(ConeNodeId(0), OwnedWord::int(1))],
        eval_sum_plus_id,
    );
    assert_eq!(
        err,
        Err(DirtyConeError::MissingInputValue { id: ConeNodeId(1) })
    );
    eng3.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-U12` replay consistency): epoch eviction records are hash-chained
/// inside `DirtyConeReplayLog`, replayed deterministically at exact wave boundaries
/// on a fresh engine, and fail closed on any eviction tamper or count mismatch.
#[test]
fn hash_chained_replay_log_with_evictions_and_tamper_detection() -> TestResult {
    let graph = DirtyConeGraph::new(
        vec![spec(0, 0, 0), spec(1, 1, 0), spec(2, 2, 0), spec(3, 3, 0)],
        vec![edge(0, 1), edge(1, 2), edge(2, 3)],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph.clone());
    let mut log = DirtyConeReplayLog::new(&graph);

    // Pre-wave eviction (boundary 0, evicts 0).
    let ev0 = eng.evict_older_than(&mut heap, 1)?;
    assert_eq!(ev0, 0);
    log.record_eviction(1, ev0);

    // Wave 1 (epoch 1): seed 0 = 15 -> 1=10, 2=12, 3=15.
    let r1 = eng.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), OwnedWord::int(15))],
        eval_clamp_node1,
    )?;
    log.record_wave(&r1);

    // Wave 2 (epoch 60): 0 = 16 -> node 1 clamps to 10 (cutoff at 1).
    let r2 = eng.commit_wave(
        &mut heap,
        60,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp_node1,
    )?;
    log.record_wave(&r2);

    // Eviction between Wave 2 and Wave 3: evicts nodes 2 and 3 (behind cached node 1).
    let ev1 = eng.evict_older_than(&mut heap, 50)?;
    assert_eq!(ev1, 2);
    log.record_eviction(50, ev1);

    // Wave 3 (epoch 100): re-send 0 = 16 unchanged -> restores 2 and 3 past cached 1.
    let r3 = eng.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp_node1,
    )?;
    log.record_wave(&r3);

    // Trailing eviction after final wave.
    let ev2 = eng.evict_older_than(&mut heap, 100)?;
    assert_eq!(ev2, 0);
    log.record_eviction(100, ev2);

    assert_eq!(log.evictions().len(), 3);
    let expected_ev_boundaries: Vec<usize> =
        log.evictions().iter().map(|e| e.after_wave_count).collect();
    assert_eq!(expected_ev_boundaries, vec![0, 2, 3]);
    assert_eq!(log.verify_chain()?, log.chain_tip());

    // Deterministic replay on a fresh engine matches bit-for-bit (including evicted recomputation!).
    let replay_inputs = vec![
        (1, vec![(ConeNodeId(0), OwnedWord::int(15))]),
        (60, vec![(ConeNodeId(0), OwnedWord::int(16))]),
        (100, vec![(ConeNodeId(0), OwnedWord::int(16))]),
    ];
    let mut fresh = DirtyConeEngine::new(graph.clone());
    let rep = log.replay_and_verify(&mut fresh, &mut heap, replay_inputs, eval_clamp_node1)?;
    assert_eq!(rep.waves_replayed, 3);
    assert_eq!(rep.chain_tip, log.chain_tip());
    assert_eq!(
        eng.snapshot_all_outputs(&heap)?,
        fresh.snapshot_all_outputs(&heap)?
    );
    fresh.release_all(&mut heap)?;

    // Tamper 1: corrupted eviction digest fails verify_chain.
    let mut t1 = log.clone();
    t1.evictions_mut()[1].record_digest = FactAddr::ZERO;
    assert!(matches!(
        t1.verify_chain(),
        Err(DirtyConeError::ReplayDivergence {
            wave_index: 2,
            epoch: 50,
            ..
        })
    ));

    // Tamper 2: tampered eviction count fails verify_chain.
    let mut t2 = log.clone();
    t2.evictions_mut()[1].evicted_count = 99;
    assert!(matches!(
        t2.verify_chain(),
        Err(DirtyConeError::ReplayDivergence { wave_index: 2, .. })
    ));

    // Tamper 3: out-of-order / out-of-bounds eviction wave boundary fails verify_chain.
    let mut t3 = log.clone();
    t3.evictions_mut()[0].after_wave_count = 99;
    assert!(matches!(
        t3.verify_chain(),
        Err(DirtyConeError::ReplayDivergence { wave_index: 99, .. })
    ));
    let mut t3b = log.clone();
    let swapped: DirtyConeEvictionRecord = t3b.evictions()[2];
    t3b.evictions_mut()[0] = swapped;
    assert!(matches!(
        t3b.verify_chain(),
        Err(DirtyConeError::ReplayDivergence { .. })
    ));

    // Tamper 4: validly hash-chained log whose recorded evicted_count disagrees with live replay
    // fails closed with ReplayDivergence and releases remaining heap-owned inputs (0 leaks).
    let mut forged = DirtyConeReplayLog::new(&graph);
    forged.record_wave(&r1);
    forged.record_eviction(50, 99);
    forged.record_wave(&r2);
    assert_eq!(forged.verify_chain()?, forged.chain_tip());
    let mut fresh_bad = DirtyConeEngine::new(graph);
    let s_keep = heap.alloc_rope_str_owned("must-release-on-evict-mismatch")?;
    let bad_inputs = vec![
        (1, vec![(ConeNodeId(0), OwnedWord::int(15))]),
        (60, vec![(ConeNodeId(0), s_keep)]),
    ];
    let bad_res = forged.replay_and_verify(&mut fresh_bad, &mut heap, bad_inputs, eval_clamp_node1);
    assert!(matches!(
        bad_res,
        Err(DirtyConeError::ReplayDivergence {
            wave_index: 1,
            epoch: 50,
            ..
        })
    ));
    fresh_bad.release_all(&mut heap)?;
    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-U12` Defect 1): a restore-only evicted predecessor (`2`) pulled
/// to evaluate node `3` MUST NOT escape into unrelated branches (`4` / input `5`),
/// whether unrelated input `5` is evicted (would falsely abort with
/// `MissingInputValue`) or still cached (would spuriously evaluate `4` and emit
/// `4` in `output_digests`).
#[test]
fn restore_only_predecessor_does_not_escape_into_unrelated_branches() -> TestResult {
    // Inputs: 0 (0,0), 1 (0,1), 5 (0,2).
    // Derived: 2 = f(0) at (1,0); 3 = g(1, 2) at (2,0); 4 = h(2, 5) at (2,1).
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 0, 1),
            spec(2, 1, 0),
            spec(3, 2, 0),
            spec(4, 2, 1),
            spec(5, 0, 2),
        ],
        vec![edge(0, 2), edge(1, 3), edge(2, 3), edge(2, 4), edge(5, 4)],
    )?;
    let mut heap = RtHeap::new();

    // Case A: unrelated input 5 is evicted along with 1, 2, 3, 4 (only 0 stays cached).
    let mut eng_a = DirtyConeEngine::new(graph.clone());
    eng_a.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    eng_a.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(10))],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng_a.evict_older_than(&mut heap, 50)?, 5);

    // Wave on input 1 MUST succeed without touching unrelated 4 or missing input 5!
    let rep_a = eng_a.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(1), OwnedWord::int(21))],
        eval_sum_plus_id,
    )?;
    assert_eq!(rep_a.evaluated_nodes, vec![ConeNodeId(2), ConeNodeId(3)]);
    assert_eq!(rep_a.output_digests.len(), 1);
    assert_eq!(rep_a.output_digests[0].0, ConeNodeId(3));
    assert_eq!(cached_int(&eng_a, &heap, 2)?, Some(12));
    assert_eq!(cached_int(&eng_a, &heap, 3)?, Some(36));
    assert_eq!(cached_int(&eng_a, &heap, 4)?, None);
    eng_a.release_all(&mut heap)?;

    // Case B: unrelated input 5 remains cached alongside 0, while 1, 2, 3, 4 are evicted.
    let mut eng_b = DirtyConeEngine::new(graph);
    eng_b.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    eng_b.commit_wave(
        &mut heap,
        100,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng_b.evict_older_than(&mut heap, 50)?, 4);

    // Wave on input 1 restores 2 and evaluates 3, NEVER spuriously evaluating sink 4!
    let rep_b = eng_b.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(1), OwnedWord::int(21))],
        eval_sum_plus_id,
    )?;
    assert_eq!(rep_b.evaluated_nodes, vec![ConeNodeId(2), ConeNodeId(3)]);
    assert_eq!(rep_b.output_digests.len(), 1);
    assert_eq!(rep_b.output_digests[0].0, ConeNodeId(3));
    assert_eq!(cached_int(&eng_b, &heap, 4)?, None);

    // Subsequent wave on input 5 restores evicted sink 4 using cached 2 & 5, then clears eviction.
    let rep_c = eng_b.commit_wave(
        &mut heap,
        102,
        vec![(ConeNodeId(5), OwnedWord::int(30))],
        eval_sum_plus_id,
    )?;
    assert_eq!(rep_c.evaluated_nodes, vec![ConeNodeId(4)]);
    assert_eq!(rep_c.output_digests.len(), 1);
    assert_eq!(rep_c.output_digests[0].0, ConeNodeId(4));
    assert_eq!(cached_int(&eng_b, &heap, 4)?, Some(46));

    eng_b.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-U12` non-upward-closed eviction, 1-hop): exact 6-node
/// counterexample where `eval_node(4)` touches cached `3` via `retain_cached_pred`
/// leaving derived `2` evicted while ZERO inputs are evicted (`0, 1, 3, 4, 5`
/// stay cached). Updating `5` MUST restore `2` and evaluate `[2, 3, 4]` cleanly.
#[test]
fn cached_consumer_with_evicted_derived_predecessor_1hop_and_2hop_calm() -> TestResult {
    let mut heap = RtHeap::new();

    // 1. Exact 6-node 1-hop counterexample: 0 -> 2 (1,0), (2,5) -> 3 (2,0), (1,3) -> 4 (3,0).
    let g1 = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 0, 1),
            spec(2, 1, 0),
            spec(3, 2, 0),
            spec(4, 3, 0),
            spec(5, 0, 2),
        ],
        vec![edge(0, 2), edge(2, 3), edge(5, 3), edge(1, 4), edge(3, 4)],
    )?;
    let mut eng1 = DirtyConeEngine::new(g1);
    eng1.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    // Wave 2 (epoch 60): 0 & 5 cut off (epoch 60); 1 updates -> eval_node(4) touches 3 (epoch 60),
    // leaving derived predecessor 2 at epoch 1!
    eng1.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(21)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng1.evict_older_than(&mut heap, 50)?, 1);
    assert_eq!(cached_int(&eng1, &heap, 2)?, None);
    assert_eq!(cached_int(&eng1, &heap, 3)?, Some(45));

    // Wave 3 (epoch 100): update input 5 -> must restore 2 before evaluating cached 3 & 4!
    let rep1 = eng1.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(5), OwnedWord::int(31))],
        eval_sum_plus_id,
    )?;
    assert_eq!(
        rep1.evaluated_nodes,
        vec![ConeNodeId(2), ConeNodeId(3), ConeNodeId(4)]
    );
    // 2=12, 3=12+31+3=46, 4=21+46+4=71.
    assert_eq!(cached_int(&eng1, &heap, 2)?, Some(12));
    assert_eq!(cached_int(&eng1, &heap, 3)?, Some(46));
    assert_eq!(cached_int(&eng1, &heap, 4)?, Some(71));
    eng1.release_all(&mut heap)?;

    // 2. 2-hop cached consumer behind CalmBarrier 3 with diamond memo hit on evicted 2:
    //    0 -> 2 (1,0) -> 4 (3,0), 5 -> 3 (2,0, CalmBarrier) -> 4 (3,0), (1,4) -> 6 (4,0),
    //    plus extra cached consumer 7 (3,1) reading (2, 3) to exercise memo cache hits & active diamond.
    let mut n3 = spec(3, 2, 0);
    n3.mode = NodeMode::CalmBarrier;
    let g2 = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 0, 1),
            spec(2, 1, 0),
            n3,
            spec(4, 3, 0),
            spec(5, 0, 2),
            spec(6, 4, 0),
            spec(7, 3, 1),
        ],
        vec![
            edge(0, 2),
            edge(2, 4),
            edge(5, 3),
            edge(3, 4),
            edge(1, 6),
            edge(4, 6),
            edge(2, 7),
            edge(3, 7),
            edge(7, 6),
        ],
    )?;
    let mut eng2 = DirtyConeEngine::new(g2);
    eng2.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    // Wave 2 (epoch 60): 0 & 5 cut off; 1 updates -> eval_node(6) touches cached 4 & 7 (epoch 60),
    // leaving 2 and 3 at epoch 1 -> evict_older_than(50) evicts 2 & 3 while 4, 6, 7 stay cached!
    eng2.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(21)),
            (ConeNodeId(5), OwnedWord::int(30)),
        ],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng2.evict_older_than(&mut heap, 50)?, 2);

    // Wave 3 (epoch 100): update 5 -> 2 (1,0) MUST pre-queue & run BEFORE CalmBarrier 3 (2,0)!
    let mut live = Vec::new();
    let rep2 = eng2.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(5), OwnedWord::int(31))],
        |id, preds, h| {
            live.push(id);
            eval_sum_plus_id(id, preds, h)
        },
    )?;
    let want = vec![
        ConeNodeId(2),
        ConeNodeId(3),
        ConeNodeId(4),
        ConeNodeId(7),
        ConeNodeId(6),
    ];
    assert_eq!(rep2.evaluated_nodes, want);
    assert_eq!(live, want);
    assert_eq!(rep2.calm_barriers_fired, vec![ConeNodeId(3)]);
    eng2.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-U12` evicted input behind cached cutoff):
/// `6 (evicted input) -> 5 (evicted derived) -> 4 (cached)`,
/// `0 (input) -> 3 (cached clamp) -> 4 (cached)`, `(1, 4) -> 2 (sink)`.
/// - When `0` updates and `3` cuts off, wave SUCCEEDS without spurious `MissingInputValue`.
/// - When `0` updates and `3` does NOT cut off, `eval_node(4)` fails closed with
///   `MissingInputValue { id: ConeNodeId(6) }` (the actual missing input, NEVER derived `5`)
///   and releases all heap handles (`live_objects() == 0`).
#[test]
fn evicted_input_behind_cached_cutoff_succeeds_on_cutoff_and_names_root_input_on_miss() -> TestResult
{
    let eval_clamp3 = |id: ConeNodeId,
                       preds: &[OwnedWord],
                       _h: &mut RtHeap|
     -> Result<OwnedWord, DirtyConeError> {
        let sum: i64 = preds.iter().filter_map(OwnedWord::as_int).sum();
        if id == ConeNodeId(3) {
            Ok(OwnedWord::int(sum.clamp(0, 10)))
        } else {
            Ok(OwnedWord::int(sum + i64::from(id.0)))
        }
    };
    // 0 (0,0) -> 3 (1,0, clamp) -> 4 (3,0) -> 2 (4,0);
    // 6 (0,1) -> 7 (1,1) -> 5 (2,0) -> 4 (3,0), plus 6 -> 8 (1,2) -> 5 (diamond evicted preds);
    // 1 (0,2) -> 2 (4,0).
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 0, 2),
            spec(2, 4, 0),
            spec(3, 1, 0),
            spec(4, 3, 0),
            spec(5, 2, 0),
            spec(6, 0, 1),
            spec(7, 1, 1),
            spec(8, 1, 2),
        ],
        vec![
            edge(0, 3),
            edge(3, 4),
            edge(4, 2),
            edge(1, 2),
            edge(6, 7),
            edge(6, 8),
            edge(7, 5),
            edge(8, 5),
            edge(5, 4),
        ],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph);
    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(15)),
            (ConeNodeId(1), OwnedWord::int(20)),
            (ConeNodeId(6), OwnedWord::int(30)),
        ],
        eval_clamp3,
    )?;
    // Wave 2 (epoch 60): 0=16 -> 3 clamps to 10 (cutoff at 3, so 0 & 3 at epoch 60);
    // 1=21 -> eval_node(2) touches cached 4 (so 1, 2, 4 at epoch 60).
    // Only 6 (input) and 7, 8, 5 (derived) stay at epoch 1!
    eng.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(16)),
            (ConeNodeId(1), OwnedWord::int(21)),
        ],
        eval_clamp3,
    )?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 4); // evicts 6, 7, 8, 5; keeps 0, 1, 2, 3, 4.

    // Case A: 0=17 -> 3 clamps to 10 (CUTOFF!) -> wave MUST SUCCEED without MissingInputValue!
    let rep_ok = eng.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(17))],
        eval_clamp3,
    )?;
    assert_eq!(rep_ok.evaluated_nodes, vec![ConeNodeId(3)]);
    assert_eq!(rep_ok.cutoff_nodes, vec![ConeNodeId(3)]);

    // Case B: 0=5 -> 3 changes from 10 to 5 (NO cutoff!) -> 4 evaluates -> MUST fail closed
    // with MissingInputValue { id: ConeNodeId(6) } (actual missing root input, NEVER derived 5!),
    // releasing heap-owned input cleanly.
    let s_err = heap.alloc_rope_str_owned("release-on-err")?;
    let err = eng.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(0), OwnedWord::int(5)), (ConeNodeId(1), s_err)],
        eval_clamp3,
    );
    assert_eq!(
        err,
        Err(DirtyConeError::MissingInputValue { id: ConeNodeId(6) })
    );

    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-U12` Defect 2): evicted derived predecessors MUST be pre-queued
/// before `propagate_dirty_cone` so every evaluated node executes in strict
/// ascending `(VersionRank, ConeNodeId)` order and `CalmBarrier` nodes never
/// fire ahead of lower-rank predecessors.
#[test]
fn evicted_predecessor_preserves_strict_rank_order_and_calm_barrier() -> TestResult {
    let mut node3 = spec(3, 2, 0);
    node3.mode = NodeMode::CalmBarrier;
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 0, 1),
            spec(2, 1, 0),
            node3,
            spec(4, 3, 0),
        ],
        vec![edge(0, 2), edge(1, 3), edge(2, 4), edge(3, 4)],
    )?;
    let mut heap = RtHeap::new();

    // Case A: 1, 2, 3, 4 evicted; wave on input 1 must evaluate [2 (1,0), 3 (2,0), 4 (3,0)].
    let mut eng = DirtyConeEngine::new(graph.clone());
    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(20)),
        ],
        eval_sum_plus_id,
    )?;
    eng.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(0), OwnedWord::int(10))],
        eval_sum_plus_id,
    )?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 4);

    let mut live_order = Vec::new();
    let rep = eng.commit_wave(
        &mut heap,
        101,
        vec![(ConeNodeId(1), OwnedWord::int(21))],
        |id, preds, h| {
            live_order.push(id);
            eval_sum_plus_id(id, preds, h)
        },
    )?;
    let expected = vec![ConeNodeId(2), ConeNodeId(3), ConeNodeId(4)];
    assert_eq!(rep.evaluated_nodes, expected);
    assert_eq!(live_order, expected);
    assert_eq!(rep.calm_barriers_fired, vec![ConeNodeId(3)]);
    // 2 = 10+2=12, 3 = 21+3=24, 4 = 12+24+4=40.
    assert_eq!(cached_int(&eng, &heap, 4)?, Some(40));
    eng.release_all(&mut heap)?;

    // Case B: CalmBarrier 3 stays cached and cuts off while 2 and 4 are evicted;
    // wave on input 1 still evaluates [2 (1,0), 3 (2,0), 4 (3,0)] in strict rank order!
    let eval_clamp_3 = |id: ConeNodeId,
                        preds: &[OwnedWord],
                        _h: &mut RtHeap|
     -> Result<OwnedWord, DirtyConeError> {
        let sum: i64 = preds.iter().filter_map(OwnedWord::as_int).sum();
        if id == ConeNodeId(3) {
            Ok(OwnedWord::int(sum.clamp(0, 10)))
        } else {
            Ok(OwnedWord::int(sum + i64::from(id.0)))
        }
    };
    let mut eng_b = DirtyConeEngine::new(graph);
    eng_b.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(15)),
        ],
        eval_clamp_3,
    )?;
    eng_b.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(10)),
            (ConeNodeId(1), OwnedWord::int(16)),
        ],
        eval_clamp_3,
    )?;
    // Nodes 0, 1, 3 are at epoch 60; nodes 2 and 4 remain at epoch 1 -> evict 2 and 4.
    assert_eq!(eng_b.evict_older_than(&mut heap, 50)?, 2);

    let mut live_order_b = Vec::new();
    let rep_b = eng_b.commit_wave(
        &mut heap,
        100,
        vec![(ConeNodeId(1), OwnedWord::int(17))],
        |id, preds, h| {
            live_order_b.push(id);
            eval_clamp_3(id, preds, h)
        },
    )?;
    assert_eq!(rep_b.evaluated_nodes, expected);
    assert_eq!(live_order_b, expected);
    assert_eq!(rep_b.cutoff_nodes, vec![ConeNodeId(3)]);
    assert_eq!(rep_b.calm_barriers_fired, vec![ConeNodeId(3)]);
    // 2 = 10+2=12, 3 = clamp(17)=10, 4 = 12+10+4=26.
    assert_eq!(cached_int(&eng_b, &heap, 4)?, Some(26));

    eng_b.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
