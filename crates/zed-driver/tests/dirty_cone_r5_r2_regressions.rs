//! Regression tests (`#1077`) for `R5-R2-A` dirty-cone eviction (`R5-R2-U3`)
//! and end-to-end `compile_source` verification of `R5-R2-U1` / `R5-R2-U2`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::fix_check::IterationOrder;
use zed_driver::{
    CompileConfig, ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError,
    DirtyConeGraph, NodeMode, compile_source,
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
        fact_addr: addr_for(u64::from(id) + 100),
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

fn eval_clamp1(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _heap: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let sum: i64 = preds.iter().filter_map(OwnedWord::as_int).sum();
    if id == ConeNodeId(1) {
        Ok(OwnedWord::int(sum.clamp(0, 10)))
    } else {
        Ok(OwnedWord::int(sum + i64::from(id.0)))
    }
}

fn cached_int(e: &DirtyConeEngine, h: &RtHeap, id: u32) -> Result<Option<i64>, DirtyConeError> {
    Ok(e.get_value(h, ConeNodeId(id))?
        .and_then(|(r, _)| r.as_word().as_int()))
}

/// `#1077` (`R5-R2-U3`): on an unchanged-input wave after non-upward-closed
/// eviction with ZERO evicted root inputs (`2` and `5` evicted while `3` stayed
/// cached via `retain_cached_pred`), restoring `2` wakes cached successor `3`,
/// whose sibling evicted derived predecessor `5` MUST be pre-queued restore-only
/// so the wave succeeds cleanly instead of failing with `MissingInputValue(5)`.
#[test]
fn r5_r2_u3_unchanged_input_wave_restores_sibling_evicted_predecessor() -> TestResult {
    // 8-node DAG: 0 -> 1(clamp 10) -> 2 -> 3 -> 7, 4 -> 5 -> 3, 6 -> 7.
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 1, 0),
            spec(2, 2, 0),
            spec(3, 3, 0),
            spec(4, 0, 1),
            spec(5, 1, 1),
            spec(6, 0, 2),
            spec(7, 4, 0),
        ],
        vec![
            edge(0, 1),
            edge(1, 2),
            edge(2, 3),
            edge(3, 7),
            edge(4, 5),
            edge(5, 3),
            edge(6, 7),
        ],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph.clone());

    // Wave 1 (epoch 1): seed all 8 nodes.
    // 1=10, 2=12, 5=25, 3=12+25+3=40, 7=40+30+7=77.
    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(15)),
            (ConeNodeId(4), OwnedWord::int(20)),
            (ConeNodeId(6), OwnedWord::int(30)),
        ],
        eval_clamp1,
    )?;
    assert_eq!(cached_int(&eng, &heap, 3)?, Some(40));
    assert_eq!(cached_int(&eng, &heap, 7)?, Some(77));

    // Wave 2 (epoch 60): 0=16 cuts off at node 1 (=10), 4=20 cuts off at 4,
    // 6=31 evaluates 7 and touches cached 3 via retain_cached_pred -> leaves 2 & 5 at epoch 1!
    eng.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(16)),
            (ConeNodeId(4), OwnedWord::int(20)),
            (ConeNodeId(6), OwnedWord::int(31)),
        ],
        eval_clamp1,
    )?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 2);
    assert_eq!(cached_int(&eng, &heap, 2)?, None);
    assert_eq!(cached_int(&eng, &heap, 5)?, None);
    assert_eq!(cached_int(&eng, &heap, 3)?, Some(40));
    assert_eq!(cached_int(&eng, &heap, 7)?, Some(78));

    // Wave 3 (epoch 61): unchanged input (0=16) MUST succeed, restoring 5 & 2
    // before evaluating 3, cutting off at 3 without re-evaluating 7!
    let rep = eng.commit_wave(
        &mut heap,
        61,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp1,
    )?;
    assert_eq!(
        rep.evaluated_nodes,
        vec![ConeNodeId(5), ConeNodeId(2), ConeNodeId(3)]
    );
    assert_eq!(rep.cutoff_nodes, vec![ConeNodeId(0), ConeNodeId(3)]);
    assert_eq!(cached_int(&eng, &heap, 2)?, Some(12));
    assert_eq!(cached_int(&eng, &heap, 5)?, Some(25));
    assert_eq!(cached_int(&eng, &heap, 3)?, Some(40));
    assert_eq!(cached_int(&eng, &heap, 7)?, Some(78));

    // Wave 4 (epoch 62): once evicted nodes are restored, unchanged input cuts off with 0 evals.
    let rep4 = eng.commit_wave(
        &mut heap,
        62,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp1,
    )?;
    assert!(rep4.evaluated_nodes.is_empty());
    assert_eq!(rep4.cutoff_nodes, vec![ConeNodeId(0)]);
    eng.release_all(&mut heap)?;

    // Part 2: 2-hop evicted sibling chain (4 -> 8 -> 5 -> 3) restores transitively in rank order.
    let g_twohop = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 1, 0),
            spec(2, 3, 0),
            spec(3, 4, 0),
            spec(4, 0, 1),
            spec(5, 2, 0),
            spec(6, 0, 2),
            spec(7, 5, 0),
            spec(8, 1, 1),
        ],
        vec![
            edge(0, 1),
            edge(1, 2),
            edge(2, 3),
            edge(3, 7),
            edge(4, 8),
            edge(8, 5),
            edge(5, 3),
            edge(6, 7),
        ],
    )?;
    let mut eng2 = DirtyConeEngine::new(g_twohop);
    eng2.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(15)),
            (ConeNodeId(4), OwnedWord::int(20)),
            (ConeNodeId(6), OwnedWord::int(30)),
        ],
        eval_clamp1,
    )?;
    eng2.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(16)),
            (ConeNodeId(4), OwnedWord::int(20)),
            (ConeNodeId(6), OwnedWord::int(31)),
        ],
        eval_clamp1,
    )?;
    assert_eq!(eng2.evict_older_than(&mut heap, 50)?, 3); // 2, 5, 8 evicted.
    let rep2 = eng2.commit_wave(
        &mut heap,
        61,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp1,
    )?;
    assert_eq!(
        rep2.evaluated_nodes,
        vec![ConeNodeId(8), ConeNodeId(5), ConeNodeId(2), ConeNodeId(3)]
    );
    eng2.release_all(&mut heap)?;

    // Part 3: when sibling root input `4` WAS evicted along with `2` and `5`,
    // unchanged input `(0=16)` fails closed naming missing root input `4` (never derived `5`).
    let mut eng3 = DirtyConeEngine::new(graph);
    eng3.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(15)),
            (ConeNodeId(4), OwnedWord::int(20)),
            (ConeNodeId(6), OwnedWord::int(30)),
        ],
        eval_clamp1,
    )?;
    eng3.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(16)),
            (ConeNodeId(6), OwnedWord::int(31)),
        ],
        eval_clamp1,
    )?;
    assert_eq!(eng3.evict_older_than(&mut heap, 50)?, 3); // 2, 4, 5 evicted.
    let err = eng3.commit_wave(
        &mut heap,
        61,
        vec![(ConeNodeId(0), OwnedWord::int(16))],
        eval_clamp1,
    );
    assert_eq!(
        err,
        Err(DirtyConeError::MissingInputValue { id: ConeNodeId(4) })
    );
    eng3.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-R3-U3`): verifies exact eviction tracking (`evicted_nodes` +
/// lazy `evicted_ancestors` / `evicted_succs`) across:
/// 1. Unrelated evicted component (`b -> c`) with early cutoff on `0 -> 1 -> leaves`,
/// 2. Single evicted leaf `leaf_0` among cached sibling leaves restored with zero
///    spurious sibling evaluations, and
/// 3. Re-eviction and `release_all` cleanup (`live_objects() == 0`).
#[test]
fn r5_r3_u3_evicted_ancestors_unrelated_cutoff_and_single_leaf_restore() -> TestResult {
    // 0 -> 1(clamp 10) -> {2, 3, 4}, touch root 5 -> {3, 4}, unrelated 6 -> 7.
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 1, 0),
            spec(2, 2, 0),
            spec(3, 2, 1),
            spec(4, 2, 2),
            spec(5, 0, 1),
            spec(6, 0, 2),
            spec(7, 1, 1),
        ],
        vec![
            edge(0, 1),
            edge(1, 2),
            edge(1, 3),
            edge(1, 4),
            edge(5, 3),
            edge(5, 4),
            edge(6, 7),
        ],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph);

    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(15)),
            (ConeNodeId(5), OwnedWord::int(0)),
            (ConeNodeId(6), OwnedWord::int(9)),
        ],
        eval_clamp1,
    )?;
    // Touch 0, 1, 3, 4, 5 at epoch 60, leaving leaf 2 and unrelated (6 -> 7) at epoch 1.
    eng.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(16)),
            (ConeNodeId(5), OwnedWord::int(1)),
        ],
        eval_clamp1,
    )?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 3); // 2, 6, 7 evicted.
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 0); // no-op second eviction.

    // Wave 3 (epoch 61): 0=17 cuts off at 1, restores ONLY leaf 2 (never 3, 4, 6, or 7).
    let rep3 = eng.commit_wave(
        &mut heap,
        61,
        vec![(ConeNodeId(0), OwnedWord::int(17))],
        eval_clamp1,
    )?;
    assert_eq!(rep3.evaluated_nodes, vec![ConeNodeId(1), ConeNodeId(2)]);
    assert_eq!(rep3.cutoff_nodes, vec![ConeNodeId(1)]);
    assert_eq!(cached_int(&eng, &heap, 2)?, Some(12));
    assert_eq!(cached_int(&eng, &heap, 6)?, None);
    assert_eq!(cached_int(&eng, &heap, 7)?, None);

    // Wave 4 (epoch 62): now only unrelated (6 -> 7) remain evicted; early cutoff
    // on 0 takes the O(1) fast path and evaluates ONLY node 1.
    let rep4 = eng.commit_wave(
        &mut heap,
        62,
        vec![(ConeNodeId(0), OwnedWord::int(18))],
        eval_clamp1,
    )?;
    assert_eq!(rep4.evaluated_nodes, vec![ConeNodeId(1)]);
    assert_eq!(rep4.cutoff_nodes, vec![ConeNodeId(1)]);

    // Wave 5 (epoch 63): supplying unrelated root 6 restores 6 & 7 cleanly.
    let rep5 = eng.commit_wave(
        &mut heap,
        63,
        vec![(ConeNodeId(6), OwnedWord::int(9))],
        eval_clamp1,
    )?;
    assert_eq!(rep5.evaluated_nodes, vec![ConeNodeId(7)]);
    assert_eq!(cached_int(&eng, &heap, 7)?, Some(16));

    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-R4-U1`): verifies incremental `evicted_ancestors` pruning AND
/// amortized `evicted_succs` list compaction (`list.len() > 2 * live`) when
/// evicted leaves under a shared hub are restored one at a time while other
/// entries stay evicted, plus derived-node restore pruning with cached fan-out
/// (`live_objects() == 0`).
#[test]
fn r5_r4_u1_incremental_restore_pruning_and_succ_list_compaction() -> TestResult {
    // Shared hub: 0 -> 1(clamp 10) -> {2, 3, 4, 5}, plus individual roots 6..=9 -> 2..=5,
    // and unrelated evicted component 10 -> 11.
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 1, 0),
            spec(2, 2, 0),
            spec(3, 2, 1),
            spec(4, 2, 2),
            spec(5, 2, 3),
            spec(6, 0, 1),
            spec(7, 0, 2),
            spec(8, 0, 3),
            spec(9, 0, 4),
            spec(10, 0, 5),
            spec(11, 1, 1),
        ],
        vec![
            edge(0, 1),
            edge(1, 2),
            edge(1, 3),
            edge(1, 4),
            edge(1, 5),
            edge(6, 2),
            edge(7, 3),
            edge(8, 4),
            edge(9, 5),
            edge(10, 11),
        ],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph);

    // Seed all 12 nodes at epoch 1.
    eng.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(0), OwnedWord::int(15)),
            (ConeNodeId(6), OwnedWord::int(1)),
            (ConeNodeId(7), OwnedWord::int(2)),
            (ConeNodeId(8), OwnedWord::int(3)),
            (ConeNodeId(9), OwnedWord::int(4)),
            (ConeNodeId(10), OwnedWord::int(9)),
        ],
        eval_clamp1,
    )?;
    // Touch 0, 1, 6, 7, 8, 9 at epoch 60 (unchanged 6..=9 cut off; 0=16 cuts off at 1),
    // leaving leaves 2..=5 and unrelated 10 -> 11 at epoch 1.
    eng.commit_wave(
        &mut heap,
        60,
        vec![
            (ConeNodeId(0), OwnedWord::int(16)),
            (ConeNodeId(6), OwnedWord::int(1)),
            (ConeNodeId(7), OwnedWord::int(2)),
            (ConeNodeId(8), OwnedWord::int(3)),
            (ConeNodeId(9), OwnedWord::int(4)),
        ],
        eval_clamp1,
    )?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 6); // 2, 3, 4, 5, 10, 11 evicted.

    // Restore leaves 2, 3, 4 one at a time via unchanged roots 6, 7, 8:
    // hub 1's `evicted_succs` drops live 4 -> 3 -> 2 -> 1 (`len == 4 > 2 * 1` compacts!).
    for (step, (root, leaf)) in [(6u32, 2u32), (7, 3), (8, 4)].into_iter().enumerate() {
        let rep = eng.commit_wave(
            &mut heap,
            61 + step as u64,
            vec![(ConeNodeId(root), OwnedWord::int((step + 1) as i64))],
            eval_clamp1,
        )?;
        assert_eq!(rep.evaluated_nodes, vec![ConeNodeId(leaf)]);
        assert_eq!(
            cached_int(&eng, &heap, leaf)?,
            Some(10 + (step + 1) as i64 + i64::from(leaf))
        );
    }
    // Restoring the last leaf (5) via root 9 empties hub 1 and prunes 0 -> 1 while 10 -> 11 stays evicted.
    let rep_last = eng.commit_wave(
        &mut heap,
        64,
        vec![(ConeNodeId(9), OwnedWord::int(4))],
        eval_clamp1,
    )?;
    assert_eq!(rep_last.evaluated_nodes, vec![ConeNodeId(5)]);
    assert_eq!(cached_int(&eng, &heap, 5)?, Some(19));

    // Early cutoff on root 0 now skips the pruned hub and evaluates ONLY node 1.
    let rep_cut = eng.commit_wave(
        &mut heap,
        65,
        vec![(ConeNodeId(0), OwnedWord::int(17))],
        eval_clamp1,
    )?;
    assert_eq!(rep_cut.evaluated_nodes, vec![ConeNodeId(1)]);
    assert_eq!(rep_cut.cutoff_nodes, vec![ConeNodeId(1)]);
    assert_eq!(cached_int(&eng, &heap, 10)?, None);
    assert_eq!(cached_int(&eng, &heap, 11)?, None);

    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-R4-U1`): a restore-only predecessor that still has an evicted
/// successor must stay in `evicted_ancestors` (`evicted_succs_live > 0`), so a
/// later unchanged-input wave on its root still restores that successor.
#[test]
fn r5_r4_u1_restored_node_with_evicted_successor_stays_in_ancestor_set() -> TestResult {
    // 0 -> 1(clamp 10) -> {3, 4}, 2 -> 3 -> 6, 5 -> 6.
    let graph = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0),
            spec(1, 1, 0),
            spec(2, 0, 1),
            spec(3, 2, 0),
            spec(4, 2, 1),
            spec(5, 0, 2),
            spec(6, 3, 0),
        ],
        vec![
            edge(0, 1),
            edge(1, 3),
            edge(1, 4),
            edge(2, 3),
            edge(3, 6),
            edge(5, 6),
        ],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph);
    let wave = |eng: &mut DirtyConeEngine, heap: &mut RtHeap, epoch: u64, d: &[(u32, i64)]| {
        let deltas = d
            .iter()
            .map(|&(id, v)| (ConeNodeId(id), OwnedWord::int(v)))
            .collect();
        eng.commit_wave(heap, epoch, deltas, eval_clamp1)
    };

    // Epoch 1: 1=10, 3=10+1+3=14, 4=14, 6=14+2+6=22.
    wave(&mut eng, &mut heap, 1, &[(0, 15), (2, 1), (5, 2)])?;
    // Epoch 60 touches 0, 2 (unchanged), 5, 6 and 3 (read by 6); 1 and 4 stay at epoch 1.
    wave(&mut eng, &mut heap, 60, &[(0, 15), (2, 1), (5, 3)])?;
    assert_eq!(eng.evict_older_than(&mut heap, 50)?, 2); // 1 and 4 evicted.

    // Root 2 changes: 3 needs evicted 1 (restore-only); 4 stays evicted.
    let rep = wave(&mut eng, &mut heap, 61, &[(2, 2)])?;
    assert_eq!(
        rep.evaluated_nodes,
        vec![ConeNodeId(1), ConeNodeId(3), ConeNodeId(6)]
    );
    assert_eq!(cached_int(&eng, &heap, 4)?, None);

    // Unchanged root 0 must still reach evicted 4 through restored 1.
    let rep = wave(&mut eng, &mut heap, 62, &[(0, 15)])?;
    assert_eq!(rep.evaluated_nodes, vec![ConeNodeId(4)]);
    assert_eq!(cached_int(&eng, &heap, 4)?, Some(14));

    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// `#1077` (`R5-R2-U1`, `R5-R2-U2`): end-to-end `compile_source` must NEVER
/// classify oscillating user-shadowed `max`/`bitOr`/`int.max` loops or
/// loop-local closure captures as `IterationOrder::Fix(_)`.
#[test]
fn r5_r2_u1_u2_compile_source_downgrades_shadowed_and_capturing_loops() -> TestResult {
    let cases = [
        r#"
max(a: int[0..=10], b: int[0..=10]) -> int[0..=10] = b;
f() -> int[0..=10] = (loop {
    initial x: int[0..=10] = 0;
    initial y: int[0..=10] = 10;
    x' = max(x, y);
    y' = max(y, x);
    until x' == x && y' == y;
}).x;
"#,
        r#"
f() -> bool = (loop {
    initial a = false;
    initial b = false;
    local g = () -> !a;
    a' = a || true;
    b' = b || g();
    until a' == a && b' == b;
}).b;
"#,
    ];
    for src in cases {
        let out = compile_source("r5_r2_a.zed", src, CompileConfig::default())?;
        assert!(
            !out.has_errors(),
            "unexpected compile errors:\n{src}\ndiags: {:?}",
            out.diagnostics
        );
        assert!(
            !out.staged.typed.fix_classifications().is_empty(),
            "expected at least one loop classification:\n{src}"
        );
        for cls in out.staged.typed.fix_classifications().values() {
            assert_eq!(
                cls.order,
                IterationOrder::Gen,
                "end-to-end compile_source must assign IterationOrder::Gen:\n{src}"
            );
        }
    }
    Ok(())
}
