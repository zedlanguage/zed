//! Round-2 `#1077` atomicity, byte-budget pre-check, epoch-eviction isolation,
//! `TraceOrderCert` round-trip, and empty-wave cross-heap regression tests for
//! `R5-02b/dirty-cone`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    NodeMode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{
    ArenaPolicy, FactAddr, FactDomain, FactHasher, MemoArena, MemoError, MemoLimits, OwnedWord,
    RtHeap,
};
use zed_span::Span;
use zed_verify::{Grade, TraceOrderCert, TraceOrderError};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, VersionRank,
    ZirType, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn addr_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

fn spec(id: u32, epoch: u64, step: u64, mode: NodeMode) -> ConeNodeSpec {
    ConeNodeSpec {
        id: ConeNodeId(id),
        fact_addr: addr_for(u64::from(id) + 1),
        rank: VersionRank::new(epoch, step),
        mode,
        zir_value: None,
    }
}

fn edge(src: u32, dst: u32) -> ConeEdgeSpec {
    ConeEdgeSpec {
        src: ConeNodeId(src),
        dst: ConeNodeId(dst),
    }
}

fn rope_text(engine: &DirtyConeEngine, heap: &RtHeap, id: u32) -> Result<String, Box<dyn Error>> {
    let (wref, _) = engine
        .get_value(heap, ConeNodeId(id))?
        .ok_or("missing node value")?;
    Ok(heap.inspect_rope_to_string(wref)?)
}

fn eval_prefix_rope(
    id: ConeNodeId,
    preds: &[OwnedWord],
    heap: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let first = heap
        .inspect_rope_to_string(preds[0].as_ref(heap).map_err(MemoError::Heap)?)
        .map_err(MemoError::Heap)?;
    Ok(heap
        .alloc_rope_str_owned(&format!("n{}:{first}", id.0))
        .map_err(MemoError::Heap)?)
}

fn bytes_for_entries(count: usize) -> usize {
    let heap = RtHeap::new();
    let mut arena = MemoArena::new();
    for i in 0..count {
        let _ = arena.insert_with_digest(
            &heap,
            addr_for(i as u64 + 10_000),
            OwnedWord::unit(),
            FactAddr::ZERO,
            0,
        );
    }
    arena.stats().bytes_used
}

#[test]
fn mid_wave_budget_exceeded_is_fully_atomic_on_fresh_and_existing_caches() -> TestResult {
    let mut heap = RtHeap::new();
    let (b2, b3) = (bytes_for_entries(2), bytes_for_entries(3));
    let (b5, b6) = (bytes_for_entries(5), bytes_for_entries(6));
    assert!(b2 < b3 && b5 < b6);

    // (a) Fresh 3-node chain `0 -> 1 -> 2` with max_bytes(b2): fits 2 entries,
    // rejects 3rd (b3) BEFORE mutating `arena`, leaving `arena.len() == 0` and 0 leaks.
    let chain = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0, NodeMode::Monotone),
            spec(1, 1, 0, NodeMode::Monotone),
            spec(2, 2, 0, NodeMode::Monotone),
        ],
        vec![edge(0, 1), edge(1, 2)],
    )?;
    let mut fresh_eng = DirtyConeEngine::with_config(
        chain,
        MemoLimits::unbounded().with_max_bytes(b2),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    let r0 = heap.alloc_rope_str_owned("seed")?;
    let err_a = fresh_eng.commit_wave(&mut heap, 1, vec![(ConeNodeId(0), r0)], eval_prefix_rope);
    assert!(matches!(
        err_a,
        Err(DirtyConeError::Memo(MemoError::BudgetExceeded {
            requested_bytes,
            limit_bytes
        })) if requested_bytes == b3 && limit_bytes == b2
    ));
    assert_eq!(fresh_eng.arena().len(), 0);
    assert_eq!(fresh_eng.stats().wave_count, 0);
    assert_eq!(fresh_eng.stats().last_epoch, None);
    assert_eq!(heap.live_objects(), 0);

    // (b) Two-branch graph (`0 -> 2`, `1 -> 3`) under max_bytes(b2):
    // Wave 1 caches `{0, 2}` (b2 <= b2).
    // Wave 2 updates existing Node(0) AND activates fresh Node(1) -> 3rd entry (b3 > b2).
    // Must reject BEFORE mutating Node(0), preventing glitch & broken early cutoff on retry!
    let two_branch = DirtyConeGraph::new(
        vec![
            spec(0, 0, 0, NodeMode::Monotone),
            spec(1, 0, 1, NodeMode::Monotone),
            spec(2, 1, 0, NodeMode::Monotone),
            spec(3, 1, 1, NodeMode::Monotone),
        ],
        vec![edge(0, 2), edge(1, 3)],
    )?;
    let mut eng = DirtyConeEngine::with_config(
        two_branch.clone(),
        MemoLimits::unbounded().with_max_bytes(b2),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    let w1_in = heap.alloc_rope_str_owned("v1")?;
    eng.commit_wave(&mut heap, 1, vec![(ConeNodeId(0), w1_in)], eval_prefix_rope)?;
    assert_eq!(eng.arena().len(), 2);
    assert_eq!(rope_text(&eng, &heap, 0)?, "v1");
    assert_eq!(rope_text(&eng, &heap, 2)?, "n2:v1");

    let w2_n0 = heap.alloc_rope_str_owned("v2")?;
    let w2_n1 = heap.alloc_rope_str_owned("overflow")?;
    let err_b = eng.commit_wave(
        &mut heap,
        2,
        vec![(ConeNodeId(0), w2_n0), (ConeNodeId(1), w2_n1)],
        eval_prefix_rope,
    );
    assert!(matches!(
        err_b,
        Err(DirtyConeError::Memo(MemoError::BudgetExceeded {
            requested_bytes,
            limit_bytes
        })) if requested_bytes == b3 && limit_bytes == b2
    ));
    assert_eq!(eng.arena().len(), 2);
    assert_eq!(eng.stats().wave_count, 1);
    assert_eq!(eng.stats().last_epoch, Some(1));
    assert_eq!(rope_text(&eng, &heap, 0)?, "v1");
    assert_eq!(rope_text(&eng, &heap, 2)?, "n2:v1");

    // Retrying Wave 2 with valid update to Node(0) only must propagate cleanly (no stale cutoff!).
    let w2_retry = heap.alloc_rope_str_owned("v2")?;
    let rep = eng.commit_wave(
        &mut heap,
        2,
        vec![(ConeNodeId(0), w2_retry)],
        eval_prefix_rope,
    )?;
    assert_eq!(rep.evaluated_nodes, vec![ConeNodeId(2)]);
    assert_eq!(rope_text(&eng, &heap, 0)?, "v2");
    assert_eq!(rope_text(&eng, &heap, 2)?, "n2:v2");

    let mut oracle = DirtyConeEngine::new(two_branch);
    let oracle_in = heap.alloc_rope_str_owned("v2")?;
    oracle.commit_wave(
        &mut heap,
        2,
        vec![(ConeNodeId(0), oracle_in)],
        eval_prefix_rope,
    )?;
    assert_eq!(
        eng.snapshot_all_outputs(&heap)?,
        oracle.snapshot_all_outputs(&heap)?
    );

    // (c) Table-growth doubling boundary (`cap = 8 -> 16` at 6th entry: b5 fits, b6 > b5).
    let six_nodes: Vec<ConeNodeSpec> = (0..6u32)
        .map(|i| spec(i, 0, u64::from(i), NodeMode::Monotone))
        .collect();
    let six_graph = DirtyConeGraph::new(six_nodes, vec![])?;
    let mut grow_eng = DirtyConeEngine::with_config(
        six_graph,
        MemoLimits::unbounded().with_max_bytes(b5),
        ArenaPolicy::Standard,
    );
    let five: Vec<(ConeNodeId, OwnedWord)> = (0..5u32)
        .map(|i| (ConeNodeId(i), OwnedWord::int(i64::from(i))))
        .collect();
    grow_eng.commit_wave(&mut heap, 1, five, eval_prefix_rope)?;
    assert_eq!(grow_eng.arena().len(), 5);
    let err_c = grow_eng.commit_wave(
        &mut heap,
        2,
        vec![
            (ConeNodeId(0), OwnedWord::int(99)),
            (ConeNodeId(5), OwnedWord::int(5)),
        ],
        eval_prefix_rope,
    );
    assert!(matches!(
        err_c,
        Err(DirtyConeError::Memo(MemoError::BudgetExceeded {
            requested_bytes,
            limit_bytes
        })) if requested_bytes == b6 && limit_bytes == b5
    ));
    assert_eq!(grow_eng.arena().len(), 5);
    assert_eq!(
        grow_eng
            .get_value(&heap, ConeNodeId(0))?
            .and_then(|(r, _)| r.as_word().as_int()),
        Some(0)
    );

    eng.release_all(&mut heap)?;
    oracle.release_all(&mut heap)?;
    grow_eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn failed_wave_does_not_pollute_last_accessed_epoch_for_eviction() -> TestResult {
    // Diamond + N-shaped DAG (`0 -> {2,3}`, `1 -> 4`, `{2,3,4} -> 5`, `4 -> 6`, `{5,6} -> 7`).
    let nodes = vec![
        spec(0, 0, 0, NodeMode::Monotone),
        spec(1, 0, 1, NodeMode::Monotone),
        spec(2, 1, 0, NodeMode::Monotone),
        spec(3, 1, 1, NodeMode::Monotone),
        spec(4, 1, 2, NodeMode::Monotone),
        spec(5, 2, 0, NodeMode::CalmBarrier),
        spec(6, 2, 1, NodeMode::Monotone),
        spec(7, 3, 0, NodeMode::Monotone),
    ];
    let edges = vec![
        edge(0, 2),
        edge(0, 3),
        edge(1, 4),
        edge(2, 5),
        edge(3, 5),
        edge(4, 5),
        edge(4, 6),
        edge(5, 7),
        edge(6, 7),
    ];
    let graph = DirtyConeGraph::new(nodes, edges)?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph.clone());

    let eval_join = |id: ConeNodeId,
                     preds: &[OwnedWord],
                     h: &mut RtHeap|
     -> Result<OwnedWord, DirtyConeError> {
        let mut parts = Vec::with_capacity(preds.len());
        for p in preds {
            let s = h
                .inspect_rope_to_string(p.as_ref(h).map_err(MemoError::Heap)?)
                .map_err(MemoError::Heap)?;
            parts.push(s);
        }
        Ok(
            h.alloc_rope_str_owned(&format!("n{}({})", id.0, parts.join("+")))
                .map_err(MemoError::Heap)?,
        )
    };

    // Wave 1 (`epoch = 1`): initialize all 8 nodes with heap Ropes.
    let (r0, r1) = (
        heap.alloc_rope_str_owned("x0")?,
        heap.alloc_rope_str_owned("x1")?,
    );
    eng.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), r0), (ConeNodeId(1), r1)],
        eval_join,
    )?;
    assert_eq!(eng.arena().len(), 8);

    // Wave 2 (`epoch = 100`): update Node(0), read unchanged predecessor Node(4) in eval_node(5),
    // then fail inside eval(5). Must NOT advance Node(4).last_accessed_epoch to 100!
    let r0_new = heap.alloc_rope_str_owned("x0_v2")?;
    let err = eng.commit_wave(&mut heap, 100, vec![(ConeNodeId(0), r0_new)], |id, p, h| {
        if id == ConeNodeId(5) {
            Err(DirtyConeError::EvalFailed {
                id,
                detail: "injected fault".to_string(),
            })
        } else {
            eval_join(id, p, h)
        }
    });
    assert!(matches!(
        err,
        Err(DirtyConeError::EvalFailed {
            id: ConeNodeId(5),
            ..
        })
    ));
    assert_eq!(eng.stats().last_epoch, Some(1));

    // ALL 8 entries must still be at epoch 1 and evicted cleanly by `evict_older_than(50)`!
    let evicted = eng.evict_older_than(&mut heap, 50)?;
    assert_eq!(evicted, 8);
    assert_eq!(eng.arena().len(), 0);
    assert_eq!(heap.live_objects(), 0);

    // Positive counterpart: when Wave 2 (`epoch = 100`) SUCCEEDS reading unchanged Node(4),
    // Phase 2 advances Node(4).last_accessed_epoch to 100 so `evict_older_than(50)` keeps it!
    let mut eng2 = DirtyConeEngine::new(graph);
    let (a0, a1) = (
        heap.alloc_rope_str_owned("a0")?,
        heap.alloc_rope_str_owned("a1")?,
    );
    eng2.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), a0), (ConeNodeId(1), a1)],
        eval_join,
    )?;
    let a0_v2 = heap.alloc_rope_str_owned("a0_v2")?;
    eng2.commit_wave(&mut heap, 100, vec![(ConeNodeId(0), a0_v2)], eval_join)?;
    // Nodes {0, 2, 3, 4(read by 5), 5, 6(read by 7), 7} are at epoch 100; Node {1} remains at epoch 1.
    assert_eq!(eng2.evict_older_than(&mut heap, 50)?, 1);
    assert_eq!(eng2.arena().len(), 7);
    assert!(eng2.get_value(&heap, ConeNodeId(4))?.is_some());
    assert!(eng2.get_value(&heap, ConeNodeId(6))?.is_some());
    assert!(eng2.get_value(&heap, ConeNodeId(1))?.is_none());

    eng2.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn certified_zir_roundtrip_with_unranked_source_and_empty_wave_cross_heap() -> TestResult {
    // Build a valid ZirModule where `v_mid` references an unranked constant `c_one` as
    // `entry.source`, while `v_out` references ranked `v_mid`.
    let mut interner = Interner::new();
    let entry_sym = interner.intern("entry");
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, region, params) =
        b.begin_function(entry_sym, &[ParamSpec::new(int_f.clone())], true, s)?;
    let v_x = params[0];
    let (_, c_one) = b.emit_const(region, ConstVal::Int(Int::from(1)), int_f.clone(), s)?;
    let (_, v_mid) = b.emit_prim(region, PrimOp::Add, &[v_x, c_one], int_f.clone(), s)?;
    let (_, v_out) = b.emit_prim(region, PrimOp::Add, &[v_mid, c_one], int_f, s)?;
    b.set_region_results(region, &[v_out])?;
    b.set_entry(fid);
    let mut module = b.finish();
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            v_mid,
            Some(c_one),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            v_out,
            Some(v_mid),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ];
    let cert = TraceOrderCert::new(
        alpha_hash_module(&module, &interner)?,
        vec![],
        vec![],
        vec![],
    );

    // Under strict `R5-U1` `L6` parity, unranked `entry.source = Some(c_one)` fails closed.
    assert!(matches!(
        DirtyConeGraph::from_certified_zir(&module, &cert, &interner),
        Err(DirtyConeError::TraceOrder(
            TraceOrderError::UnrankedSource {
                value,
                source_value,
            }
        )) if value == v_mid && source_value == c_one
    ));

    // Ground `v_mid` with `source: None` (keeping `v_out` -> `v_mid`) and re-hash.
    module.ddg_ranks[0].source = None;
    let cert = TraceOrderCert::new(
        alpha_hash_module(&module, &interner)?,
        vec![],
        vec![],
        vec![],
    );

    // `from_certified_zir` -> `attach_trace_order_cert` round-trip must succeed (`Grade::Proved`).
    let mut g = DirtyConeGraph::from_certified_zir(&module, &cert, &interner)?;
    assert_eq!(g.node_count(), 2);
    assert_eq!(g.edge_count(), 1);
    let rep = g.attach_trace_order_cert(&module, &cert, &interner)?;
    assert_eq!(rep.grade, Grade::Proved);

    // Removing the ranked edge `v_mid -> v_out` still fails closed.
    let mut missing_ranked = DirtyConeGraph::new(g.nodes().to_vec(), vec![])?;
    assert!(matches!(
        missing_ranked.attach_trace_order_cert(&module, &cert, &interner),
        Err(DirtyConeError::CertRankMismatch {
            id: ConeNodeId(1),
            ..
        })
    ));

    // Empty wave (`deltas = vec![]`) against a different RtHeap fails closed with HeapMismatch.
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let mut eng = DirtyConeEngine::new(g);
    let bind_val = heap_a.alloc_rope_str_owned("heap-a-bound")?;
    eng.commit_wave(
        &mut heap_a,
        1,
        vec![(ConeNodeId(0), bind_val)],
        eval_prefix_rope,
    )?;
    let stats_before = eng.stats();
    let empty_err = eng.commit_wave(&mut heap_b, 2, vec![], eval_prefix_rope);
    assert!(matches!(
        empty_err,
        Err(DirtyConeError::Memo(MemoError::HeapMismatch))
    ));
    assert_eq!(eng.stats(), stats_before);

    eng.release_all(&mut heap_a)?;
    assert_eq!((heap_a.live_objects(), heap_b.live_objects()), (0, 0));
    Ok(())
}
