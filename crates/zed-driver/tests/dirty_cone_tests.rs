//! Comprehensive unit, property, `TraceOrderCert`, deterministic replay,
//! zero-leak RC, and 4-way differential parity tests for `R5-02b/dirty-cone`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    DirtyConeReplayLog, MAX_STANDALONE_AOT_BYTES, NodeMode, OracleConfig,
    check_all_ranks_consistent, check_edge_version_rank, format_word_canonical,
    verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{
    ArenaPolicy, FactAddr, FactDomain, FactHasher, MemoError, MemoLimits, OwnedWord, RtContext,
    RtHeap,
};
use zed_span::Span;
use zed_verify::{Grade, TraceOrderCert, TraceOrderError};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, ValueId,
    VersionRank, ZirModule, ZirType, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;
type ZirFixture = (Interner, ZirModule, TraceOrderCert, Vec<ValueId>);

macro_rules! assert_err {
    ($expr:expr, $pat:pat) => {
        assert!(matches!($expr, Err($pat)));
    };
}

fn addr_for(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

fn node_spec(id: u32, epoch: u64, step: u64, mode: NodeMode) -> ConeNodeSpec {
    ConeNodeSpec {
        id: ConeNodeId(id),
        fact_addr: addr_for(u64::from(id) + 1),
        rank: VersionRank::new(epoch, step),
        mode,
        zir_value: None,
    }
}

fn vr(epoch: u64, step: u64) -> VersionRank {
    VersionRank::new(epoch, step)
}

fn ids(xs: &[u32]) -> Vec<ConeNodeId> {
    xs.iter().copied().map(ConeNodeId).collect()
}

fn int_deltas(xs: &[(u32, i64)]) -> Vec<(ConeNodeId, OwnedWord)> {
    xs.iter()
        .map(|&(id, v)| (ConeNodeId(id), OwnedWord::int(v)))
        .collect()
}

fn edges_of(pairs: &[(u32, u32)]) -> Vec<ConeEdgeSpec> {
    pairs.iter().map(|&(s, d)| edge(s, d)).collect()
}

fn cached_int(e: &DirtyConeEngine, h: &RtHeap, id: u32) -> Result<Option<i64>, DirtyConeError> {
    Ok(e.get_value(h, ConeNodeId(id))?
        .and_then(|(r, _)| r.as_word().as_int()))
}

fn eval_rope(id: ConeNodeId, _: &[OwnedWord], h: &mut RtHeap) -> Result<OwnedWord, DirtyConeError> {
    Ok(h.alloc_rope_str_owned(&format!("v{}", id.0))
        .map_err(MemoError::Heap)?)
}

fn edge(src: u32, dst: u32) -> ConeEdgeSpec {
    ConeEdgeSpec {
        src: ConeNodeId(src),
        dst: ConeNodeId(dst),
    }
}

fn zir_node(id: u32, step: u64, v: ValueId) -> ConeNodeSpec {
    ConeNodeSpec {
        id: ConeNodeId(id),
        fact_addr: addr_for(u64::from(id) + 10),
        rank: VersionRank::new(0, step),
        mode: NodeMode::Monotone,
        zir_value: Some(v),
    }
}

const DIAMOND_EDGES: &[(u32, u32)] = &[
    (0, 2),
    (0, 3),
    (1, 4),
    (2, 5),
    (3, 5),
    (4, 5),
    (4, 6),
    (5, 7),
    (6, 7),
];

fn build_diamond_n_graph() -> Result<DirtyConeGraph, DirtyConeError> {
    // Inputs: 0 (x0), 1 (x1); Layer 1: 2, 3, 4; Layer 2: 5 (CalmBarrier), 6; Layer 3: 7.
    let nodes = vec![
        node_spec(0, 0, 0, NodeMode::Monotone),
        node_spec(1, 0, 1, NodeMode::Monotone),
        node_spec(2, 1, 0, NodeMode::Monotone),
        node_spec(3, 1, 1, NodeMode::Monotone),
        node_spec(4, 1, 2, NodeMode::Monotone),
        node_spec(5, 2, 0, NodeMode::CalmBarrier),
        node_spec(6, 2, 1, NodeMode::Monotone),
        node_spec(7, 3, 0, NodeMode::Monotone),
    ];
    DirtyConeGraph::new(nodes, edges_of(DIAMOND_EDGES))
}

fn eval_diamond_n(
    id: ConeNodeId,
    preds: &[OwnedWord],
    _heap: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let int_at = |i: usize| preds.get(i).and_then(OwnedWord::as_int).unwrap_or(0);
    let val = match id.0 {
        2 => int_at(0) + 1,
        3 => int_at(0) * 2,
        4 => int_at(0).clamp(0, 10),
        5 => int_at(0) + int_at(1) + int_at(2),
        6 => int_at(0) * 10,
        7 => int_at(0) + int_at(1),
        _ => {
            return Err(DirtyConeError::EvalFailed {
                id,
                detail: "unexpected node id".to_string(),
            });
        }
    };
    Ok(OwnedWord::int(val))
}

fn build_certified_zir_fixture() -> Result<ZirFixture, Box<dyn Error>> {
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
    let (_, c_two) = b.emit_const(region, ConstVal::Int(Int::from(2)), int_f.clone(), s)?;
    let (_, v_out) = b.emit_prim(region, PrimOp::Mul, &[v_mid, c_two], int_f, s)?;
    b.set_region_results(region, &[v_out])?;
    b.set_entry(fid);
    let mut module = b.finish();
    module.ddg_ranks = vec![
        ValueDdgRank::new(v_x, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            v_mid,
            Some(v_x),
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
    let alpha = alpha_hash_module(&module, &interner)?;
    let cert = TraceOrderCert::new(alpha, vec![], vec![], vec![]);
    Ok((interner, module, cert, vec![v_x, v_mid, v_out]))
}

#[test]
fn graph_validation_and_rank_consistency_edges() -> TestResult {
    assert!(check_edge_version_rank(vr(0, 1), vr(0, 2)));
    assert!(check_edge_version_rank(vr(0, 99), vr(1, 0)));
    assert!(!check_edge_version_rank(vr(1, 0), vr(1, 0)));
    assert!(!check_edge_version_rank(vr(2, 0), vr(1, 9)));

    let valid_nodes = vec![
        node_spec(0, 0, 0, NodeMode::Monotone),
        node_spec(1, 0, 1, NodeMode::CalmBarrier),
    ];
    let valid_edges = vec![edge(0, 1)];
    assert!(check_all_ranks_consistent(&valid_nodes, &valid_edges));
    assert!(!check_all_ranks_consistent(&valid_nodes, &[edge(1, 0)]));
    assert!(!check_all_ranks_consistent(&valid_nodes, &[edge(9, 1)]));
    assert!(!check_all_ranks_consistent(&valid_nodes, &[edge(0, 9)]));

    let g = DirtyConeGraph::new(valid_nodes.clone(), valid_edges)?;
    assert_eq!((g.node_count(), g.edge_count()), (2, 1));
    assert_eq!(g.sinks(), &[ConeNodeId(1)]);
    assert!(g.is_sink(ConeNodeId(1)) && !g.is_sink(ConeNodeId(0)) && !g.is_sink(ConeNodeId(9)));
    assert_eq!(g.succs(ConeNodeId(0)), &[ConeNodeId(1)]);
    assert_eq!(g.preds(ConeNodeId(1)), &[ConeNodeId(0)]);
    assert!(g.succs(ConeNodeId(99)).is_empty() && g.preds(ConeNodeId(99)).is_empty());
    assert!(g.check_pair_rank(ConeNodeId(0), ConeNodeId(1)));
    assert!(!g.check_pair_rank(ConeNodeId(1), ConeNodeId(0)));
    assert!(!g.check_pair_rank(ConeNodeId(99), ConeNodeId(1)));
    assert!(!g.check_pair_rank(ConeNodeId(0), ConeNodeId(99)));
    assert!(g.verify_all_edge_ranks() && g.certified_report().is_none());
    assert_ne!(g.graph_digest(), FactAddr::ZERO);

    // Reject OutOfBoundsNode, DuplicateNode, DuplicateFactAddr.
    assert_err!(
        DirtyConeGraph::new(vec![node_spec(5, 0, 0, NodeMode::Monotone)], vec![]),
        DirtyConeError::OutOfBoundsNode {
            id: ConeNodeId(5),
            node_count: 1
        }
    );
    assert_err!(
        DirtyConeGraph::new(
            vec![
                node_spec(0, 0, 0, NodeMode::Monotone),
                node_spec(0, 0, 1, NodeMode::Monotone)
            ],
            vec![],
        ),
        DirtyConeError::DuplicateNode { id: ConeNodeId(0) }
    );
    let mut dup_addr_nodes = valid_nodes.clone();
    dup_addr_nodes[1].fact_addr = dup_addr_nodes[0].fact_addr;
    assert_err!(
        DirtyConeGraph::new(dup_addr_nodes, vec![]),
        DirtyConeError::DuplicateFactAddr {
            first: ConeNodeId(0),
            second: ConeNodeId(1)
        }
    );

    // Reject out-of-bounds edges, self-edge, duplicate edge, backward rank / 2-cycle.
    assert_err!(
        DirtyConeGraph::new(valid_nodes.clone(), vec![edge(5, 1)]),
        DirtyConeError::OutOfBoundsNode {
            id: ConeNodeId(5),
            ..
        }
    );
    assert_err!(
        DirtyConeGraph::new(valid_nodes.clone(), vec![edge(0, 5)]),
        DirtyConeError::OutOfBoundsNode {
            id: ConeNodeId(5),
            ..
        }
    );
    assert_err!(
        DirtyConeGraph::new(valid_nodes.clone(), vec![edge(0, 0)]),
        DirtyConeError::SelfEdge { id: ConeNodeId(0) }
    );
    assert_err!(
        DirtyConeGraph::new(valid_nodes.clone(), vec![edge(0, 1), edge(0, 1)]),
        DirtyConeError::DuplicateEdge {
            src: ConeNodeId(0),
            dst: ConeNodeId(1)
        }
    );
    assert_err!(
        DirtyConeGraph::new(valid_nodes, vec![edge(0, 1), edge(1, 0)]),
        DirtyConeError::RankViolation {
            src: ConeNodeId(1),
            dst: ConeNodeId(0),
            ..
        }
    );
    Ok(())
}

#[test]
fn diamond_n_shaped_glitch_freedom_calm_barrier_and_early_cutoff() -> TestResult {
    let mut heap = RtHeap::new();
    let graph = build_diamond_n_graph()?;
    let mut engine = DirtyConeEngine::new(graph);
    assert_eq!(engine.arena().len(), 0);

    // Wave 1: full initialization of diamond + N-shaped DAG (`x0=3, x1=5`).
    let w1 = engine.commit_wave(&mut heap, 1, int_deltas(&[(1, 5), (0, 3)]), eval_diamond_n)?;
    assert_eq!(w1.evaluated_nodes, ids(&[2, 3, 4, 5, 6, 7]));
    assert_eq!(w1.calm_barriers_fired, ids(&[5]));
    assert!(w1.cutoff_nodes.is_empty() && w1.output_digests.len() == 1);
    assert_eq!(cached_int(&engine, &heap, 7)?, Some(65));

    // Wave 2: identical input `x0=3` cuts off immediately -> 0 evaluations.
    let w2 = engine.commit_wave(&mut heap, 2, int_deltas(&[(0, 3)]), eval_diamond_n)?;
    assert!(
        w2.evaluated_nodes.is_empty()
            && w2.calm_barriers_fired.is_empty()
            && w2.output_digests.is_empty()
    );
    assert_eq!(w2.cutoff_nodes, ids(&[0]));

    // Wave 3: `x1=15` -> `c = clamp(15) = 10` updates ONLY `{4, 5, 6, 7}` (`2, 3` skipped!).
    let w3 = engine.commit_wave(&mut heap, 3, int_deltas(&[(1, 15)]), eval_diamond_n)?;
    assert_eq!(w3.evaluated_nodes, ids(&[4, 5, 6, 7]));
    assert_eq!(w3.calm_barriers_fired, ids(&[5]));
    assert_eq!(cached_int(&engine, &heap, 7)?, Some(120));

    // Wave 4: `x1=25` -> `c = clamp(25) = 10` (UNCHANGED) -> early cutoff stops `{5, 6, 7}`!
    let w4 = engine.commit_wave(&mut heap, 4, int_deltas(&[(1, 25)]), eval_diamond_n)?;
    assert_eq!(w4.evaluated_nodes, ids(&[4]));
    assert_eq!(w4.cutoff_nodes, ids(&[4]));
    assert!(w4.calm_barriers_fired.is_empty() && w4.output_digests.is_empty());

    // Wave 5: simultaneous edit `(x0=4, x1=2)` -> `d` (`CalmBarrier`) still runs ONCE after `{a,b,c}`.
    let w5 = engine.commit_wave(&mut heap, 5, int_deltas(&[(0, 4), (1, 2)]), eval_diamond_n)?;
    assert_eq!(w5.evaluated_nodes, ids(&[2, 3, 4, 5, 6, 7]));
    assert_eq!(w5.calm_barriers_fired, ids(&[5]));
    assert_eq!(cached_int(&engine, &heap, 7)?, Some(35));

    // Wave 6: empty delta wave advances epoch cleanly.
    let w6 = engine.commit_wave(&mut heap, 6, vec![], eval_diamond_n)?;
    assert_eq!(w6.dirty_cone_size, 0);
    assert!(w6.evaluated_nodes.is_empty());

    assert_eq!(
        (
            engine.stats().wave_count,
            engine.stats().total_calm_barriers
        ),
        (6, 3)
    );
    assert_eq!(engine.evict_older_than(&mut heap, 5)?, 0);
    assert_eq!(engine.release_all(&mut heap)?, 8);
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn multi_wave_authoritative_equivalence_55_waves_heap_and_scalars() -> TestResult {
    // 10-node DAG mixing heap Ropes, Tuples, Arrays, and Int scalars:
    // Inputs: 0 (i0: Int), 1 (i1: Int), 2 (tag: Rope)
    // Layer 1: 3 (clamp(i0, 0..=4)), 4 (i0 + i1), 5 (Rope prefix of tag)
    // Layer 2: 6 (Tuple(n3, n5)), 7 (CalmBarrier Array([n3, n4]))
    // Layer 3: 8 (Tuple(n6, n7) sink 0), 9 (n3 * 100 + n4 sink 1)
    let nodes: Vec<_> = [
        (0, 0, 0, false),
        (1, 0, 1, false),
        (2, 0, 2, false),
        (3, 1, 0, false),
        (4, 1, 1, false),
        (5, 1, 2, false),
        (6, 2, 0, false),
        (7, 2, 1, true),
        (8, 3, 0, false),
        (9, 3, 1, false),
    ]
    .into_iter()
    .map(|(i, e, s, calm)| {
        node_spec(
            i,
            e,
            s,
            if calm {
                NodeMode::CalmBarrier
            } else {
                NodeMode::Monotone
            },
        )
    })
    .collect();
    let edges = edges_of(&[
        (0, 3),
        (0, 4),
        (1, 4),
        (2, 5),
        (3, 6),
        (5, 6),
        (3, 7),
        (4, 7),
        (6, 8),
        (7, 8),
        (3, 9),
        (4, 9),
    ]);
    let graph = DirtyConeGraph::new(nodes, edges)?;
    let mut heap = RtHeap::new();
    let mut inc = DirtyConeEngine::new(graph.clone());

    let eval_rich = |id: ConeNodeId,
                     preds: &[OwnedWord],
                     h: &mut RtHeap|
     -> Result<OwnedWord, DirtyConeError> {
        match id.0 {
            3 => Ok(OwnedWord::int(preds[0].as_int().unwrap_or(0).clamp(0, 4))),
            4 => Ok(OwnedWord::int(
                preds[0].as_int().unwrap_or(0) + preds[1].as_int().unwrap_or(0),
            )),
            5 => {
                let s = h
                    .inspect_rope_to_string(preds[0].as_ref(h).map_err(MemoError::Heap)?)
                    .map_err(MemoError::Heap)?;
                let short: String = s.chars().take(3).collect();
                Ok(h.alloc_rope_str_owned(&short).map_err(MemoError::Heap)?)
            }
            6 | 8 => Ok(h
                .alloc_tuple_owned(&[&preds[0], &preds[1]])
                .map_err(MemoError::Heap)?),
            7 => Ok(h
                .alloc_array_owned(&[&preds[0], &preds[1]])
                .map_err(MemoError::Heap)?),
            9 => Ok(OwnedWord::int(
                preds[0].as_int().unwrap_or(0) * 100 + preds[1].as_int().unwrap_or(0),
            )),
            _ => Err(DirtyConeError::EvalFailed {
                id,
                detail: "unknown".to_string(),
            }),
        }
    };

    let (mut cur_i0, mut cur_i1, mut cur_tag) = (2i64, 10i64, "alpha-0".to_string());
    let full = |h: &mut RtHeap,
                a: i64,
                b: i64,
                t: &str|
     -> Result<Vec<(ConeNodeId, OwnedWord)>, Box<dyn Error>> {
        Ok(vec![
            (ConeNodeId(0), OwnedWord::int(a)),
            (ConeNodeId(1), OwnedWord::int(b)),
            (ConeNodeId(2), h.alloc_rope_str_owned(t)?),
        ])
    };
    let init_d = full(&mut heap, cur_i0, cur_i1, &cur_tag)?;
    inc.commit_wave(&mut heap, 1, init_d, eval_rich)?;

    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let tags = ["alpha-1", "alpha-2", "beta-1", "beta-9", "gamma-0"];

    for wave in 2..=56u64 {
        let mask = (next_u64() % 7) + 1;
        let mut deltas = Vec::new();
        if (mask & 1) != 0 {
            cur_i0 = ((next_u64() % 12) as i64) - 2;
            deltas.push((ConeNodeId(0), OwnedWord::int(cur_i0)));
        }
        if (mask & 2) != 0 {
            cur_i1 = ((next_u64() % 40) as i64) - 10;
            deltas.push((ConeNodeId(1), OwnedWord::int(cur_i1)));
        }
        if (mask & 4) != 0 {
            cur_tag = tags[(next_u64() as usize) % tags.len()].to_string();
            deltas.push((ConeNodeId(2), heap.alloc_rope_str_owned(&cur_tag)?));
        }
        inc.commit_wave(&mut heap, wave, deltas, eval_rich)?;

        let mut fresh = DirtyConeEngine::new(graph.clone());
        let fd = full(&mut heap, cur_i0, cur_i1, &cur_tag)?;
        fresh.commit_wave(&mut heap, wave, fd, eval_rich)?;
        assert_eq!(
            inc.snapshot_all_outputs(&heap)?,
            fresh.snapshot_all_outputs(&heap)?,
            "authoritative equivalence diverged at wave {wave}"
        );
        fresh.release_all(&mut heap)?;
    }

    assert!(inc.stats().total_cutoffs > 0);
    assert_eq!(inc.release_all(&mut heap)?, 10);
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn trace_order_cert_binding_certified_zir_and_fail_closed_rejections() -> TestResult {
    let (interner, module, cert, vals) = build_certified_zir_fixture()?;

    // 1. Construct directly from certified ZIR (`from_certified_zir`).
    let certified_graph = DirtyConeGraph::from_certified_zir(&module, &cert, &interner)?;
    assert_eq!(certified_graph.node_count(), 3);
    assert_eq!(certified_graph.edge_count(), 2);
    assert_eq!(
        certified_graph.certified_report().map(|r| r.grade),
        Some(Grade::Proved)
    );
    assert_ne!(certified_graph.graph_digest(), FactAddr::ZERO);

    let mut heap = RtHeap::new();
    let mut engine = DirtyConeEngine::new(certified_graph);
    assert_eq!(engine.stats().certified_grade, Some(Grade::Proved));
    assert_eq!(engine.stats().cert_digest, Some(cert.cert_digest));
    engine.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), OwnedWord::int(10))],
        |id, preds, _| match id.0 {
            1 => Ok(OwnedWord::int(preds[0].as_int().unwrap_or(0) + 1)),
            2 => Ok(OwnedWord::int(preds[0].as_int().unwrap_or(0) * 2)),
            _ => Ok(OwnedWord::int(0)),
        },
    )?;
    let (res_ref, _) = engine
        .get_value(&heap, ConeNodeId(2))?
        .ok_or("missing certified sink")?;
    assert_eq!(res_ref.as_word().as_int(), Some(22));
    engine.release_all(&mut heap)?;

    // 2. Attach TraceOrderCert onto a manually built matching graph.
    let manual_nodes = vec![
        zir_node(0, 0, vals[0]),
        zir_node(1, 1, vals[1]),
        zir_node(2, 2, vals[2]),
    ];
    let mut manual_graph = DirtyConeGraph::new(manual_nodes.clone(), vec![edge(0, 1), edge(1, 2)])?;
    let rep = manual_graph.attach_trace_order_cert(&module, &cert, &interner)?;
    assert_eq!(rep.grade, Grade::Proved);

    // 3. Adversarial TraceOrderCert rejections:
    let mut bad_digest = cert.clone();
    bad_digest.cert_digest = zed_hash::Digest::ZERO;
    assert_err!(
        DirtyConeGraph::from_certified_zir(&module, &bad_digest, &interner),
        DirtyConeError::TraceOrder(TraceOrderError::DigestMismatch)
    );
    let bad_alpha = TraceOrderCert::new(zed_hash::Digest::ZERO, vec![], vec![], vec![]);
    assert_err!(
        DirtyConeGraph::from_certified_zir(&module, &bad_alpha, &interner),
        DirtyConeError::TraceOrder(TraceOrderError::ModuleAlphaHashMismatch { .. })
    );
    let mut bad_mod = module.clone();
    bad_mod.ddg_ranks[1].version_rank = vr(0, 0);
    let bad_rcert = TraceOrderCert::new(
        alpha_hash_module(&bad_mod, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert_err!(
        DirtyConeGraph::from_certified_zir(&bad_mod, &bad_rcert, &interner),
        DirtyConeError::TraceOrder(TraceOrderError::NonIncreasingVersionRank { .. })
    );
    let mut wrong_rank = manual_nodes.clone();
    wrong_rank[1].rank = vr(0, 5);
    wrong_rank[2].rank = vr(0, 6);
    let mut g_wr = DirtyConeGraph::new(wrong_rank, edges_of(&[(0, 1), (1, 2)]))?;
    assert_err!(
        g_wr.attach_trace_order_cert(&module, &cert, &interner),
        DirtyConeError::CertRankMismatch {
            id: ConeNodeId(1),
            ..
        }
    );
    let mut g_me = DirtyConeGraph::new(manual_nodes.clone(), vec![edge(0, 1)])?;
    assert_err!(
        g_me.attach_trace_order_cert(&module, &cert, &interner),
        DirtyConeError::CertRankMismatch {
            id: ConeNodeId(2),
            ..
        }
    );
    let mut dup_z = manual_nodes.clone();
    dup_z[2].zir_value = Some(vals[1]);
    dup_z[2].rank = vr(0, 1);
    let mut g_dz = DirtyConeGraph::new(dup_z, vec![edge(0, 1)])?;
    assert_err!(
        g_dz.attach_trace_order_cert(&module, &cert, &interner),
        DirtyConeError::CertRankMismatch {
            id: ConeNodeId(2),
            ..
        }
    );
    let mut unk_z = manual_nodes.clone();
    unk_z[2].zir_value = Some(ValueId(999));
    let mut g_uz = DirtyConeGraph::new(unk_z, edges_of(&[(0, 1), (1, 2)]))?;
    assert_err!(
        g_uz.attach_trace_order_cert(&module, &cert, &interner),
        DirtyConeError::CertRankMismatch {
            id: ConeNodeId(2),
            found: None,
            ..
        }
    );
    let mut unmapped = manual_nodes;
    unmapped[2].zir_value = None;
    let mut g_unm = DirtyConeGraph::new(unmapped, edges_of(&[(0, 1), (1, 2)]))?;
    assert_err!(
        g_unm.attach_trace_order_cert(&module, &cert, &interner),
        DirtyConeError::CertRankMismatch {
            id: ConeNodeId(2),
            found: None,
            ..
        }
    );
    let mut g_miss_up = DirtyConeGraph::new(vec![zir_node(0, 1, vals[1])], vec![])?;
    assert_err!(
        g_miss_up.attach_trace_order_cert(&module, &cert, &interner),
        DirtyConeError::CertRankMismatch {
            id: ConeNodeId(0),
            ..
        }
    );

    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn deterministic_wave_replay_and_tamper_detection() -> TestResult {
    // Include an input-only sink (node 8) alongside the diamond graph.
    let mut nodes = build_diamond_n_graph()?.nodes().to_vec();
    nodes.push(node_spec(8, 0, 2, NodeMode::Monotone));
    let graph = DirtyConeGraph::new(nodes, edges_of(DIAMOND_EDGES))?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(graph.clone());
    let mut log = DirtyConeReplayLog::new(&graph);
    assert_eq!(
        (log.graph_digest(), log.chain_tip()),
        (graph.graph_digest(), graph.graph_digest())
    );
    assert!(log.records().is_empty());

    let script: Vec<(u64, Vec<(u32, i64)>)> = vec![
        (1, vec![(0, 3), (1, 5), (8, 99)]),
        (2, vec![(0, 3)]),
        (3, vec![(1, 15)]),
        (4, vec![(1, 25)]),
        (5, vec![(0, 4), (1, 2), (8, 100)]),
    ];
    for (ep, pairs) in &script {
        let rep = eng.commit_wave(&mut heap, *ep, int_deltas(pairs), eval_diamond_n)?;
        log.record_wave(&rep);
    }
    assert_eq!(log.records().len(), script.len());
    assert_eq!(log.verify_chain()?, log.chain_tip());

    let mk = |s: &[(u64, Vec<(u32, i64)>)]| {
        s.iter()
            .map(|(e, p)| (*e, int_deltas(p)))
            .collect::<Vec<_>>()
    };
    let mut fresh = DirtyConeEngine::new(graph.clone());
    let rep = log.replay_and_verify(&mut fresh, &mut heap, mk(&script), eval_diamond_n)?;
    assert_eq!(
        (rep.waves_replayed, rep.chain_tip),
        (script.len(), log.chain_tip())
    );
    assert_eq!(
        eng.snapshot_all_outputs(&heap)?,
        fresh.snapshot_all_outputs(&heap)?
    );
    fresh.release_all(&mut heap)?;

    // Tampers 1-2: corrupted digest and non-monotonic epoch fail verify_chain.
    let mut t1 = log.clone();
    t1.records_mut()[2].record_digest = FactAddr::ZERO;
    assert_err!(
        t1.verify_chain(),
        DirtyConeError::ReplayDivergence { wave_index: 2, .. }
    );
    let mut t2 = log.clone();
    t2.records_mut()[2].epoch = 1;
    assert_err!(
        t2.verify_chain(),
        DirtyConeError::ReplayDivergence { wave_index: 2, .. }
    );

    // Tampers 3-4: mismatched graph digest and wave count fail preconditions.
    let mut e3 = DirtyConeEngine::new(build_diamond_n_graph()?);
    assert_err!(
        log.replay_and_verify(&mut e3, &mut heap, mk(&script), eval_diamond_n),
        DirtyConeError::ReplayDivergence { .. }
    );
    let mut e4 = DirtyConeEngine::new(graph.clone());
    assert_err!(
        log.replay_and_verify(&mut e4, &mut heap, mk(&script[..2]), eval_diamond_n),
        DirtyConeError::ReplayDivergence { .. }
    );

    // Tampers 5-6: modified input digest and modified epoch fail wave match.
    let (mut mod_in, mut mod_ep) = (script.clone(), script.clone());
    mod_in[0].1[0].1 = 999;
    mod_ep[1].0 = 20;
    for (idx, bad) in [(0usize, mod_in), (1, mod_ep)] {
        let mut e = DirtyConeEngine::new(graph.clone());
        let r = log.replay_and_verify(&mut e, &mut heap, mk(&bad), eval_diamond_n);
        assert!(
            matches!(r, Err(DirtyConeError::ReplayDivergence { wave_index, .. }) if wave_index == idx)
        );
        e.release_all(&mut heap)?;
    }

    // Tampers 7-8: divergent output and divergent cutoff schedule caught immediately.
    let mut e7 = DirtyConeEngine::new(graph.clone());
    let r7 = log.replay_and_verify(&mut e7, &mut heap, mk(&script), |id, p, h| {
        let v = eval_diamond_n(id, p, h)?;
        Ok(if id == ConeNodeId(7) {
            OwnedWord::int(v.as_int().unwrap_or(0) + 1)
        } else {
            v
        })
    });
    assert_err!(r7, DirtyConeError::ReplayDivergence { wave_index: 0, .. });
    e7.release_all(&mut heap)?;

    let mut e8 = DirtyConeEngine::new(graph.clone());
    let r8 = log.replay_and_verify(&mut e8, &mut heap, mk(&script), |id, p, h| {
        if id == ConeNodeId(4) && p[0].as_int() == Some(25) {
            Ok(OwnedWord::int(11))
        } else {
            eval_diamond_n(id, p, h)
        }
    });
    assert_err!(r8, DirtyConeError::ReplayDivergence { wave_index: 3, .. });
    e8.release_all(&mut heap)?;

    // Tamper 9: evaluator error mid-replay releases remaining heap handles cleanly.
    let mut e9 = DirtyConeEngine::new(graph);
    let mut wave_with_heap = mk(&script);
    wave_with_heap[4].1[2] = (
        ConeNodeId(8),
        heap.alloc_rope_str_owned("must-release-on-err")?,
    );
    let r9 = log.replay_and_verify(&mut e9, &mut heap, wave_with_heap, |id, p, h| {
        if id == ConeNodeId(5) {
            Err(DirtyConeError::EvalFailed {
                id,
                detail: "injected fault".to_string(),
            })
        } else {
            eval_diamond_n(id, p, h)
        }
    });
    assert_err!(
        r9,
        DirtyConeError::EvalFailed {
            id: ConeNodeId(5),
            ..
        }
    );
    e9.release_all(&mut heap)?;

    let dummy_rep = eng.commit_wave(&mut heap, 99, vec![], eval_diamond_n)?;
    assert_err!(
        log.verify_wave_match(99, &dummy_rep),
        DirtyConeError::ReplayDivergence { wave_index: 99, .. }
    );
    eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn error_paths_budget_limits_cryptosafe_and_zero_leaks() -> TestResult {
    let graph = build_diamond_n_graph()?;
    let mut heap = RtHeap::new();
    let mut engine = DirtyConeEngine::with_config(
        graph.clone(),
        MemoLimits::unbounded(),
        ArenaPolicy::CryptoWipeOnDrop,
    );

    // OutOfBoundsNode, DeltaTargetsDerivedNode, DuplicateDelta release heap handles cleanly.
    assert_err!(
        engine.get_value(&heap, ConeNodeId(99)),
        DirtyConeError::OutOfBoundsNode {
            id: ConeNodeId(99),
            ..
        }
    );
    let s1 = heap.alloc_rope_str_owned("oob-delta")?;
    assert_err!(
        engine.commit_wave(&mut heap, 1, vec![(ConeNodeId(99), s1)], eval_diamond_n),
        DirtyConeError::OutOfBoundsNode {
            id: ConeNodeId(99),
            ..
        }
    );
    let s2 = heap.alloc_rope_str_owned("derived-target")?;
    assert_err!(
        engine.commit_wave(&mut heap, 1, vec![(ConeNodeId(2), s2)], eval_diamond_n),
        DirtyConeError::DeltaTargetsDerivedNode { id: ConeNodeId(2) }
    );
    let (s3, s4) = (
        heap.alloc_rope_str_owned("dup-a")?,
        heap.alloc_rope_str_owned("dup-b")?,
    );
    assert_err!(
        engine.commit_wave(
            &mut heap,
            1,
            vec![(ConeNodeId(0), s3), (ConeNodeId(0), s4)],
            eval_diamond_n
        ),
        DirtyConeError::DuplicateDelta { id: ConeNodeId(0) }
    );

    // MissingInputValue when only x0 is initialized and node 5 also needs c (from x1).
    let s5 = heap.alloc_rope_str_owned("only-x0")?;
    assert_err!(
        engine.commit_wave(&mut heap, 1, vec![(ConeNodeId(0), s5)], eval_rope),
        DirtyConeError::MissingInputValue { id: ConeNodeId(4) }
    );
    engine.release_all(&mut heap)?;

    // NonMonotonicEpoch rejected cleanly after epoch 5.
    engine.commit_wave(&mut heap, 5, int_deltas(&[(0, 1), (1, 1)]), eval_diamond_n)?;
    let s6 = heap.alloc_rope_str_owned("stale-epoch")?;
    assert_err!(
        engine.commit_wave(&mut heap, 5, vec![(ConeNodeId(0), s6)], eval_diamond_n),
        DirtyConeError::NonMonotonicEpoch {
            last_epoch: 5,
            given_epoch: 5
        }
    );

    // ClosureNotHashable on input delta and derived output both fail closed with 0 leaks.
    let (clo_in, extra_in) = (
        heap.alloc_closure_owned(0x100, 0, &[])?,
        heap.alloc_rope_str_owned("trailing")?,
    );
    assert_err!(
        engine.commit_wave(
            &mut heap,
            6,
            vec![(ConeNodeId(0), clo_in), (ConeNodeId(1), extra_in)],
            eval_diamond_n
        ),
        DirtyConeError::Memo(MemoError::ClosureNotHashable)
    );
    assert_err!(
        engine.commit_wave(&mut heap, 7, int_deltas(&[(0, 99)]), |id, _, h| {
            if id == ConeNodeId(2) {
                Ok(h.alloc_closure_owned(0x200, 1, &[])
                    .map_err(MemoError::Heap)?)
            } else {
                Ok(OwnedWord::int(0))
            }
        }),
        DirtyConeError::Memo(MemoError::ClosureNotHashable)
    );

    // Cross-heap HeapMismatch, EntryLimitExceeded, and BudgetExceeded leave stats intact & 0 leaks.
    let mut other_heap = RtHeap::new();
    let s_bind = heap.alloc_rope_str_owned("bind-heap")?;
    engine.commit_wave(&mut heap, 8, vec![(ConeNodeId(0), s_bind)], eval_rope)?;
    let stats_before_err = engine.stats();
    assert_err!(
        engine.get_value(&other_heap, ConeNodeId(0)),
        DirtyConeError::Memo(MemoError::HeapMismatch)
    );
    let s_other = other_heap.alloc_rope_str_owned("other")?;
    assert_err!(
        engine.commit_wave(
            &mut other_heap,
            9,
            vec![(ConeNodeId(0), s_other)],
            eval_diamond_n
        ),
        DirtyConeError::Memo(MemoError::HeapMismatch)
    );
    assert_eq!(engine.stats(), stats_before_err);

    let mut capped = DirtyConeEngine::with_config(
        graph.clone(),
        MemoLimits::unbounded().with_max_entries(2),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    assert_err!(
        capped.commit_wave(&mut heap, 1, int_deltas(&[(0, 1), (1, 2)]), eval_diamond_n),
        DirtyConeError::Memo(MemoError::EntryLimitExceeded { limit_entries: 2 })
    );
    assert_eq!(
        (capped.stats().wave_count, capped.stats().total_evaluated),
        (0, 0)
    );

    let mut byte_cap = DirtyConeEngine::with_config(
        graph.clone(),
        MemoLimits::unbounded().with_max_bytes(16),
        ArenaPolicy::CryptoWipeOnDrop,
    );
    let (s_bc, s_bc2) = (
        heap.alloc_rope_str_owned("bc1")?,
        heap.alloc_rope_str_owned("bc2")?,
    );
    assert_err!(
        byte_cap.commit_wave(
            &mut heap,
            1,
            vec![(ConeNodeId(0), s_bc), (ConeNodeId(1), s_bc2)],
            eval_rope
        ),
        DirtyConeError::Memo(MemoError::BudgetExceeded { .. })
    );

    // Atomic wave rollback + retry: mid-wave EvalFailed must NOT poison arena or cutoff state!
    let mut atomic = DirtyConeEngine::new(graph.clone());
    atomic.commit_wave(&mut heap, 1, int_deltas(&[(0, 3), (1, 5)]), eval_diamond_n)?;
    let before_stats = atomic.stats();
    assert_err!(
        atomic.commit_wave(&mut heap, 2, int_deltas(&[(0, 10)]), |id, p, h| {
            if id == ConeNodeId(5) {
                Err(DirtyConeError::EvalFailed {
                    id,
                    detail: "mid-wave fault".to_string(),
                })
            } else {
                eval_diamond_n(id, p, h)
            }
        }),
        DirtyConeError::EvalFailed {
            id: ConeNodeId(5),
            ..
        }
    );
    assert_eq!(atomic.stats(), before_stats);
    assert_eq!(
        (
            cached_int(&atomic, &heap, 0)?,
            cached_int(&atomic, &heap, 7)?
        ),
        (Some(3), Some(65))
    );
    let retry_rep = atomic.commit_wave(&mut heap, 2, int_deltas(&[(0, 10)]), eval_diamond_n)?;
    assert_eq!(retry_rep.evaluated_nodes, ids(&[2, 3, 5, 7]));
    assert_eq!(cached_int(&atomic, &heap, 7)?, Some(86));
    let mut fresh = DirtyConeEngine::new(graph);
    fresh.commit_wave(&mut heap, 2, int_deltas(&[(0, 10), (1, 5)]), eval_diamond_n)?;
    assert_eq!(
        atomic.snapshot_all_outputs(&heap)?,
        fresh.snapshot_all_outputs(&heap)?
    );

    for e in [
        &mut engine,
        &mut capped,
        &mut byte_cap,
        &mut atomic,
        &mut fresh,
    ] {
        e.release_all(&mut heap)?;
    }
    assert_eq!((heap.live_objects(), other_heap.live_objects()), (0, 0));
    Ok(())
}

#[test]
fn end_to_end_four_way_differential_parity_against_zed_program() -> TestResult {
    let graph = build_diamond_n_graph()?;
    let mut ctx = RtContext::new(256);
    let mut engine = DirtyConeEngine::new(graph);

    // Four waves covering fresh init, cutoff at depth 1 (y=15 -> y=25), and multi-input update.
    for (epoch, x, y) in [(1u64, 3i64, 5i64), (2, 3, 15), (3, 3, 25), (4, 7, -4)] {
        engine.commit_wave(
            &mut ctx.heap,
            epoch,
            int_deltas(&[(0, x), (1, y)]),
            eval_diamond_n,
        )?;
        let (out_ref, _) = engine
            .get_value(&ctx.heap, ConeNodeId(7))?
            .ok_or("missing sink")?;
        let dirty_canon = format_word_canonical(&ctx, out_ref);

        let zed_src = format!(
            "clamp(v: int) -> int = if v > 10 {{ 10 }} else {{ if v < 0 {{ 0 }} else {{ v }} }};\n\
             main() -> int = {{ x = {x}; y = {y}; a = x + 1; b = x * 2; c = clamp(y); d = a + b + c; e = c * 10; d + e }};\n"
        );
        let rep = verify_differential(
            &format!("dirty_cone_wave_{epoch}"),
            &zed_src,
            &OracleConfig::default(),
        )?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert_eq!(rep.aot_canonical, dirty_canon);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        eprintln!(
            "[dirty_cone_4way] wave={epoch} x={x} y={y} canonical={dirty_canon} aot_bytes={}",
            rep.aot_size_bytes
        );
    }

    engine.release_all(&mut ctx.heap)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
