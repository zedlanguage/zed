#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling verification suite for `R5-02b/gallery-suite`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Enforces:
//! 1. `r5_gallery_corpus15_spreadsheet_dirty_cone_o1_vs_sheet_size`: `#15`
//!    spreadsheet localized edit (`k = 6` downstream cells) stays `O(1)`
//!    (`<= 1.5x` work & bytes) as total sheet size scales `512 -> 4,096` cells,
//! 2. `r5_gallery_corpus17_29_dbsp_window_wave_delta_scales_linearly`: `#17` +
//!    `#29` DBSP tumbling & first-arrival dedup wave delta processing scales
//!    linearly (`1,024 -> 8,192` events, `<= 9.0x` work & bytes, `MustAllocate`),
//! 3. `r5_gallery_corpus14_memo_steady_lookup_zero_alloc`: `#14` memoized
//!    agglomerative pair distance steady cache lookup (`4,096 -> 32,768`
//!    queries, `<= 9.0x` work, **`0 -> 0 B` `BytesExpectation::ExpectZero`**),
//! 4. `r5_gallery_trace_order_cert_full_gallery_scales_linearly`: full-gallery
//!    Tier 1–3 `alpha_hash_module` + `verify_trace_order_cert` (`64 -> 512`
//!    ranked values, `<= 9.0x` work & bytes, `MustAllocate`),
//! 5. `r5_gallery_scaling_negative_controls`: quadratic `O(n^2)`
//!    (`WorkLimitExceeded`) + `ExpectZero` (`UnexpectedAllocation`) controls.

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_driver::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    NodeMode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::dbsp::{FirstArrivalDedupWindow, LatePolicy, TumblingWindow};
use zed_rt::{FactAddr, FactDomain, FactHasher, MemoArena, OwnedWord, RtHeap};
use zed_span::Span;
use zed_verify::{Grade, HyperplaneWitness, TraceOrderCert, verify_trace_order_cert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, PrimOp, ValueDdgRank, VersionRank, ZirModule,
    ZirType, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn addr(salt: u64, id: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(salt);
    h.write_u64(id);
    h.finish()
}

fn assert_linear_alloc(rep: &ScalingReport) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", rep.name))?;
    assert!(
        br <= PREFERRED_RATIO,
        "{}: bytes {:.2}x > {:.2}x",
        rep.name,
        br,
        PREFERRED_RATIO
    );
    eprintln!(
        "r5_gallery_scaling[{}]: metric={:?} work={:.2}x bytes={:.2}x ({} -> {} B)",
        rep.name, rep.metric, rep.work_ratio, br, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

struct SheetFixture {
    heap: RtHeap,
    engine: DirtyConeEngine,
    epoch: u64,
}

impl Drop for SheetFixture {
    fn drop(&mut self) {
        let _ = self.engine.release_all(&mut self.heap);
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn eval_sheet_cell(
    _id: ConeNodeId,
    preds: &[OwnedWord],
    _heap: &mut RtHeap,
) -> Result<OwnedWord, DirtyConeError> {
    let sum: i64 = preds.iter().filter_map(OwnedWord::as_int).sum();
    Ok(OwnedWord::int(sum.wrapping_add(1)))
}

#[test]
fn r5_gallery_corpus15_spreadsheet_dirty_cone_o1_vs_sheet_size() -> TestRes {
    const CHAIN: usize = 6;
    let empty_graph = DirtyConeGraph::new(Vec::new(), Vec::new())?;
    let rep = check_scaling(
        "r5_corpus15_spreadsheet_dirty_cone_o1",
        512,
        7,
        |n| {
            let mut nodes = Vec::with_capacity(n);
            let mut edges = Vec::with_capacity(n);
            let mut init_deltas = Vec::new();
            for i in 0..n {
                let block_pos = i % CHAIN;
                nodes.push(ConeNodeSpec {
                    id: ConeNodeId(u32::try_from(i).unwrap_or(u32::MAX)),
                    fact_addr: addr(0x15, u64::try_from(i).unwrap_or(0)),
                    rank: VersionRank::new(u64::try_from(block_pos).unwrap_or(0), i as u64),
                    mode: NodeMode::Monotone,
                    zir_value: None,
                });
                if block_pos == 0 {
                    init_deltas.push((
                        ConeNodeId(u32::try_from(i).unwrap_or(u32::MAX)),
                        OwnedWord::int(i as i64),
                    ));
                } else {
                    edges.push(ConeEdgeSpec {
                        src: ConeNodeId(u32::try_from(i - 1).unwrap_or(0)),
                        dst: ConeNodeId(u32::try_from(i).unwrap_or(u32::MAX)),
                    });
                }
            }
            let graph = DirtyConeGraph::new(nodes, edges).unwrap_or_else(|_| empty_graph.clone());
            let mut heap = RtHeap::new();
            let mut engine = DirtyConeEngine::new(graph);
            let _ = engine.commit_wave(&mut heap, 1, init_deltas, eval_sheet_cell);
            RefCell::new(SheetFixture {
                heap,
                engine,
                epoch: 2,
            })
        },
        |cell| {
            let mut fx = cell.borrow_mut();
            let ep = fx.epoch;
            fx.epoch += 1;
            let SheetFixture { heap, engine, .. } = &mut *fx;
            let mut evals = 0usize;
            if let Ok(r) = engine.commit_wave(
                heap,
                ep,
                vec![(ConeNodeId(0), OwnedWord::int(ep as i64))],
                eval_sheet_cell,
            ) {
                evals = r.evaluated_nodes.len();
            }
            black_box(evals)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= 1.5, "sheet edit bytes ratio {br:.2}x > 1.5x");
    eprintln!(
        "r5_gallery_scaling[{}]: metric={:?} work={:.2}x bytes={:.2}x ({} -> {} B)",
        rep.name, rep.metric, rep.work_ratio, br, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

#[test]
fn r5_gallery_corpus17_29_dbsp_window_wave_delta_scales_linearly() -> TestRes {
    let rep = check_scaling(
        "r5_corpus17_29_dbsp_window_waves",
        1_024,
        5,
        |n| {
            let mut events: Vec<(i64, u32, i64)> = Vec::with_capacity(n);
            for i in 0..n {
                let t = i64::try_from(i).unwrap_or(0);
                let sensor = u32::try_from(i % 8).unwrap_or(0);
                events.push((t, sensor, (t * 7) % 100));
            }
            events
        },
        |events| {
            let (Ok(mut w17), Ok(mut w29)) = (
                TumblingWindow::<u32, i64>::new(10, 0, LatePolicy::Drop),
                FirstArrivalDedupWindow::<u32, i64>::new(10, 5, LatePolicy::Drop),
            ) else {
                return 0usize;
            };
            let mut closed = 0usize;
            for &(t, s, v) in events {
                if let Ok(o) = w17.push(t, s, v, 1) {
                    closed += o.closed.len();
                }
                if let Ok(o) = w29.push(t, s, v) {
                    closed += o.closed.len();
                }
            }
            closed += w17.finish().len() + w29.finish().len();
            black_box(closed)
        },
    )?;
    assert_linear_alloc(&rep)
}

struct MemoQueryFixture {
    heap: RtHeap,
    arena: MemoArena,
    keys: Vec<FactAddr>,
}

impl Drop for MemoQueryFixture {
    fn drop(&mut self) {
        let _ = self.arena.release_all(&mut self.heap);
        assert_eq!(self.heap.live_objects(), 0);
    }
}

#[test]
fn r5_gallery_corpus14_memo_steady_lookup_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "r5_corpus14_memo_steady_lookup_zero_alloc",
        4_096,
        7,
        |n| {
            let heap = RtHeap::new();
            let mut arena = MemoArena::new();
            let distinct = 256usize;
            for i in 0..distinct {
                let k = addr(0x14, i as u64);
                let _ = arena.insert(&heap, k, OwnedWord::int((i * i) as i64), 1);
            }
            let keys: Vec<FactAddr> = (0..n).map(|i| addr(0x14, (i % distinct) as u64)).collect();
            MemoQueryFixture { heap, arena, keys }
        },
        |fx| {
            let mut acc = 0i64;
            for &k in &fx.keys {
                if let Ok(Some((wref, _))) = fx.arena.get_ref(&fx.heap, k)
                    && let Some(v) = wref.as_word().as_int()
                {
                    acc = acc.wrapping_add(v);
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!((rep.bytes_small, rep.bytes_large), (0, 0));
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    eprintln!(
        "r5_gallery_scaling[{}]: metric={:?} work={:.2}x bytes={} -> {} B",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

struct GalleryCertFixture {
    module: ZirModule,
    interner: Interner,
}

#[test]
fn r5_gallery_trace_order_cert_full_gallery_scales_linearly() -> TestRes {
    let rep = check_scaling(
        "r5_gallery_trace_order_cert",
        64,
        5,
        |n| {
            let mut interner = Interner::new();
            let mut b = ModuleBuilder::new();
            let s = Span::synthetic();
            let int_f = EdgeFact::typed(ZirType::Int);
            let mut ranks = Vec::with_capacity(n);
            if let Ok((_, rid, _)) = b.begin_function(interner.intern("gal"), &[], true, s)
                && let Ok((_, mut prev)) =
                    b.emit_const(rid, ConstVal::Int(Int::zero()), int_f.clone(), s)
            {
                ranks.push(ValueDdgRank::new(
                    prev,
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 0),
                ));
                for step in 1..n {
                    if let Ok((_, nxt)) =
                        b.emit_prim(rid, PrimOp::Add, &[prev, prev], int_f.clone(), s)
                    {
                        let edge = if step % 2 == 0 {
                            DdgEdgeRank::Tier1Static
                        } else {
                            DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 }
                        };
                        ranks.push(ValueDdgRank::new(
                            nxt,
                            Some(prev),
                            edge,
                            VersionRank::new(0, step as u64),
                        ));
                        prev = nxt;
                    }
                }
                let _ = b.set_region_results(rid, &[prev]);
            }
            let mut module = b.finish();
            module.ddg_ranks = ranks;
            GalleryCertFixture { module, interner }
        },
        |fx| {
            let Ok(alpha) = alpha_hash_module(&fx.module, &fx.interner) else {
                return 0usize;
            };
            let cert = TraceOrderCert::new(
                alpha,
                Vec::new(),
                vec![HyperplaneWitness {
                    schedule_id: 1,
                    normal: vec![1, 2],
                    deps: vec![vec![1, 0], vec![0, 1], vec![-1, 1]],
                }],
                Vec::new(),
            );
            match verify_trace_order_cert(&fx.module, &cert, &fx.interner) {
                Ok(r) => {
                    assert_eq!(r.grade, Grade::Proved);
                    black_box(r.tier1_count + r.tier3_count)
                }
                Err(_) => 0usize,
            }
        },
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn r5_gallery_scaling_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "r5_gallery_neg_quadratic",
        128,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64) ^ (j as u64));
                }
            }
            black_box(acc)
        },
    );
    let quad_err = match quad_res {
        Ok(r) => r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(e) => Err(e),
    };
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let leaky = check_scaling(
        "r5_gallery_neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        leaky.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
