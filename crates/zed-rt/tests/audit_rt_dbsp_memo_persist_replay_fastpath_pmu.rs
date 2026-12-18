//! Core-0 Hardware-PMU `1x -> 8x` scaling, zero-allocation hot-path, leak-freedom,
//! and fail-closed negative-control audit for DBSP incremental dataflow, Memoization
//! cache hits, PersistStore snapshot/WAL codecs, and Replay/Merkle codecs.
//!
//! Run with:
//! `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test -p zed-rt \
//!   --all-features --profile bench-test \
//!   --test audit_rt_dbsp_memo_persist_replay_fastpath_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "PMU integration tests"
)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_rt::PamBudget;
use zed_rt::abi_dbsp_ops::{FILTER_VAL_GT, MAP_ADD_VAL, eval_zset_map};
use zed_rt::dbsp::{
    DbspDistinctPipeline, DbspKWayJoinCircuit, DbspPlanBuilder, DbspPlanHandle, JoinColumn,
    JoinProjection, PlanOp, ZDelay, ZDifferentiator, ZIntegrator,
};
use zed_rt::iter_drop::ResourceFinalizerRegistry;
use zed_rt::memo::{
    ArenaPolicy, ConcurrentMemoArena, FactAddr, MemoArena, MemoLimits, PromotedWord,
};
use zed_rt::owned::OwnedWord;
use zed_rt::persist_store::{PersistConfig, PersistStore, PersistTxn, VersionedSchema};
use zed_rt::replay::{ReplayEvent, ReplayLog, ReplayMerkleChain};
use zed_rt::zset::{ZBatch, ZEntry};
use zed_rt::{
    ClockReading, CommitStrength, RtHeap, StoreColType, StoreColumn, StoreKind, StoreRow,
    StoreSchema, StoreValue,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PLAN_DELTA_BASE_N: usize = 64;
const PLAN_EMPTY_BASE_N: usize = 512;
const KWAY_EMPTY_BASE_N: usize = 512;
const MAP_BASE_N: usize = 512;
const MEMO_BASE_N: usize = 512;
const REPLAY_BASE_N: usize = 128;
const PERSIST_BASE_N: usize = 64;
const QUAD_BASE_N: usize = 128;

fn assert_linear(rep: &zed_benchkit::ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!("PMU_REPORT: {rep:?}");
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    Ok(())
}

fn assert_o1_zero_alloc(rep: &zed_benchkit::ScalingReport) -> TestRes {
    eprintln!("PMU_REPORT: {rep:?}");
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn build_seeded_plan(seed_rows: usize) -> DbspPlanHandle {
    let mut b = DbspPlanBuilder::new();
    let in_l = b.input("left").expect("in_l");
    let in_r = b.input("right").expect("in_r");
    let mapped_l = b
        .push(PlanOp::Map {
            src: in_l,
            tag: MAP_ADD_VAL,
            param: 7,
        })
        .expect("map");
    let filt_l = b
        .push(PlanOp::Filter {
            src: mapped_l,
            tag: FILTER_VAL_GT,
            param: 0,
        })
        .expect("filter");
    let joined = b
        .push(PlanOp::Join {
            left: filt_l,
            right: in_r,
            proj: JoinProjection {
                key: JoinColumn::Key,
                val: JoinColumn::Left,
            },
        })
        .expect("join");
    let dist = b.push(PlanOp::Distinct { src: joined }).expect("distinct");
    let _out_j = b.output("joined", joined).expect("out_j");
    let _out_d = b.output("distinct", dist).expect("out_d");
    let plan = b.build().expect("build plan");
    let mut handle = plan.instantiate().expect("instantiate plan");
    let seed_l = ZBatch::from_unsorted((0..seed_rows as i64).map(|i| ZEntry::new(i, i + 1, 1)))
        .expect("seed_l");
    let seed_r = ZBatch::from_unsorted((0..seed_rows as i64).map(|i| ZEntry::new(i, i * 2, 1)))
        .expect("seed_r");
    handle.stage(&[seed_l, seed_r]).expect("stage seed");
    let _ = handle.prepare().expect("prepare seed");
    let _ = handle.commit().expect("commit seed");
    handle
}

#[test]
fn pmu_01_dbsp_plan_incremental_delta() -> TestRes {
    let rep = check_scaling(
        "dbsp_plan_incremental_delta_linear",
        PLAN_DELTA_BASE_N,
        3,
        |n| {
            let handle = build_seeded_plan(4_096);
            let dl =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(10_000 + i, i + 10, 1)))
                    .expect("dl");
            let dr =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(10_000 + i, i * 3, 1)))
                    .expect("dr");
            (std::cell::RefCell::new(handle), dl, dr)
        },
        |(cell, dl, dr)| {
            let mut h = cell.borrow_mut();
            h.stage(&[dl.clone(), dr.clone()]).expect("stage");
            let out_len = h
                .prepare()
                .expect("prepare")
                .iter()
                .map(ZBatch::len)
                .sum::<usize>();
            h.rollback();
            black_box(out_len)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn pmu_02_dbsp_plan_empty_delta_noop() -> TestRes {
    let rep = check_scaling(
        "dbsp_plan_empty_delta_noop_o1",
        PLAN_EMPTY_BASE_N,
        3,
        |n| {
            let mut handle = build_seeded_plan(n);
            let empty = [ZBatch::empty(), ZBatch::empty()];
            handle.stage(&empty).expect("warm stage");
            let _ = handle.prepare().expect("warm prepare");
            let _ = handle.commit().expect("warm commit");
            std::cell::RefCell::new(handle)
        },
        |cell| {
            let mut h = cell.borrow_mut();
            let empty = [ZBatch::empty(), ZBatch::empty()];
            let mut acc = 0usize;
            for _ in 0..64 {
                h.stage(black_box(&empty)).expect("stage empty");
                let _ = h.prepare().expect("prepare empty");
                let outs = h.commit().expect("commit empty");
                acc += outs.len();
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep)
}

#[test]
fn pmu_03_dbsp_kway_join_empty_delta_noop() -> TestRes {
    let rep = check_scaling(
        "dbsp_kway_join_empty_delta_noop_o1",
        KWAY_EMPTY_BASE_N,
        3,
        |n| {
            let mut circuit = DbspKWayJoinCircuit::<i64, i64>::new(3).expect("kway");
            let b0 =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i, i, 1))).expect("b0");
            let b1 =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i, i + 1, 1))).expect("b1");
            let b2 =
                ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i, i + 2, 1))).expect("b2");
            let _ = circuit.step_deltas(&[b0, b1, b2]).expect("seed kway");
            std::cell::RefCell::new(circuit)
        },
        |cell| {
            let mut c = cell.borrow_mut();
            let empty = [ZBatch::empty(), ZBatch::empty(), ZBatch::empty()];
            let mut acc = 0usize;
            for _ in 0..128 {
                let out = c.step_deltas(black_box(&empty)).expect("empty kway");
                acc += out.len();
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep)
}

#[test]
fn pmu_04_dbsp_map_monotonic() -> TestRes {
    let rep = check_scaling(
        "dbsp_map_monotonic_linear",
        MAP_BASE_N,
        3,
        |n| {
            ZBatch::from_unsorted((0..n as i64).map(|i| ZEntry::new(i, i * 3 + 1, 1)))
                .expect("batch")
        },
        |batch| {
            let out = eval_zset_map(black_box(batch), MAP_ADD_VAL, 7).expect("map");
            black_box(out.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn make_fact_addr(i: u64) -> FactAddr {
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&i.to_le_bytes());
    bytes[8..16].copy_from_slice(&i.wrapping_mul(0x9E37_79B9_7F4A_7C15).to_le_bytes());
    FactAddr::from_bytes(bytes)
}

#[test]
fn pmu_05_memo_hit_o1_zero_alloc() -> TestRes {
    let rep_seq = check_scaling(
        "memo_seq_hit_touch_o1",
        MEMO_BASE_N,
        3,
        |n| {
            let heap = RtHeap::new();
            let mut arena = MemoArena::new();
            let mut probe_keys = Vec::with_capacity(256);
            for i in 0..n as u64 {
                let addr = make_fact_addr(i);
                arena
                    .insert(&heap, addr, OwnedWord::int(i as i64 * 5), 1)
                    .expect("insert");
                if i < 256 {
                    probe_keys.push(addr);
                }
            }
            (heap, std::cell::RefCell::new(arena), probe_keys)
        },
        |(heap, arena, keys)| {
            let mut a = arena.borrow_mut();
            let mut acc = 0i64;
            for &k in keys.iter() {
                if let Ok(Some((w, _))) = a.get_and_touch(heap, black_box(k), 1) {
                    acc = acc.wrapping_add(w.as_word().as_int().unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep_seq)?;

    let rep_conc = check_scaling(
        "memo_concurrent_hit_touch_o1",
        MEMO_BASE_N,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let arena =
                ConcurrentMemoArena::with_config(MemoLimits::unbounded(), ArenaPolicy::Standard);
            let mut probe_keys = Vec::with_capacity(256);
            for i in 0..n as u64 {
                let addr = make_fact_addr(i);
                let pw = PromotedWord::promote(&mut heap, OwnedWord::int(i as i64 * 7))
                    .expect("promote");
                let _ = arena.insert(addr, pw, addr, 1).expect("insert");
                if i < 256 {
                    probe_keys.push(addr);
                }
            }
            assert_eq!(heap.live_objects(), 0);
            (arena, probe_keys)
        },
        |(arena, keys)| {
            let mut acc = 0i64;
            for &k in keys.iter() {
                if let Some(hit) = arena.get_and_touch(black_box(k), 1) {
                    acc = acc.wrapping_add(hit.word.as_int().unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep_conc)
}

#[test]
fn pmu_06_replay_codec_and_merkle() -> TestRes {
    let rep = check_scaling(
        "replay_codec_and_merkle_linear",
        REPLAY_BASE_N,
        3,
        |n| {
            let mut log = ReplayLog::new();
            let payload = vec![b'x'; 192];
            for i in 0..n as u64 {
                match i % 3 {
                    0 => log.push(ReplayEvent::StdoutWrite {
                        bytes: payload.clone(),
                    }),
                    1 => log.push(ReplayEvent::FileWrite {
                        path: format!("/tmp/replay_file_{i}.bin"),
                        bytes: payload[..128].to_vec(),
                    }),
                    _ => log.push(ReplayEvent::ClockNow(ClockReading {
                        wall_ns: 1_700_000_000_000 + i * 17,
                        monotonic_ns: 1_000_000 + i * 17,
                    })),
                }
            }
            log
        },
        |log| {
            let enc = black_box(log).encode();
            let dec = ReplayLog::decode(&enc).expect("decode");
            let chain = ReplayMerkleChain::build(&dec, None);
            chain.verify(&dec, None).expect("verify");
            let hex = chain.merkle_root_hex();
            black_box(hex.len() + enc.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn build_test_schema() -> VersionedSchema {
    let schema = StoreSchema::new(
        "perf_items",
        StoreKind::File,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("title", StoreColType::Utf8String { max_len: None }),
            StoreColumn::new("payload", StoreColType::Utf8String { max_len: None }),
        ],
    )
    .expect("schema");
    VersionedSchema::new(1, schema, vec![]).expect("versioned schema")
}

#[test]
fn pmu_07_persist_store_snapshot_wal() -> TestRes {
    let rep = check_scaling(
        "persist_store_snapshot_wal_linear",
        PERSIST_BASE_N,
        3,
        |n| {
            let schema = build_test_schema();
            let payload = "p".repeat(160);
            let rows: Vec<(String, StoreRow)> = (0..n)
                .map(|i| {
                    let mut row = StoreRow::new();
                    row.set("id", StoreValue::Int(i as i64));
                    row.set("title", StoreValue::Utf8(format!("item_{i:06}")));
                    row.set("payload", StoreValue::Utf8(payload.clone()));
                    (format!("k_{i:06}"), row)
                })
                .collect();
            (schema, rows)
        },
        |(schema, rows)| {
            let mut store =
                PersistStore::open_memory(schema.clone(), PersistConfig::default()).expect("open");
            let mut reg = ResourceFinalizerRegistry::<PersistStore>::new();
            let mut txn = PersistTxn::begin(&mut store, &mut reg).expect("txn");
            for (k, r) in rows {
                txn.put(k.clone(), r.clone());
            }
            let _ = txn.commit(&mut store, &mut reg).expect("commit");
            let pages = store.checkpoint().expect("checkpoint");
            let stats = store.close().expect("close");
            black_box((pages, stats.live_rows))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn pmu_08_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_work_limit_exceeded",
        QUAD_BASE_N,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc_neg = check_scaling(
        "neg_unexpected_allocation",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero must fail closed with UnexpectedAllocation"
    );

    let zero_neg = check_scaling(
        "neg_expected_allocation_missing",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| black_box(xs.iter().copied().sum::<u64>()),
    )?;
    assert!(
        matches!(
            zero_neg.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "MustAllocate must fail closed with UnexpectedZeroBytes"
    );
    Ok(())
}

#[test]
fn pmu_09_fastpath_edge_coverage() {
    let mut h = build_seeded_plan(4);
    let _ = h.prepare().expect("noop prepare");
    assert!(h.prepare().is_err());
    h.rollback();
    let _ = h.prepare().expect("noop prepare 2");
    let _ = h.commit().expect("noop commit");
    let mut del = ZDelay::<i64, i64>::new(2).expect("del");
    let b1 = ZBatch::from_unsorted([ZEntry::new(1, 2, 1)]).expect("b1");
    assert!(del.step(b1.clone()).is_empty() && del.slots_oldest_first().len() == 2);
    let mut diff = ZDifferentiator::<i64, i64>::default();
    assert!(diff.step(ZBatch::empty()).expect("diff0").is_empty());
    assert!(!diff.step(b1.clone()).expect("diff1").is_empty());
    let mut integ = ZIntegrator::<i64, i64>::default();
    integ.step(&ZBatch::empty()).expect("i0");
    integ.step(&b1).expect("i1");
    assert_eq!(integ.snapshot().expect("snap").to_batch(), integ.to_batch());
    let mut dist = DbspDistinctPipeline::<i64, i64>::default();
    assert!(dist.step_delta(&ZBatch::empty()).expect("d0").is_empty());
    assert!(!dist.step_delta(&b1).expect("d1").is_empty());
    assert!(!dist.output_state().to_batch().is_empty());
    let mut budget = PamBudget::new();
    let empty = ZBatch::empty();
    integ.step_budgeted(&empty, &mut budget).expect("b0");
    integ.step_budgeted(&b1, &mut budget).expect("b1");
    let mut log = ReplayLog::new().with_initial_monotonic_ns(42);
    log.push(ReplayEvent::StderrWrite { bytes: vec![2] });
    log.push(ReplayEvent::StdoutWrite { bytes: vec![1, 2] });
    log.push(ReplayEvent::ClockNow(ClockReading {
        wall_ns: 7,
        monotonic_ns: 9,
    }));
    let enc = log.encode();
    for cut in 0..enc.len() {
        assert!(ReplayLog::decode_with_version(&enc[..cut]).is_err());
    }
}
