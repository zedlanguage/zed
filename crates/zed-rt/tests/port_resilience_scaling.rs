//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `R5-01a/resilience` (`port_policy` and `store`).
//!
//! Enforces:
//! - Bounded ring `OverflowPolicy` (`#dropOldest`, `#dropNewest`, `#full`),
//!   `RateLimiter`, `CircuitBreaker`, and `PeerRouter` steady-state ops
//!   (`2_048 -> 16_384`): `WorkExpectation::Linear`, `<= 9.0x`, **`0 -> 0` B `ExpectZero`**.
//! - Store schema startup catalog bidirectional-subtyping check (`64 -> 512` cols):
//!   `WorkExpectation::Linear`, `<= 9.0x` work & bytes.
//! - `StoreTxn` begin/put/commit & rollback cycle (`512 -> 4_096` txns):
//!   `WorkExpectation::Linear`, `<= 9.0x` work & bytes (`MustAllocate`).
//! - Zero-alloc Step-2 `onAbort(rollback)` release via `ResourceFinalizerRegistry::release_all`:
//!   - `64 -> 512` stores x `8` concurrent open txns (`512 -> 4_096` txns): `<= 9.0x`, **`0 -> 0` B `ExpectZero`**.
//!   - `512 -> 4_096` independent open txns in one registry (`BinaryHeap` `O(n log n)`): `< 10.5x`, **`0 -> 0` B `ExpectZero`**.
//! - Negative controls proving quadratic schema scans (`WorkLimitExceeded`),
//!   unexpected allocations (`UnexpectedAllocation`), and sublinear limits
//!   (`SublinearLimitExceeded`) are all caught.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{
    BoundedPortQueue, CircuitBreaker, CommitStrength, OverflowPolicy, PeerAssignMode, PeerRouter,
    QueuePushOutcome, RateLimiter, ResourceFinalizerRegistry, Store, StoreAccessMode, StoreColType,
    StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema, StoreTxn, StoreValue,
    verify_catalog_handshake,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[port_resilience_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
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

fn build_wide_schema(num_cols: usize) -> Result<StoreSchema, StoreError> {
    let mut cols = Vec::with_capacity(num_cols);
    cols.push(StoreColumn::new("col_0000", StoreColType::Int64).primary_key());
    for i in 1..num_cols {
        let name = format!("col_{i:04}");
        let col = if i % 3 == 0 {
            StoreColumn::new(name, StoreColType::Utf8String { max_len: Some(64) }).nullable()
        } else if i % 3 == 1 {
            StoreColumn::new(name, StoreColType::Int32).with_default()
        } else {
            StoreColumn::new(name, StoreColType::Int64)
        };
        cols.push(col);
    }
    StoreSchema::new(
        "wide",
        StoreKind::Postgres,
        CommitStrength::Transactional,
        cols,
    )
}

fn txn_schema() -> Result<StoreSchema, StoreError> {
    StoreSchema::new(
        "kv_bench",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Int64),
        ],
    )
}

#[test]
fn port_resilience_hardware_pmu_scaling_suite() -> TestRes {
    // 1. Steady-state bounded ring (DropOldest/DropNewest/Full) + RateLimiter +
    //    CircuitBreaker + PeerRouter over N = 2_048 -> 16_384 ops: 0 -> 0 B ExpectZero!
    let r_steady = check_scaling_fresh(
        "resilience_ring_rate_breaker_steady_zero_alloc_2048_to_16384",
        2_048,
        3,
        |n| {
            let mut q_old =
                BoundedPortQueue::<u64>::new(16, OverflowPolicy::DropOldest).expect("q_old");
            let mut q_new =
                BoundedPortQueue::<u64>::new(16, OverflowPolicy::DropNewest).expect("q_new");
            let mut q_full =
                BoundedPortQueue::<u64>::new(16, OverflowPolicy::Full).expect("q_full");
            for i in 0..16u64 {
                assert_eq!(q_old.push(i), QueuePushOutcome::Enqueued);
                assert_eq!(q_new.push(i), QueuePushOutcome::Enqueued);
                assert_eq!(q_full.push(i), QueuePushOutcome::Enqueued);
            }
            let rl = RateLimiter::new(100, 1_000, 0).expect("rate limiter");
            let cb = CircuitBreaker::new(4, 500).expect("circuit breaker");
            let router = PeerRouter::new(
                vec!["p0".into(), "p1".into(), "p2".into(), "p3".into()],
                PeerAssignMode::ConsistentHash,
            )
            .expect("peer router");
            (n, q_old, q_new, q_full, rl, cb, router)
        },
        |(n, mut q_old, mut q_new, mut q_full, mut rl, mut cb, router)| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                let now = i * 25;
                let old = match q_old.push(i) {
                    QueuePushOutcome::DroppedOldest(v) => Some(v),
                    _ => None,
                }
                .expect("expected DroppedOldest");
                acc = acc.wrapping_add(old);
                let new_v = match q_new.push(i) {
                    QueuePushOutcome::DroppedNewest(v) => Some(v),
                    _ => None,
                }
                .expect("expected DroppedNewest");
                acc = acc.wrapping_add(new_v);
                let full_v = match q_full.push(i) {
                    QueuePushOutcome::Full(v) => Some(v),
                    _ => None,
                }
                .expect("expected Full");
                acc = acc.wrapping_add(full_v);
                rl.try_acquire(now).expect("rate token available");
                cb.allow_request(now).expect("breaker closed");
                if i % 9 == 0 {
                    cb.record_failure(now);
                } else {
                    cb.record_success();
                }
                acc = acc.wrapping_add(router.select_by_key(i).len() as u64);
            }
            assert_eq!(q_old.dropped_count(), n as u64);
            assert_eq!(q_new.dropped_count(), n as u64);
            black_box((q_old, q_new, q_full, rl, cb, router, acc))
        },
    )?;
    assert_linear(
        &r_steady,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Store schema startup catalog bidirectional-subtyping check: |cols| = 64 -> 512.
    let r_schema = check_scaling(
        "store_catalog_handshake_64_to_512_cols",
        64,
        3,
        |cols| {
            (
                build_wide_schema(cols).expect("pinned schema"),
                build_wide_schema(cols).expect("live schema"),
            )
        },
        |(pinned, live)| {
            let mut total = 0usize;
            for _ in 0..64 {
                let rep = verify_catalog_handshake(pinned, live, StoreAccessMode::ReadWrite, None)
                    .expect("catalog handshake must succeed");
                total = total.wrapping_add(rep.checked_read_columns);
                black_box(rep);
            }
            assert_eq!(total, 64 * pinned.columns().len());
            black_box(total)
        },
    )?;
    assert_linear(
        &r_schema,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. StoreTxn begin -> put -> commit & rollback cycle: N = 512 -> 4_096 txns.
    let r_txns = check_scaling_fresh(
        "store_txn_commit_rollback_cycle_512_to_4096",
        512,
        3,
        |n| {
            let store = Store::new(txn_schema().expect("txn schema"));
            let reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
            let keys: Vec<String> = (0..n).map(|i| format!("k{i}")).collect();
            let rows: Vec<StoreRow> = (0..n)
                .map(|i| {
                    StoreRow::new()
                        .with_col("id", StoreValue::Int(i as i64))
                        .with_col("val", StoreValue::Int((i as i64) * 3))
                })
                .collect();
            (store, reg, keys, rows)
        },
        |(mut store, mut reg, keys, rows)| {
            let expected_total = keys.len() as u64;
            let mut committed = 0u64;
            let mut rolled_back = 0u64;
            let mut gens = 0u64;
            for (idx, (key, row)) in keys.into_iter().zip(rows).enumerate() {
                let mut tx = StoreTxn::begin(&mut store, &mut reg).expect("begin txn");
                tx.put(key, row);
                if idx % 4 == 0 {
                    tx.rollback(&mut store, &mut reg).expect("rollback txn");
                    rolled_back += 1;
                } else {
                    let g = tx.commit(&mut store, &mut reg).expect("commit txn");
                    gens = gens.wrapping_add(g);
                    committed += 1;
                }
            }
            assert_eq!(store.active_txn_count(), 0);
            assert_eq!(store.committed_count(), committed);
            assert_eq!(store.rolled_back_count(), rolled_back);
            assert_eq!(committed + rolled_back, expected_total);
            black_box((store, reg, gens))
        },
    )?;
    assert_linear(
        &r_txns,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4a. Zero-alloc Step-2 onAbort(rollback) across 64 -> 512 scopes x 8 concurrent
    // open txns (512 -> 4_096 total txns): O(N) <= 9.0x and 0 -> 0 B (ExpectZero).
    let r_abort_scopes = check_scaling_fresh(
        "store_txn_step2_on_abort_scopes_zero_alloc_512_to_4096",
        64,
        3,
        |n_scopes| {
            let schema = txn_schema().expect("txn schema");
            let mut scopes = Vec::with_capacity(n_scopes);
            for _ in 0..n_scopes {
                let mut store = Store::new(schema.clone());
                let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
                let mut txns = Vec::with_capacity(8);
                for _ in 0..8 {
                    txns.push(StoreTxn::begin(&mut store, &mut reg).expect("begin scope txn"));
                }
                scopes.push((store, reg, txns));
            }
            scopes
        },
        |mut scopes| {
            let expected = scopes.len() * 8;
            let mut total_released = 0usize;
            for (store, reg, txns) in &mut scopes {
                let released = reg.release_all(store);
                assert_eq!(released, txns.len());
                assert_eq!(store.active_txn_count(), 0);
                assert_eq!(store.aborted_count(), txns.len() as u64);
                total_released += released;
            }
            assert_eq!(total_released, expected);
            black_box((scopes, total_released))
        },
    )?;
    assert_linear(
        &r_abort_scopes,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 4b. Zero-alloc Step-2 onAbort(rollback) for 512 -> 4_096 independent open txns in
    // one ResourceFinalizerRegistry (BinaryHeap tie-break => O(n log n) < 10.5x, 0 -> 0 B).
    let r_abort = check_scaling_fresh(
        "store_txn_step2_on_abort_single_reg_zero_alloc_512_to_4096",
        512,
        3,
        |n| {
            let mut store = Store::new(txn_schema().expect("txn schema"));
            let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
            let mut txns = Vec::with_capacity(n);
            for _ in 0..n {
                txns.push(StoreTxn::begin(&mut store, &mut reg).expect("begin reg txn"));
            }
            (store, reg, txns)
        },
        |(mut store, mut reg, txns)| {
            let released = reg.release_all(&mut store);
            assert_eq!(released, txns.len());
            assert_eq!(store.active_txn_count(), 0);
            assert_eq!(store.aborted_count(), txns.len() as u64);
            black_box((store, reg, txns, released))
        },
    )?;
    assert_linear(&r_abort, BytesExpectation::ExpectZero, 5.0, 10.5, 1.0)?;

    // 5. Negative control A: quadratic O(|cols|^2) schema scan MUST fail < 10.5x!
    let neg_quad = check_scaling(
        "store_schema_quadratic_neg_control",
        128,
        3,
        |n| (0..n).map(|i| format!("c{i}")).collect::<Vec<_>>(),
        |cols| {
            let mut matches = 0usize;
            for a in cols {
                for b in cols {
                    if a == b {
                        matches += 1;
                    }
                }
            }
            black_box(matches)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[port_resilience_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 6. Negative control B: unexpected allocation MUST fail ExpectZero!
    let neg_alloc = check_scaling(
        "resilience_alloc_neg_control_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 7. Negative control C: linear scan MUST fail Sublinear(<= 2.0x)!
    let neg_sub = check_scaling(
        "resilience_linear_neg_control_for_sublinear",
        512,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut sum = 0u64;
            for &x in xs {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
