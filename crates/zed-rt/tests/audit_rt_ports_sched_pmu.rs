//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for Slice B
//! (`replay`, `merkle`, `port_policy`, `port_policy_ring`, `cancel_group`, `store`).
//!
//! Enforces:
//! - Linear `O(n)` `ReplayMerkleChain::build` + `verify` (`512 -> 4_096` events):
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 9.0x`.
//! - Linear `O(n)` `ReplayLog::encode` + `decode` (`512 -> 4_096` events):
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 9.0x`.
//! - Steady-state `O(1)`-per-op `BoundedPortQueue::push` + `pop` (`4_096 -> 32_768` ops):
//!   `WorkExpectation::Linear`, `BytesExpectation::ExpectZero` (`0 -> 0` bytes), `<= 9.0x`.
//! - Steady-state `O(1)`-per-op `CircuitBreaker` + `RateLimiter` (`4_096 -> 32_768` ops):
//!   `WorkExpectation::Linear`, `BytesExpectation::ExpectZero` (`0 -> 0` bytes), `<= 9.0x`.
//! - Steady-state `O(1)`-per-op `CancelToken::is_cancelled` (`8_192 -> 65_536` ops):
//!   `WorkExpectation::Linear`, `BytesExpectation::ExpectZero` (`0 -> 0` bytes), `<= 9.0x`.
//! - Linear `O(n)` `Store` transaction `put` + `commit` + `get` (`256 -> 2_048` rows):
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 10.5x`.
//! - Fail-closed negative controls for quadratic work (`WorkLimitExceeded`) and
//!   unexpected heap allocation (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::cancel_group::CancelToken;
use zed_rt::replay::merkle::ReplayMerkleChain;
use zed_rt::replay::{ReplayEvent, ReplayLog};
use zed_rt::store::{
    Store, StoreColType, StoreColumn, StoreKind, StoreRow, StoreSchema, StoreTxn, StoreValue,
};
use zed_rt::{
    BoundedPortQueue, CircuitBreaker, CommitStrength, OverflowPolicy, RateLimiter,
    ResourceFinalizerRegistry,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_RUNS: usize = 5;
const HARD_CAP_RATIO: f64 = 10.5;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_rt_ports_sched_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_replay_log(n: usize) -> ReplayLog {
    let events = (0..n)
        .map(|i| ReplayEvent::FileRead {
            path: format!("file_{i}.txt"),
            content: Some(vec![(i & 0xFF) as u8; 16]),
        })
        .collect();
    ReplayLog::from_events(events)
}

fn build_store_schema() -> Result<StoreSchema, Box<dyn Error>> {
    Ok(StoreSchema::new(
        "pmu_items",
        StoreKind::Kv,
        CommitStrength::Idempotent,
        vec![StoreColumn::new("val", StoreColType::Int64).primary_key()],
    )?)
}

#[test]
fn o_n_replay_merkle_build_and_verify_512_to_4096() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_replay_merkle_build_and_verify_512_to_4096",
        512,
        BENCH_RUNS,
        build_replay_log,
        |log| {
            let chain = ReplayMerkleChain::build(&log, None);
            let ok = chain.verify(&log, None).is_ok();
            black_box((chain.entries.len(), ok))
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )
}

#[test]
fn o_n_replay_log_encode_decode_512_to_4096() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_replay_log_encode_decode_512_to_4096",
        512,
        BENCH_RUNS,
        build_replay_log,
        |log| {
            let encoded = log.encode();
            let decoded_len = ReplayLog::decode(&encoded).map_or(0, |d| d.len());
            black_box((encoded.len(), decoded_len))
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )
}

#[test]
fn o_n_bounded_port_queue_push_pop_zero_alloc_4096_to_32768() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_bounded_port_queue_push_pop_zero_alloc_4096_to_32768",
        4_096,
        BENCH_RUNS,
        |n| {
            (
                n,
                BoundedPortQueue::<u64>::new(64, OverflowPolicy::DropOldest).ok(),
            )
        },
        |(n, mut q)| {
            let mut sum = 0u64;
            if let Some(q) = q.as_mut() {
                for i in 0..n as u64 {
                    let _ = q.push(i);
                    if let Some(v) = q.pop() {
                        sum = sum.wrapping_add(v);
                    }
                }
            }
            black_box(sum)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn o_n_circuit_breaker_and_rate_limiter_zero_alloc_4096_to_32768() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_circuit_breaker_and_rate_limiter_zero_alloc_4096_to_32768",
        4_096,
        BENCH_RUNS,
        |n| {
            (
                n,
                CircuitBreaker::new(4, 1_000).ok(),
                RateLimiter::new(100, 1_000, 0).ok(),
            )
        },
        |(n, mut cb, mut rl)| {
            let mut ok = 0u64;
            if let (Some(cb), Some(rl)) = (cb.as_mut(), rl.as_mut()) {
                for i in 0..n as u64 {
                    let now = i.wrapping_mul(10);
                    if cb.allow_request(now).is_ok() {
                        cb.record_success();
                        ok += 1;
                    }
                    if rl.try_acquire(now).is_ok() {
                        ok += 1;
                    }
                }
            }
            black_box(ok)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn o_n_cancel_token_poll_zero_alloc_8192_to_65536() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_cancel_token_poll_zero_alloc_8192_to_65536",
        8_192,
        BENCH_RUNS,
        |n| (n, CancelToken::new()),
        |(n, tok)| {
            let mut active = 0u64;
            for _ in 0..n {
                if !tok.is_cancelled() {
                    active += 1;
                }
            }
            black_box(active)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn o_n_store_commit_and_get_256_to_2048() -> TestRes {
    let schema = build_store_schema()?;
    let rep = check_scaling_fresh(
        "o_n_store_commit_and_get_256_to_2048",
        256,
        BENCH_RUNS,
        |n| {
            let keys: Vec<String> = (0..n).map(|i| format!("k{i:06}")).collect();
            let store = Store::new(schema.clone());
            let reg = ResourceFinalizerRegistry::new();
            (keys, store, reg)
        },
        |(keys, mut store, mut reg)| {
            let mut found = 0usize;
            if let Ok(mut txn) = StoreTxn::begin(&mut store, &mut reg) {
                for (i, k) in keys.iter().enumerate() {
                    let mut row = StoreRow::new();
                    row.set("val", StoreValue::Int(i as i64));
                    txn.put(k, row);
                }
                if txn.commit(&mut store, &mut reg).is_ok() {
                    for k in &keys {
                        if store.get(k).is_ok() {
                            found += 1;
                        }
                    }
                }
            }
            black_box(found)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )
}

#[test]
fn negative_controls_quadratic_and_unexpected_alloc() -> TestRes {
    let quad = check_scaling_fresh(
        "neg_ctrl_quadratic_ports_sched",
        64,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    eprintln!("[audit_rt_ports_sched_pmu] neg_ctrl_quadratic: {quad:?}");
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling_fresh(
        "neg_ctrl_unexpected_alloc_ports_sched",
        16,
        BENCH_RUNS,
        |n| n,
        |n| black_box(vec![1u8; n].len()),
    )?;
    log_report(&alloc);
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
