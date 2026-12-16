//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for the deterministic
//! fault-injection simulator (`port_fault_sim` & `port_fault_wal`, `TODO.md §10.2`).
//!
//! Enforces:
//! - Linear `O(n)` WAL record encode + append + CRC32 recovery (`128 -> 1_024` records):
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 9.0x`.
//! - Linear `O(n)` steady-state deterministic PRNG + `FaultSimPortHost::decide_fault`
//!   (`2_048 -> 16_384` decisions): `WorkExpectation::Linear`, `BytesExpectation::ExpectZero`
//!   (`0 -> 0` bytes), `<= 9.0x`.
//! - Fail-closed negative controls proving quadratic work (`WorkLimitExceeded`) and
//!   unexpected allocations (`UnexpectedAllocation`) fail cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::port_fault_sim::{FaultSimConfig, FaultSimPortHost};
use zed_rt::port_fault_wal::{FaultMask, WalRecord, encode_wal_record, recover_wal_bytes};
use zed_rt::{CommitStrength, PortCaps};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_RUNS: usize = 5;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[port_fault_sim_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_records(n: usize) -> Vec<WalRecord> {
    (0..n)
        .map(|i| WalRecord {
            seq: i as u64,
            tx_id: (i / 2) as u64,
            strength: if i % 4 == 0 {
                CommitStrength::Idempotent
            } else {
                CommitStrength::Transactional
            },
            is_commit: i % 2 == 1,
            idem_key: if i % 4 == 0 {
                format!("k{i:05}")
            } else {
                String::new()
            },
            payload: vec![u8::try_from(i & 0xFF).unwrap_or(0); 32],
        })
        .collect()
}

#[test]
fn o_n_wal_encode_and_crc32_recovery_128_to_1024() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_wal_encode_and_crc32_recovery_128_to_1024",
        128,
        BENCH_RUNS,
        build_records,
        |recs| {
            let mut stream = Vec::with_capacity(recs.len() * 80);
            for r in &recs {
                stream.extend_from_slice(&encode_wal_record(r));
            }
            let recovered = recover_wal_bytes(&stream);
            black_box(recovered.valid_bytes + recovered.committed_tx.len())
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn o_n_steady_state_fault_decision_zero_alloc_2048_to_16384() -> TestRes {
    let rep = check_scaling_fresh(
        "o_n_steady_state_fault_decision_zero_alloc_2048_to_16384",
        2_048,
        BENCH_RUNS,
        |n| {
            (
                n,
                FaultSimPortHost::new(
                    PortCaps::deny_all(),
                    FaultSimConfig::new(0x1234_5678, FaultMask::ALL, 0),
                ),
            )
        },
        |(n, mut host)| {
            let mut hits = 0usize;
            for step in 0..n {
                if host.decide_fault(step, FaultMask::ALL).is_some() {
                    hits += 1;
                }
            }
            black_box(hits)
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
fn scaling_negative_controls_quadratic_and_unexpected_alloc() -> TestRes {
    let quad = check_scaling_fresh(
        "neg_ctrl_quadratic_fault_scan",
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
    eprintln!("[port_fault_sim_scaling] neg_ctrl_quadratic: {quad:?}");
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling_fresh(
        "neg_ctrl_unexpected_alloc",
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
