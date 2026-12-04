//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `R5-01a/test-doubles` (`MockPortHost` and `ZEDRLOG3` wave-boundary replay).
//!
//! Enforces:
//! - `ZEDRLOG3` record + encode + decode + strict wave-boundary replay
//!   (`128 -> 1_024` waves): `WorkExpectation::Linear`, `<= 9.0x` work & bytes
//!   (`BytesExpectation::MustAllocate`), plus single-byte mutation negative control.
//! - Steady-state `MockPortHost` virtual `PolicyClock` + `CircuitBreaker` +
//!   `RateLimiter` + `BoundedPortQueue` + `SeededRandom::fill_bytes`
//!   (`1_024 -> 8_192` ops): `WorkExpectation::Linear`, `<= 9.0x`, **`0 -> 0` B
//!   `BytesExpectation::ExpectZero`**.
//! - Negative controls proving quadratic replay matching (`WorkLimitExceeded`) and
//!   unexpected per-op allocations (`UnexpectedAllocation`) fail cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::port_fs::{DirEntry, FileKind};
use zed_rt::port_log::LogMode;
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_policy::{
    BoundedPortQueue, CircuitBreaker, PolicyClock, QueuePushOutcome, RateLimiter,
};
use zed_rt::port_proc::{ProcGrant, ProcStatus};
use zed_rt::port_types::{OverflowPolicy, PortAck};
use zed_rt::store::{StoreRow, StoreValue};
use zed_rt::{
    FsDirEvent, LogEvent, MockPortHost, NetEvent, PolicyEvent, PortCaps, ProcEvent, RandomEvent,
    RecordingHost, ReplayFormatVersion, ReplayFsDirOp, ReplayHost, ReplayLog, ReplayNetOp,
    ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp, ReplayWaveStamp, RtPortHost, StoreEvent,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[port_mock_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn mock_caps() -> Result<PortCaps, Box<dyn Error>> {
    let loopback = NetGrant::new(HostPattern::loopback_v4(), PortRange::new(8000, 9000)?);
    let proc_grant = ProcGrant::new("/usr/bin/echo")?;
    Ok(PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("work")?
        .allow_write("work")?
        .allow_net_connect(loopback)
        .allow_proc_spawn(proc_grant))
}

fn run_zedrlog3_round_trip(n_waves: usize, caps: &PortCaps) -> Result<usize, Box<dyn Error>> {
    let host = MockPortHost::new(caps.clone()).with_clock(1_000, 10_000, 10);
    let mut rec = RecordingHost::new(host);
    let row = StoreRow::new().with_col("id", StoreValue::Int(1));
    let entry = DirEntry {
        name: "f.txt".to_owned(),
        kind: FileKind::File,
    };

    for w in 0..n_waves as u64 {
        rec.begin_wave(ReplayWaveStamp::new(w, 0), w.wrapping_mul(0x9E37_79B9));
        rec.stdout_write(b"wave-out")?;
        rec.record_fs_dir(FsDirEvent {
            op: ReplayFsDirOp::List,
            path: "work".to_owned(),
            entries: vec![entry.clone()],
            reason: None,
        });
        rec.record_net(NetEvent {
            op: ReplayNetOp::TcpSend,
            addr: "127.0.0.1:8080".to_owned(),
            payload: b"pkt".to_vec(),
            ack: PortAck::Ok,
        });
        rec.record_proc(ProcEvent {
            executable: "/usr/bin/echo".to_owned(),
            args: vec!["ok".to_owned()],
            stdout: b"ok\n".to_vec(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        });
        rec.record_store(StoreEvent {
            op: ReplayStoreOp::CommitPut,
            key: "k1".to_owned(),
            generation: w + 1,
            row: Some(row.clone()),
            collision: false,
        });
        rec.record_log(LogEvent {
            mode: LogMode::Precise,
            keypath: vec![w],
            rendered: "0 ok\n".to_owned(),
            discarded: false,
        });
        rec.record_random(RandomEvent {
            keypath: vec![1],
            draw_index: w,
            bytes: vec![0xAA; 16],
        });
        rec.record_policy(PolicyEvent {
            kind: ReplayPolicyKind::Breaker,
            target: "net".to_owned(),
            clock_ns: 10_000 + w * 10,
            outcome: ReplayPolicyOutcome::Ok,
        });
    }

    let (_, log) = rec.into_parts();
    let encoded = log.encode();
    let (decoded, version) = ReplayLog::decode_with_version(&encoded)?;
    assert_eq!(version, ReplayFormatVersion::V3);

    let mut rep = ReplayHost::new(caps.clone(), decoded);
    let args = vec!["ok".to_owned()];
    for w in 0..n_waves as u64 {
        rep.expect_wave_boundary(ReplayWaveStamp::new(w, 0), w.wrapping_mul(0x9E37_79B9))?;
        rep.stdout_write(b"wave-out")?;
        assert!(rep.replay_fs_dir(ReplayFsDirOp::List, "work")?.is_ok());
        let _ = rep.replay_net(ReplayNetOp::TcpSend, "127.0.0.1:8080", Some(b"pkt"))?;
        let _ = rep.replay_proc("/usr/bin/echo", &args)?;
        let _ = rep.replay_store(ReplayStoreOp::CommitPut, "k1", Some(&row))?;
        rep.replay_log(LogMode::Precise, &[w], "0 ok\n", false)?;
        let _ = rep.replay_random(&[1], w, 16)?;
        let _ = rep.replay_policy(ReplayPolicyKind::Breaker, "net")?;
    }
    rep.finish()?;
    Ok(encoded.len())
}

#[test]
fn port_mock_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    let caps = mock_caps()?;

    // 1. ZEDRLOG3 record + encode + decode + strict wave-boundary replay (128 -> 1_024 waves).
    let r_v3 = check_scaling_fresh(
        "zedrlog3_record_encode_decode_replay_128_to_1024_waves",
        128,
        3,
        |n| (n, caps.clone()),
        |(n, c)| {
            let bytes = run_zedrlog3_round_trip(n, &c).expect("zedrlog3 round-trip");
            black_box(bytes)
        },
    )?;
    assert_linear(
        &r_v3,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Steady-state MockPortHost clock + CircuitBreaker + RateLimiter + BoundedPortQueue +
    //    prepared SeededRandom::fill_bytes (1_024 -> 8_192 ops): 0 -> 0 B ExpectZero!
    let r_steady = check_scaling_fresh(
        "mock_port_host_steady_policy_clock_random_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| {
            let mut host = MockPortHost::new(caps.clone())
                .with_clock(1_000, 10_000, 10)
                .with_random_seed([0x5A; 32]);
            host.prepare_random_stream(&[1, 2, 3]);
            let breaker = CircuitBreaker::new(4, 200).expect("breaker");
            let limiter = RateLimiter::new(100, 1_000, host.now_monotonic_ns()).expect("limiter");
            let mut queue =
                BoundedPortQueue::<u64>::new(16, OverflowPolicy::DropOldest).expect("q");
            for i in 0..16u64 {
                assert_eq!(queue.push(i), QueuePushOutcome::Enqueued);
            }
            (n, host, breaker, limiter, queue)
        },
        |(n, mut host, mut breaker, mut limiter, mut queue)| {
            let mut acc = 0u64;
            let mut rnd = [0u8; 32];
            for i in 0..n as u64 {
                host.advance_ns(20);
                let _ = host.check_rate_limit(&mut limiter);
                let val = host
                    .execute_breaker(&mut breaker, |h| Ok(h.now_monotonic_ns()))
                    .expect("closed breaker");
                let evicted = match queue.push(i) {
                    QueuePushOutcome::DroppedOldest(v) => v,
                    _ => 0,
                };
                let draw_idx = host.fill_random_zero_alloc(&[1, 2, 3], &mut rnd);
                acc = acc
                    .wrapping_add(val)
                    .wrapping_add(evicted)
                    .wrapping_add(draw_idx)
                    .wrapping_add(u64::from(rnd[0]));
            }
            black_box(acc)
        },
    )?;
    assert_linear(
        &r_steady,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 3. Negative control A: single-byte mutation on ZEDRLOG3 fails decode or strict replay.
    let mut rec = RecordingHost::new(MockPortHost::new(caps.clone()));
    rec.begin_wave(ReplayWaveStamp::new(0, 0), 0xABCD);
    rec.stdout_write(b"exact-bytes")?;
    let (_, log) = rec.into_parts();
    let encoded = log.encode();
    for pos in [0usize, 8, 17, encoded.len() - 1] {
        let mut mutated = encoded.clone();
        mutated[pos] ^= 0x01;
        let failed = match ReplayLog::decode(&mutated) {
            Err(_) => true,
            Ok(dec) => {
                let mut rep = ReplayHost::new(caps.clone(), dec);
                rep.expect_wave_boundary(ReplayWaveStamp::new(0, 0), 0xABCD)
                    .is_err()
                    || rep.stdout_write(b"exact-bytes").is_err()
                    || rep.finish().is_err()
            }
        };
        assert!(failed, "single-byte flip at offset {pos} must be rejected");
    }

    // 4. Negative control B: quadratic O(N^2) event cross-check trips WorkLimitExceeded.
    let quad_res = check_scaling_fresh(
        "neg_ctrl_quadratic_replay_scan",
        128,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |events| {
            let mut sum = 0u64;
            for &a in &events {
                for &b in &events {
                    sum = sum.wrapping_add(a ^ b);
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trip WorkLimitExceeded, got {quad_res:?}"
    );

    // 5. Negative control C: unexpected allocation inside ExpectZero trips UnexpectedAllocation.
    let r_alloc = check_scaling_fresh(
        "neg_ctrl_unexpected_alloc_in_steady_mock",
        64,
        3,
        |n| n,
        |n| {
            let mut total = 0usize;
            for i in 0..n {
                let mut v = Vec::with_capacity(32);
                v.resize(32, i as u8);
                total += black_box(v.len());
            }
            black_box(total)
        },
    )?;
    log_report(&r_alloc);
    assert!(
        matches!(
            r_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "unexpected allocation negative control must trip UnexpectedAllocation"
    );
    Ok(())
}
