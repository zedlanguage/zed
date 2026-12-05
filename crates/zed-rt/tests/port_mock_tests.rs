//! Comprehensive tests for deterministic in-memory port test doubles (`MockPortHost`,
//! `MockFs`, `MockNet`, `MockProc`, `MockStore`, `FaultScript`), `ZEDRLOG3` wire codec
//! (tags `1..=18`, backward compatibility, anti-OOM bounds), and strict divergence latching
//! (`R5-01a/test-doubles`, `design/03-06 §6.10`, `design/05-05 §5.1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::net::SocketAddr;

use zed_rt::port_fs::{DirEdit, DirEntry, FileKind, FsError};
use zed_rt::port_log::{LogError, LogKeypath, LogMode};
use zed_rt::port_net::{HostPattern, NetError, NetGrant, PortRange};
use zed_rt::port_policy::{
    BackoffSchedule, BoundedPortQueue, BreakerState, CircuitBreaker, Deadline, HedgeLegResult,
    HedgePolicy, HedgeWinner, PolicyClock, PolicyError, QueuePushOutcome, RateLimiter, RetryPolicy,
    TimeoutPolicy,
};
use zed_rt::port_proc::{
    ExitCode, OomCause, ProcError, ProcGrant, ProcStatus, RunOutput, SpawnSpec,
};
use zed_rt::port_types::{CommitStrength, IoReason, OverflowPolicy, PortAck};
use zed_rt::store::{
    StoreColType, StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema, StoreValue,
};
use zed_rt::{
    ClockReading, FaultScript, FaultTarget, FsDirEvent, LogEvent, MockFault, MockFsNode,
    MockPortHost, MockStore, NetEvent, PolicyEvent, PortCaps, PortError, ProcEvent, RandomEvent,
    RecordingHost, ReplayEvent, ReplayFormatVersion, ReplayFsDirOp, ReplayHost, ReplayLog,
    ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp, ReplayWaveStamp, RtPortHost,
    StoreEvent, StoreReplayResult, Word, builtin_atom,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_fs_reason<T: std::fmt::Debug>(res: Result<T, FsError>, want: IoReason) {
    assert_eq!(res.err().map(|err| err.reason()), Some(want));
}

fn assert_log_reason(res: Result<(), LogError>, want: IoReason) {
    assert!(matches!(res, Err(LogError::Io { reason, .. }) if reason == want));
}

fn assert_denied<T>(res: Result<T, PortError>) {
    assert!(matches!(res, Err(PortError::PermissionDenied { .. })));
}

fn assert_mismatch_at<T>(res: Result<T, PortError>, at: usize) {
    assert!(matches!(res, Err(PortError::ReplayMismatch { index, .. }) if index == at));
}

fn de(name: &str, kind: FileKind) -> DirEntry {
    DirEntry {
        name: name.to_owned(),
        kind,
    }
}

fn ok_run(stdout: &[u8]) -> RunOutput {
    RunOutput {
        stdout: stdout.to_vec(),
        stderr: Vec::new(),
        status: ProcStatus::Ok,
    }
}

fn v3_frame(prefix: &[u8], zeros: usize, suffix: &[u8]) -> Vec<u8> {
    let mut frame = b"ZEDRLOG3".to_vec();
    frame.push(0);
    frame.extend_from_slice(&1u64.to_le_bytes());
    frame.extend_from_slice(prefix);
    frame.resize(frame.len() + zeros, 0);
    frame.extend_from_slice(suffix);
    frame
}

fn rich_caps() -> Result<PortCaps, PortError> {
    let loopback = NetGrant::new(HostPattern::loopback_v4(), PortRange::new(8000, 9000)?);
    let proc_grant = ProcGrant::new("/usr/bin/echo")?.allow_env("MODE")?;
    Ok(PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("work")?
        .allow_write("work")?
        .allow_read("/abs")?
        .allow_write("/abs")?
        .allow_net_connect(loopback.clone())
        .allow_net_listen(loopback)
        .allow_proc_spawn(proc_grant))
}

fn store_schema() -> Result<StoreSchema, StoreError> {
    StoreSchema::new(
        "orders",
        StoreKind::Postgres,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("note", StoreColType::Utf8String { max_len: Some(64) }).nullable(),
            StoreColumn::new("code", StoreColType::Int64).unique(),
        ],
    )
}

#[test]
fn mock_port_host_all_eight_doubles_and_capability_checks() -> TestRes {
    let caps = rich_caps()?;
    let mut host = MockPortHost::new(caps.clone())
        .with_stdin("alpha\r\nbeta-long-line\n")
        .with_clock(10_000, 5_000, 250)
        .with_log_mode(LogMode::Precise)
        .with_random_seed([7u8; 32])
        .with_file("work/sub/b.txt", b"beta")?;

    // 1. stdio + virtual clock (zero OS wall-clock dependency).
    assert_eq!(host.stdin_read_line()?, Some("alpha".to_owned()));
    let sb = host.stdin_read_line_bounded(Some(4));
    assert_eq!(
        sb,
        Err(PortError::BudgetExceeded {
            bytes: 14,
            limit: 4
        })
    );
    assert_eq!(host.stdin_read_line()?, None);
    host.stdout_write(b"out-1")?;
    host.stderr_write(b"err-1")?;
    assert_eq!(
        (host.stdout_bytes(), host.stderr_bytes()),
        (&b"out-1"[..], &b"err-1"[..])
    );
    let cr = ClockReading {
        wall_ns: 10_000,
        monotonic_ns: 5_000,
    };
    assert_eq!(host.clock_reading(), cr);
    let (m0, m1) = (
        host.clock_now()?.monotonic_ns,
        host.clock_now()?.monotonic_ns,
    );
    assert_eq!(
        (m0, m1, host.monotonic_ns_unchecked()),
        (5_000, 5_250, 5_250)
    );
    host.advance_ns(1_000);
    assert_eq!(host.now_monotonic_ns(), 6_250);

    // 2. MockFs: files, dirs, symlinks (relative, absolute, escaped, loop), other, list/edit/delete.
    let fs = host.fs_mut();
    fs.seed_file("work/sub/a.txt", b"alpha")?;
    fs.seed_dir("work/sub/nested")?;
    for (lnk, tgt) in [
        ("work/sub/link_a", "a.txt"),
        ("work/sub/link_abs", "/abs/target.txt"),
        ("work/sub/link_escape", "/secret/nope.txt"),
        ("work/sub/loop_a", "loop_b"),
        ("work/sub/loop_b", "loop_a"),
    ] {
        fs.seed_symlink(lnk, tgt)?;
    }
    fs.seed_other("work/sub/fifo")?;
    fs.seed_file("/abs/target.txt", b"abs-ok")?;
    fs.seed_file("/secret/nope.txt", b"secret")?;

    assert_eq!(host.file_read("work/sub/a.txt")?, b"alpha");
    assert_eq!(host.file_read("work/sub/link_a")?, b"alpha");
    assert_eq!(host.file_read("work/sub/link_abs")?, b"abs-ok");
    for denied in ["work/sub/link_escape", "work/sub/loop_a"] {
        assert_denied(host.file_read(denied));
    }
    let fb = host.file_read_bounded("work/sub/a.txt", Some(2));
    assert_eq!(fb, Err(PortError::BudgetExceeded { bytes: 5, limit: 2 }));
    for io_p in ["work/sub/nested", "work/sub/fifo"] {
        assert!(matches!(host.file_read(io_p), Err(PortError::Io { .. })));
    }
    let nf = host.file_read("work/sub/missing");
    assert!(matches!(nf, Err(PortError::NotFound { .. })));

    host.file_write("work/sub/out.txt", b"written")?;
    let fs_ref = host.fs();
    assert_eq!(fs_ref.file_bytes("work/sub/out.txt"), Some(&b"written"[..]));
    assert!(fs_ref.contains("work/sub/out.txt") && fs_ref.file_bytes("work/sub/nested").is_none());
    assert!(host.file_write("work/sub/nested", b"x").is_err());
    assert!(host.file_write("work/sub/a.txt/child", b"x").is_err());
    // Regression: writing under a regular-file ancestor fails closed without corrupting MockFs!
    let nw = host.file_write("work/sub/a.txt/deep/nested.txt", b"data");
    assert!(matches!(nw, Err(PortError::Io { op: "fs.write", .. })));
    let (has_d, has_f) = (
        host.fs().contains("work/sub/a.txt/deep"),
        host.fs().contains("work/sub/a.txt/deep/nested.txt"),
    );
    assert!(!has_d && !has_f && host.file_read("work/sub/a.txt")? == b"alpha");

    // list_dir sorted UTF-8, excludes `.`/`..`, never follows symlinks!
    let listed = host.list_dir("work/sub")?;
    let names: Vec<(&str, FileKind)> = listed.iter().map(|e| (e.name.as_str(), e.kind)).collect();
    assert_eq!(
        names,
        vec![
            ("a.txt", FileKind::File),
            ("b.txt", FileKind::File),
            ("fifo", FileKind::Other),
            ("link_a", FileKind::Link),
            ("link_abs", FileKind::Link),
            ("link_escape", FileKind::Link),
            ("loop_a", FileKind::Link),
            ("loop_b", FileKind::Link),
            ("nested", FileKind::Dir),
            ("out.txt", FileKind::File),
        ]
    );
    for (p, r) in [
        ("work/sub/link_a", IoReason::NotADirectory),
        ("work/missing_dir", IoReason::NotFound),
    ] {
        assert_fs_reason(host.list_dir(p), r);
    }

    // DirEdit: Create, CreateParents, Remove, RemoveTree + error branches.
    host.edit_dir("work/d1", DirEdit::Create)?;
    host.edit_dir("work/deep/a/b", DirEdit::CreateParents)?;
    host.edit_dir("work/deep/a/b", DirEdit::CreateParents)?;
    for (p, ed, want) in [
        ("work/d1", DirEdit::Create, IoReason::Exists),
        (
            "work/missing_parent/child",
            DirEdit::Create,
            IoReason::NotFound,
        ),
        (
            "work/sub/a.txt/child",
            DirEdit::Create,
            IoReason::NotADirectory,
        ),
        (
            "work/sub/a.txt",
            DirEdit::CreateParents,
            IoReason::NotADirectory,
        ),
        ("work/deep", DirEdit::Remove, IoReason::Exists),
        ("work/sub/link_a", DirEdit::Remove, IoReason::NotADirectory),
        ("work/no_dir", DirEdit::Remove, IoReason::NotFound),
        (
            "work/sub/a.txt",
            DirEdit::RemoveTree,
            IoReason::NotADirectory,
        ),
        ("work/no_tree", DirEdit::RemoveTree, IoReason::NotFound),
    ] {
        assert_fs_reason(host.edit_dir(p, ed), want);
    }
    host.edit_dir("work/d1", DirEdit::Remove)?;
    host.edit_dir("work/deep", DirEdit::RemoveTree)?;
    assert!(!host.fs().contains("work/deep/a/b"));

    // #delete rejects directories with #notAFile and unlinks symlink without touching target.
    assert_fs_reason(host.delete_file("work/sub/nested"), IoReason::NotAFile);
    assert_fs_reason(host.delete_file("work/sub/ghost"), IoReason::NotFound);
    host.delete_file("work/sub/link_a")?;
    assert!(!host.fs().contains("work/sub/link_a"));
    assert_eq!(host.file_read("work/sub/a.txt")?, b"alpha");
    assert_fs_reason(host.delete_file("work/../escape"), IoReason::BadName);
    let d_err = host.delete_file("/denied/x");
    assert!(matches!(d_err, Err(FsError::PermissionDenied { .. })));

    // 3. MockNet: TCP/UDP listen, connect, send, recv, budget, and denied cap checks.
    let (addr, denied_addr): (SocketAddr, SocketAddr) =
        ("127.0.0.1:8080".parse()?, "127.0.0.1:9999".parse()?);
    let na = "127.0.0.1:8080";
    let (la, ca) = (host.tcp_listen(addr)?, host.tcp_connect(addr)?);
    assert_eq!((la, ca), (PortAck::Ok, PortAck::Ok));
    assert!(host.net().is_listening(addr) && host.net().is_connected(addr));
    assert_eq!(host.tcp_send(addr, b"ping")?, PortAck::Ok);
    assert!(host.net().sent_tcp().len() == 1 && host.tcp_recv(addr, 64)?.is_empty());
    host.net_mut().enqueue_tcp_recv(na, b"pong".to_vec());
    assert_eq!(host.tcp_recv(addr, 64)?, b"pong");
    host.net_mut().enqueue_tcp_recv(na, b"too-large".to_vec());
    let tb = host.tcp_recv(addr, 4);
    assert_eq!(tb, Err(NetError::BudgetExceeded { bytes: 9, limit: 4 }));
    assert_eq!(host.udp_send(addr, b"dgram")?, PortAck::Ok);
    assert!(host.net().sent_udp().len() == 1 && host.udp_recv(addr, 64).is_err());
    host.net_mut()
        .enqueue_udp_recv(na, "127.0.0.1:8081", b"hello-udp".to_vec());
    assert_eq!(host.udp_recv(addr, 64)?.1, b"hello-udp");
    host.net_mut()
        .enqueue_udp_recv(na, "127.0.0.1:8081", b"oversize".to_vec());
    let ub = host.udp_recv(addr, 3);
    assert_eq!(ub, Err(NetError::BudgetExceeded { bytes: 8, limit: 3 }));
    assert!(host.tcp_connect(denied_addr).is_err() && host.tcp_listen(denied_addr).is_err());

    // 4. MockProc: direct argv matching, env/cwd cap checks, budget, unscripted #notFound.
    host.proc_mut()
        .script_run("/usr/bin/echo", vec!["hello".into()], ok_run(b"hello\n"));
    let spec = SpawnSpec::new("/usr/bin/echo")
        .with_args(["hello"])
        .with_env("MODE", "test")
        .with_cwd("work");
    let run_out = host.run_proc(&spec)?;
    assert_eq!(
        (run_out.stdout.as_slice(), run_out.status),
        (&b"hello\n"[..], ProcStatus::Ok)
    );
    assert_eq!(host.proc().invocations().len(), 1);
    assert!(host.run_proc(&spec).is_err());
    host.proc_mut()
        .script_run("/usr/bin/echo", vec!["big".into()], ok_run(b"0123456789"));
    let big_spec = SpawnSpec::new("/usr/bin/echo")
        .with_args(["big"])
        .with_max_output_bytes(4);
    assert_eq!(
        host.run_proc(&big_spec),
        Err(ProcError::BudgetExceeded {
            bytes: 10,
            limit: 4
        })
    );
    assert!(host.run_proc(&SpawnSpec::new("/bin/sh")).is_err());

    // 5. StructuredLogger (Precise sorting + escaped() sanitization) + SeededRandom.
    host.log_message(LogKeypath::new(vec![2, 1]), "second\nforged")?;
    host.log_message(LogKeypath::new(vec![1, 0]), "first\x1b[31m")?;
    let entries = host.logger_mut().drain_entries();
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0].rendered, "1.0 first\\u{001b}[31m\n");
    assert_eq!(entries[1].rendered, "2.1 second\\nforged\n");

    let (idx0, draw0) = host.draw_random(&[1, 2], 16);
    assert_eq!(idx0, 0);
    let mut buf = [0u8; 16];
    assert_eq!(host.fill_random_zero_alloc(&[1, 2], &mut buf), 1);
    assert_ne!(draw0.as_slice(), &buf);
    let mut unprepped = [0u8; 8];
    assert_eq!(host.fill_random_zero_alloc(&[9, 9], &mut unprepped), 0);

    // 6. MockStore delegating directly to real Store + StoreTxn + Step-2 onAbort.
    let mut mstore = MockStore::new(store_schema()?);
    let mut txn = mstore.begin_txn()?;
    let row = StoreRow::new()
        .with_col("id", StoreValue::Int(1))
        .with_col("note", StoreValue::Utf8("init".to_owned()))
        .with_col("code", StoreValue::Int(100));
    txn.put("k1", row.clone());
    assert_eq!(mstore.commit_txn(txn, host.faults_mut())?, 1);
    assert_eq!(mstore.get("k1", host.faults_mut())?, &row);
    let txn_rb = mstore.begin_txn()?;
    mstore.rollback_txn(txn_rb)?;
    assert_eq!(mstore.store().rolled_back_count(), 1);
    let _leaked_txn = mstore.begin_txn()?;
    assert_eq!(mstore.abort_all(), 1);
    assert_eq!(mstore.store().aborted_count(), 1);
    assert_eq!(mstore.store_mut().active_txn_count(), 0);
    assert_eq!(mstore.registry_mut().active_count(), 0);

    // Verify MockFsNode enum matching.
    let _ = MockFsNode::Dir;
    Ok(())
}

#[test]
fn fault_script_all_17_io_reasons_and_real_resilience_state_machines() -> TestRes {
    // 1. Every canonical IoReason variant + non-IO MockFault variants convert cleanly.
    use FaultTarget as FT;
    use MockFault as MF;
    let mut all_faults: Vec<MF> = IoReason::UNIT_VARIANTS.into_iter().map(MF::Io).collect();
    all_faults.extend([
        MF::Io(IoReason::Other(123)),
        MF::Timeout,
        MF::Full,
        MF::BreakerOpen {
            retry_after_ns: 500,
        },
        MF::Collision { key: "k1".into() },
        MF::PermissionDenied {
            capability: "fs.write",
            target: "work/x".into(),
        },
        MF::BudgetExceeded {
            bytes: 99,
            limit: 16,
        },
    ]);
    assert_eq!(all_faults.len(), 23);
    for fault in &all_faults {
        let _ = (
            fault.to_atom_word(),
            fault.to_port_ack(),
            fault.to_policy_error(1_000),
            fault.to_port_error("op", "target"),
            fault.to_fs_error("fs.op", "work/p"),
            fault.to_net_error("net.op", "127.0.0.1:8080"),
            fault.to_proc_error("proc.op", "/usr/bin/echo"),
            fault.to_store_error("k1"),
        );
    }
    for (fault, atom) in [
        (MF::Timeout, builtin_atom::TIMEOUT),
        (MF::Full, builtin_atom::FULL),
        (
            MF::BreakerOpen { retry_after_ns: 1 },
            builtin_atom::BREAKER_OPEN,
        ),
        (MF::Collision { key: "k".into() }, builtin_atom::COLLISION),
        (
            MF::BudgetExceeded { bytes: 8, limit: 4 },
            builtin_atom::ALLOC_FAILED,
        ),
    ] {
        assert_eq!(fault.to_atom_word(), Word::atom(atom));
    }

    // 2. FaultScript FIFO queues across all FaultTargets on MockPortHost + MockStore.
    let caps = rich_caps()?;
    let mut host = MockPortHost::new(caps)
        .with_stdin("ok\n")
        .with_clock(100, 1_000, 100);
    let addr: SocketAddr = "127.0.0.1:8080".parse()?;
    for (tgt, fault) in [
        (FT::Stdin, MF::Io(IoReason::Lost)),
        (FT::Stdout, MF::Io(IoReason::NoSpace)),
        (FT::Stderr, MF::Timeout),
        (FT::Clock, MF::Full),
        (FT::FsRead, MF::Io(IoReason::Busy)),
        (FT::FsWrite, MF::Io(IoReason::NoSpace)),
        (FT::FsDir, MF::Io(IoReason::DeviceError)),
        (FT::FsDir, MF::Io(IoReason::Denied)),
        (FT::FsDelete, MF::Io(IoReason::Busy)),
        (FT::NetListen, MF::Io(IoReason::Refused)),
        (FT::NetConnect, MF::Timeout),
        (FT::NetSend, MF::Full),
        (FT::NetSend, MF::Timeout),
        (FT::NetRecv, MF::Io(IoReason::Unreachable)),
        (FT::NetRecv, MF::Io(IoReason::Lost)),
        (FT::ProcRun, MF::Io(IoReason::NotExecutable)),
    ] {
        host.faults_mut().push_fault(tgt, fault);
    }
    assert!(
        [
            host.stdin_read_line().is_err(),
            host.stdout_write(b"x").is_err(),
            host.stderr_write(b"x").is_err(),
            host.clock_now().is_err(),
            host.file_read("work/a").is_err(),
            host.file_write("work/a", b"x").is_err(),
            host.list_dir("work").is_err(),
            host.edit_dir("work/x", DirEdit::Create).is_err(),
            host.delete_file("work/a").is_err(),
            host.tcp_listen(addr).is_err(),
            matches!(host.tcp_connect(addr), Err(NetError::Timeout { .. })),
            host.tcp_send(addr, b"a")? == PortAck::Full,
            host.udp_send(addr, b"a")? == PortAck::Timeout,
            host.tcp_recv(addr, 16).is_err(),
            host.udp_recv(addr, 16).is_err(),
            host.run_proc(&SpawnSpec::new("/usr/bin/echo")).is_err(),
        ]
        .into_iter()
        .all(|b| b)
    );
    host.faults_mut().push_sequence(
        FT::Log,
        [
            Some(MF::PermissionDenied {
                capability: "log",
                target: "log".into(),
            }),
            Some(MF::BudgetExceeded {
                bytes: 32,
                limit: 8,
            }),
            Some(MF::Timeout),
            Some(MF::Full),
            Some(MF::Io(IoReason::DeviceError)),
            None,
        ],
    );
    let kp = || LogKeypath::new(vec![1]);
    assert_eq!(host.faults().pending_len(FT::Log), 6);
    assert!(matches!(
        host.log_message(kp(), "a"),
        Err(LogError::PermissionDenied)
    ));
    assert!(matches!(
        host.log_message(kp(), "a"),
        Err(LogError::BudgetExceeded { .. })
    ));
    for want in [IoReason::Lost, IoReason::Limit, IoReason::DeviceError] {
        assert_log_reason(host.log_message(kp(), "a"), want);
    }
    host.log_message(kp(), "ok")?;

    let mut mstore = MockStore::new(store_schema()?);
    host.faults_mut()
        .push_fault(FT::StoreGet, MF::Io(IoReason::NotFound));
    assert!(matches!(
        mstore.get("k1", host.faults_mut()),
        Err(StoreError::NotFound { .. })
    ));
    let txn = mstore.begin_txn()?;
    host.faults_mut()
        .push_fault(FT::StoreCommit, MF::Collision { key: "k1".into() });
    assert!(matches!(
        mstore.commit_txn(txn, host.faults_mut()),
        Err(StoreError::Collision { .. })
    ));
    assert_eq!(mstore.store().active_txn_count(), 0);

    // 3. Real RetryPolicy + CircuitBreaker + RateLimiter + TimeoutPolicy + HedgePolicy + Queue.
    let retry = RetryPolicy::new(3, BackoffSchedule::Constant { delay_ns: 50 });
    host.faults_mut().push_sequence(
        FT::NetSend,
        [Some(MF::Io(IoReason::Busy)), Some(MF::Timeout), None],
    );
    let t0 = host.now_monotonic_ns();
    let retry_out = host.execute_retry(
        retry,
        CommitStrength::Idempotent,
        Some(Deadline::at_ns(t0 + 500)),
        |_, h| {
            let now = h.now_monotonic_ns();
            h.faults_mut()
                .next_fault(FT::NetSend)
                .map_or(Ok("committed"), |f| Err(f.to_policy_error(now)))
        },
    )?;
    assert_eq!(
        (
            retry_out.value,
            retry_out.attempts,
            retry_out.total_backoff_ns,
            host.now_monotonic_ns()
        ),
        ("committed", 3, 100, t0 + 100)
    );
    assert!(matches!(
        host.execute_retry(retry, CommitStrength::Raw, None, |_, _| Ok(())),
        Err(PolicyError::ContractMismatch { .. })
    ));

    let mut breaker = CircuitBreaker::new(2, 200)?;
    for _ in 0..2 {
        assert!(
            host.execute_breaker(&mut breaker, |_| Err::<(), _>(PolicyError::Io(
                IoReason::Refused
            )))
            .is_err()
        );
    }
    assert!(matches!(breaker.state(), BreakerState::Open { .. }));
    assert!(matches!(
        host.execute_breaker(&mut breaker, |_| Ok(())),
        Err(PolicyError::BreakerOpen { .. })
    ));
    host.advance_ns(200);
    assert_eq!(host.execute_breaker(&mut breaker, |_| Ok(42))?, 42);
    assert_eq!(
        breaker.state(),
        BreakerState::Closed {
            consecutive_failures: 0
        }
    );

    let mut limiter = RateLimiter::new(2, 100, host.now_monotonic_ns())?;
    host.check_rate_limit(&mut limiter)?;
    host.check_rate_limit(&mut limiter)?;
    assert!(matches!(
        host.check_rate_limit(&mut limiter),
        Err(PolicyError::RateLimited { .. })
    ));
    host.advance_ns(100);
    host.check_rate_limit(&mut limiter)?;

    let timeout = TimeoutPolicy::new(50)?;
    assert!(matches!(
        timeout.execute(&mut host, |clk, _| {
            clk.advance_ns(60);
            Ok(())
        }),
        Err(PolicyError::Timeout { .. })
    ));

    let hedge = HedgePolicy::new(30)?;
    let leg = |d, v| HedgeLegResult {
        duration_ns: d,
        outcome: Ok(v),
    };
    let h_out = hedge.execute_raced(
        CommitStrength::Idempotent,
        &mut host,
        None,
        || leg(90, "slow"),
        || leg(10, "fast"),
    )?;
    assert_eq!(
        (h_out.winner, h_out.value),
        (HedgeWinner::Secondary, "fast")
    );

    let mut q = BoundedPortQueue::<u32>::new(1, OverflowPolicy::Full)?;
    assert_eq!(
        (q.push(1), q.push(2)),
        (QueuePushOutcome::Enqueued, QueuePushOutcome::Full(2))
    );
    let mut fs = FaultScript::new();
    fs.push_ok(FT::Stdin);
    assert_eq!(fs.next_fault(FT::Stdin), None);
    Ok(())
}

fn build_all_v3_events_log() -> ReplayLog {
    let mut row = StoreRow::new();
    row.set("c_null", StoreValue::Null);
    row.set("c_bool", StoreValue::Bool(true));
    row.set("c_int", StoreValue::Int(-42));
    row.set("c_f64", StoreValue::f64(3.5));
    row.set("c_utf8", StoreValue::Utf8("zed".to_owned()));
    row.set("c_bytes", StoreValue::Bytes(vec![1, 2, 3]));
    row.set("c_ts", StoreValue::Timestamp(999_000));

    let mut log = ReplayLog::new().with_initial_monotonic_ns(12_345);
    log.push(ReplayEvent::WaveBoundary {
        stamp: ReplayWaveStamp::new(1, 0),
        input_digest: 0xDEAD_BEEF_CAFE_BABE,
    });
    for (op, reason) in [
        (ReplayFsDirOp::List, None),
        (ReplayFsDirOp::Edit(DirEdit::Create), None),
        (ReplayFsDirOp::Edit(DirEdit::CreateParents), None),
        (ReplayFsDirOp::Edit(DirEdit::Remove), Some(IoReason::Exists)),
        (ReplayFsDirOp::Edit(DirEdit::RemoveTree), None),
        (ReplayFsDirOp::Delete, Some(IoReason::Other(-7))),
    ] {
        log.push(ReplayEvent::FsDir(FsDirEvent {
            op,
            path: "work/dir".to_owned(),
            entries: vec![
                de("a", FileKind::File),
                de("b", FileKind::Dir),
                de("c", FileKind::Link),
                de("d", FileKind::Other),
            ],
            reason,
        }));
    }
    for (op, ack) in [
        (ReplayNetOp::TcpConnect, PortAck::Ok),
        (ReplayNetOp::TcpListen, PortAck::IoError(IoReason::Refused)),
        (ReplayNetOp::TcpSend, PortAck::Timeout),
        (ReplayNetOp::TcpRecv, PortAck::Full),
        (ReplayNetOp::UdpSend, PortAck::IoError(IoReason::Other(99))),
        (ReplayNetOp::UdpRecv, PortAck::Ok),
    ] {
        log.push(ReplayEvent::Net(NetEvent {
            op,
            addr: "127.0.0.1:8080".to_owned(),
            payload: b"pkt".to_vec(),
            ack,
        }));
    }
    for status in [
        ProcStatus::Ok,
        ProcStatus::Exit(ExitCode::from_u8(2)),
        ProcStatus::Signal(15),
        ProcStatus::OutOfMemory(OomCause::Limit),
        ProcStatus::OutOfMemory(OomCause::System),
        ProcStatus::Timeout,
    ] {
        log.push(ReplayEvent::Proc(ProcEvent {
            executable: "/usr/bin/echo".to_owned(),
            args: vec!["--flag".to_owned()],
            stdout: b"o".to_vec(),
            stderr: b"e".to_vec(),
            status,
        }));
    }
    for (op, maybe_row, collision) in [
        (ReplayStoreOp::Get, Some(row.clone()), false),
        (ReplayStoreOp::CommitPut, Some(row), false),
        (ReplayStoreOp::CommitDelete, None, true),
        (ReplayStoreOp::Rollback, None, false),
    ] {
        log.push(ReplayEvent::Store(StoreEvent {
            op,
            key: "k1".to_owned(),
            generation: 7,
            row: maybe_row,
            collision,
        }));
    }
    for (mode, kp, rendered, discarded) in [
        (LogMode::Precise, vec![1, 2], "1.2 hello\n", false),
        (LogMode::AsObserved, vec![3], "3 discarded\n", true),
    ] {
        log.push(ReplayEvent::Log(LogEvent {
            mode,
            keypath: kp,
            rendered: rendered.to_owned(),
            discarded,
        }));
    }
    log.push(ReplayEvent::Random(RandomEvent {
        keypath: vec![4, 5],
        draw_index: 2,
        bytes: vec![0xAA, 0xBB, 0xCC],
    }));
    use ReplayPolicyKind as PK;
    use ReplayPolicyOutcome as PO;
    for (kind, outcome) in [
        (PK::Timeout, PO::Timeout),
        (PK::Retry, PO::Ok),
        (PK::Hedge, PO::Full),
        (PK::Breaker, PO::BreakerOpen),
        (PK::RateLimit, PO::RateLimited),
        (PK::Bound, PO::IoError(IoReason::Busy)),
        (PK::Retry, PO::ContractMismatch),
    ] {
        log.push(ReplayEvent::Policy(PolicyEvent {
            kind,
            target: "port:net".to_owned(),
            clock_ns: 55_000,
            outcome,
        }));
    }
    log
}

#[test]
fn zedrlog3_round_trip_backward_compat_and_anti_oom_corruption() -> TestRes {
    // 1. Full ZEDRLOG3 round-trip over all v3 event tags & variants.
    let v3_log = build_all_v3_events_log();
    assert!(v3_log.requires_v3());
    let encoded_v3 = v3_log.encode();
    assert!(encoded_v3.starts_with(b"ZEDRLOG3"));
    let (decoded_v3, ver) = ReplayLog::decode_with_version(&encoded_v3)?;
    assert_eq!(ver, ReplayFormatVersion::V3);
    assert_eq!(decoded_v3, v3_log);

    // 2. Pure R1 logs preserve ZEDRLOG2 by default, while encode_v3 emits ZEDRLOG3.
    let mut r1_log = ReplayLog::new().with_initial_monotonic_ns(99);
    r1_log.push(ReplayEvent::StdoutWrite {
        bytes: b"hi".to_vec(),
    });
    assert!(!r1_log.requires_v3());
    let (enc_v2, enc_v3_r1) = (r1_log.encode(), r1_log.encode_v3());
    assert!(enc_v2.starts_with(b"ZEDRLOG2") && enc_v3_r1.starts_with(b"ZEDRLOG3"));
    assert_eq!(
        ReplayLog::decode_with_version(&enc_v2)?.1,
        ReplayFormatVersion::V2
    );
    assert_eq!(
        ReplayLog::decode_with_version(&enc_v3_r1)?.1,
        ReplayFormatVersion::V3
    );

    // Legacy ZEDRLOG1 header decodes as V1; v3 tag inside ZEDRLOG2 is rejected.
    let mut v1_bytes = b"ZEDRLOG1".to_vec();
    v1_bytes.extend_from_slice(&0u64.to_le_bytes());
    let (v1_dec, v1_ver) = ReplayLog::decode_with_version(&v1_bytes)?;
    assert!(v1_ver == ReplayFormatVersion::V1 && v1_dec.is_empty());

    let mut smuggled_v2 = b"ZEDRLOG2".to_vec();
    smuggled_v2.push(0);
    smuggled_v2.extend_from_slice(&1u64.to_le_bytes());
    smuggled_v2.push(11);
    smuggled_v2.extend_from_slice(&[0u8; 24]);
    assert!(matches!(
        ReplayLog::decode(&smuggled_v2),
        Err(PortError::CorruptReplayLog { detail, .. }) if detail.contains("ZEDRLOG3")
    ));

    let mut flipped = encoded_v3.clone();
    let tail = flipped.len() - 1;
    flipped[tail] ^= 0x01;
    assert!(matches!(
        ReplayLog::decode(&flipped),
        Err(PortError::CorruptReplayLog { .. })
    ));

    // Exhaustive prefix truncations on ZEDRLOG3 frame (every byte boundary).
    for cut in 0..encoded_v3.len() {
        assert_eq!(
            ReplayLog::decode(&encoded_v3[..cut])
                .err()
                .map(|err| err.to_atom()),
            Some(Word::atom(builtin_atom::REPLAY_MISMATCH))
        );
    }

    // 5. Anti-OOM bombs & invalid enum discriminant tags across all v3 tags.
    let max64 = u64::MAX.to_le_bytes();
    let bad_dir_kind: [u8; 17] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99];
    let bad_store_oom: [u8; 9] = [1, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF];
    let bad_store_val: [u8; 18] = [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99];
    for frame in [
        v3_frame(&[99], 0, &[]),
        v3_frame(&[12, 99], 0, &[]),
        v3_frame(&[12], 9, &max64),
        v3_frame(&[12], 9, &bad_dir_kind),
        v3_frame(&[12], 17, &[1, 99]),
        v3_frame(&[13, 99], 0, &[]),
        v3_frame(&[13], 17, &[99]),
        v3_frame(&[14], 8, &max64),
        v3_frame(&[14], 32, &[99]),
        v3_frame(&[14], 32, &[3, 99]),
        v3_frame(&[15, 99], 0, &[]),
        v3_frame(&[15], 17, &bad_store_oom),
        v3_frame(&[15], 17, &bad_store_val),
        v3_frame(&[16, 99], 0, &[]),
        v3_frame(&[16, 0], 0, &max64),
        v3_frame(&[17], 0, &max64),
        v3_frame(&[18, 99], 0, &[]),
        v3_frame(&[18], 17, &[99]),
    ] {
        assert!(matches!(
            ReplayLog::decode(&frame),
            Err(PortError::CorruptReplayLog { .. })
        ));
    }
    Ok(())
}

#[test]
fn replay_host_v3_recording_replay_and_strict_divergence_latch() -> TestRes {
    let caps = rich_caps()?;
    let mock = MockPortHost::new(caps.clone()).with_clock(2_000, 10_000, 50);
    let mut rec = RecordingHost::new(mock);
    assert_eq!(rec.now_monotonic_ns(), 10_000);
    rec.advance_ns(100);
    assert_eq!(rec.inner_mut().now_monotonic_ns(), 10_100);

    let stamp0 = ReplayWaveStamp::new(0, 0);
    let stamp1 = ReplayWaveStamp::new(1, 0);
    let row = StoreRow::new().with_col("id", StoreValue::Int(7));
    rec.begin_wave(stamp0, 0x1111);
    rec.stdout_write(b"wave0")?;
    rec.record_fs_dir(FsDirEvent {
        op: ReplayFsDirOp::List,
        path: "work".into(),
        entries: vec![de("a.txt", FileKind::File)],
        reason: None,
    });
    rec.record_fs_dir(FsDirEvent {
        op: ReplayFsDirOp::Delete,
        path: "work/dir".into(),
        entries: Vec::new(),
        reason: Some(IoReason::NotAFile),
    });
    let net_ev = NetEvent {
        op: ReplayNetOp::TcpSend,
        addr: "127.0.0.1:8080".into(),
        payload: b"hello".to_vec(),
        ack: PortAck::Ok,
    };
    let proc_ev = ProcEvent {
        executable: "/usr/bin/echo".into(),
        args: vec!["ok".into()],
        stdout: b"ok\n".to_vec(),
        stderr: Vec::new(),
        status: ProcStatus::Ok,
    };
    rec.record_net(net_ev.clone());
    rec.record_proc(proc_ev.clone());
    rec.record_store(StoreEvent {
        op: ReplayStoreOp::CommitPut,
        key: "k7".into(),
        generation: 1,
        row: Some(row.clone()),
        collision: false,
    });
    rec.record_log(LogEvent {
        mode: LogMode::Precise,
        keypath: vec![1],
        rendered: "1 hi\n".into(),
        discarded: false,
    });
    rec.record_random(RandomEvent {
        keypath: vec![2],
        draw_index: 0,
        bytes: vec![1, 2, 3, 4],
    });
    rec.record_policy(PolicyEvent {
        kind: ReplayPolicyKind::Breaker,
        target: "net".into(),
        clock_ns: 12_000,
        outcome: ReplayPolicyOutcome::Ok,
    });
    rec.begin_wave(stamp1, 0x2222);
    rec.stdout_write(b"wave1")?;

    let (_, log) = rec.into_parts();
    let encoded = log.encode();
    let decoded = ReplayLog::decode(&encoded)?;

    // Full matching replay.
    let mut rep = ReplayHost::new(caps.clone(), decoded.clone());
    assert_eq!(rep.next_wave_boundary(), Some(stamp0));
    assert_eq!(rep.remaining_events(), 12);
    rep.expect_wave_boundary(stamp0, 0x1111)?;
    assert_eq!(rep.current_wave(), Some(stamp0));
    assert_eq!(rep.next_wave_boundary(), None);
    rep.stdout_write(b"wave0")?;
    assert_eq!(
        rep.replay_fs_dir(ReplayFsDirOp::List, "work")?,
        Ok(vec![de("a.txt", FileKind::File)])
    );
    assert_eq!(
        rep.replay_fs_dir(ReplayFsDirOp::Delete, "work/dir")?,
        Err(IoReason::NotAFile)
    );
    assert_eq!(
        rep.replay_net(ReplayNetOp::TcpSend, "127.0.0.1:8080", Some(b"hello"))?,
        (b"hello".to_vec(), PortAck::Ok)
    );
    assert_eq!(
        rep.replay_proc("/usr/bin/echo", &["ok".into()])?.stdout,
        b"ok\n"
    );
    assert_eq!(
        rep.replay_store(ReplayStoreOp::CommitPut, "k7", Some(&row))?,
        StoreReplayResult {
            generation: 1,
            row: Some(row),
            collision: false
        }
    );
    rep.replay_log(LogMode::Precise, &[1], "1 hi\n", false)?;
    assert_eq!(rep.replay_random(&[2], 0, 4)?, vec![1, 2, 3, 4]);
    assert_eq!(
        rep.replay_policy(ReplayPolicyKind::Breaker, "net")?,
        (12_000, ReplayPolicyOutcome::Ok)
    );
    assert_eq!(rep.now_monotonic_ns(), 12_000);
    rep.advance_ns(50);
    assert_eq!(
        (rep.now_monotonic_ns(), rep.next_wave_boundary()),
        (12_050, Some(stamp1))
    );
    rep.finish_at_boundary(10)?;
    assert!(rep.finish_at_boundary(9).is_err());
    rep.expect_wave_boundary(stamp1, 0x2222)?;
    rep.stdout_write(b"wave1")?;
    rep.finish()?;

    // Strict divergence latching: once mismatched at event 1, matching retry stays latched!
    let mut latched = ReplayHost::new(caps.clone(), decoded.clone());
    latched.expect_wave_boundary(stamp0, 0x1111)?;
    assert_mismatch_at(latched.stdout_write(b"WRONG"), 1);
    assert!(latched.is_diverged() && latched.diverged_at() == Some(1));
    assert_mismatch_at(latched.stdout_write(b"wave0"), 1);
    assert!(latched.finish().is_err() && latched.finish_at_boundary(1).is_err());

    // Regressions: deny_all cap checks on replay_net/replay_proc + normalized proc path!
    let net_only = ReplayLog::from_events(vec![ReplayEvent::Net(net_ev)]);
    let proc_only = ReplayLog::from_events(vec![ReplayEvent::Proc(proc_ev)]);
    let mut denied_net = ReplayHost::new(PortCaps::deny_all(), net_only.clone());
    assert_denied(denied_net.replay_net(ReplayNetOp::TcpSend, "127.0.0.1:8080", Some(b"hello")));
    assert_denied(denied_net.replay_net(ReplayNetOp::TcpListen, "127.0.0.1:8080", None));
    let bad_addr =
        ReplayHost::new(caps.clone(), net_only).replay_net(ReplayNetOp::TcpSend, "bad-addr", None);
    assert!(matches!(bad_addr, Err(PortError::Io { op: "net", .. })));
    let mut denied_proc = ReplayHost::new(PortCaps::deny_all(), proc_only.clone());
    assert_denied(denied_proc.replay_proc("/usr/bin/echo", &["ok".into()]));
    let norm_out =
        ReplayHost::new(caps.clone(), proc_only).replay_proc("/usr/bin//echo", &["ok".into()])?;
    assert_eq!(norm_out.stdout, b"ok\n");

    // Regression: duplicate & backward ReplayWaveStamp rejected and latched!
    let wb = |s, d| ReplayEvent::WaveBoundary {
        stamp: s,
        input_digest: d,
    };
    let s12 = ReplayWaveStamp::new(1, 2);
    for bad in [s12, ReplayWaveStamp::new(1, 1), ReplayWaveStamp::new(0, 9)] {
        let mut rnm = ReplayHost::new(
            caps.clone(),
            ReplayLog::from_events(vec![wb(s12, 1), wb(bad, 2)]),
        );
        rnm.expect_wave_boundary(s12, 1)?;
        assert_mismatch_at(rnm.expect_wave_boundary(bad, 2), 1);
        assert!(rnm.is_diverged() && rnm.diverged_at() == Some(1));
    }

    // Verify tag mismatches across all v3 replay methods.
    let mk = || ReplayHost::new(caps.clone(), decoded.clone());
    let tag_errs = [
        mk().expect_wave_boundary(stamp0, 0x9999).is_err(),
        mk().replay_fs_dir(ReplayFsDirOp::List, "work").is_err(),
        mk().replay_net(ReplayNetOp::TcpSend, "127.0.0.1:8080", Some(b"x"))
            .is_err(),
        mk().replay_proc("/usr/bin/echo", &[]).is_err(),
        mk().replay_store(ReplayStoreOp::Get, "k", None).is_err(),
        mk().replay_log(LogMode::Precise, &[1], "bad", false)
            .is_err(),
        mk().replay_random(&[2], 0, 4).is_err(),
        mk().replay_policy(ReplayPolicyKind::Breaker, "net")
            .is_err(),
    ];
    assert!(tag_errs.into_iter().all(|ok| ok));
    Ok(())
}
