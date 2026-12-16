//! Slice B pre-`v0.0.1` soundness, security, concurrency, and coverage audit
//! for `zed-rt` ports, replay/Merkle, store, memo, cancel, TLS, and scheduler.

#![forbid(unsafe_code)]

use std::net::{Ipv4Addr, Ipv6Addr};
use std::sync::{Arc, Barrier};
use std::{error::Error, io, thread, time::Duration};

use zed_rt::cancel_group::{PureRef, RefCapabilityGrant, SyncRefHandle, UpdaterEffectContract};
use zed_rt::port_fs::{FileKind, SandboxedFs};
use zed_rt::port_net::{HostPattern, NetHost};
use zed_rt::port_proc::{ExitCode, ProcGrant, ProcHost, ProcStatus, SpawnSpec};
use zed_rt::replay::{ReplayEvent, ReplayLog, ReplayMerkleChain};
use zed_rt::tls_tcp::record::{TLS_CT_APPLICATION_DATA, TlsRecordLayer};
use zed_rt::*;

type TestResult = Result<(), Box<dyn Error>>;

struct MinimalPortHost(PortCaps);
impl RtPortHost for MinimalPortHost {
    fn caps(&self) -> &PortCaps {
        &self.0
    }
    fn stdout_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn stderr_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Ok(None)
    }
    fn file_read(&mut self, _: &str) -> Result<Vec<u8>, PortError> {
        Ok(Vec::new())
    }
    fn file_write(&mut self, _: &str, _: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Ok(ClockReading {
            wall_ns: 0,
            monotonic_ns: 0,
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}

#[test]
fn audit_default_rt_port_host_denies_all_optional_caps() {
    let mut h = MinimalPortHost(PortCaps::deny_all());
    let a = "127.0.0.1:0";
    let errs = [
        h.stdin_read_bytes_bounded(16).is_err(),
        h.file_exists("/a").is_err(),
        h.file_list("/a").is_err(),
        h.log_write("x").is_err(),
        h.net_tcp_listen(a).is_err(),
        h.net_tcp_connect(a).is_err(),
        h.net_tcp_accept(1).is_err(),
        h.net_tcp_send(1, b"a").is_err(),
        h.net_tcp_recv(1, 8).is_err(),
        h.net_local_addr(1).is_err(),
        h.net_udp_bind(a).is_err(),
        h.net_udp_send_to(1, a, b"a").is_err(),
        h.net_udp_recv_from(1, 8).is_err(),
        h.net_close(1).is_err(),
        h.proc_run("echo", &[], None).is_err(),
        h.signal_subscribe(SignalKind::SigInt).is_err(),
        h.signal_unsubscribe(SignalKind::SigInt).is_err(),
        h.signal_poll().is_err(),
    ];
    assert!(errs.into_iter().all(|b| b));
}

#[test]
fn audit_mock_fs_hardening_and_replay_host_and_signal_paths() -> TestResult {
    let mut caps = PortCaps::deny_all();
    caps.read_paths.extend(["/".into(), ".".into()]);
    caps.write_paths.insert("/".into());
    (caps.stdout, caps.log, caps.signal, caps.stdin, caps.clock) = (true, true, true, true, true);
    caps.proc_spawn.insert(ProcGrant::new("/bin/echo")?);
    let mut fs = MockFs::new();
    assert!(
        fs.seed_file("", b"x").is_err()
            && fs.seed_dir("").is_err()
            && fs.seed_symlink("", "x").is_err()
            && fs.seed_other("").is_err()
    );
    fs.seed_file("/a.txt", b"ok")?;
    fs.seed_file("rel.txt", b"ok")?;
    fs.seed_symlink("/rel_link", "a.txt")?;
    fs.seed_symlink("rel_dot", "rel.txt")?;
    fs.seed_other("/dev_other")?;
    assert!(matches!(
        fs.write_file(&caps, "/rel_link", b"x"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        fs.write_file(&caps, "/dev_other", b"x"),
        Err(PortError::Io { .. })
    ));
    assert_eq!(fs.read_file(&caps, "/rel_link", None)?, b"ok");
    assert_eq!(fs.read_file(&caps, "rel_dot", None)?, b"ok");
    assert!(fs.read_file(&caps, "", None).is_err() && fs.delete_file(&caps, "").is_err());
    assert!(
        MockProc::default()
            .run(
                &PortCaps::deny_all(),
                &SpawnSpec::new(""),
                &mut FaultScript::default()
            )
            .is_err()
    );
    assert!(fs.list_dir(&caps, "/")?.iter().any(|e| e.name == "a.txt"));
    assert!(
        fs.list_dir(&caps, ".")?
            .iter()
            .any(|e| e.kind == FileKind::File)
    );
    let mut host = MockPortHost::new(caps.clone());
    assert!(host.logger().emitted().is_empty());
    host.signal_subscribe(SignalKind::SigInt)?;
    let _ = host.queue_signal(SignalKind::SigInt);
    assert!(host.signal_poll()?.is_some());
    host.signal_unsubscribe(SignalKind::SigInt)?;
    let mut fault_host = MockPortHost::new(caps.clone());
    fault_host
        .faults_mut()
        .push_fault(FaultTarget::Signal, MockFault::Timeout);
    assert!(fault_host.signal_poll().is_err());
    fault_host.faults_mut().push_fault(
        FaultTarget::Stdout,
        MockFault::BudgetExceeded { bytes: 9, limit: 4 },
    );
    let mut rec_b = RecordingHost::new(fault_host);
    assert!(rec_b.stdout_write(b"123456789").is_err());
    let mut tighter = caps.clone();
    tighter.log = false;
    assert!(host.restrict_to(&tighter).log_write("blocked").is_err());
    let mut log = ReplayLog::new();
    log.push(ReplayEvent::StdinRead {
        line: Some("line1".into()),
    });
    log.push(ReplayEvent::ClockNow(ClockReading {
        wall_ns: 100,
        monotonic_ns: 200,
    }));
    log.push(ReplayEvent::FileRead {
        path: "/cfg.txt".into(),
        content: Some(b"val".to_vec()),
    });
    log.push(ReplayEvent::Proc(ProcEvent {
        executable: "/bin/echo".into(),
        args: vec!["hi".into()],
        status: ProcStatus::Exit(ExitCode::OK),
        stdout: b"hi\n".to_vec(),
        stderr: Vec::new(),
    }));
    let mut rp = MockPortHost::from_replay_log(caps.clone(), &log);
    assert_eq!(rp.stdin_read_line()?.as_deref(), Some("line1"));
    assert_eq!(
        (rp.clock_now()?.monotonic_ns, rp.file_read("/cfg.txt")?),
        (200, b"val".to_vec())
    );
    assert_eq!(rp.proc_run("/bin/echo", &["hi".into()], None)?.0, 0);
    let ml = ReplayLog::new().with_initial_monotonic_ns(999);
    assert_eq!(
        MockPortHost::from_replay_log(caps, &ml)
            .clock_now()?
            .monotonic_ns,
        999
    );
    Ok(())
}

#[test]
fn audit_replay_merkle_and_replay_err_hardening() -> TestResult {
    let key = [0x5Au8; 32];
    let ev = |t: &str| ReplayEvent::StdinRead {
        line: Some(t.into()),
    };
    let log = ReplayLog::from_events(vec![ev("alpha"), ev("beta")]);
    let wire = ReplayMerkleChain::build(&log, Some(&key)).encode();
    ReplayMerkleChain::decode(&wire)?.verify(&log, Some(&key))?;
    let mut tampered = wire.clone();
    if let Some(b) = tampered.last_mut() {
        *b ^= 0xFF;
    }
    assert!(
        ReplayMerkleChain::decode(&tampered)?
            .verify(&log, Some(&key))
            .is_err()
    );
    assert!(ReplayMerkleChain::decode(&wire[..wire.len() - 4]).is_err());
    let mut dos_wire = wire[..16].to_vec();
    dos_wire[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(ReplayMerkleChain::decode(&dos_wire).is_err());
    let mut rec = RecordingHost::new(MockPortHost::new(PortCaps::deny_all()));
    assert!(rec.signal_poll().is_err());
    let (_, rec_log) = rec.into_parts();
    let mut rh = ReplayHost::new(PortCaps::deny_all(), rec_log);
    assert!(rh.signal_poll().is_err());
    let mut co = PortCaps::deny_all();
    co.stdout = true;
    let mut el = ReplayLog::new();
    for (b, kind, d) in [(b"a", 4, "4096:1024"), (b"b", 6, "no-colon-detail")] {
        el.push(ReplayEvent::WriteError {
            op: "stdout.write".into(),
            target: String::new(),
            bytes: b.to_vec(),
            kind,
            capability: String::new(),
            detail: d.into(),
        });
    }
    let mut erh = ReplayHost::new(co, el);
    assert_eq!(
        erh.stdout_write(b"a"),
        Err(PortError::BudgetExceeded {
            bytes: 4096,
            limit: 1024
        })
    );
    assert!(erh.stdout_write(b"b").is_err());
    Ok(())
}

#[test]
fn audit_host_pattern_policy_retry_hedge_and_store_cross_txn() -> TestResult {
    for hp in [
        HostPattern::ipv4_cidr(Ipv4Addr::new(10, 0, 0, 0), 8)?,
        HostPattern::ipv6_cidr(Ipv6Addr::LOCALHOST, 128)?,
        HostPattern::exact_host("api.example.com")?,
    ] {
        assert_eq!(HostPattern::parse_str(&hp.encode_str())?, hp);
    }
    for bad in [
        "",
        "v4:bad",
        "v4:bad/8",
        "v4:1.2.3.4/xx",
        "v4:1.2.3.4/99",
        "v6:bad",
        "v6:bad/8",
        "v6:::1/xx",
        "h:",
        "x:foo",
    ] {
        assert!(HostPattern::parse_str(bad).is_err());
    }
    let non_idem = WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE;
    assert!(!non_idem.allows_retry_or_hedge());
    assert!(non_idem.check_policy("retry").is_err());
    let with_key = non_idem.with_idempotency_key();
    assert!(with_key.allows_retry_or_hedge());
    with_key.check_policy("retry")?;
    let retry = RetryPolicy::new(2, BackoffSchedule::Constant { delay_ns: 10 });
    assert!(retry.validate_idempotency(non_idem).is_err());
    let mut clock = ManualClock::new(0);
    assert_eq!(
        retry
            .execute_checked(with_key, &mut clock, None, |_, _| Ok(42u32))?
            .value,
        42
    );
    let hedge = HedgePolicy::new(5)?;
    assert!(hedge.validate_idempotency(non_idem).is_err());
    let mk_leg = |d, v| HedgeLegResult {
        duration_ns: d,
        outcome: Ok(v),
    };
    let ho = hedge.execute_raced_checked(
        with_key,
        &mut clock,
        None,
        || mk_leg(2, 7u32),
        || mk_leg(4, 9u32),
    )?;
    assert_eq!(ho.value, 7);
    let schema = StoreSchema::new(
        "users",
        StoreKind::Kv,
        CommitStrength::Idempotent,
        vec![StoreColumn::new("name", StoreColType::Utf8String { max_len: None }).primary_key()],
    )?;
    let (mut s1, mut s2) = (Store::new(schema.clone()), Store::new(schema));
    let mut reg = ResourceFinalizerRegistry::new();
    let mut txn_a = StoreTxn::begin(&mut s1, &mut reg)?;
    assert_eq!(txn_a.store_id(), s1.store_id());
    assert!(s1.txn_slot_count() >= 1);
    let mut row = StoreRow::new();
    row.set("name", StoreValue::Utf8("alice".into()));
    txn_a.put("k1", row);
    assert!(matches!(
        txn_a.commit(&mut s2, &mut reg),
        Err(StoreError::ContractMismatch { .. })
    ));
    let txn_b = StoreTxn::begin(&mut s1, &mut reg)?;
    assert!(matches!(
        txn_b.rollback(&mut s2, &mut reg),
        Err(StoreError::ContractMismatch { .. })
    ));
    Ok(())
}

#[test]
fn audit_tls_tcp_bind_and_record_errors() -> TestResult {
    let mut rl = TlsRecordLayer::new([1u8; 32], [2u8; 12], [1u8; 32], [2u8; 12]);
    assert_eq!((rl.write_seq(), rl.read_seq()), (0, 0));
    assert!(
        rl.open_record(&[TLS_CT_APPLICATION_DATA, 0x03, 0x01, 0, 17])
            .is_err()
    );
    assert!(
        rl.open_record(&[TLS_CT_APPLICATION_DATA, 0x03, 0x03, 0xFF, 0xFF])
            .is_err()
    );
    assert!(
        rl.seal_record(TLS_CT_APPLICATION_DATA, &vec![0u8; 17_000], 0)
            .is_err()
    );
    let small = rl.seal_record(TLS_CT_APPLICATION_DATA, b"hi", 0)?;
    assert!(rl.open_record(&small[..small.len() - 1]).is_err());
    assert!(
        TlsTcpListener::bind(&NetHost::new(PortCaps::deny_all()), "127.0.0.1:0".parse()?).is_err()
    );
    Ok(())
}

#[test]
fn audit_unix_fs_proc_io_deadline_worker_env_memo_sync_and_heartbeat() -> TestResult {
    let _ = resolve_env_workers();
    assert!(parse_worker_count_str("99999999").is_some());
    assert_eq!(
        resolve_executor_workers_from(0, None, None, None, 4, 1, 2, 1, 4),
        1
    );
    assert!(resolve_executor_workers(0, None, 1024, 64, 1, 4) >= 1);
    let past = MonotonicDeadline::after(Duration::from_nanos(1));
    thread::sleep(Duration::from_millis(2));
    assert!(past.is_expired());
    let timed: io::Result<()> = retry_on_eintr_with_deadline(Some(Duration::from_nanos(1)), |_| {
        thread::sleep(Duration::from_millis(2));
        Err(io::Error::from(io::ErrorKind::Interrupted))
    });
    assert_eq!(timed.unwrap_err().kind(), io::ErrorKind::TimedOut);
    let (mut nc, mut dc) = (PortCaps::deny_all(), PortCaps::deny_all());
    nc.read_paths.insert("/tmp/bad\0root".into());
    dc.write_paths.insert("/dev".into());
    assert!(SandboxedFs::new(nc).list_dir("/tmp/bad\0root").is_err());
    assert!(
        SandboxedFs::new(dc)
            .write_file_durable("/dev/null", b"x", false)
            .is_err()
    );
    let fifo = format!("/tmp/zed_audit_fifo_{}", std::process::id());
    let _ = std::fs::remove_file(&fifo);
    if std::process::Command::new("mkfifo")
        .arg(&fifo)
        .status()
        .is_ok_and(|st| st.success())
    {
        let mut fc = PortCaps::deny_all();
        fc.write_paths.insert("/tmp".into());
        assert!(
            SandboxedFs::new(fc)
                .write_file_durable(&fifo, b"x", false)
                .is_err()
        );
        let _ = std::fs::remove_file(&fifo);
    }
    let mut pcaps = PortCaps::deny_all();
    for exe in ["/bin/true", "/bin/sleep", "/usr/bin/yes"] {
        pcaps.proc_spawn.insert(ProcGrant::new(exe)?);
    }
    let proc_host = ProcHost::new(pcaps);
    let big_stdin = vec![b'a'; 262_144];
    let _ = proc_host.run(&SpawnSpec::new("/bin/true"), Some(&big_stdin), None)?;
    let mut sleep_spec = SpawnSpec::new("/bin/sleep");
    sleep_spec.args = vec!["2".into()];
    sleep_spec.timeout_ns = Some(60_000_000);
    assert_eq!(
        proc_host.run(&sleep_spec, Some(&big_stdin), None)?.status,
        ProcStatus::Timeout
    );
    let mut yes_spec = SpawnSpec::new("/usr/bin/yes");
    yes_spec.timeout_ns = Some(30_000_000);
    assert_eq!(
        proc_host.run(&yes_spec, None, None)?.status,
        ProcStatus::Timeout
    );
    let mut heap = RtHeap::new();
    let b_word = heap.alloc_bytes_owned(&[0xABu8; 40])?;
    let iv_word = heap.alloc_interval_set_owned(&[(1, 5), (10, 20)])?;
    assert_ne!(
        FactHasher::hash_word(&heap, b_word.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, iv_word.as_ref(&heap)?)?
    );
    heap.release(b_word)?;
    heap.release(iv_word)?;
    assert_eq!(heap.live_objects(), 0);
    let arena = Arc::new(ConcurrentMemoArena::with_initial_capacity(
        2,
        MemoLimits::default(),
        ArenaPolicy::default(),
    ));
    let bar = Arc::new(Barrier::new(8));
    let handles: Vec<_> = (0..8u64)
        .map(|tid| {
            let (a, b) = (Arc::clone(&arena), Arc::clone(&bar));
            thread::spawn(move || {
                b.wait();
                for i in 0..256u64 {
                    let mut fh = FactHasher::new(FactDomain::FactAddr);
                    fh.write_u64(if i % 3 == 0 { i % 4 } else { tid * 1000 + i });
                    let k = fh.finish();
                    if let Ok(pw) = PromotedWord::from_scalar(Word::int(i as i64)) {
                        let _ = a.insert(k, pw, k, 1);
                    }
                }
            })
        })
        .collect();
    for h in handles {
        h.join().map_err(|_| "memo")?;
    }
    const PURE: UpdaterEffectContract = UpdaterEffectContract::PURE;
    let denied = SyncRefHandle::with_capability(0u64, RefCapabilityGrant::denied("audit"));
    assert!(
        denied.get_snapshot().is_err()
            && denied.update_pure(PURE, |v| *v + 1).is_err()
            && denied.modify_pure(PURE, |v| (*v + 1, ())).is_err()
            && denied.update_effect(|v| *v + 1).is_err()
            && denied.modify_effect(|v| (*v + 1, ())).is_err()
            && denied.try_update_effect::<(), _>(|v| Ok(*v + 1)).is_err()
            && denied
                .try_modify_effect::<(), (), _>(|v| Ok((*v + 1, ())))
                .is_err()
    );
    let sref = Arc::new(SyncRefHandle::new(0u64));
    let pref = Arc::new(PureRef::new(0u64));
    let bar2 = Arc::new(Barrier::new(4));
    let shandles: Vec<_> = (0..4)
        .map(|_| {
            let (r, p2, b) = (Arc::clone(&sref), Arc::clone(&pref), Arc::clone(&bar2));
            thread::spawn(move || {
                b.wait();
                for _ in 0..120 {
                    let _ = r.modify_pure(PURE, |v| {
                        thread::yield_now();
                        (*v + 1, ())
                    });
                    let _ = p2.update_pure(PURE, |v| {
                        thread::yield_now();
                        v + 1
                    });
                }
            })
        })
        .collect();
    for h in shandles {
        h.join().map_err(|_| "sync")?;
    }
    assert_eq!((*sref.get_snapshot()?, pref.get_snapshot()?), (480, 480));
    let mut cfg = HeartbeatConfig::default();
    (cfg.worker_count, cfg.min_grain) = (2, 64);
    cfg.mode = HeartbeatMode::Timed {
        interval: Duration::from_micros(50),
        check_stride: 1,
    };
    let sched = HeartbeatScheduler::new(cfg)?;
    let _ = <HeartbeatScheduler as Scheduler>::idle_workers(&sched);
    let data: Vec<i64> = (0..2048).collect();
    let total = sched.scope(|ctx| {
        ctx.par_reduce_canonical_tree(&data, 0i64, &|x: &i64| *x, &|a: i64, b: i64| a + b)
    });
    assert_eq!(total, (0..2048i64).sum::<i64>());
    let add = |a: i64, b: i64| Ok(a + b);
    let ok = try_par_scan_canonical(
        &sched,
        &data[..256],
        ScanKind::Inclusive,
        &|| 0,
        &|x| Ok(*x),
        &add,
    );
    let er = try_par_scan_canonical(
        &sched,
        &data,
        ScanKind::Inclusive,
        &|| 0,
        &|x| if *x == 100 { Err(100) } else { Ok(*x) },
        &add,
    );
    assert_eq!((ok.map(|(v, _)| v.len()), er), (Ok(256), Err(100)));
    Ok(())
}
