//! Slice-05 (`crates/zed-rt`) ports, replay, resource limits, C-ABI, and
//! checked-constructor audit regressions (`S5-05`, `S5-08`, `S5-09`, `S5-12`,
//! `S5-18`, `S5-19`, `S5-21`, `S5-22`, `S5-24`).

use std::error::Error;
use std::io::Cursor;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use zed_rt::abi::{
    zed_rt_check_limits, zed_rt_ctx_free_checked, zed_rt_ctx_new, zed_rt_ctx_new_with_limits,
    zed_rt_ctx_try_free, zed_rt_port_file_read, zed_rt_port_stdin_read_line,
    zed_rt_port_stdout_write, zed_rt_range_len_word, zed_rt_record_new,
};
use zed_rt::replay::{PORT_ERR_NOT_FOUND, PORT_ERR_PERMISSION_DENIED};
use zed_rt::{
    ClockReading, DEFAULT_STACK_LIMIT, DurableWrite, MainLimits, MemoryPortHost, PamBudget,
    PamError, PamTree, PortCaps, PortError, RecordField, RecordingHost, ReplayEvent, ReplayHost,
    ReplayLog, RtContext, RtPortHost, StdPortHost, SumI64, Word, builtin_atom,
};

type TestRes = Result<(), Box<dyn Error>>;

struct FailingPortHost {
    caps: PortCaps,
}

impl RtPortHost for FailingPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Err(PortError::Io {
            op: "stdin.read_line",
            detail: "broken stdin".to_owned(),
        })
    }
    fn stdout_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::Io {
            op: "stdout.write",
            detail: "broken pipe".to_owned(),
        })
    }
    fn stderr_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::PermissionDenied {
            capability: "stderr.write",
            target: "stderr".to_owned(),
        })
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        Err(PortError::Io {
            op: "fs.read",
            detail: format!("eio:{path}"),
        })
    }
    fn file_write(&mut self, path: &str, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::NotFound {
            path: path.to_owned(),
        })
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Err(PortError::Io {
            op: "clock.now",
            detail: "clock unavailable".to_owned(),
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}

#[test]
fn s5_05_replay_port_errors_and_s5_19_forged_count() -> TestRes {
    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("a.txt")?
        .allow_write("b.txt")?;
    let mut rec = RecordingHost::new(FailingPortHost { caps: caps.clone() });
    assert!(rec.stdin_read_line().is_err());
    assert!(rec.stdout_write(b"x").is_err());
    assert!(rec.stderr_write(b"y").is_err());
    assert!(rec.file_read("a.txt").is_err());
    assert!(rec.file_write("b.txt", b"z").is_err());
    assert!(rec.clock_now().is_err());

    let (_, log) = rec.into_parts();
    assert_eq!(log.len(), 6);
    assert!(matches!(log.events()[0], ReplayEvent::PortError { .. }));
    let decoded = ReplayLog::decode(&log.encode())?;
    assert_eq!(decoded, log);

    let mut rep = ReplayHost::new(caps, decoded);
    assert!(
        matches!(rep.stdin_read_line(), Err(PortError::Io { detail, .. }) if detail == "broken stdin")
    );
    assert!(
        matches!(rep.stdout_write(b"x"), Err(PortError::Io { detail, .. }) if detail == "broken pipe")
    );
    assert!(matches!(
        rep.stderr_write(b"y"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(
        matches!(rep.file_read("a.txt"), Err(PortError::Io { detail, .. }) if detail == "eio:a.txt")
    );
    assert!(matches!(
        rep.file_write("b.txt", b"z"),
        Err(PortError::NotFound { path }) if path == "b.txt"
    ));
    assert!(
        matches!(rep.clock_now(), Err(PortError::Io { detail, .. }) if detail == "clock unavailable")
    );
    rep.finish()?;

    // ReplayHost bounded error round-trip + empty-detail PortError fallback.
    let mut mem_over = MemoryPortHost::new(PortCaps::stdio().allow_read("f.txt")?)
        .with_file("f.txt", vec![b'a'; 32])?;
    let mut rec_over = RecordingHost::new(mem_over.clone());
    assert!(matches!(
        rec_over.file_read_bounded("f.txt", Some(4)),
        Err(PortError::BudgetExceeded {
            bytes: 32,
            limit: 4
        })
    ));
    let (_, budget_log) = rec_over.into_parts();
    let budget_dec = ReplayLog::decode(&budget_log.encode())?;
    let mut rep_budget = ReplayHost::new(PortCaps::stdio().allow_read("f.txt")?, budget_dec);
    assert!(matches!(
        rep_budget.file_read_bounded("f.txt", Some(4)),
        Err(PortError::BudgetExceeded {
            bytes: 32,
            limit: 4
        })
    ));
    rep_budget.finish()?;
    let _ = mem_over.file_read("f.txt")?;
    let mut synth = ReplayLog::new();
    synth.push(ReplayEvent::PortError {
        op: "stdin.read_line".to_owned(),
        target: "stdin".to_owned(),
        kind: PORT_ERR_PERMISSION_DENIED,
        detail: String::new(),
    });
    synth.push(ReplayEvent::PortError {
        op: "fs.read".to_owned(),
        target: "missing.txt".to_owned(),
        kind: PORT_ERR_NOT_FOUND,
        detail: String::new(),
    });
    let mut rep_synth = ReplayHost::new(PortCaps::stdio().allow_read("missing.txt")?, synth);
    assert!(matches!(
        rep_synth.stdin_read_line_bounded(Some(64)),
        Err(PortError::PermissionDenied { target, .. }) if target == "stdin"
    ));
    assert!(matches!(
        rep_synth.file_read_bounded("missing.txt", Some(64)),
        Err(PortError::NotFound { path }) if path == "missing.txt"
    ));
    rep_synth.finish()?;

    // Forged u64::MAX event count with real `ZEDRLOG1` magic reaches count check at offset 16.
    let mut forged = b"ZEDRLOG1".to_vec();
    forged.extend_from_slice(&u64::MAX.to_le_bytes());
    assert!(matches!(
        ReplayLog::decode(&forged),
        Err(PortError::CorruptReplayLog {
            offset: 16,
            detail
        }) if detail.contains("count")
    ));
    Ok(())
}

#[test]
fn s5_08_budget_enforcement_and_s5_18_stdin_utf8_advance() -> TestRes {
    let mut mem = MemoryPortHost::new(PortCaps::stdio().allow_read("big.txt")?)
        .with_stdin(b"0123456789abcdef\n".to_vec())
        .with_file("big.txt", vec![b'X'; 4096])?;
    assert!(matches!(
        mem.stdin_read_line_bounded(Some(8)),
        Err(PortError::BudgetExceeded {
            bytes: 17,
            limit: 8
        })
    ));
    assert!(matches!(
        mem.file_read_bounded("big.txt", Some(64)),
        Err(PortError::BudgetExceeded {
            bytes: 4096,
            limit: 64
        })
    ));

    let mut ctx = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(128));
    ctx.set_ports(Box::new(mem));
    let path_w = ctx.heap.alloc_rope_str("big.txt")?;
    let fields: Vec<RecordField> = (0..8u32)
        .map(|k| RecordField::new(k, Word::int(0)))
        .collect();
    #[expect(
        unsafe_code,
        reason = "testing C-ABI bounded port and record budget enforcement"
    )]
    // SAFETY: `&mut ctx` is exclusively owned, `path_w` is a live rope, and `fields` is valid.
    unsafe {
        assert_eq!(
            zed_rt_port_file_read(&mut ctx, path_w),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(
            zed_rt_record_new(&mut ctx, fields.as_ptr(), fields.len()),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        ctx.heap.dec_rc(path_w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let mut cur = Cursor::new(b"01234567890123456789\n".as_slice());
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut cur, Some(8)),
        Err(PortError::BudgetExceeded { limit: 8, .. })
    ));
    let mut cur_ok = Cursor::new(b"ok\r\n".as_slice());
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut cur_ok, Some(64))?,
        Some("ok".to_owned())
    );
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut cur_ok, Some(64))?,
        None
    );
    let mut cur_bad = Cursor::new(b"\xff\n".as_slice());
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut cur_bad, Some(64)),
        Err(PortError::Io { .. })
    ));
    let mut denied_std = StdPortHost::new(PortCaps::deny_all());
    assert!(matches!(
        denied_std.stdin_read_line_bounded(Some(8)),
        Err(PortError::PermissionDenied { .. })
    ));

    // Direct stream-bounded read & failing writer error mapping (e.g., pipes/FIFOs).
    let mut stream = Cursor::new(b"0123456789".as_slice());
    assert!(matches!(
        StdPortHost::read_bounded_from(&mut stream, "fifo", Some(4)),
        Err(PortError::BudgetExceeded { bytes: 5, limit: 4 })
    ));
    let mut short_stream = Cursor::new(b"abc".as_slice());
    assert_eq!(
        StdPortHost::read_bounded_from(&mut short_stream, "fifo", Some(8))?,
        b"abc"
    );
    struct FailSink;
    impl std::io::Write for FailSink {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("broken pipe"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    impl std::io::Read for FailSink {
        fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("eio"))
        }
    }
    assert!(matches!(
        StdPortHost::write_all_to(&mut FailSink, "stdout.write", "stdout", b"x"),
        Err(PortError::Io {
            op: "stdout.write",
            ..
        })
    ));
    assert!(matches!(
        StdPortHost::read_bounded_from(&mut FailSink, "fifo", None),
        Err(PortError::Io { op: "fs.read", .. })
    ));

    // S5-18: MemoryPortHost::stdin_read_line advances past invalid UTF-8 line.
    let mut bad_stdin = MemoryPortHost::new(PortCaps::stdio()).with_stdin(b"\xff\xfe\nsecond\n");
    assert!(matches!(
        bad_stdin.stdin_read_line(),
        Err(PortError::Io { .. })
    ));
    assert_eq!(bad_stdin.stdin_read_line()?, Some("second".to_owned()));
    assert_eq!(bad_stdin.stdin_read_line()?, None);

    let mut ctx2 = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(32));
    ctx2.set_ports(Box::new(
        MemoryPortHost::new(PortCaps::stdio()).with_stdin("x".repeat(256).into_bytes()),
    ));
    #[expect(
        unsafe_code,
        reason = "testing C-ABI bounded stdin read under max_heap_bytes"
    )]
    // SAFETY: `&mut ctx2` is a live, exclusively borrowed `RtContext`.
    let line_res = unsafe { zed_rt_port_stdin_read_line(&mut ctx2) };
    assert_eq!(line_res, Word::atom(builtin_atom::ALLOC_FAILED));
    assert_eq!(ctx2.heap.live_objects(), 0);

    // Budgeted rope-to-host-string rejects stdout_write when remaining headroom < byte_len.
    let mut ctx3 = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(64));
    ctx3.set_ports(Box::new(MemoryPortHost::new(PortCaps::stdio())));
    let msg = ctx3.heap.alloc_rope_str("012345678901234567890123456789")?;
    #[expect(
        unsafe_code,
        reason = "testing C-ABI budgeted_rope_string OOM rejection on stdout_write"
    )]
    // SAFETY: `&mut ctx3` is exclusively owned and `msg` is a live rope from `ctx3.heap`.
    unsafe {
        let out_res = zed_rt_port_stdout_write(&mut ctx3, msg);
        assert_eq!(out_res, Word::atom(builtin_atom::ALLOC_FAILED));
        ctx3.heap.dec_rc(msg)?;
    }
    assert_eq!(ctx3.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn s5_09_wall_clock_s5_12_range_len_s5_21_s5_22_and_s5_24_std_grants() -> TestRes {
    let mut ctx = RtContext::with_main_limits(MainLimits::unbounded().with_wall_ns(1));
    std::thread::sleep(Duration::from_micros(50));
    assert!(ctx.check_limits(0).is_err());

    #[expect(
        unsafe_code,
        reason = "testing C-ABI ctx lifecycle, wall-clock limits, and range_len_word"
    )]
    // SAFETY: `raw` and `def_ctx` are non-null contexts created by `zed_rt_ctx_new*` and freed once.
    unsafe {
        let raw = zed_rt_ctx_new_with_limits(64, 0, 1, 0);
        assert!(!raw.is_null());
        std::thread::sleep(Duration::from_micros(50));
        assert_eq!(
            zed_rt_check_limits(raw, 0),
            Word::atom(builtin_atom::TIMEOUT)
        );
        assert_eq!(zed_rt_ctx_free_checked(raw), 0);

        let def_ctx = zed_rt_ctx_new(0);
        assert_eq!((*def_ctx).stack.limit(), DEFAULT_STACK_LIMIT);
        let r_small = (*def_ctx).heap.alloc_range(0, 10, 2, false)?;
        assert_eq!(zed_rt_range_len_word(def_ctx, r_small), Word::int(5));
        let r_huge = (*def_ctx).heap.alloc_range(i64::MIN, i64::MAX, 1, true)?;
        let len_big = zed_rt_range_len_word(def_ctx, r_huge);
        assert_eq!(
            (*def_ctx).heap.bigint_parts(len_big)?,
            (1, [0u64, 1u64].as_slice())
        );
        let r_open = (*def_ctx).heap.alloc_range_open(0, 1)?;
        assert_eq!(
            zed_rt_range_len_word(def_ctx, r_open),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            zed_rt_range_len_word(def_ctx, Word::int(0)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        for w in [len_big, r_small, r_huge, r_open] {
            (*def_ctx).heap.dec_rc(w)?;
        }
        // `zed_rt_ctx_try_free` refuses teardown while live objects exist so caller can clean up.
        let held = (*def_ctx).heap.alloc_tuple(&[Word::int(1)])?;
        assert_eq!(zed_rt_ctx_try_free(def_ctx), 1);
        (*def_ctx).heap.dec_rc(held)?;
        assert_eq!(zed_rt_ctx_try_free(def_ctx), 0);
        assert_eq!(zed_rt_ctx_try_free(std::ptr::null_mut()), 0);
        assert_eq!(zed_rt_ctx_free_checked(std::ptr::null_mut()), 0);
    }

    // S5-22: from_sorted_checked rejects unsorted and duplicate inputs cleanly with zero leaks.
    let mut b = PamBudget::new();
    let ok_t: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted_checked([(1, 10), (2, 20), (3, 30)])?;
    assert_eq!(ok_t.len(), 3);
    assert!(matches!(
        PamTree::<i64, i64, SumI64>::from_sorted_checked_by_budgeted(
            &zed_rt::StdOrd,
            [(1, 1), (3, 3), (2, 2)],
            &mut Some(&mut b),
        ),
        Err(PamError::UnsortedInput)
    ));
    assert!(matches!(
        PamTree::<i64, i64, SumI64>::from_sorted_checked([(1, 1), (1, 2)]),
        Err(PamError::UnsortedInput)
    ));
    assert_eq!(b.stats().live_nodes, 0);

    // S5-24: StdPortHost pre-canonicalized grants + file_read_bounded on real temp file.
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let dir = std::env::temp_dir().join(format!("zed_rt_s5_{}_{stamp}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let dir_str = dir.to_string_lossy().into_owned();
    let file_str = dir.join("sample.txt").to_string_lossy().into_owned();
    let caps = PortCaps::deny_all()
        .allow_read(&dir_str)?
        .allow_write(&dir_str)?;
    let mut host = StdPortHost::new(caps);
    host.file_write(&file_str, b"0123456789abcdef")?;
    assert_eq!(
        host.file_read_bounded(&file_str, Some(64))?,
        b"0123456789abcdef"
    );
    assert!(matches!(
        host.file_read_bounded(&file_str, Some(8)),
        Err(PortError::BudgetExceeded {
            bytes: 16,
            limit: 8
        })
    ));
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn durable_write_propagates_flush_and_sync_errors_and_clock_advances() -> TestRes {
    struct MockDurableSink {
        buf: Vec<u8>,
        fail_flush: bool,
        fail_sync: bool,
        flushed: bool,
        synced: std::cell::Cell<bool>,
    }
    impl std::io::Write for MockDurableSink {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            self.buf.extend_from_slice(data);
            Ok(data.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            if self.fail_flush {
                return Err(std::io::Error::other("simulated flush failure"));
            }
            self.flushed = true;
            Ok(())
        }
    }
    impl DurableWrite for MockDurableSink {
        fn sync_durable(&self) -> std::io::Result<()> {
            if self.fail_sync {
                return Err(std::io::Error::other("simulated sync_data failure"));
            }
            self.synced.set(true);
            Ok(())
        }
    }

    let mut flush_fail = MockDurableSink {
        buf: Vec::new(),
        fail_flush: true,
        fail_sync: false,
        flushed: false,
        synced: std::cell::Cell::new(false),
    };
    let err = StdPortHost::write_durable_to(&mut flush_fail, "out.dat", b"abc")
        .expect_err("flush error must propagate");
    assert!(
        matches!(err, PortError::Io { op: "fs.write", ref detail } if detail.contains("flush"))
    );
    assert!(!flush_fail.synced.get());

    let mut sync_fail = MockDurableSink {
        buf: Vec::new(),
        fail_flush: false,
        fail_sync: true,
        flushed: false,
        synced: std::cell::Cell::new(false),
    };
    let err = StdPortHost::write_durable_to(&mut sync_fail, "out.dat", b"abc")
        .expect_err("sync_data error must propagate");
    assert!(matches!(err, PortError::Io { op: "fs.write", ref detail } if detail.contains("sync")));
    assert!(sync_fail.flushed);
    assert!(!sync_fail.synced.get());

    let mut ok_sink = MockDurableSink {
        buf: Vec::new(),
        fail_flush: false,
        fail_sync: false,
        flushed: false,
        synced: std::cell::Cell::new(false),
    };
    StdPortHost::write_durable_to(&mut ok_sink, "out.dat", b"hello")?;
    assert_eq!(ok_sink.buf, b"hello");
    assert!(ok_sink.flushed);
    assert!(ok_sink.synced.get());

    // StdPortHost monotonic clock advances smoothly across a short sleep.
    let mut clock_host = StdPortHost::new(PortCaps::deny_all().with_clock(true));
    let c1 = clock_host.clock_now()?;
    std::thread::sleep(Duration::from_millis(2));
    let c2 = clock_host.clock_now()?;
    assert!(
        c2.monotonic_ns > c1.monotonic_ns,
        "expected StdPortHost monotonic clock advance: c1={c1:?}, c2={c2:?}"
    );
    Ok(())
}

#[test]
fn replay_host_budget_exceeded_maps_to_alloc_failed_over_c_abi() -> TestRes {
    let caps = PortCaps::deny_all().allow_read("big.bin")?;

    // 1. Recorded `ReplayEvent::BudgetExceeded` maps through C-ABI `zed_rt_port_file_read` to `#allocFailed`.
    let log_err = ReplayLog::from_events(vec![ReplayEvent::BudgetExceeded {
        op: "fs.read".to_owned(),
        target: "big.bin".to_owned(),
        bytes: 4096,
        limit: 64,
    }]);
    let mut ctx1 = RtContext::with_main_limits(MainLimits::unbounded());
    ctx1.set_ports(Box::new(ReplayHost::new(caps.clone(), log_err)));
    let p1 = ctx1.heap.alloc_rope_str("big.bin")?;
    #[expect(
        unsafe_code,
        reason = "testing C-ABI zed_rt_port_file_read ReplayHost BudgetExceeded mapping"
    )]
    // SAFETY: `&mut ctx1` is exclusively owned and `p1` is a live rope from `ctx1.heap`.
    unsafe {
        let res = zed_rt_port_file_read(&mut ctx1, p1);
        assert_eq!(res, Word::atom(builtin_atom::ALLOC_FAILED));
        ctx1.heap.dec_rc(p1)?;
    }
    assert_eq!(ctx1.heap.live_objects(), 0);

    // 2. Recorded large `FileRead` under tight `max_heap_bytes` triggers `ReplayHost::file_read_bounded`
    //    `BudgetExceeded` before heap allocation and maps to `#allocFailed` with zero leaks.
    let log_big = ReplayLog::from_events(vec![ReplayEvent::FileRead {
        path: "big.bin".to_owned(),
        content: Some(vec![b'z'; 256]),
    }]);
    let mut ctx2 = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(96));
    ctx2.set_ports(Box::new(ReplayHost::new(caps, log_big)));
    let p2 = ctx2.heap.alloc_rope_str("big.bin")?;
    #[expect(
        unsafe_code,
        reason = "testing C-ABI zed_rt_port_file_read bounded replay limit under max_heap_bytes"
    )]
    // SAFETY: `&mut ctx2` is exclusively owned and `p2` is a live rope from `ctx2.heap`.
    unsafe {
        let res = zed_rt_port_file_read(&mut ctx2, p2);
        assert_eq!(res, Word::atom(builtin_atom::ALLOC_FAILED));
        ctx2.heap.dec_rc(p2)?;
    }
    assert_eq!(ctx2.heap.live_objects(), 0);
    Ok(())
}
