//! Ports, replay, stack, and limit regressions covering capability grant
//! pinning, durable file writes, stdin bounded-line draining, exhaustive
//! replay error and write-byte fidelity, wall-clock anchor and tick parity,
//! combined C-ABI write budgets, `StackGuard` unwind safety, and
//! `LimitTracker` / `RtContext` edge cases.

use std::error::Error;
use std::io::Cursor;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use zed_rt::abi::zed_rt_port_file_write;
use zed_rt::replay::{PORT_ERR_BUDGET_EXCEEDED, PORT_ERR_INVALID_PATH, PORT_ERR_REPLAY_MISMATCH};
use zed_rt::{
    ClockReading, LimitTracker, MainLimits, MemoryPortHost, PortCaps, PortError, RecordingHost,
    ReplayEvent, ReplayHost, ReplayLog, RtContext, RtPortHost, StackGuard, StdPortHost, Word,
    builtin_atom,
};

type TestRes = Result<(), Box<dyn Error>>;

struct ExhaustiveErrHost {
    caps: PortCaps,
    phase: u8,
}

impl RtPortHost for ExhaustiveErrHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }
    fn stdin_read_line_bounded(&mut self, _: Option<usize>) -> Result<Option<String>, PortError> {
        self.phase += 1;
        match self.phase {
            1 => Err(PortError::BudgetExceeded {
                bytes: 512,
                limit: 64,
            }),
            2 => Err(PortError::PermissionDenied {
                capability: "stdin",
                target: "stdin".to_owned(),
            }),
            _ => Err(PortError::InvalidPath {
                path: "bad".to_owned(),
            }),
        }
    }
    fn stdout_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::Io {
            op: "stdout.write",
            detail: "epipe".to_owned(),
        })
    }
    fn stderr_write(&mut self, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::PermissionDenied {
            capability: "stderr",
            target: "stderr".to_owned(),
        })
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.file_read_bounded(path, None)
    }
    fn file_read_bounded(&mut self, path: &str, _: Option<usize>) -> Result<Vec<u8>, PortError> {
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            target: path.to_owned(),
        })
    }
    fn file_write(&mut self, path: &str, _: &[u8]) -> Result<(), PortError> {
        Err(PortError::ReplayMismatch {
            index: 7,
            detail: format!("nested:{path}"),
        })
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Err(PortError::CorruptReplayLog {
            offset: 3,
            detail: "synthetic",
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}

#[test]
fn replay_exhaustive_errors_write_bytes_latch_clock_and_bounded_reads() -> TestRes {
    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("f.txt")?
        .allow_write("out.txt")?;

    // Exhaustive error round-trip + attempted write bytes verified.
    let mut rec = RecordingHost::new(ExhaustiveErrHost {
        caps: caps.clone(),
        phase: 0,
    });
    assert!(matches!(
        rec.stdin_read_line_bounded(Some(64)),
        Err(PortError::BudgetExceeded {
            bytes: 512,
            limit: 64
        })
    ));
    assert!(matches!(
        rec.stdin_read_line(),
        Err(PortError::PermissionDenied {
            capability: "stdin",
            ..
        })
    ));
    assert!(matches!(
        rec.stdin_read_line(),
        Err(PortError::InvalidPath { .. })
    ));
    assert!(rec.stdout_write(b"attempt-out").is_err());
    assert!(rec.stderr_write(b"attempt-err").is_err());
    assert!(rec.file_read("f.txt").is_err());
    assert!(rec.file_write("out.txt", b"attempt-file").is_err());
    assert!(rec.clock_now().is_err());
    let (_, log) = rec.into_parts();
    assert_eq!(log.initial_monotonic_ns(), Some(0));

    let encoded = log.encode();
    // Exercise exhaustive prefix-truncation across all ZEDRLOG2 error event tags.
    for cut in 0..encoded.len() {
        assert!(matches!(
            ReplayLog::decode(&encoded[..cut]),
            Err(PortError::CorruptReplayLog { .. })
        ));
    }
    let decoded = ReplayLog::decode(&encoded)?;
    assert_eq!(decoded, log);

    // Exact replay reproduces every original variant, capability, and byte payload.
    let mut rep = ReplayHost::new(caps.clone(), decoded.clone());
    assert!(matches!(
        rep.stdin_read_line_bounded(Some(64)),
        Err(PortError::BudgetExceeded {
            bytes: 512,
            limit: 64
        })
    ));
    assert!(matches!(
        rep.stdin_read_line(),
        Err(PortError::PermissionDenied {
            capability: "stdin",
            ..
        })
    ));
    assert!(matches!(
        rep.stdin_read_line(),
        Err(PortError::InvalidPath { path }) if path == "bad"
    ));
    assert!(matches!(
        rep.stdout_write(b"attempt-out"),
        Err(PortError::Io { detail, .. }) if detail == "epipe"
    ));
    assert!(matches!(
        rep.stderr_write(b"attempt-err"),
        Err(PortError::PermissionDenied {
            capability: "stderr",
            ..
        })
    ));
    assert!(matches!(
        rep.file_read("f.txt"),
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            target
        }) if target == "f.txt"
    ));
    assert!(matches!(
        rep.file_write("out.txt", b"attempt-file"),
        Err(PortError::ReplayMismatch { index: 7, detail }) if detail == "nested:out.txt"
    ));
    assert!(matches!(rep.clock_now(), Err(PortError::Io { .. })));
    rep.finish()?;

    // Divergent bytes on a failed write return ReplayMismatch AND latch finish().
    let mut bad_w = RecordingHost::new(ExhaustiveErrHost {
        caps: caps.clone(),
        phase: 0,
    });
    let _ = bad_w.stdout_write(b"expected-bytes");
    let (_, w_log) = bad_w.into_parts();
    let mut rep_div = ReplayHost::new(caps.clone(), w_log);
    assert!(matches!(
        rep_div.stdout_write(b"WRONG-bytes"),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));
    assert_eq!(rep_div.cursor(), 0);
    assert!(matches!(
        rep_div.finish(),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));

    // Unknown PortError kind tag rejected by ReplayLog::decode as CorruptReplayLog.
    let mut bad_kind_log = ReplayLog::new();
    bad_kind_log.push(ReplayEvent::PortError {
        op: "fs.read".to_owned(),
        target: "f.txt".to_owned(),
        kind: 99,
        detail: "x".to_owned(),
    });
    assert!(matches!(
        ReplayLog::decode(&bad_kind_log.encode()),
        Err(PortError::CorruptReplayLog { detail, .. }) if detail.contains("kind")
    ));

    // Also cover manual PortError with PORT_ERR_BUDGET_EXCEEDED / INVALID_PATH / REPLAY_MISMATCH.
    let mut manual = ReplayLog::new();
    manual.push(ReplayEvent::PortError {
        op: "fs.read".to_owned(),
        target: "f.txt".to_owned(),
        kind: PORT_ERR_BUDGET_EXCEEDED,
        detail: "40:8".to_owned(),
    });
    manual.push(ReplayEvent::PortError {
        op: "fs.write".to_owned(),
        target: "out.txt".to_owned(),
        kind: PORT_ERR_INVALID_PATH,
        detail: "bad".to_owned(),
    });
    manual.push(ReplayEvent::PortError {
        op: "clock.now".to_owned(),
        target: String::new(),
        kind: PORT_ERR_REPLAY_MISMATCH,
        detail: "2:oops".to_owned(),
    });
    let manual_dec = ReplayLog::decode(&manual.encode())?;
    let mut rep_man = ReplayHost::new(caps.clone(), manual_dec);
    assert!(matches!(
        rep_man.file_read("f.txt"),
        Err(PortError::BudgetExceeded {
            bytes: 40,
            limit: 8
        })
    ));
    assert!(matches!(
        rep_man.file_write("out.txt", b"ignored"),
        Err(PortError::InvalidPath { path }) if path == "bad"
    ));
    assert!(matches!(
        rep_man.clock_now(),
        Err(PortError::ReplayMismatch { index: 2, detail }) if detail == "oops"
    ));
    rep_man.finish()?;

    // ReplayHost bounded reads enforce max_bytes BEFORE cloning recorded buffers.
    let mut big_log = ReplayLog::new();
    big_log.push(ReplayEvent::StdinRead {
        line: Some("0123456789abcdef".to_owned()),
    });
    big_log.push(ReplayEvent::FileRead {
        path: "f.txt".to_owned(),
        content: Some(vec![b'A'; 32]),
    });
    let mut rep_bnd = ReplayHost::new(caps.clone(), big_log);
    assert!(matches!(
        rep_bnd.stdin_read_line_bounded(Some(4)),
        Err(PortError::BudgetExceeded {
            bytes: 16,
            limit: 4
        })
    ));
    assert!(matches!(
        rep_bnd.file_read_bounded("f.txt", Some(4)),
        Err(PortError::BudgetExceeded {
            bytes: 32,
            limit: 4
        })
    ));
    rep_bnd.finish()?;

    // MemoryPortHost::clock_now ticks BEFORE reading on 2nd+ calls so record & replay agree.
    let lim_100 = MainLimits::unbounded().with_wall_ns(100);
    let clk_caps = PortCaps::deny_all().with_clock(true);
    let mut rec_clk =
        RecordingHost::new(MemoryPortHost::new(clk_caps.clone()).with_clock(10, 0, 200));
    let mut rec_ctx = RtContext::with_main_limits(lim_100);
    rec_ctx.set_ports(Box::new(rec_clk.clone()));
    let c1 = rec_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    assert_eq!(c1.monotonic_ns, 0);
    assert_eq!(rec_ctx.check_limits(0), Ok(()));
    let c2 = rec_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    assert_eq!(c2.monotonic_ns, 200);
    assert_eq!(
        rec_ctx.check_limits(0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );

    let _ = rec_clk.clock_now()?;
    let _ = rec_clk.clock_now()?;
    let (_, clk_log) = rec_clk.into_parts();
    let clk_dec = ReplayLog::decode(&clk_log.encode())?;
    let mut rep_ctx = RtContext::with_main_limits(lim_100);
    rep_ctx.set_ports(Box::new(ReplayHost::new(clk_caps.clone(), clk_dec)));
    assert_eq!(
        rep_ctx
            .ports_mut()
            .ok_or("no ports")?
            .clock_now()?
            .monotonic_ns,
        0
    );
    assert_eq!(rep_ctx.check_limits(0), Ok(()));
    assert_eq!(
        rep_ctx
            .ports_mut()
            .ok_or("no ports")?
            .clock_now()?
            .monotonic_ns,
        200
    );
    assert_eq!(
        rep_ctx.check_limits(0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );

    // Session-start `initial_monotonic_ns` preserved across ZEDRLOG2 -> #timeout at 4s > 3s.
    let shifted_log = ReplayLog::from_events(vec![ReplayEvent::ClockNow(ClockReading {
        wall_ns: 4_000_000_000,
        monotonic_ns: 4_000_000_000,
    })])
    .with_initial_monotonic_ns(0);
    let shifted_dec = ReplayLog::decode(&shifted_log.encode())?;
    assert_eq!(shifted_dec.initial_monotonic_ns(), Some(0));
    let mut shift_ctx =
        RtContext::with_main_limits(MainLimits::unbounded().with_wall_ns(3_000_000_000));
    shift_ctx.set_ports(Box::new(ReplayHost::new(clk_caps, shifted_dec)));
    let _ = shift_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    assert_eq!(
        shift_ctx.check_limits(0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );
    Ok(())
}

#[test]
fn port_cap_pinning_stdin_drain_combined_write_budget_stack_and_limits() -> TestRes {
    // Both MemoryPortHost and StdPortHost drain oversized lines cleanly through '\n'
    // (including multi-byte UTF-8 straddling the limit!) so the next read returns "ok".
    let payload = "0123456\u{20AC}rest-of-line\nok\n";
    let mut mem = MemoryPortHost::new(PortCaps::stdio()).with_stdin(payload.as_bytes().to_vec());
    assert!(matches!(
        mem.stdin_read_line_bounded(Some(8)),
        Err(PortError::BudgetExceeded { limit: 8, .. })
    ));
    assert_eq!(mem.stdin_read_line_bounded(Some(8))?, Some("ok".to_owned()));
    assert_eq!(mem.stdin_read_line_bounded(Some(8))?, None);

    let mut cur = Cursor::new(payload.as_bytes());
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut cur, Some(8)),
        Err(PortError::BudgetExceeded { limit: 8, .. })
    ));
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut cur, Some(8))?,
        Some("ok".to_owned())
    );
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut cur, Some(8))?,
        None
    );

    // C-ABI file_write preflights combined path + content against remaining_budget.
    let mut ctx = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(256));
    let path_str = format!("w/{}", "p".repeat(58));
    ctx.set_ports(Box::new(MemoryPortHost::new(
        PortCaps::deny_all().allow_write("w")?,
    )));
    let w_path = ctx.heap.alloc_rope_str(&path_str)?;
    let w_body = ctx.heap.alloc_rope_str(&"b".repeat(60))?;
    // Each rope is 84B live -> 168B live, 88B remaining; 60B + 60B = 120B > 88B -> #allocFailed!
    #[expect(
        unsafe_code,
        reason = "testing C-ABI combined path+content write budget check"
    )]
    // SAFETY: `&mut ctx` is exclusively owned and `w_path`/`w_body` are live ropes from `ctx.heap`.
    unsafe {
        let res = zed_rt_port_file_write(&mut ctx, w_path, w_body);
        assert_eq!(res, Word::atom(builtin_atom::ALLOC_FAILED));
        ctx.heap.dec_rc(w_path)?;
        ctx.heap.dec_rc(w_body)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Startup-pinned grant fails closed if symlink grant switches to directory B (Unix).
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let base = std::env::temp_dir().join(format!("zed_rt_a505_{}_{stamp}", std::process::id()));
        let dir_a = base.join("a");
        let dir_b = base.join("b");
        let grant_link = base.join("grant");
        std::fs::create_dir_all(&dir_a)?;
        std::fs::create_dir_all(&dir_b)?;
        std::fs::write(dir_a.join("f.txt"), b"from-a")?;
        std::fs::write(dir_b.join("f.txt"), b"from-b")?;
        symlink(&dir_a, &grant_link)?;

        let g_str = grant_link.to_string_lossy().into_owned();
        let caps = PortCaps::deny_all()
            .allow_read(&g_str)?
            .allow_write(&g_str)?;
        let mut host = StdPortHost::new(caps);
        let target = format!("{g_str}/f.txt");
        assert_eq!(host.file_read(&target)?, b"from-a");

        // Retarget symlink `grant` from `dir_a` -> `dir_b` after startup: must fail closed!
        std::fs::remove_file(&grant_link)?;
        symlink(&dir_b, &grant_link)?;
        assert!(matches!(
            host.file_read(&target),
            Err(PortError::PermissionDenied {
                capability: "fs.read",
                ..
            })
        ));
        assert!(matches!(
            host.file_write(&target, b"pwn"),
            Err(PortError::PermissionDenied {
                capability: "fs.write",
                ..
            })
        ));
        assert_eq!(std::fs::read(dir_b.join("f.txt"))?, b"from-b");
        let _ = std::fs::remove_dir_all(&base);
    }

    // StackGuard unwind safety, take_ports clock preservation, and u64::MAX step overflow.
    let mut sg = StackGuard::new(4);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            let _ = sg.with_frame(|_| -> () { resume_unwind(Box::new("frame unwind")) });
        }))
        .is_err()
    );
    assert_eq!(sg.depth(), 0);
    assert_eq!(sg.peak(), 1);

    let mut wall_ctx = RtContext::with_main_limits(MainLimits::unbounded().with_wall_ns(1));
    std::thread::sleep(Duration::from_micros(50));
    assert!(wall_ctx.take_ports().is_none());
    assert_eq!(
        wall_ctx.check_limits(0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );

    let mut carry_ctx = RtContext::with_main_limits(MainLimits::unbounded().with_wall_ns(1_000));
    let mut mem_clk =
        MemoryPortHost::new(PortCaps::deny_all().with_clock(true)).with_clock(0, 0, 800);
    carry_ctx.set_ports(Box::new(mem_clk.clone()));
    let _ = carry_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    let _ = carry_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    assert_eq!(carry_ctx.check_limits(0), Ok(()));
    assert!(carry_ctx.take_ports().is_some());
    std::thread::sleep(Duration::from_micros(50));
    assert_eq!(
        carry_ctx.check_limits(0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );
    // Swapping one active host for another carries prior elapsed time cleanly.
    let mut swap_ctx = RtContext::with_main_limits(MainLimits::unbounded().with_wall_ns(1_000));
    swap_ctx.set_ports(Box::new(mem_clk.clone()));
    let _ = swap_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    let _ = swap_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    mem_clk.advance_clock(500);
    swap_ctx.set_ports(Box::new(mem_clk));
    let _ = swap_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    let _ = swap_ctx.ports_mut().ok_or("no ports")?.clock_now()?;
    assert_eq!(
        swap_ctx.check_limits(0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );

    let mut lt = LimitTracker::new(MainLimits::unbounded().with_steps(u64::MAX));
    assert_eq!(lt.tick(u64::MAX, None, 0, 0), Ok(()));
    assert_eq!(
        lt.tick(1, None, 0, 0),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );
    Ok(())
}
