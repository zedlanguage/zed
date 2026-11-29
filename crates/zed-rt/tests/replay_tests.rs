//! Deterministic record, binary codec, bit-identical replay, divergence detection,
//! corrupt-log fuzzing, and `MainLimits::max_wall_ns` replay tests for `zed-rt` (`R1-03b`).

use zed_rt::{
    ClockReading, MainLimits, MemoryPortHost, PortCaps, PortError, RecordingHost, ReplayEvent,
    ReplayHost, ReplayLog, RtContext, RtPortHost, Word, builtin_atom,
};

fn run_sample_workload(host: &mut dyn RtPortHost) -> Result<(String, ClockReading), PortError> {
    let line1 = host.stdin_read_line()?.unwrap_or_default();
    let eof = host.stdin_read_line()?;
    assert_eq!(eof, None);
    let clock = host.clock_now()?;
    let cfg = host.file_read("cfg/app.txt")?;
    let missing = host.file_read("cfg/nope.txt");
    assert!(matches!(missing, Err(PortError::NotFound { .. })));
    let msg = format!(
        "{line1}:{}@{}",
        String::from_utf8_lossy(&cfg),
        clock.monotonic_ns
    );
    host.stdout_write(msg.as_bytes())?;
    host.stderr_write(b"warn:ok")?;
    host.file_write("out/report.txt", msg.as_bytes())?;
    Ok((msg, clock))
}

#[test]
fn replay_log_record_codec_bit_identical_replay_and_mismatch_detection() {
    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("cfg")
        .unwrap()
        .allow_write("out")
        .unwrap();
    let mem = MemoryPortHost::new(caps.clone())
        .with_stdin("zed-user\n")
        .with_file("cfg/app.txt", b"v1")
        .unwrap()
        .with_clock(9_000_000, 42_000, 1_000);

    // 1. Record execution.
    let mut recorder = RecordingHost::new(mem);
    assert!(recorder.caps().clock);
    assert_eq!(recorder.monotonic_ns_unchecked(), 42_000);
    let (msg1, clk1) = run_sample_workload(&mut recorder).unwrap();
    assert!(recorder.log().len() == 8 && !recorder.log().is_empty());
    assert_eq!(recorder.inner().stdout_str().unwrap(), msg1);
    let (orig_mem, log) = recorder.into_parts();

    // 2. Lossless binary serialize -> deserialize round-trip.
    let encoded = log.encode();
    let decoded = ReplayLog::decode(&encoded).unwrap();
    assert_eq!(decoded, log);
    assert_eq!(decoded.events(), log.events());

    // 3. Bit-identical offline replay.
    let mut replay = ReplayHost::new(caps.clone(), decoded.clone());
    assert!(replay.caps().clock);
    let (msg2, clk2) = run_sample_workload(&mut replay).unwrap();
    assert_eq!(msg2, msg1);
    assert_eq!(clk2, clk1);
    assert_eq!(replay.cursor(), 8);
    assert_eq!(replay.monotonic_ns_unchecked(), clk1.monotonic_ns);
    assert_eq!(replay.stdout_bytes(), orig_mem.stdout_bytes());
    assert_eq!(replay.stderr_bytes(), orig_mem.stderr_bytes());
    assert_eq!(
        replay.file_bytes("out/report.txt"),
        orig_mem.file_bytes("out/report.txt")
    );
    assert_eq!(replay.finish(), Ok(()));
    assert!(replay.stdin_read_line().is_err());

    // 4. Divergence detection across every operation & unfinished log.
    let mut early = ReplayHost::new(caps.clone(), decoded.clone());
    assert!(matches!(
        early.finish(),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));
    assert_eq!(
        early.clock_now().unwrap_err().to_atom(),
        Word::atom(builtin_atom::REPLAY_MISMATCH)
    );
    let mut wrong_stdin = ReplayHost::new(
        caps.clone(),
        ReplayLog::from_events(vec![ReplayEvent::ClockNow(clk1)]),
    );
    assert!(matches!(
        wrong_stdin.stdin_read_line(),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));
    let mut wrong_stdout = ReplayHost::new(
        caps.clone(),
        ReplayLog::from_events(vec![ReplayEvent::StdoutWrite {
            bytes: b"expected".to_vec(),
        }]),
    );
    assert!(matches!(
        wrong_stdout.stdout_write(b"diverged"),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));
    let mut wrong_stderr = ReplayHost::new(
        caps.clone(),
        ReplayLog::from_events(vec![ReplayEvent::StderrWrite {
            bytes: b"e1".to_vec(),
        }]),
    );
    assert!(matches!(
        wrong_stderr.stderr_write(b"e2"),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));
    let mut wrong_fread = ReplayHost::new(
        caps.clone(),
        ReplayLog::from_events(vec![ReplayEvent::FileRead {
            path: "cfg/a.txt".to_owned(),
            content: Some(b"x".to_vec()),
        }]),
    );
    assert!(matches!(
        wrong_fread.file_read("cfg/b.txt"),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));
    let mut wrong_fwrite = ReplayHost::new(
        caps,
        ReplayLog::from_events(vec![ReplayEvent::FileWrite {
            path: "out/a.txt".to_owned(),
            bytes: b"ok".to_vec(),
        }]),
    );
    assert!(matches!(
        wrong_fwrite.file_write("out/a.txt", b"bad"),
        Err(PortError::ReplayMismatch { index: 0, .. })
    ));

    // 4b. Denied capabilities on RecordingHost & ReplayHost + non-NotFound inner error forwarding.
    let mut rec_deny = RecordingHost::new(MemoryPortHost::new(PortCaps::deny_all()));
    assert!(rec_deny.stdin_read_line().is_err());
    assert!(rec_deny.stdout_write(b"x").is_err());
    assert!(rec_deny.stderr_write(b"x").is_err());
    assert!(rec_deny.file_read("cfg/a").is_err());
    assert!(rec_deny.file_write("out/a", b"x").is_err());
    assert!(rec_deny.clock_now().is_err());
    let mut rep_deny = ReplayHost::new(PortCaps::deny_all(), decoded);
    assert!(rep_deny.stdin_read_line().is_err());
    assert!(rep_deny.stdout_write(b"x").is_err());
    assert!(rep_deny.stderr_write(b"x").is_err());
    assert!(rep_deny.file_read("cfg/a").is_err());
    assert!(rep_deny.file_write("out/a", b"x").is_err());
    assert!(rep_deny.clock_now().is_err());
    assert_eq!(rep_deny.file_bytes("../bad"), None);
    let mut rec_err_wrap = RecordingHost::new(ReplayHost::new(
        PortCaps::deny_all().allow_read("cfg").unwrap(),
        ReplayLog::new(),
    ));
    assert!(matches!(
        rec_err_wrap.file_read("cfg/a"),
        Err(PortError::ReplayMismatch { .. })
    ));

    // 5. Exhaustive prefix-truncation & corrupt binary log rejection (zero panics).
    for cut in 0..encoded.len() {
        let err = ReplayLog::decode(&encoded[..cut]).unwrap_err();
        assert_eq!(err.to_atom(), Word::atom(builtin_atom::REPLAY_MISMATCH));
    }
    let mut trailing = encoded;
    trailing.push(0);
    let bad_magic = b"BADMAGIC\x00\x00\x00\x00\x00\x00\x00\x00".to_vec();
    let forged_count = b"ZEDRLOG1\xff\xff\xff\xff\xff\xff\xff\xff".to_vec();
    let bad_tag = b"ZEDRLOG1\x01\x00\x00\x00\x00\x00\x00\x00\x7f".to_vec();
    let bad_flag = b"ZEDRLOG1\x01\x00\x00\x00\x00\x00\x00\x00\x01\x02".to_vec();
    let bad_utf8 =
        b"ZEDRLOG1\x01\x00\x00\x00\x00\x00\x00\x00\x01\x01\x02\x00\x00\x00\x00\x00\x00\x00\xff\xfe"
            .to_vec();
    for corrupt in [
        &trailing[..],
        &bad_magic,
        &forged_count,
        &bad_tag,
        &bad_flag,
        &bad_utf8,
    ] {
        let err = ReplayLog::decode(corrupt).unwrap_err();
        assert_eq!(err.to_atom(), Word::atom(builtin_atom::REPLAY_MISMATCH));
    }

    // 6. Replay determinism under MainLimits::max_wall_ns with non-zero initial monotonic_ns.
    let wall_limits = MainLimits::unbounded().with_wall_ns(1_000);
    let clk_caps = PortCaps::deny_all().with_clock(true);
    let rec_mem = MemoryPortHost::new(clk_caps.clone()).with_clock(5_000_000, 50_000, 200);
    let mut rec_ctx =
        RtContext::with_main_limits(wall_limits).with_ports(Box::new(RecordingHost::new(rec_mem)));
    for _ in 0..3 {
        let _ = rec_ctx.ports_mut().unwrap().clock_now().unwrap();
        assert_eq!(rec_ctx.check_limits(1), Ok(()));
    }
    let mut rec_direct = RecordingHost::new(
        MemoryPortHost::new(clk_caps.clone()).with_clock(5_000_000, 50_000, 200),
    );
    for _ in 0..3 {
        let _ = rec_direct.clock_now().unwrap();
    }
    let (_, wall_log) = rec_direct.into_parts();
    let wall_decoded = ReplayLog::decode(&wall_log.encode()).unwrap();
    let mut rep_ctx = RtContext::with_main_limits(wall_limits)
        .with_ports(Box::new(ReplayHost::new(clk_caps, wall_decoded)));
    for _ in 0..3 {
        let _ = rep_ctx.ports_mut().unwrap().clock_now().unwrap();
        assert_eq!(rep_ctx.check_limits(1), Ok(()));
    }
}
