//! End-to-end driver tests for `R5-01a/test-doubles`:
//! - Wave-boundary `Replay` vs `Continue` 3-tier handoff (`ZEDRLOG3`),
//! - Single-byte & single-event mutation rejection,
//! - `zed-kernel` `MemoryPorts` scripted reads & fault acks sync,
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) with
//!   `MockPortHost` + `ZEDRLOG3` replay.

#![forbid(unsafe_code)]

use std::error::Error;
use std::net::SocketAddr;

use zed_codegen::AtomTable;
use zed_driver::{
    ContinueTier, DriverError, MAX_STANDALONE_AOT_BYTES, ReplayBoundaryMode, WaveBatch,
    WaveScriptStep, classify_continue_tier, record_waves, replay_waves,
    verify_mock_four_way_parity, verify_mock_port_zir_parity,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Commutes, KernelError, MemoryPorts, PortHost, Value};
use zed_rt::port_fs::DirEdit;
use zed_rt::port_log::LogMode;
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::{ProcGrant, ProcStatus, RunOutput, SpawnSpec};
use zed_rt::port_types::PortAck;
use zed_rt::{
    FaultTarget, MockFault, MockPortHost, PortCaps, PortError, ReplayFormatVersion,
    ReplayPolicyKind, ReplayPolicyOutcome, ReplayWaveStamp, builtin_atom,
};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

fn driver_caps() -> Result<PortCaps, Box<dyn Error>> {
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

fn seeded_host(caps: PortCaps) -> Result<MockPortHost, Box<dyn Error>> {
    let mut host = MockPortHost::new(caps)
        .with_clock(5_000, 10_000, 100)
        .with_log_mode(LogMode::Precise)
        .with_random_seed([3u8; 32])
        .with_file("work/cfg.txt", b"v1")?;
    host.fs_mut().seed_dir("work/keep_dir")?;
    host.fs_mut().seed_file("work/tmp.txt", b"bye")?;
    host.proc_mut().script_run(
        "/usr/bin/echo",
        vec!["wave".to_owned()],
        RunOutput {
            stdout: b"wave\n".to_vec(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        },
    );
    host.faults_mut()
        .push_sequence(FaultTarget::NetSend, [None, Some(MockFault::Timeout)]);
    Ok(host)
}

fn build_three_waves(addr: SocketAddr) -> Vec<WaveBatch> {
    vec![
        WaveBatch {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 0xAA00,
            steps: vec![
                WaveScriptStep::Stdout(b"w0-out".to_vec()),
                WaveScriptStep::Stderr(b"w0-err".to_vec()),
                WaveScriptStep::FileRead {
                    path: "work/cfg.txt".to_owned(),
                },
                WaveScriptStep::FileRead {
                    path: "work/missing.txt".to_owned(),
                },
                WaveScriptStep::FileWrite {
                    path: "work/written.txt".to_owned(),
                    bytes: b"hello".to_vec(),
                },
                WaveScriptStep::Clock,
            ],
        },
        WaveBatch {
            stamp: ReplayWaveStamp::new(1, 0),
            input_digest: 0xBB11,
            steps: vec![
                WaveScriptStep::FsList {
                    path: "work".to_owned(),
                },
                WaveScriptStep::FsList {
                    path: "work/nope".to_owned(),
                },
                WaveScriptStep::FsEdit {
                    path: "work/new_dir".to_owned(),
                    edit: DirEdit::Create,
                },
                WaveScriptStep::FsEdit {
                    path: "work/new_dir".to_owned(),
                    edit: DirEdit::Create,
                },
                WaveScriptStep::FsDelete {
                    path: "work/tmp.txt".to_owned(),
                },
                WaveScriptStep::FsDelete {
                    path: "work/keep_dir".to_owned(),
                },
                WaveScriptStep::NetSend {
                    addr,
                    bytes: b"msg1".to_vec(),
                },
                WaveScriptStep::NetSend {
                    addr,
                    bytes: b"msg2".to_vec(),
                },
                WaveScriptStep::ProcRun {
                    spec: SpawnSpec::new("/usr/bin/echo").with_args(["wave"]),
                },
                WaveScriptStep::Log {
                    keypath: vec![1, 0],
                    message: "line\n1".to_owned(),
                },
                WaveScriptStep::Random {
                    keypath: vec![7],
                    len: 16,
                },
                WaveScriptStep::PolicyCheck {
                    kind: ReplayPolicyKind::Retry,
                    target: "net".to_owned(),
                    outcome: ReplayPolicyOutcome::Ok,
                },
            ],
        },
        WaveBatch {
            stamp: ReplayWaveStamp::new(2, 0),
            input_digest: 0xCC22,
            steps: vec![
                WaveScriptStep::Clock,
                WaveScriptStep::Stdout(b"w2-live".to_vec()),
                WaveScriptStep::Random {
                    keypath: vec![7],
                    len: 8,
                },
            ],
        },
    ]
}

#[test]
fn continue_tier_classification_covers_all_three_tiers() {
    assert_eq!(
        classify_continue_tier(10, 10, 20, 20),
        ContinueTier::ExactReuse
    );
    assert_eq!(
        classify_continue_tier(10, 11, 20, 20),
        ContinueTier::RecomputeDownstream
    );
    assert_eq!(
        classify_continue_tier(10, 10, 20, 21),
        ContinueTier::RequiresMigration
    );
}

#[test]
fn multi_wave_record_replay_continue_and_mutation_rejection() -> TestRes {
    let caps = driver_caps()?;
    let addr: SocketAddr = "127.0.0.1:8080".parse()?;
    let waves = build_three_waves(addr);

    // 1. Record all 3 waves into ZEDRLOG3.
    let (_, log, rec_outcomes) = record_waves(seeded_host(caps.clone())?, &waves)?;
    assert!(log.requires_v3());
    let encoded = log.encode();
    assert!(encoded.starts_with(b"ZEDRLOG3"));
    assert_eq!(rec_outcomes[0].failure_atoms, vec![builtin_atom::NOT_FOUND]);
    assert_eq!(
        rec_outcomes[1].failure_atoms,
        vec![
            builtin_atom::IO_NOT_FOUND,
            builtin_atom::IO_EXISTS,
            builtin_atom::IO_NOT_A_FILE,
        ]
    );
    assert_eq!(
        rec_outcomes[1].net_acks,
        vec![PortAck::Ok, PortAck::Timeout]
    );

    // 2. Strict offline Replay reproduces every wave bit-identically with zero live host!
    let rep_report = replay_waves(
        caps.clone(),
        &encoded,
        &waves,
        ReplayBoundaryMode::Replay,
        None,
        None,
    )?;
    assert_eq!(rep_report.format_version, ReplayFormatVersion::V3);
    assert_eq!(rep_report.waves_replayed, 3);
    assert_eq!(rep_report.live_waves_continued, 0);
    assert_eq!(rep_report.outcomes, rec_outcomes);

    // 3. Continue handoff at wave_epoch = 2: waves 0..2 replayed offline, wave 2 runs live!
    let live_host = MockPortHost::new(caps.clone())
        .with_clock(5_000, 10_000, 100)
        .with_random_seed([9u8; 32]);
    let cont_report = replay_waves(
        caps.clone(),
        &encoded,
        &waves,
        ReplayBoundaryMode::Continue {
            stop_before_wave: Some(2),
        },
        Some(live_host),
        Some(ContinueTier::ExactReuse),
    )?;
    assert_eq!(cont_report.waves_replayed, 2);
    assert_eq!(cont_report.live_waves_continued, 1);
    assert_eq!(cont_report.continue_tier, Some(ContinueTier::ExactReuse));
    assert_eq!(cont_report.outcomes[..2], rec_outcomes[..2]);
    assert_eq!(cont_report.outcomes[2].stdout, b"w2-live");

    // Continue with stop_before_wave = None over a 2-wave log executes wave 2 live after log ends.
    let (_, log_two, _) = record_waves(seeded_host(caps.clone())?, &waves[..2])?;
    let enc_two = log_two.encode();
    let cont_end = replay_waves(
        caps.clone(),
        &enc_two,
        &waves,
        ReplayBoundaryMode::Continue {
            stop_before_wave: None,
        },
        Some(MockPortHost::new(caps.clone()).with_clock(5_000, 10_000, 100)),
        Some(ContinueTier::RecomputeDownstream),
    )?;
    assert_eq!(cont_end.waves_replayed, 2);
    assert_eq!(cont_end.live_waves_continued, 1);

    // Continue with all waves already replayed needs no live continuation waves.
    let cont_none_left = replay_waves(
        caps.clone(),
        &encoded,
        &waves,
        ReplayBoundaryMode::Continue {
            stop_before_wave: None,
        },
        None,
        Some(ContinueTier::ExactReuse),
    )?;
    assert_eq!(cont_none_left.waves_replayed, 3);
    assert_eq!(cont_none_left.live_waves_continued, 0);

    // Continue missing live_host when live waves remain -> DriverError::Runtime.
    assert!(matches!(
        replay_waves(
            caps.clone(),
            &encoded,
            &waves,
            ReplayBoundaryMode::Continue {
                stop_before_wave: Some(2)
            },
            None,
            Some(ContinueTier::ExactReuse),
        ),
        Err(DriverError::Runtime(_))
    ));

    // Continue with RequiresMigration MUST be rejected!
    assert!(matches!(
        replay_waves(
            caps.clone(),
            &encoded,
            &waves,
            ReplayBoundaryMode::Continue {
                stop_before_wave: Some(2)
            },
            None,
            Some(ContinueTier::RequiresMigration),
        ),
        Err(DriverError::Port(_))
    ));

    // Continue with stop_before_wave beyond all waves replays all 3 cleanly.
    let cont_past = replay_waves(
        caps.clone(),
        &encoded,
        &waves,
        ReplayBoundaryMode::Continue {
            stop_before_wave: Some(99),
        },
        None,
        Some(ContinueTier::ExactReuse),
    )?;
    assert_eq!(
        (cont_past.waves_replayed, cont_past.live_waves_continued),
        (3, 0)
    );

    // Denied capability errors propagate cleanly during record_waves and replay_waves.
    let deny_steps = [
        WaveScriptStep::Stdout(b"x".to_vec()),
        WaveScriptStep::Stderr(b"x".to_vec()),
        WaveScriptStep::FileRead {
            path: "work/cfg.txt".to_owned(),
        },
        WaveScriptStep::FileWrite {
            path: "work/out.txt".to_owned(),
            bytes: b"x".to_vec(),
        },
        WaveScriptStep::Clock,
        WaveScriptStep::FsList {
            path: "work".to_owned(),
        },
        WaveScriptStep::FsEdit {
            path: "work/d".to_owned(),
            edit: DirEdit::Create,
        },
        WaveScriptStep::FsDelete {
            path: "work/tmp.txt".to_owned(),
        },
        WaveScriptStep::NetSend {
            addr,
            bytes: b"x".to_vec(),
        },
        WaveScriptStep::ProcRun {
            spec: SpawnSpec::new("/usr/bin/echo"),
        },
        WaveScriptStep::Log {
            keypath: vec![1],
            message: "hi".to_owned(),
        },
    ];
    for step in deny_steps {
        let w = [WaveBatch {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 1,
            steps: vec![step],
        }];
        assert!(matches!(
            record_waves(MockPortHost::new(PortCaps::deny_all()), &w),
            Err(DriverError::Port(_))
        ));
    }
    // Exercise replay error branches across all step variants + early-stop finish() + live error.
    let mismatch_steps = [
        WaveScriptStep::Stdout(b"WRONG".to_vec()),
        WaveScriptStep::Stderr(b"WRONG".to_vec()),
        WaveScriptStep::FileRead {
            path: "work/cfg.txt".to_owned(),
        },
        WaveScriptStep::FileWrite {
            path: "work/out.txt".to_owned(),
            bytes: b"x".to_vec(),
        },
        WaveScriptStep::Clock,
        WaveScriptStep::FsList {
            path: "work".to_owned(),
        },
        WaveScriptStep::FsEdit {
            path: "work/d".to_owned(),
            edit: DirEdit::Create,
        },
        WaveScriptStep::FsDelete {
            path: "work/tmp.txt".to_owned(),
        },
        WaveScriptStep::NetSend {
            addr,
            bytes: b"x".to_vec(),
        },
        WaveScriptStep::ProcRun {
            spec: SpawnSpec::new("/usr/bin/echo"),
        },
        WaveScriptStep::Log {
            keypath: vec![1],
            message: "hi".to_owned(),
        },
        WaveScriptStep::Random {
            keypath: vec![9],
            len: 4,
        },
        WaveScriptStep::PolicyCheck {
            kind: ReplayPolicyKind::Timeout,
            target: "bad".to_owned(),
            outcome: ReplayPolicyOutcome::Ok,
        },
    ];
    for step in mismatch_steps {
        let w = [WaveBatch {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 0xAA00,
            steps: vec![step],
        }];
        assert!(matches!(
            replay_waves(
                caps.clone(),
                &encoded,
                &w,
                ReplayBoundaryMode::Replay,
                None,
                None
            ),
            Err(DriverError::Port(_))
        ));
    }
    assert!(matches!(
        replay_waves(
            caps.clone(),
            &encoded,
            &waves[..2],
            ReplayBoundaryMode::Replay,
            None,
            None,
        ),
        Err(DriverError::Port(_))
    ));
    assert!(matches!(
        replay_waves(
            caps.clone(),
            &encoded,
            &waves,
            ReplayBoundaryMode::Continue {
                stop_before_wave: Some(2)
            },
            Some(MockPortHost::new(PortCaps::deny_all())),
            Some(ContinueTier::ExactReuse),
        ),
        Err(DriverError::Port(_))
    ));
    // Also exercise MockFs root/dot symlinks & MockNet/MockProc denied-cap paths for coverage.
    let root_caps = PortCaps::deny_all()
        .allow_read(".")?
        .allow_write(".")?
        .allow_read("/")?
        .allow_write("/")?;
    let mut rhost = MockPortHost::new(root_caps);
    assert!(rhost.fs_mut().seed_file("../bad", b"x").is_err());
    assert!(rhost.fs_mut().seed_dir("../bad").is_err());
    assert!(rhost.fs_mut().seed_symlink("../bad", "a").is_err());
    assert!(rhost.fs_mut().seed_other("../bad").is_err());
    rhost.fs_mut().seed_file("top.txt", b"t")?;
    assert!(rhost.fs_mut().seed_file("top.txt/child", b"x").is_err());
    assert!(rhost.fs_mut().seed_dir("top.txt/child").is_err());
    assert!(rhost.fs_mut().seed_symlink("top.txt/child", "a").is_err());
    assert!(rhost.fs_mut().seed_other("top.txt/child").is_err());
    assert!(
        rhost
            .edit_dir("top.txt/a/b", DirEdit::CreateParents)
            .is_err()
    );
    assert!(!rhost.fs().contains("../bad") && rhost.fs().file_bytes("../bad").is_none());
    rhost.fs_mut().seed_symlink("top_link", "top.txt")?;
    rhost.fs_mut().seed_file("/abs/x.txt", b"x")?;
    rhost.fs_mut().seed_symlink("/root_link", "abs/x.txt")?;
    assert_eq!(zed_rt::RtPortHost::file_read(&mut rhost, "top_link")?, b"t");
    assert_eq!(
        zed_rt::RtPortHost::file_read(&mut rhost, "/root_link")?,
        b"x"
    );
    assert!(!rhost.list_dir(".")?.is_empty() && !rhost.list_dir("/")?.is_empty());
    assert!(rhost.edit_dir(".", DirEdit::Create).is_err());
    rhost.edit_dir("/abs", DirEdit::RemoveTree)?;
    assert!(!rhost.fs().contains("/abs/x.txt"));
    let mut dhost = MockPortHost::new(PortCaps::deny_all());
    assert!(dhost.list_dir("work").is_err() && dhost.edit_dir("work/a", DirEdit::Create).is_err());
    assert!(zed_rt::RtPortHost::file_read(&mut dhost, "work/a").is_err());
    assert!(zed_rt::RtPortHost::file_write(&mut dhost, "work/a", b"x").is_err());
    assert!(dhost.tcp_send(addr, b"x").is_err() && dhost.tcp_recv(addr, 8).is_err());
    assert!(dhost.udp_send(addr, b"x").is_err() && dhost.udp_recv(addr, 8).is_err());
    assert!(dhost.run_proc(&SpawnSpec::new("relative/exe")).is_err());
    let mut phost =
        MockPortHost::new(PortCaps::deny_all().allow_proc_spawn(ProcGrant::new("/usr/bin/echo")?));
    assert!(
        phost
            .run_proc(&SpawnSpec::new("/usr/bin/echo").with_cwd("/denied"))
            .is_err()
    );
    assert!(
        verify_mock_four_way_parity(
            "bad_src",
            "x = 1;\n",
            caps.clone(),
            MockPortHost::new(caps.clone())
        )
        .is_err()
    );

    // 4. Single-event mutation & single-byte corruption are caught cleanly.
    let mut bad_waves = waves.clone();
    bad_waves[0].input_digest ^= 1;
    assert!(matches!(
        replay_waves(
            caps.clone(),
            &encoded,
            &bad_waves,
            ReplayBoundaryMode::Replay,
            None,
            None
        ),
        Err(DriverError::Port(_))
    ));
    let mut corrupt = encoded.clone();
    let last = corrupt.len() - 1;
    corrupt[last] ^= 0xFF;
    assert!(matches!(
        replay_waves(
            caps,
            &corrupt,
            &waves,
            ReplayBoundaryMode::Replay,
            None,
            None
        ),
        Err(DriverError::Port(_))
    ));
    Ok(())
}

#[test]
fn kernel_memory_ports_scripted_reads_and_acks_match_mock_faults() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let in_port = interner.intern("in_stream");
    let out_port = interner.intern("out_stream");
    let timeout_atom = interner.intern("timeout");

    let mut ports = MemoryPorts::new();
    ports.add_input(in_port, Value::Int(999.into()), Commutes::None);
    ports.add_output(out_port, Commutes::None, Some(4));
    ports.enqueue_read(in_port, Value::Int(10.into()));
    ports.enqueue_read(in_port, Value::Int(20.into()));
    ports.enqueue_ack(out_port, Value::atom(timeout_atom));
    ports.enqueue_ack(out_port, Value::atom(atoms.ok));

    // Scripted reads drain FIFO ahead of static fallback.
    assert_eq!(ports.read(in_port, &[])?, Value::Int(10.into()));
    assert_eq!(ports.read(in_port, &[])?, Value::Int(20.into()));
    assert_eq!(ports.read(in_port, &[])?, Value::Int(999.into()));

    // Scripted failing ack returns #timeout without mutating committed entries; #ok commits.
    assert_eq!(
        ports.push(out_port, None, Value::Int(1.into()), &[], atoms)?,
        Value::atom(timeout_atom)
    );
    assert!(ports.output_entries(out_port).is_empty());
    assert_eq!(
        ports.push(out_port, None, Value::Int(2.into()), &[], atoms)?,
        Value::atom(atoms.ok)
    );
    assert_eq!(ports.output_entries(out_port).len(), 1);
    assert_eq!(
        ports.output_entries(out_port)[0].value,
        Value::Int(2.into())
    );
    Ok(())
}

#[test]
fn mock_port_host_four_way_differential_parity_and_port_zir_aot_parity() -> TestRes {
    // 1. Real Zed source: 4-way differential parity (zed-kernel == Pre-PE JIT ==
    //    Post-PE JIT == stripped AOT ELF < 1 MB, 0 compiler symbols, live_objects() == 0)
    //    + RecordingHost<MockPortHost> -> ZEDRLOG3 -> ReplayHost!
    let src = r#"
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
main() -> (int, Utf8String) = (fib(10), "mock-parity");
"#;
    let caps = PortCaps::stdio().with_clock(true);
    let mock = MockPortHost::new(caps.clone()).with_clock(1_000, 42_000, 100);
    let report = verify_mock_four_way_parity("r5_mock_4way", src, caps.clone(), mock)?;
    assert_eq!(
        report.oracle.kernel_canonical,
        "tuple:(int:55,str:\"mock-parity\")"
    );
    assert_eq!(
        report.oracle.jit_pre_pe_canonical,
        report.oracle.kernel_canonical
    );
    assert_eq!(
        report.oracle.jit_post_pe_canonical,
        report.oracle.kernel_canonical
    );
    assert_eq!(report.oracle.aot_canonical, report.oracle.kernel_canonical);
    assert!(report.oracle.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(report.encoded_v3_bytes >= 17);

    // 2. Port-calling ZIR module with MockPortHost -> ReplayHost == standalone AOT ELF < 1 MB!
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");
    let stdout_sym = interner.intern("stdout");
    let stderr_sym = interner.intern("stderr");
    let clock_sym = interner.intern("clock");
    let sp = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp)?;
    b.set_entry(fid);
    let (_, st_tok) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, out_msg) = b.emit_const(
        rid,
        ConstVal::Str("mock-stdout\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, err_msg) = b.emit_const(
        rid,
        ConstVal::Str("mock-stderr\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, _s1) = b.emit_port_call(
        rid,
        stdout_sym,
        PortOp::Push,
        &[st_tok, out_msg],
        &[EdgeFact::typed(ZirType::State(stdout_sym))],
        sp,
    )?;
    let (_, _s2) = b.emit_port_call(
        rid,
        stderr_sym,
        PortOp::Push,
        &[st_tok, err_msg],
        &[EdgeFact::typed(ZirType::State(stderr_sym))],
        sp,
    )?;
    let (_, s3) = b.emit_port_call(
        rid,
        clock_sym,
        PortOp::Sync,
        &[st_tok],
        &[
            EdgeFact::typed(ZirType::State(clock_sym)),
            EdgeFact::typed(ZirType::Int),
        ],
        sp,
    )?;
    b.set_region_results(rid, &[s3[1]])?;
    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;

    let port_host = MockPortHost::new(caps.clone()).with_clock(1_000, 42_000, 500);
    let port_rep = verify_mock_port_zir_parity(
        "r5_mock_port_zir",
        &module,
        &rc_plan,
        atoms,
        &interner,
        caps,
        port_host,
    )?;
    assert_eq!(port_rep.events_verified, 3);
    assert_eq!(port_rep.stdout, b"mock-stdout\n");
    assert_eq!(port_rep.stderr, b"mock-stderr\n");
    assert!(port_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn continue_handoff_monotonic_waves_proc_norm_and_distinct_keys_retry() -> TestRes {
    let caps = driver_caps()?;

    // 1. Continue handoff rejects mid-wave unconsumed trailing events for BOTH
    //    `stop_before_wave: Some(1)` and `stop_before_wave: None` (and earlier boundary)!
    let rec_waves = vec![
        WaveBatch {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 0xAA,
            steps: vec![
                WaveScriptStep::Stdout(b"a".to_vec()),
                WaveScriptStep::Stdout(b"extra".to_vec()),
            ],
        },
        WaveBatch {
            stamp: ReplayWaveStamp::new(1, 0),
            input_digest: 0xBB,
            steps: vec![WaveScriptStep::Stdout(b"b".to_vec())],
        },
    ];
    let (_, log, _) = record_waves(MockPortHost::new(caps.clone()), &rec_waves)?;
    let encoded = log.encode_v3();

    let truncated_w0 = WaveBatch {
        stamp: ReplayWaveStamp::new(0, 0),
        input_digest: 0xAA,
        steps: vec![WaveScriptStep::Stdout(b"a".to_vec())],
    };
    let live_w1 = rec_waves[1].clone();
    let res_some = replay_waves(
        caps.clone(),
        &encoded,
        &[truncated_w0.clone(), live_w1],
        ReplayBoundaryMode::Continue {
            stop_before_wave: Some(1),
        },
        Some(MockPortHost::new(caps.clone())),
        Some(ContinueTier::ExactReuse),
    );
    assert!(matches!(
        res_some,
        Err(DriverError::Port(PortError::ReplayMismatch { .. }))
    ));
    let res_none = replay_waves(
        caps.clone(),
        &encoded,
        &[truncated_w0],
        ReplayBoundaryMode::Continue {
            stop_before_wave: None,
        },
        Some(MockPortHost::new(caps.clone())),
        Some(ContinueTier::ExactReuse),
    );
    assert!(matches!(
        res_none,
        Err(DriverError::Port(PortError::ReplayMismatch { .. }))
    ));
    let res_early_epoch = replay_waves(
        caps.clone(),
        &encoded,
        &[rec_waves[0].clone()],
        ReplayBoundaryMode::Continue {
            stop_before_wave: Some(2),
        },
        Some(MockPortHost::new(caps.clone())),
        Some(ContinueTier::ExactReuse),
    );
    assert!(matches!(
        res_early_epoch,
        Err(DriverError::Port(PortError::ReplayMismatch { .. }))
    ));

    // 2. Non-monotonic wave stamps fail closed in `record_waves` AND across
    //    the replay -> live handoff in `Continue` mode!
    for bad_pair in [
        (ReplayWaveStamp::new(1, 0), ReplayWaveStamp::new(1, 0)),
        (ReplayWaveStamp::new(1, 0), ReplayWaveStamp::new(0, 5)),
        (ReplayWaveStamp::new(1, 2), ReplayWaveStamp::new(1, 1)),
    ] {
        let bad_waves = vec![
            WaveBatch {
                stamp: bad_pair.0,
                input_digest: 1,
                steps: vec![WaveScriptStep::Stdout(b"x".to_vec())],
            },
            WaveBatch {
                stamp: bad_pair.1,
                input_digest: 2,
                steps: vec![WaveScriptStep::Stdout(b"y".to_vec())],
            },
        ];
        assert!(matches!(
            record_waves(MockPortHost::new(caps.clone()), &bad_waves),
            Err(DriverError::Port(PortError::ReplayMismatch { .. }))
        ));
    }
    let w1_only = vec![WaveBatch {
        stamp: ReplayWaveStamp::new(1, 2),
        input_digest: 0x12,
        steps: vec![WaveScriptStep::Stdout(b"w1".to_vec())],
    }];
    let (_, w1_log, _) = record_waves(MockPortHost::new(caps.clone()), &w1_only)?;
    let w1_enc = w1_log.encode_v3();
    for bad_live_stamp in [
        ReplayWaveStamp::new(1, 2),
        ReplayWaveStamp::new(1, 1),
        ReplayWaveStamp::new(0, 9),
    ] {
        let handoff_waves = vec![
            w1_only[0].clone(),
            WaveBatch {
                stamp: bad_live_stamp,
                input_digest: 0x99,
                steps: vec![WaveScriptStep::Stdout(b"live".to_vec())],
            },
        ];
        let err = replay_waves(
            caps.clone(),
            &w1_enc,
            &handoff_waves,
            ReplayBoundaryMode::Continue {
                stop_before_wave: None,
            },
            Some(MockPortHost::new(caps.clone())),
            Some(ContinueTier::ExactReuse),
        );
        assert!(matches!(
            err,
            Err(DriverError::Port(PortError::ReplayMismatch { .. }))
        ));
    }

    // 3. Unnormalized proc path in MockProc::script_run & record_proc_run normalizes to
    //    canonical `/usr/bin/echo` for bit-exact replay; ungranted proc fails closed.
    let mut proc_host = MockPortHost::new(caps.clone());
    proc_host.proc_mut().script_run(
        "/usr/bin//echo",
        vec!["norm".into()],
        RunOutput {
            stdout: b"norm\n".to_vec(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        },
    );
    let rec_proc_waves = vec![WaveBatch {
        stamp: ReplayWaveStamp::new(0, 0),
        input_digest: 0x33,
        steps: vec![WaveScriptStep::ProcRun {
            spec: SpawnSpec::new("/usr/bin//echo").with_args(["norm"]),
        }],
    }];
    let (_, proc_log, _) = record_waves(proc_host, &rec_proc_waves)?;
    let replay_proc_waves = vec![WaveBatch {
        stamp: ReplayWaveStamp::new(0, 0),
        input_digest: 0x33,
        steps: vec![WaveScriptStep::ProcRun {
            spec: SpawnSpec::new("/usr/bin/echo").with_args(["norm"]),
        }],
    }];
    let rep = replay_waves(
        caps.clone(),
        &proc_log.encode_v3(),
        &replay_proc_waves,
        ReplayBoundaryMode::Replay,
        None,
        None,
    )?;
    assert_eq!(rep.outcomes[0].proc_outputs[0].stdout, b"norm\n");
    let denied_proc = vec![WaveBatch {
        stamp: ReplayWaveStamp::new(0, 0),
        input_digest: 0x44,
        steps: vec![WaveScriptStep::ProcRun {
            spec: SpawnSpec::new("/bin/denied").with_args(["x"]),
        }],
    }];
    assert!(matches!(
        record_waves(MockPortHost::new(caps.clone()), &denied_proc),
        Err(DriverError::Port(PortError::PermissionDenied { .. }))
    ));
    let unscripted_proc = vec![WaveBatch {
        stamp: ReplayWaveStamp::new(0, 0),
        input_digest: 0x45,
        steps: vec![WaveScriptStep::ProcRun {
            spec: SpawnSpec::new("/usr/bin/echo").with_args(["missing"]),
        }],
    }];
    assert!(matches!(
        record_waves(MockPortHost::new(caps), &unscripted_proc),
        Err(DriverError::Port(PortError::Io { op: "proc.run", .. }))
    ));

    // 4. MemoryPorts `Commutes::DistinctKeys`: failed `#timeout` push MUST NOT poison the
    //    key — retrying the same key succeeds on `#ok`, while a later duplicate commit still
    //    fails with `KernelError::DistinctKeysCollision`!
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let dk_port = interner.intern("dk_out");
    let timeout_atom = Value::atom(interner.intern("timeout"));
    let ok_atom = Value::atom(atoms.ok);
    let key = Value::Int(77.into());
    let mut mem = MemoryPorts::new();
    mem.add_output(dk_port, Commutes::DistinctKeys, None);
    mem.enqueue_ack(dk_port, timeout_atom.clone());
    mem.enqueue_ack(dk_port, ok_atom.clone());

    assert_eq!(
        mem.push(dk_port, Some(key.clone()), Value::Int(1.into()), &[], atoms)?,
        timeout_atom
    );
    assert!(mem.output_entries(dk_port).is_empty());
    assert_eq!(
        mem.push(dk_port, Some(key.clone()), Value::Int(2.into()), &[], atoms)?,
        ok_atom
    );
    assert_eq!(mem.output_entries(dk_port).len(), 1);
    assert_eq!(mem.output_entries(dk_port)[0].value, Value::Int(2.into()));
    assert_eq!(
        mem.push(dk_port, Some(key.clone()), Value::Int(3.into()), &[], atoms),
        Err(KernelError::DistinctKeysCollision { port: dk_port, key })
    );
    Ok(())
}
