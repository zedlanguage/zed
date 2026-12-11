//! Tamper-evident `ZEDRLOG3` BLAKE3 Merkle hash-chaining verification suite
//! (`R9-02c/verification-hardening`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::port_fs::{DirEntry, FileKind};
use zed_rt::port_log::LogMode;
use zed_rt::port_proc::ProcStatus;
use zed_rt::replay::{
    FsDirEvent, LogEvent, NetEvent, PORT_ERR_IO, PORT_ERR_PERMISSION_DENIED, PolicyEvent,
    ProcEvent, REPLAY_MERKLE_MAGIC_V3, RandomEvent, ReplayEvent, ReplayFsDirOp, ReplayLog,
    ReplayMerkleChain, ReplayMerkleError, ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome,
    ReplayStoreOp, ReplayWaveStamp, StoreEvent, compute_replay_genesis, compute_replay_merkle_root,
    digest_hex, verify_replay_merkle_chain,
};
use zed_rt::{ClockReading, PortAck, StoreRow, StoreValue};

type TestRes = Result<(), Box<dyn Error>>;

fn all_18_replay_events() -> Vec<ReplayEvent> {
    vec![
        ReplayEvent::StdinRead {
            line: Some("hello".to_owned()),
        },
        ReplayEvent::StdinRead { line: None },
        ReplayEvent::FileRead {
            path: "a.txt".to_owned(),
            content: Some(b"data".to_vec()),
        },
        ReplayEvent::FileRead {
            path: "missing.txt".to_owned(),
            content: None,
        },
        ReplayEvent::ClockNow(ClockReading {
            wall_ns: 1_000,
            monotonic_ns: 500,
        }),
        ReplayEvent::StdoutWrite {
            bytes: b"out\n".to_vec(),
        },
        ReplayEvent::StderrWrite {
            bytes: b"err\n".to_vec(),
        },
        ReplayEvent::FileWrite {
            path: "b.txt".to_owned(),
            bytes: b"written".to_vec(),
        },
        ReplayEvent::PortError {
            op: "fs.read".to_owned(),
            target: "x".to_owned(),
            kind: PORT_ERR_IO,
            detail: "io failure".to_owned(),
        },
        ReplayEvent::BudgetExceeded {
            op: "fs.read".to_owned(),
            target: "big.bin".to_owned(),
            bytes: 4096,
            limit: 1024,
        },
        ReplayEvent::WriteError {
            op: "fs.write".to_owned(),
            target: "ro.txt".to_owned(),
            bytes: b"no".to_vec(),
            kind: PORT_ERR_PERMISSION_DENIED,
            capability: "fs.write".to_owned(),
            detail: "denied".to_owned(),
        },
        ReplayEvent::PermissionError {
            op: "clock.now".to_owned(),
            capability: "clock".to_owned(),
            target: String::new(),
        },
        ReplayEvent::WaveBoundary {
            stamp: ReplayWaveStamp::new(2, 7),
            input_digest: 0xDEAD_BEEF,
        },
        ReplayEvent::FsDir(FsDirEvent {
            op: ReplayFsDirOp::List,
            path: "dir".to_owned(),
            entries: vec![DirEntry {
                name: "f.zed".to_owned(),
                kind: FileKind::File,
            }],
            reason: None,
        }),
        ReplayEvent::Net(NetEvent {
            op: ReplayNetOp::TcpSend,
            addr: "127.0.0.1:8080".to_owned(),
            payload: b"ping".to_vec(),
            ack: PortAck::Ok,
        }),
        ReplayEvent::Proc(ProcEvent {
            executable: "/bin/true".to_owned(),
            args: vec!["--ok".to_owned()],
            stdout: Vec::new(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        }),
        ReplayEvent::Store(StoreEvent {
            op: ReplayStoreOp::CommitPut,
            key: "k1".to_owned(),
            generation: 3,
            row: Some(StoreRow::new().with_col("v", StoreValue::Int(42))),
            collision: false,
        }),
        ReplayEvent::Log(LogEvent {
            mode: LogMode::Precise,
            keypath: vec![1, 2],
            rendered: "1.2 ok\n".to_owned(),
            discarded: false,
        }),
        ReplayEvent::Random(RandomEvent {
            keypath: vec![9],
            draw_index: 0,
            bytes: vec![1, 2, 3, 4],
        }),
        ReplayEvent::Policy(PolicyEvent {
            kind: ReplayPolicyKind::Retry,
            target: "svc".to_owned(),
            clock_ns: 999,
            outcome: ReplayPolicyOutcome::Ok,
        }),
    ]
}

#[test]
fn merkle_chain_covers_empty_singleton_odd_even_and_all_18_event_variants() -> TestRes {
    let key = [0xA5u8; 32];

    // Empty log (unkeyed & keyed, with and without monotonic anchor).
    let empty = ReplayLog::new();
    let empty_chain = empty.build_merkle_chain(None);
    assert_eq!(empty_chain.magic, REPLAY_MERKLE_MAGIC_V3);
    assert_eq!(empty_chain.event_count, 0);
    assert_eq!(empty_chain.chain_tip, empty_chain.genesis_hash);
    assert_eq!(empty_chain.merkle_root_hex().len(), 64);
    assert_eq!(empty_chain.chain_tip_hex().len(), 64);
    empty.verify_merkle_chain(&empty_chain, None)?;

    let empty_keyed = empty.build_merkle_chain(Some(&key));
    assert_ne!(empty_keyed.genesis_hash, empty_chain.genesis_hash);
    empty_keyed.verify(&empty, Some(&key))?;

    // All 18 ReplayEvent variants in one ZEDRLOG3 bundle + wire round-trip.
    let events = all_18_replay_events();
    for count in [1usize, 2, 3, 4, 5, 7, events.len()] {
        let log = ReplayLog::from_events(events[..count].to_vec()).with_initial_monotonic_ns(12345);
        // Existing ReplayLog binary codec stays 100% backwards-compatible.
        let encoded_log = log.encode();
        let decoded_log = ReplayLog::decode(&encoded_log)?;
        assert_eq!(decoded_log, log);

        let chain = ReplayMerkleChain::build(&log, Some(&key));
        verify_replay_merkle_chain(&log, &chain, Some(&key))?;

        let wire = chain.encode();
        let restored = ReplayMerkleChain::decode(&wire)?;
        assert_eq!(restored, chain);
        restored.verify(&log, Some(&key))?;
    }

    // Domain separation: single-leaf Merkle root hashes leaf with `ZEDRLOG3:LEAF:` tag.
    let leaf_a = [0x11u8; 32];
    let leaf_b = [0x22u8; 32];
    let root_single = compute_replay_merkle_root(&[leaf_a], None);
    assert_ne!(root_single, leaf_a);
    assert_eq!(
        compute_replay_merkle_root(&[], None),
        compute_replay_genesis(None, None)
    );
    assert_ne!(
        compute_replay_merkle_root(&[leaf_a, leaf_b], None),
        compute_replay_merkle_root(&[leaf_b, leaf_a], None)
    );
    assert_eq!(digest_hex(&[0x0F; 32]).len(), 64);
    Ok(())
}

#[test]
fn merkle_chain_fails_closed_on_1bit_tamper_truncation_reordering_and_corrupt_wire() -> TestRes {
    let key = [0x5Au8; 32];
    let wrong_key = [0x5Bu8; 32];
    let events = vec![
        ReplayEvent::StdoutWrite {
            bytes: b"step-0".to_vec(),
        },
        ReplayEvent::StdoutWrite {
            bytes: b"step-1".to_vec(),
        },
        ReplayEvent::FileWrite {
            path: "out.txt".to_owned(),
            bytes: b"payload-2".to_vec(),
        },
        ReplayEvent::WaveBoundary {
            stamp: ReplayWaveStamp::new(1, 1),
            input_digest: 77,
        },
    ];
    let log = ReplayLog::from_events(events).with_initial_monotonic_ns(999);
    let chain = log.build_merkle_chain(Some(&key));
    log.verify_merkle_chain(&chain, Some(&key))?;

    // 1. 1-bit flip in event 2 payload -> StepHashMismatch { index: 2 }.
    let mut bad_payload = log.clone();
    let mut evs = bad_payload.events().to_vec();
    if let ReplayEvent::FileWrite { bytes, .. } = &mut evs[2] {
        bytes[0] ^= 0x01;
    }
    bad_payload = ReplayLog::from_events(evs).with_initial_monotonic_ns(999);
    assert_eq!(
        bad_payload.verify_merkle_chain(&chain, Some(&key)),
        Err(ReplayMerkleError::StepHashMismatch { index: 2 })
    );

    // 2. 1-bit flip in entry[1].prev_hash -> ChainLinkBreak { index: 1 }.
    let mut bad_prev = chain.clone();
    bad_prev.entries[1].prev_hash[0] ^= 0x01;
    assert_eq!(
        log.verify_merkle_chain(&bad_prev, Some(&key)),
        Err(ReplayMerkleError::ChainLinkBreak { index: 1 })
    );

    // 3. 1-bit flip in entry[0].step_hash -> StepHashMismatch { index: 0 }.
    let mut bad_step = chain.clone();
    bad_step.entries[0].step_hash[31] ^= 0x80;
    assert_eq!(
        log.verify_merkle_chain(&bad_step, Some(&key)),
        Err(ReplayMerkleError::StepHashMismatch { index: 0 })
    );

    // 4. 1-bit flip in chain_tip -> ChainTipMismatch.
    let mut bad_tip = chain.clone();
    bad_tip.chain_tip[0] ^= 0x01;
    assert_eq!(
        log.verify_merkle_chain(&bad_tip, Some(&key)),
        Err(ReplayMerkleError::ChainTipMismatch)
    );

    // 5. 1-bit flip in merkle_root -> MerkleRootMismatch.
    let mut bad_root = chain.clone();
    bad_root.merkle_root[15] ^= 0x04;
    assert_eq!(
        log.verify_merkle_chain(&bad_root, Some(&key)),
        Err(ReplayMerkleError::MerkleRootMismatch)
    );

    // 6. Wrong key or tampered initial_monotonic_ns -> GenesisMismatch.
    assert_eq!(
        log.verify_merkle_chain(&chain, Some(&wrong_key)),
        Err(ReplayMerkleError::GenesisMismatch)
    );
    let bad_anchor = ReplayLog::from_events(log.events().to_vec()).with_initial_monotonic_ns(1000);
    assert_eq!(
        bad_anchor.verify_merkle_chain(&chain, Some(&key)),
        Err(ReplayMerkleError::GenesisMismatch)
    );

    // 7. Invalid magic -> InvalidMagic.
    let mut bad_magic = chain.clone();
    bad_magic.magic = *b"ZEDRLOG2";
    assert_eq!(
        log.verify_merkle_chain(&bad_magic, Some(&key)),
        Err(ReplayMerkleError::InvalidMagic {
            found: *b"ZEDRLOG2"
        })
    );

    // 8. Event count mismatch -> EventCountMismatch.
    let mut bad_count = chain.clone();
    bad_count.event_count = 99;
    assert_eq!(
        log.verify_merkle_chain(&bad_count, Some(&key)),
        Err(ReplayMerkleError::EventCountMismatch {
            declared: 99,
            actual: 4
        })
    );

    // 9. Sequence mismatch -> SequenceMismatch.
    let mut bad_seq = chain.clone();
    bad_seq.entries[2].seq = 9;
    assert_eq!(
        log.verify_merkle_chain(&bad_seq, Some(&key)),
        Err(ReplayMerkleError::SequenceMismatch {
            index: 2,
            expected: 2,
            found: 9
        })
    );

    // 10. Truncated log -> LogLengthMismatch.
    let trunc = ReplayLog::from_events(log.events()[..3].to_vec()).with_initial_monotonic_ns(999);
    assert_eq!(
        trunc.verify_merkle_chain(&chain, Some(&key)),
        Err(ReplayMerkleError::LogLengthMismatch {
            chain_events: 4,
            log_events: 3
        })
    );

    // 11. Reordered events -> StepHashMismatch at swapped index 0.
    let mut reordered = log.events().to_vec();
    reordered.swap(0, 1);
    let swapped = ReplayLog::from_events(reordered).with_initial_monotonic_ns(999);
    assert_eq!(
        swapped.verify_merkle_chain(&chain, Some(&key)),
        Err(ReplayMerkleError::StepHashMismatch { index: 0 })
    );

    // 12. Wire decode errors: truncated header, bad magic, mismatched payload length.
    assert!(matches!(
        ReplayMerkleChain::decode(&[0u8; 10]),
        Err(ReplayMerkleError::WireCorrupt { .. })
    ));
    let mut bad_wire = chain.encode();
    bad_wire[7] = b'2';
    assert!(matches!(
        ReplayMerkleChain::decode(&bad_wire),
        Err(ReplayMerkleError::InvalidMagic { .. })
    ));
    let mut trunc_wire = chain.encode();
    trunc_wire.pop();
    assert!(matches!(
        ReplayMerkleChain::decode(&trunc_wire),
        Err(ReplayMerkleError::WireCorrupt { .. })
    ));
    Ok(())
}
