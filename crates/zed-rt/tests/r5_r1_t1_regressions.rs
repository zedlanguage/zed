//! Targeted `#1077` regression tests for Ring-`R5` Round-1 Track 1 (`R5-R1-T1`):
//! - `R5-U8` (`R5-O-B5`): `ProcHost::run` 2 MiB `/bin/cat` deadlock-free 3-fd `poll(2)`,
//!   early `EPIPE` stdin close, and sustained `stdout` flood honoring `timeout_ns` with bounded bytes;
//! - `R5-O-NB1`: `stop_pgroup_and_reap` sends `SIGKILL` to `-pid` before final `waitpid` reap;
//! - `R5-U9` (`R5-O-B6`): `Utf8StreamDecoder`, `Utf16StreamDecoder`, `Utf32StreamDecoder`, and
//!   `decode_utf16_units` strict `RtHeap` budget enforcement + atomic rollback (incl. `finish()`);
//! - `R5-U10` (`R5-O-B7`): `port_log::escaped` unified with canonical `codec_text::escape`;
//! - `R5-O-NB3`: `Store` free-list `txn_slots` reuse + `store_id` cross-store isolation;
//! - `L7`: `SandboxedFs::write_file_durable` rejects FIFOs and character devices with `#notAFile`;
//! - `L10`: `word_cmp_key::PtrSet` open-addressed growth, lookup, and DAG memoization.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrd};
use std::thread;
use std::time::{Duration, Instant};

use zed_rt::port_fs::{FsError, SandboxedFs};
use zed_rt::port_log::escaped;
use zed_rt::port_proc::{KillPolicy, ProcError, ProcGrant, ProcHost, ProcStatus, SpawnSpec};
use zed_rt::{
    CommitStrength, Endian, InvalidMode, IoReason, OwnedWord, PortCaps, ResourceFinalizerRegistry,
    RtHeap, Store, StoreColType, StoreColumn, StoreError, StoreKind, StoreRow, StoreSchema,
    StoreTxn, StoreValue, TextCodecError, TxnLifecycleState, Utf8StreamDecoder, Utf16StreamDecoder,
    Utf32StreamDecoder, Word, decode_escaped, decode_utf16_units, encode_escaped, needs_escape,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let n = TMP_COUNTER.fetch_add(1, AtomicOrd::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_r5_r1_t1_{tag}_{}_{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn proc_host_with(execs: &[&str]) -> Result<ProcHost, Box<dyn Error>> {
    let mut caps = PortCaps::deny_all();
    for &exe in execs {
        caps = caps.allow_proc_spawn(ProcGrant::new(exe)?);
    }
    Ok(ProcHost::new(caps))
}

#[test]
fn r5_u8_proc_2mib_cat_no_deadlock_and_early_epipe() -> TestRes {
    let host = proc_host_with(&["/bin/cat", "/bin/sh"])?;

    // 2 MiB stdin -> stdout round-trip through /bin/cat must not deadlock on pipe buffers.
    let payload: Vec<u8> = (0usize..(2 * 1024 * 1024))
        .map(|i| ((i.wrapping_mul(31).wrapping_add(7)) & 0xFF) as u8)
        .collect();
    let spec = SpawnSpec::new("/bin/cat").with_timeout_ns(5_000_000_000);
    let t0 = Instant::now();
    let out = host.run(&spec, Some(&payload), None)?;
    assert_eq!(out.status, ProcStatus::Ok);
    assert_eq!(out.stdout.len(), payload.len());
    assert_eq!(out.stdout, payload);
    assert!(out.stderr.is_empty());
    assert!(t0.elapsed() < Duration::from_secs(4));

    // Child exiting immediately without reading 256 KiB stdin must close stdin cleanly on EPIPE.
    let big_unused = vec![b'A'; 256 * 1024];
    let early = SpawnSpec::new("/bin/sh")
        .with_args(["-c", "printf 'done'"])
        .with_timeout_ns(5_000_000_000);
    let early_out = host.run(&early, Some(&big_unused), None)?;
    assert_eq!(early_out.status, ProcStatus::Ok);
    assert_eq!(early_out.stdout, b"done");

    // Slow-draining stdin consumer fills the kernel pipe, frees 1 page (4 KiB) to trigger POLLOUT
    // followed by EAGAIN (WouldBlock) on the remaining turn budget, and preserves every remaining byte.
    let slow_payload: Vec<u8> = (0usize..(256 * 1024))
        .map(|i| ((i.wrapping_mul(17).wrapping_add(3)) & 0xFF) as u8)
        .collect();
    let slow_spec = SpawnSpec::new("/bin/sh")
        .with_args(["-c", "head -c 4096 >/dev/null; sleep 0.04; cat"])
        .with_timeout_ns(5_000_000_000);
    let slow_out = host.run(&slow_spec, Some(&slow_payload), None)?;
    assert_eq!(slow_out.status, ProcStatus::Ok);
    assert_eq!(slow_out.stdout.len(), slow_payload.len() - 4096);
    assert_eq!(slow_out.stdout, &slow_payload[4096..]);

    // Silent sleeping child hits poll(2) == 0 timeout cleanly.
    let silent = SpawnSpec::new("/bin/sh")
        .with_args(["-c", "sleep 1"])
        .with_timeout_ns(30_000_000)
        .with_kill_policy(KillPolicy::ImmediateKill);
    let silent_out = host.run(&silent, None, None)?;
    assert_eq!(silent_out.status, ProcStatus::Timeout);

    // Child that closes stdout/stderr early before sleeping hits wait_pid_with_deadline timeout.
    let closed_pipes = SpawnSpec::new("/bin/sh")
        .with_args(["-c", "exec >&- 2>&-; sleep 1"])
        .with_timeout_ns(30_000_000)
        .with_kill_policy(KillPolicy::ImmediateKill);
    let closed_out = host.run(&closed_pipes, None, None)?;
    assert_eq!(closed_out.status, ProcStatus::Timeout);
    Ok(())
}

#[test]
fn r5_u8_proc_sustained_flood_honors_timeout_and_bounds_memory() -> TestRes {
    let yes_path = if std::path::Path::new("/usr/bin/yes").exists() {
        "/usr/bin/yes"
    } else {
        "/bin/sh"
    };
    let host = proc_host_with(&[yes_path, "/bin/sh"])?;

    // 1. Sustained `yes` flood under 25 ms timeout & budget=None must honor timeout promptly
    //    (cannot stall inside `drain_nonblocking_fd` waiting for `WouldBlock`).
    let flood_spec = if yes_path == "/usr/bin/yes" {
        SpawnSpec::new(yes_path)
    } else {
        SpawnSpec::new("/bin/sh").with_args(["-c", "while true; do printf 'y\\n'; done"])
    }
    .with_timeout_ns(25_000_000)
    .with_kill_policy(KillPolicy::ImmediateKill);
    let t0 = Instant::now();
    let res = host.run(&flood_spec, None, None)?;
    assert_eq!(res.status, ProcStatus::Timeout);
    assert!(!res.stdout.is_empty());
    assert!(
        t0.elapsed() < Duration::from_millis(500),
        "flood overrun elapsed={:?}",
        t0.elapsed()
    );

    // 2. Sustained `yes` flood under an explicit 64 KiB output budget fails closed immediately.
    let budgeted_spec = if yes_path == "/usr/bin/yes" {
        SpawnSpec::new(yes_path)
    } else {
        SpawnSpec::new("/bin/sh").with_args(["-c", "while true; do printf 'y\\n'; done"])
    }
    .with_max_output_bytes(64 * 1024)
    .with_timeout_ns(5_000_000_000)
    .with_kill_policy(KillPolicy::ImmediateKill);
    let t1 = Instant::now();
    let res_budget = host.run(&budgeted_spec, None, None);
    assert!(
        matches!(
            res_budget,
            Err(ProcError::BudgetExceeded { limit: 65_536, .. })
        ),
        "unexpected result: {res_budget:?}"
    );
    assert!(t1.elapsed() < Duration::from_millis(500));

    // 3. Continuous stdout flood (> 128 KiB before stderr output) must not starve stderr.
    let dual = SpawnSpec::new("/bin/sh")
        .with_args([
            "-c",
            "i=0; while true; do printf '0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\\n'; i=$((i+1)); if [ \"$i\" -eq 1000 ]; then printf 'err-marker' >&2; fi; done",
        ])
        .with_timeout_ns(120_000_000)
        .with_kill_policy(KillPolicy::ImmediateKill);
    let dual_out = host.run(&dual, None, None)?;
    assert_eq!(dual_out.status, ProcStatus::Timeout);
    assert!(
        dual_out
            .stderr
            .windows(b"err-marker".len())
            .any(|w| w == b"err-marker"),
        "stderr was starved by stdout flood: {:?}",
        dual_out.stderr
    );
    Ok(())
}

#[test]
fn r5_nb1_stop_pgroup_sigkill_before_reap_kills_grandchildren() -> TestRes {
    let dir = fresh_temp_dir("pgroup")?;
    let marker = dir.join("grandchild_ready");
    let host = proc_host_with(&["/bin/sh"])?;

    // Leader spawns background grandchild in its pgroup and exits 0 immediately (zombie leader).
    let cmd = format!(
        "(sleep 30) </dev/null >/dev/null 2>&1 & printf ok > '{}'; exit 0",
        marker.display()
    );
    let mut child = host.spawn(
        &SpawnSpec::new("/bin/sh")
            .with_args(["-c", &cmd])
            .with_kill_policy(KillPolicy::term(100_000_000, None)?),
    )?;
    for _ in 0..200 {
        if marker.exists() {
            break;
        }
        thread::sleep(Duration::from_millis(2));
    }
    assert!(marker.exists());
    // Wait briefly so leader exits to zombie while grandchild stays alive in `-pid`.
    thread::sleep(Duration::from_millis(20));
    let status = child.stop();
    assert_eq!(status, ProcStatus::Ok);
    assert!(child.is_reaped());
    assert!(!child.pgroup_alive());
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn r5_u9_unicode_stream_budget_enforced_with_rollback() -> TestRes {
    let heap = RtHeap::with_memory_limit(100);

    // Attack 1: UTF-8 Replace expands 80 x 0xFF -> 240 B (> 100 B limit); must fail & roll back.
    let mut u8_dec = Utf8StreamDecoder::new(InvalidMode::Replace, 0);
    let mut u8_out = String::new();
    let bad80 = vec![0xFFu8; 80];
    let err8 = u8_dec.push_chunk(&bad80, Some(&heap), &mut u8_out);
    assert!(matches!(
        err8,
        Err(TextCodecError::BudgetExceeded {
            layer: "utf8Text",
            ..
        })
    ));
    assert!(u8_out.is_empty());

    // Attack 2: UTF-16 Strict expands 90 B of U+20AC ('€') -> 135 B (> 100 B limit); must fail & roll back.
    let mut u16_dec = Utf16StreamDecoder::new(Endian::Big, InvalidMode::Strict, 0);
    let mut u16_out = String::new();
    let euro_be: Vec<u8> = [0x20u8, 0xAC].repeat(45);
    let err16 = u16_dec.push_chunk(&euro_be, Some(&heap), &mut u16_out);
    assert!(matches!(
        err16,
        Err(TextCodecError::BudgetExceeded {
            layer: "utf16Text",
            ..
        })
    ));
    assert!(u16_out.is_empty());

    // Attack 3: UTF-16 Replace unpaired surrogates + decode_utf16_units 3x expansion.
    let mut u16_rep = Utf16StreamDecoder::new(Endian::Little, InvalidMode::Replace, 0);
    let surr_le: Vec<u8> = [0x00u8, 0xDC].repeat(40);
    let mut surr_out = String::new();
    assert!(matches!(
        u16_rep.push_chunk(&surr_le, Some(&heap), &mut surr_out),
        Err(TextCodecError::BudgetExceeded {
            layer: "utf16Text",
            ..
        })
    ));
    assert!(surr_out.is_empty());

    let units_euro = vec![0x20ACu16; 40];
    let mut units_out = String::new();
    assert!(matches!(
        decode_utf16_units(
            &units_euro,
            InvalidMode::Strict,
            0,
            Some(&heap),
            &mut units_out
        ),
        Err(TextCodecError::BudgetExceeded {
            layer: "utf16Units",
            ..
        })
    ));
    assert!(units_out.is_empty());

    // Attack 4: `finish()` exceeding budget rolls back cleanly across UTF-8, UTF-16, and UTF-32.
    let mut fin8 = Utf8StreamDecoder::new(InvalidMode::Replace, 0);
    let mut out8 = "a".repeat(99);
    fin8.push_chunk(&[0xE2], Some(&heap), &mut out8)?;
    assert!(matches!(
        fin8.finish(Some(&heap), &mut out8),
        Err(TextCodecError::BudgetExceeded {
            layer: "utf8Text",
            ..
        })
    ));
    assert_eq!(out8.len(), 99);

    let mut fin16 = Utf16StreamDecoder::new(Endian::Big, InvalidMode::Replace, 0);
    let mut out16 = "b".repeat(97);
    // Pending high surrogate (3 B on finish -> 100) + trailing odd byte (3 B -> 103 > 100): rolls back BOTH!
    fin16.push_chunk(&[0xD8, 0x00, 0x41], Some(&heap), &mut out16)?;
    assert!(matches!(
        fin16.finish(Some(&heap), &mut out16),
        Err(TextCodecError::BudgetExceeded {
            layer: "utf16Text",
            ..
        })
    ));
    assert_eq!(out16.len(), 97);

    let mut fin32 = Utf32StreamDecoder::new(Endian::Big, InvalidMode::Replace, 0);
    let mut out32 = "c".repeat(99);
    fin32.push_chunk(&[0x00, 0x00], Some(&heap), &mut out32)?;
    assert!(matches!(
        fin32.finish(Some(&heap), &mut out32),
        Err(TextCodecError::BudgetExceeded {
            layer: "utf32Text",
            ..
        })
    ));
    assert_eq!(out32.len(), 99);

    // Positive controls strictly within the 100-byte budget succeed cleanly.
    let mut ok8 = String::new();
    let mut ok8_dec = Utf8StreamDecoder::new(InvalidMode::Replace, 0);
    assert_eq!(ok8_dec.push_chunk(&[0xFF; 33], Some(&heap), &mut ok8)?, 99);
    assert_eq!(ok8_dec.finish(Some(&heap), &mut ok8)?, 0);
    assert_eq!(ok8.len(), 99);

    let mut ok16 = String::new();
    let mut ok16_dec = Utf16StreamDecoder::new(Endian::Big, InvalidMode::Strict, 0);
    let euro33 = [0x20u8, 0xAC].repeat(33);
    assert_eq!(ok16_dec.push_chunk(&euro33, Some(&heap), &mut ok16)?, 99);
    assert_eq!(ok16_dec.finish(Some(&heap), &mut ok16)?, 0);
    assert_eq!(ok16, "€".repeat(33));
    Ok(())
}

#[test]
fn r5_u10_port_log_escaped_matches_canonical_codec_roundtrip() -> TestRes {
    assert!(needs_escape('\u{2028}') && needs_escape('\u{2029}'));
    assert!(needs_escape('\x1b') && needs_escape('\u{fdd0}') && needs_escape('\u{fffe}'));

    let samples = [
        "\x1b",
        "\x1b[31mred\x1b[0m",
        "\u{2028}",
        "\u{2029}",
        "\u{fdd0}",
        "\u{fdef}",
        "\u{fffe}",
        "\u{ffff}",
        "\u{1fffe}",
        "\u{10ffff}",
        "ctrl:\0\x07\n\r\t\\\x7f\u{0085}",
        "bidi:\u{202a}\u{202b}\u{202c}\u{202d}\u{202e}\u{2066}\u{2067}\u{2068}\u{2069}",
        "plain ascii & emoji 🦀",
    ];
    for &sample in &samples {
        let log_enc = escaped(sample);
        let mut canon_enc = String::new();
        encode_escaped(sample, &mut canon_enc);
        assert_eq!(log_enc, canon_enc, "divergence on sample {sample:?}");

        let mut decoded = String::new();
        decode_escaped(&log_enc, 0, None, &mut decoded)?;
        assert_eq!(decoded, sample, "round-trip failed on sample {sample:?}");
    }

    // Raw unescaped U+2028 and U+2029 must be rejected by decode_escaped.
    for raw in ["line1\u{2028}line2", "para1\u{2029}para2"] {
        assert!(matches!(
            decode_escaped(raw, 0, None, &mut String::new()),
            Err(TextCodecError::InvalidEscape { .. })
        ));
    }
    Ok(())
}

#[test]
fn r5_nb3_store_txn_slot_reuse_and_cross_store_isolation() -> TestRes {
    let schema = StoreSchema::new(
        "items",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Utf8String { max_len: Some(64) }),
        ],
    )?;
    let mut store_a = Store::new(schema.clone());
    let store_b = Store::new(schema);
    assert_ne!(store_a.store_id(), store_b.store_id());

    let mut reg_a: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();

    // 1. Sequential commit / rollback / abort cycles must reuse a single slot (`txn_slot_count == 1`).
    for i in 0..300u64 {
        let mut tx = StoreTxn::begin(&mut store_a, &mut reg_a)?;
        assert_eq!(tx.store_id(), store_a.store_id());
        assert_eq!(tx.txn_id(), i);
        tx.put(
            format!("k{i}"),
            StoreRow::new()
                .with_col("id", StoreValue::Int(i as i64))
                .with_col("val", StoreValue::Utf8("v".to_owned())),
        );
        match i % 3 {
            0 => {
                let _ = tx.commit(&mut store_a, &mut reg_a)?;
            }
            1 => {
                tx.rollback(&mut store_a, &mut reg_a)?;
            }
            _ => {
                assert_eq!(reg_a.release_all(&mut store_a), 1);
                assert_eq!(store_a.txn_state(i), Some(TxnLifecycleState::Aborted));
                drop(tx);
            }
        }
        assert_eq!(store_a.txn_slot_count(), 1);
    }
    assert_eq!(store_a.active_txn_count(), 0);
    assert!(store_a.audit_unconsumed_txns().is_ok());

    // 2. Peak concurrency of 4 bounds `txn_slot_count()` to 4 across subsequent cycles.
    let mut batch = Vec::new();
    for _ in 0..4 {
        batch.push(StoreTxn::begin(&mut store_a, &mut reg_a)?);
    }
    assert_eq!(store_a.txn_slot_count(), 4);
    for tx in batch {
        tx.rollback(&mut store_a, &mut reg_a)?;
    }
    for _ in 0..20 {
        let tx = StoreTxn::begin(&mut store_a, &mut reg_a)?;
        tx.rollback(&mut store_a, &mut reg_a)?;
    }
    assert_eq!(store_a.txn_slot_count(), 4);

    // 3. Cross-store isolation: tx_a and tx_b share identical empty snapshot / slot_idx / txn_id.
    let mut sa = Store::new(store_a.schema().clone());
    let mut sb = Store::new(store_b.schema().clone());
    let mut ra: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut rb: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();

    let mut tx_a = StoreTxn::begin(&mut sa, &mut ra)?;
    let mut tx_b = StoreTxn::begin(&mut sb, &mut rb)?;
    assert_eq!(tx_a.txn_id(), 0);
    assert_eq!(tx_b.txn_id(), 0);
    tx_a.put(
        "k",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("val", StoreValue::Utf8("from_a".to_owned())),
    );
    tx_b.put(
        "k",
        StoreRow::new()
            .with_col("id", StoreValue::Int(2))
            .with_col("val", StoreValue::Utf8("from_b".to_owned())),
    );
    // Cross-store get fails closed.
    assert_eq!(
        tx_a.get(&sb, "k"),
        Err(StoreError::TxnAlreadyConsumed { txn_id: 0 })
    );
    // Cross-store commit fails closed without touching sb or rb.
    assert!(matches!(
        tx_a.commit(&mut sb, &mut rb),
        Err(StoreError::ContractMismatch { .. })
    ));
    assert_eq!(sb.generation(), 0);
    assert_eq!(sb.active_txn_count(), 1);
    assert_eq!(rb.active_count(), 1);

    // Cross-store rollback also fails closed without touching sb or rb.
    let tx_a2 = StoreTxn::begin(&mut sa, &mut ra)?;
    assert!(matches!(
        tx_a2.rollback(&mut sb, &mut rb),
        Err(StoreError::ContractMismatch { .. })
    ));
    assert_eq!(sb.active_txn_count(), 1);
    assert_eq!(rb.active_count(), 1);

    // Cross-store release_all does not abort sb's active txn.
    let _ = ra.release_all(&mut sb);
    assert_eq!(sb.active_txn_count(), 1);
    // Legitimate commit on sb still succeeds cleanly!
    assert_eq!(tx_b.commit(&mut sb, &mut rb)?, 1);
    assert_eq!(
        sb.get("k")?.get("val"),
        Some(&StoreValue::Utf8("from_b".to_owned()))
    );
    Ok(())
}

#[test]
fn r5_l7_write_rejects_fifo_and_device_with_not_a_file() -> TestRes {
    let dir = fresh_temp_dir("fifo")?;
    let fifo_path = dir.join("pipe.fifo");
    let status = Command::new("mkfifo").arg(&fifo_path).status()?;
    assert!(status.success(), "mkfifo failed");

    let dir_str = dir.to_string_lossy().into_owned();
    let fifo_str = fifo_path.to_string_lossy().into_owned();
    let caps = PortCaps::deny_all()
        .allow_write(&dir_str)?
        .allow_write("/dev")?;
    let fs = SandboxedFs::new(caps);

    // 1. Readerless FIFO must not block and must reject with IoReason::NotAFile.
    let t0 = Instant::now();
    let fifo_err = fs.write_file_durable(&fifo_str, b"blocked?", false);
    assert!(t0.elapsed() < Duration::from_secs(2));
    assert!(matches!(
        fifo_err,
        Err(FsError::Io {
            reason: IoReason::NotAFile,
            ..
        })
    ));

    // 2. Character device (/dev/null) opens immediately and is rejected post-open via statx(AT_EMPTY_PATH).
    let dev_err = fs.write_file_durable("/dev/null", b"nope", false);
    assert!(matches!(
        dev_err,
        Err(FsError::Io {
            reason: IoReason::NotAFile,
            ..
        })
    ));

    // 3. Regular file write inside the same directory still succeeds.
    let reg_str = dir.join("regular.txt").to_string_lossy().into_owned();
    fs.write_file_durable(&reg_str, b"hello", true)?;
    assert_eq!(std::fs::read(dir.join("regular.txt"))?, b"hello");
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn r5_l10_ptr_set_open_addressing_growth_and_memo() -> TestRes {
    let mut heap = RtHeap::new();
    let mut a = OwnedWord::from_scalar(Word::int(1))?;
    let mut b = OwnedWord::from_scalar(Word::int(1))?;
    let mut c = OwnedWord::from_scalar(Word::int(2))?;
    // Build independently allocated 48-level shared DAGs (> 48 distinct heap addresses)
    // to exercise multiple `PtrSet::grow()` doublings, probe collisions, and memo hits.
    for i in 0..48i64 {
        let leaf = OwnedWord::from_scalar(Word::int(i))?;
        let na = heap.alloc_tuple_owned(&[&a, &a, &leaf])?;
        let nb = heap.alloc_tuple_owned(&[&b, &b, &leaf])?;
        let nc = heap.alloc_tuple_owned(&[&c, &c, &leaf])?;
        heap.release(a).map_err(|e| e.error)?;
        heap.release(b).map_err(|e| e.error)?;
        heap.release(c).map_err(|e| e.error)?;
        heap.release(leaf).map_err(|e| e.error)?;
        a = na;
        b = nb;
        c = nc;
    }
    assert_eq!(
        heap.inspect_cmp_words(a.as_ref(&heap)?, b.as_ref(&heap)?)?,
        Ordering::Equal
    );
    assert_eq!(
        heap.inspect_cmp_words(a.as_ref(&heap)?, c.as_ref(&heap)?)?,
        Ordering::Less
    );
    assert_eq!(
        heap.inspect_cmp_words(c.as_ref(&heap)?, a.as_ref(&heap)?)?,
        Ordering::Greater
    );
    heap.release(a).map_err(|e| e.error)?;
    heap.release(b).map_err(|e| e.error)?;
    heap.release(c).map_err(|e| e.error)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
