//! 1x-vs-8x scaling benchmarks for `zed-rt` enforcing `<= 9.0x` on retired instructions and bytes.

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
};
use zed_rt::{
    MemoryPortHost, PortCaps, PortError, RecordingHost, ReplayHost, ReplayLog, RtError, RtHeap,
    RtPortHost, Word,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_preferred_scaling(report: &ScalingReport, expected_bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(expected_bytes).is_ok(),
        "bytes expectation {:?} failed in `{}`: {report:?}",
        expected_bytes,
        report.name
    );
    assert!(
        !report.above_preferred,
        "scaling regression in `{}`: work={:.2}x (limit <= {PREFERRED_RATIO:.1}x), bytes={:?}",
        report.name, report.work_ratio, report.bytes_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work ratio exceeded {PREFERRED_RATIO:.1}x in `{}`: {:.2}x",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio exceeded {PREFERRED_RATIO:.1}x in `{}`: {:.2}x",
            report.name,
            br
        );
    }
}

fn require_int(w: Word) -> Result<i64, RtError> {
    w.as_int()
        .ok_or_else(|| RtError::NotHeapPtr { tag: w.tag() })
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_rc_alloc_inc_dec(n: usize) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut acc = 0i64;
        for i in 0..n as i64 {
            let b = heap.alloc_bigint(1, &[i.cast_unsigned() + 1])?;
            let a = heap.alloc_atom_payload(7, b)?;
            let t = heap.alloc_tuple(&[a, Word::int(i)])?;
            heap.inc_rc(t)?;
            let v = require_int(heap.tuple_get(t, 1)?)?;
            acc = acc.wrapping_add(v);
            heap.dec_rc(t)?;
            heap.dec_rc(t)?;
            heap.dec_rc(a)?;
            heap.dec_rc(b)?;
        }
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_perceus_reuse_loop(n: usize) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut tup =
            heap.alloc_tuple(&[Word::int(0), Word::int(1), Word::int(2), Word::int(3)])?;
        for i in 0..n as i64 {
            tup = heap.tuple_set_or_reuse(tup, (i as usize) & 3, Word::int(i))?;
        }
        assert_eq!(heap.stats().total_reuses, n as u64);
        assert_eq!(heap.stats().total_allocs, 1);
        let sum = require_int(heap.tuple_get(tup, 0)?)?;
        heap.dec_rc(tup)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(sum)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_rope_concat_index_drop(n: usize) -> Result<u64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let chunk = heap.alloc_rope_str("zed-rope-chunk!!")?;
        let mut rope = heap.alloc_rope_str("")?;
        for _ in 0..n {
            let next = heap.rope_concat(rope, chunk)?;
            heap.dec_rc(rope)?;
            rope = next;
        }
        let total_bytes = heap.rope_byte_len(rope)?;
        let mut checksum = 0u64;
        for i in 0..(n / 4) as u64 {
            let pos = (i.wrapping_mul(37)) % total_bytes;
            checksum = checksum.wrapping_add(u64::from(heap.rope_byte_at(rope, pos)?));
        }
        heap.rope_for_each_chunk(rope, |s| {
            checksum = checksum.wrapping_add(s.len() as u64);
        })?;
        heap.dec_rc(rope)?;
        heap.dec_rc(chunk)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(checksum)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_tuple_closure_lifecycle(n: usize) -> Result<usize, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut closures = Vec::with_capacity(n);
        for i in 0..n as i64 {
            let label = heap.alloc_rope_str("closure-env")?;
            let tup = heap.alloc_tuple(&[label, Word::int(i)])?;
            let cl = heap.alloc_closure(0x1000 + (i as usize), 2, &[tup, Word::int(i + 1)])?;
            heap.dec_rc(tup)?;
            heap.dec_rc(label)?;
            closures.push(cl);
        }
        let mut acc = 0usize;
        for &cl in &closures {
            let (fp, arity, caps) = heap.closure_info(cl)?;
            acc = acc.wrapping_add(fp).wrapping_add(usize::from(arity));
            acc = acc.wrapping_add(caps.len());
        }
        for cl in closures {
            heap.dec_rc(cl)?;
        }
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}

/// Exercises `MemoryPortHost` with `n` distinct file paths so the virtual
/// filesystem map genuinely grows `O(n)` (`n -> 8n`) rather than overwriting
/// a single static filename.
fn run_memory_port_io_batch(paths: &[String]) -> Result<usize, PortError> {
    let n = paths.len();
    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("io")?
        .allow_write("io")?;
    let stdin_data = "line-payload\n".repeat(n);
    let mut host = MemoryPortHost::new(caps)
        .with_stdin(stdin_data)
        .with_file("io/cfg.txt", b"config-value")?
        .with_clock(1_000_000, 0, 100);
    let mut total = 0usize;
    for path in paths {
        if let Some(line) = host.stdin_read_line()? {
            total += line.len();
            host.stdout_write(line.as_bytes())?;
        }
        let reading = host.clock_now()?;
        total += (reading.monotonic_ns as usize) & 0xff;
        let cfg = host.file_read("io/cfg.txt")?;
        host.file_write(path, &cfg)?;
        let roundtrip = host.file_read(path)?;
        assert_eq!(roundtrip, cfg);
        total += roundtrip.len();
    }
    Ok(total + host.stdout_bytes().len())
}

fn run_replay_record_codec_replay(n: usize) -> Result<usize, PortError> {
    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("io")?
        .allow_write("io")?;
    let stdin_data = "event-row\n".repeat(n);
    let mem = MemoryPortHost::new(caps.clone())
        .with_stdin(stdin_data)
        .with_file("io/in.txt", b"data-16-bytes!!!")?
        .with_clock(5_000, 0, 50);
    let mut rec = RecordingHost::new(mem);
    for _ in 0..n {
        if let Some(line) = rec.stdin_read_line()? {
            let _ = rec.clock_now()?;
            let bytes = rec.file_read("io/in.txt")?;
            rec.stdout_write(line.as_bytes())?;
            rec.file_write("io/out.txt", &bytes)?;
        }
    }
    let (_, log) = rec.into_parts();
    let encoded = log.encode();
    let decoded = ReplayLog::decode(&encoded)?;
    let mut replay = ReplayHost::new(caps, decoded);
    for _ in 0..n {
        if let Some(line) = replay.stdin_read_line()? {
            let _ = replay.clock_now()?;
            let bytes = replay.file_read("io/in.txt")?;
            replay.stdout_write(line.as_bytes())?;
            replay.file_write("io/out.txt", &bytes)?;
        }
    }
    replay.finish()?;
    Ok(encoded.len() + replay.stdout_bytes().len())
}

#[test]
fn zed_rt_scaling_suite() {
    // Run sequentially in a single test so the process-global CountingAllocator
    // observes zero cross-thread allocation interference.
    let r1 = check_scaling_allocating(
        "rt_rc_alloc_inc_dec",
        4_000,
        3,
        |n| n,
        |&n| run_rc_alloc_inc_dec(n).unwrap(),
    )
    .unwrap();
    let r2 = check_scaling_allocating(
        "rt_perceus_reuse_loop",
        10_000,
        3,
        |n| n,
        |&n| run_perceus_reuse_loop(n).unwrap(),
    )
    .unwrap();
    let r3 = check_scaling_allocating(
        "rt_rope_concat_index_drop",
        2_000,
        3,
        |n| n,
        |&n| run_rope_concat_index_drop(n).unwrap(),
    )
    .unwrap();
    let r4 = check_scaling_allocating(
        "rt_tuple_closure_lifecycle",
        3_000,
        3,
        |n| n,
        |&n| run_tuple_closure_lifecycle(n).unwrap(),
    )
    .unwrap();
    let r5 = check_scaling_allocating(
        "rt_memory_port_io_batch",
        2_000,
        3,
        |n| (0..n).map(|i| format!("io/f_{i}.txt")).collect::<Vec<_>>(),
        |paths| run_memory_port_io_batch(paths).unwrap(),
    )
    .unwrap();
    let r6 = check_scaling_allocating(
        "rt_replay_record_codec_replay",
        1_000,
        3,
        |n| n,
        |&n| run_replay_record_codec_replay(n).unwrap(),
    )
    .unwrap();
    assert_eq!(r2.bytes_ratio, Some(1.0));
    for report in [r1, r2, r3, r4, r5, r6] {
        assert_preferred_scaling(&report, BytesExpectation::MustAllocate);
    }
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
