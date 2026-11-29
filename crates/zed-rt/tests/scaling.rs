//! 1x-vs-8x scaling benchmarks for `zed-rt` enforcing `<= 9.0x` on retired instructions and bytes.

use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_preferred_scaling(report: &ScalingReport) {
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

fn run_rc_alloc_inc_dec(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let mut acc = 0i64;
    for i in 0..n as i64 {
        let b = heap.alloc_bigint(1, &[i.cast_unsigned() + 1])?;
        let a = heap.alloc_atom_payload(7, b)?;
        let t = heap.alloc_tuple(&[a, Word::int(i)])?;
        heap.inc_rc(t)?;
        if let Some(v) = heap.tuple_get(t, 1)?.as_int() {
            acc = acc.wrapping_add(v);
        }
        heap.dec_rc(t)?;
        heap.dec_rc(t)?;
        heap.dec_rc(a)?;
        heap.dec_rc(b)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(acc)
}

fn run_perceus_reuse_loop(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let mut tup = heap.alloc_tuple(&[Word::int(0), Word::int(1), Word::int(2), Word::int(3)])?;
    for i in 0..n as i64 {
        tup = heap.tuple_set_or_reuse(tup, (i as usize) & 3, Word::int(i))?;
    }
    assert_eq!(heap.stats().total_reuses, n as u64);
    assert_eq!(heap.stats().total_allocs, 1);
    let sum = heap.tuple_get(tup, 0)?.as_int().unwrap_or(0);
    heap.dec_rc(tup)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(sum)
}

fn run_rope_concat_index_drop(n: usize) -> Result<u64, RtError> {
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

fn run_tuple_closure_lifecycle(n: usize) -> Result<usize, RtError> {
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

#[test]
fn zed_rt_scaling_suite() {
    // Run sequentially in a single test so the process-global CountingAllocator
    // observes zero cross-thread allocation interference.
    let r1 = check_scaling(
        "rt_rc_alloc_inc_dec",
        4_000,
        3,
        |n| n,
        |&n| {
            black_box(run_rc_alloc_inc_dec(n).unwrap());
        },
    )
    .unwrap();
    let r2 = check_scaling(
        "rt_perceus_reuse_loop",
        10_000,
        3,
        |n| n,
        |&n| {
            black_box(run_perceus_reuse_loop(n).unwrap());
        },
    )
    .unwrap();
    let r3 = check_scaling(
        "rt_rope_concat_index_drop",
        2_000,
        3,
        |n| n,
        |&n| {
            black_box(run_rope_concat_index_drop(n).unwrap());
        },
    )
    .unwrap();
    let r4 = check_scaling(
        "rt_tuple_closure_lifecycle",
        3_000,
        3,
        |n| n,
        |&n| {
            black_box(run_tuple_closure_lifecycle(n).unwrap());
        },
    )
    .unwrap();
    for report in [r1, r2, r3, r4] {
        assert_preferred_scaling(&report);
    }
}
