//! 1x-vs-8x scaling benchmarks for `R3-01` persistent collections (`pvec`, `pmap`,
//! `pset`, zero-copy `Bytes`, and exact `Range`), enforcing `<= 9.0x` on retired
//! instructions and heap bytes (including `1.00x` Perceus reuse bytes on unique updates).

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
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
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

fn run_pvec_push_get_pop(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let mut v = heap.alloc_pvec_empty()?;
    for i in 0..n as i64 {
        v = heap.pvec_push(v, Word::int(i))?;
    }
    let mut acc = 0i64;
    for i in 0..n as u64 {
        let idx = (i.wrapping_mul(37)) % (n as u64);
        acc = acc.wrapping_add(heap.pvec_get(v, idx)?.as_int().unwrap_or(0));
    }
    for _ in 0..n {
        let (next, popped) = heap.pvec_pop(v)?;
        acc = acc.wrapping_add(popped.as_int().unwrap_or(0));
        v = next;
    }
    heap.dec_rc(v)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(acc)
}

fn run_pvec_perceus_unique_set(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let base_len = 2_048usize;
    let items: Vec<Word> = (0..base_len as i64).map(Word::int).collect();
    let mut v = heap.alloc_pvec(&items)?;
    let allocs_before = heap.stats().total_allocs;
    for i in 0..n {
        let idx = ((i.wrapping_mul(131)) % base_len) as u64;
        v = heap.pvec_set(v, idx, Word::int(i as i64))?;
    }
    assert_eq!(heap.stats().total_allocs, allocs_before);
    let out = heap.pvec_get(v, 0)?.as_int().unwrap_or(0);
    heap.dec_rc(v)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(out)
}

fn run_pvec_shared_persistent_set(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let base_len = 2_048usize;
    let items: Vec<Word> = (0..base_len as i64).map(Word::int).collect();
    let v0 = heap.alloc_pvec(&items)?;
    let mut acc = 0i64;
    for i in 0..n {
        heap.inc_rc(v0)?;
        let idx = ((i.wrapping_mul(97)) % base_len) as u64;
        let v1 = heap.pvec_set(v0, idx, Word::int(i as i64))?;
        acc = acc.wrapping_add(heap.pvec_get(v1, idx)?.as_int().unwrap_or(0));
        heap.dec_rc(v1)?;
    }
    heap.dec_rc(v0)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(acc)
}

fn run_pmap_insert_lookup_remove(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let mut m = heap.alloc_pmap_empty()?;
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for i in 0..n as i64 {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let key = (seed >> 16) as i64;
        m = heap.pmap_insert(m, Word::int(key), Word::int(i))?;
    }
    let mut acc = 0i64;
    for (k, v) in heap.pmap_entries(m)? {
        acc = acc
            .wrapping_add(k.as_int().unwrap_or(0))
            .wrapping_add(v.as_int().unwrap_or(0));
    }
    seed = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..(n / 2) {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let key = (seed >> 16) as i64;
        if let Some(v) = heap.pmap_get(m, Word::int(key))? {
            acc = acc.wrapping_add(v.as_int().unwrap_or(0));
        }
        let (next, _) = heap.pmap_remove(m, Word::int(key))?;
        m = next;
    }
    heap.dec_rc(m)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(acc)
}

fn run_pmap_perceus_unique_update(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let base_keys = 1_024i64;
    let mut m = heap.alloc_pmap_empty()?;
    for k in 0..base_keys {
        m = heap.pmap_insert(m, Word::int(k), Word::int(k))?;
    }
    let allocs_before = heap.stats().total_allocs;
    for i in 0..n as i64 {
        let k = (i.wrapping_mul(37)) % base_keys;
        m = heap.pmap_insert(m, Word::int(k), Word::int(i))?;
    }
    assert_eq!(heap.stats().total_allocs, allocs_before);
    let out = heap
        .pmap_get(m, Word::int(0))?
        .and_then(Word::as_int)
        .unwrap_or(0);
    heap.dec_rc(m)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(out)
}

fn run_pset_algebra(n: usize) -> Result<u64, RtError> {
    let mut heap = RtHeap::new();
    let mut a = heap.alloc_pset_empty()?;
    let mut b = heap.alloc_pset_empty()?;
    let half = (n / 2) as i64;
    for i in 0..n as i64 {
        a = heap.pset_insert(a, Word::int(i))?;
        b = heap.pset_insert(b, Word::int(i + half))?;
    }
    let u = heap.pset_union(a, b)?;
    let inter = heap.pset_intersect(a, b)?;
    let diff = heap.pset_diff(a, b)?;
    let total = heap.pset_len(u)? + heap.pset_len(inter)? + heap.pset_len(diff)?;
    for w in [a, b, u, inter, diff] {
        heap.dec_rc(w)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(total)
}

fn run_bytes_zero_copy_reuse_slice(n: usize) -> Result<u64, RtError> {
    let mut heap = RtHeap::new();
    let buf_data = vec![0x5au8; 262_144];
    let full = heap.alloc_bytes(&buf_data)?;
    let mut sub = heap.bytes_slice(full, 0, buf_data.len())?;
    let allocs_before = heap.stats().total_allocs;
    let mut acc = 0u64;
    for i in 0..n {
        let len = heap.bytes_len(sub)?;
        sub = heap.bytes_slice_or_reuse(sub, 1, len - 1)?;
        acc = acc.wrapping_add(u64::from(heap.bytes_get(sub, i % heap.bytes_len(sub)?)?));
    }
    assert_eq!(heap.stats().total_allocs, allocs_before);
    heap.dec_rc(sub)?;
    heap.dec_rc(full)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(acc)
}

fn run_range_index_and_iter(n: usize) -> Result<i64, RtError> {
    let mut heap = RtHeap::new();
    let open = heap.alloc_range_open(10, 3)?;
    let mut acc = 0i64;
    for i in 0..n as u64 {
        let v = heap.range_get(open, i)?;
        acc = acc.wrapping_add(v);
        if heap.range_contains(open, v)? {
            acc = acc.wrapping_add(1);
        }
    }
    let finite = heap.range_slice(open, 0, Some(n as u64))?;
    for v in heap.range_iter(finite)? {
        acc = acc.wrapping_add(v);
    }
    heap.dec_rc(finite)?;
    heap.dec_rc(open)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(acc)
}

#[test]
fn zed_rt_collections_scaling_suite() {
    let reports = [
        check_scaling(
            "rt_pvec_push_get_pop",
            4_000,
            3,
            |n| n,
            |&n| {
                black_box(run_pvec_push_get_pop(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_pvec_perceus_unique_set",
            16_000,
            3,
            |n| n,
            |&n| {
                black_box(run_pvec_perceus_unique_set(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_pvec_shared_persistent_set",
            2_000,
            3,
            |n| n,
            |&n| {
                black_box(run_pvec_shared_persistent_set(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_pmap_insert_lookup_remove",
            8_000,
            3,
            |n| n,
            |&n| {
                black_box(run_pmap_insert_lookup_remove(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_pmap_perceus_unique_update",
            8_000,
            3,
            |n| n,
            |&n| {
                black_box(run_pmap_perceus_unique_update(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_pset_algebra",
            1_000,
            3,
            |n| n,
            |&n| {
                black_box(run_pset_algebra(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_bytes_zero_copy_reuse_slice",
            10_000,
            3,
            |n| n,
            |&n| {
                black_box(run_bytes_zero_copy_reuse_slice(n).unwrap());
            },
        )
        .unwrap(),
        check_scaling(
            "rt_range_index_and_iter",
            8_000,
            3,
            |n| n,
            |&n| {
                black_box(run_range_index_and_iter(n).unwrap());
            },
        )
        .unwrap(),
    ];

    for report in &reports {
        assert_preferred_scaling(report);
    }
    // Explicitly confirm 1.00x bytes on Perceus unique update & zero-copy reuse loops!
    assert_eq!(reports[1].bytes_ratio, Some(1.0));
    assert_eq!(reports[4].bytes_ratio, Some(1.0));
    assert_eq!(reports[6].bytes_ratio, Some(1.0));
    assert_eq!(reports[7].bytes_ratio, Some(1.0));
}
