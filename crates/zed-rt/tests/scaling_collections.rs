//! 1x-vs-8x scaling benchmarks for `R3-01` persistent collections (`pvec`, `pmap`,
//! `pset`, zero-copy `Bytes`, and exact `Range`), enforcing `<= 9.0x` on retired
//! instructions and heap bytes.
//!
//! Collection and buffer sizes scale `n -> 8n` *alongside* operations (constructed
//! outside the timed region via [`zed_benchkit::check_scaling_fresh`]) so any
//! `O(N)` full-copy or linear-scan regression explodes to `~64x` instead of being
//! masked by constant-size fixtures.

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn require_int(w: Word) -> Result<i64, RtError> {
    w.as_int()
        .ok_or_else(|| RtError::NotHeapPtr { tag: w.tag() })
}

fn assert_preferred_scaling(
    report: &ScalingReport,
    expected_bytes: BytesExpectation,
    max_bytes_ratio: f64,
) {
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
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "work ratio exceeded {PREFERRED_RATIO:.1}x in `{}`: {:.2}x",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes_ratio,
            "bytes ratio exceeded {max_bytes_ratio:.2}x in `{}`: {:.2}x",
            report.name,
            br
        );
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pvec_push_get_pop(n: usize) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut v = heap.alloc_pvec_empty()?;
        for i in 0..n as i64 {
            v = heap.pvec_push(v, Word::int(i))?;
        }
        let mut acc = 0i64;
        for i in 0..n as u64 {
            let idx = (i.wrapping_mul(37)) % (n as u64);
            let elem = require_int(heap.pvec_get(v, idx)?)?;
            acc = acc.wrapping_add(elem);
        }
        for _ in 0..n {
            let (next, popped) = heap.pvec_pop(v)?;
            acc = acc.wrapping_add(require_int(popped)?);
            v = next;
        }
        heap.dec_rc(v)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_pvec_fixture(n: usize) -> Result<(RtHeap, Word, usize), RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
        let v = heap.alloc_pvec(&items)?;
        Ok((heap, v, n))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pvec_perceus_unique_set(
    (mut heap, mut v, n): (RtHeap, Word, usize),
) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let allocs_before = heap.stats().total_allocs;
        for i in 0..n {
            let idx = ((i.wrapping_mul(131)) % n) as u64;
            v = heap.pvec_set(v, idx, Word::int(i as i64))?;
        }
        // Proves strictly zero RtHeap object allocations across all `n` updates on size-`n` PVec!
        assert_eq!(heap.stats().total_allocs, allocs_before);
        let out = require_int(heap.pvec_get(v, 0)?)?;
        heap.dec_rc(v)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(out)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pvec_shared_persistent_set_ops(
    (mut heap, v0, base_len): (RtHeap, Word, usize),
    ops: usize,
) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut acc = 0i64;
        for i in 0..ops {
            heap.inc_rc(v0)?;
            let idx = ((i.wrapping_mul(97)) % base_len) as u64;
            let v1 = heap.pvec_set(v0, idx, Word::int(i as i64))?;
            let readback = require_int(heap.pvec_get(v1, idx)?)?;
            assert_eq!(readback, i as i64);
            acc = acc.wrapping_add(readback);
            heap.dec_rc(v1)?;
        }
        heap.dec_rc(v0)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pmap_insert_lookup_remove(n: usize) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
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
                .wrapping_add(require_int(k)?)
                .wrapping_add(require_int(v)?);
        }
        seed = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..(n / 2) {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let key = (seed >> 16) as i64;
            let v = heap
                .pmap_get(m, Word::int(key))?
                .ok_or(RtError::NotHeapPtr { tag: 0 })?;
            acc = acc.wrapping_add(require_int(v)?);
            let (next, _) = heap.pmap_remove(m, Word::int(key))?;
            m = next;
        }
        heap.dec_rc(m)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_pmap_fixture(n: usize) -> Result<(RtHeap, Word, i64), RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut m = heap.alloc_pmap_empty()?;
        for k in 0..n as i64 {
            m = heap.pmap_insert(m, Word::int(k), Word::int(k))?;
        }
        Ok((heap, m, n as i64))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pmap_perceus_unique_update_ops(
    (mut heap, mut m, map_len): (RtHeap, Word, i64),
    ops: i64,
) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let allocs_before = heap.stats().total_allocs;
        for i in 0..ops {
            let k = (i.wrapping_mul(37)) % map_len;
            m = heap.pmap_insert(m, Word::int(k), Word::int(i))?;
        }
        // Proves strictly zero RtHeap object allocations across all `ops` updates on size-`map_len` PMap!
        assert_eq!(heap.stats().total_allocs, allocs_before);
        let found = heap
            .pmap_get(m, Word::int(0))?
            .ok_or(RtError::NotHeapPtr { tag: 0 })?;
        let out = require_int(found)?;
        heap.dec_rc(m)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(out)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pset_algebra(n: usize) -> Result<u64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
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
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_bytes_fixture(n: usize) -> Result<(RtHeap, Word, Word, usize), RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        // Backing buffer size scales 8x WITH `n` (`4 * n` bytes: 16 KiB -> 128 KiB).
        let buf_data = vec![0x5au8; n * 4];
        let full = heap.alloc_bytes(&buf_data)?;
        let sub = heap.bytes_slice(full, 0, buf_data.len())?;
        Ok((heap, full, sub, n))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_bytes_zero_copy_reuse_slice(
    (mut heap, full, mut sub, n): (RtHeap, Word, Word, usize),
) -> Result<u64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let allocs_before = heap.stats().total_allocs;
        let mut acc = 0u64;
        for i in 0..n {
            let len = heap.bytes_len(sub)?;
            sub = heap.bytes_slice_or_reuse(sub, 1, len - 1)?;
            let b = heap.bytes_get(sub, i % heap.bytes_len(sub)?)?;
            assert_eq!(b, 0x5a);
            acc = acc.wrapping_add(u64::from(b));
        }
        // Proves strictly zero RtHeap object allocations across all `n` zero-copy slices!
        assert_eq!(heap.stats().total_allocs, allocs_before);
        heap.dec_rc(sub)?;
        heap.dec_rc(full)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_range_index_and_iter(n: usize) -> Result<i64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let open = heap.alloc_range_open(10, 3)?;
        let mut acc = 0i64;
        for i in 0..n as u64 {
            let v = heap.range_get(open, i)?;
            acc = acc.wrapping_add(v);
            assert!(heap.range_contains(open, v)?);
            acc = acc.wrapping_add(1);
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
}

#[test]
fn zed_rt_collections_scaling_suite() {
    let r_push = check_scaling_allocating(
        "rt_pvec_push_get_pop",
        4_000,
        3,
        |n| n,
        |&n| run_pvec_push_get_pop(n).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_push, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    // Collection size AND update count both scale `2_048 -> 16_384` with strictly zero
    // allocations (`0 -> 0` B, including zero-allocation intrusive teardown).
    let r_pvec_uniq = check_scaling_fresh(
        "rt_pvec_perceus_unique_set",
        2_048,
        3,
        |n| setup_pvec_fixture(n).unwrap(),
        |fixture| run_pvec_perceus_unique_set(fixture).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_pvec_uniq, BytesExpectation::ExpectZero, 3.0);

    // Shared persistent `pvec_set` scaled by **collection size `N` (`2_048 -> 16_384`)**
    // at fixed 4_000 updates: proves genuine `O(log_32 N)` structural sharing (`<= 2.0x`
    // work AND bytes — an `O(N)` full-copy bug explodes to `8.0x` and fails immediately!).
    let r_pvec_shared_size = check_scaling_fresh(
        "rt_pvec_shared_persistent_set_by_size",
        2_048,
        3,
        |n| setup_pvec_fixture(n).unwrap(),
        |fixture| run_pvec_shared_persistent_set_ops(fixture, 4_000).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_pvec_shared_size, BytesExpectation::MustAllocate, 2.0);
    assert!(
        r_pvec_shared_size.work_ratio <= 2.0,
        "shared persistent pvec_set must be sublinear O(log_32 N) in size: {:.2}x",
        r_pvec_shared_size.work_ratio
    );

    // Shared persistent `pvec_set` scaled by **operation count (`2_000 -> 16_000`)** on a
    // 4_096-element 3-level trie (`<= 9.0x` work and bytes).
    let r_pvec_shared_ops = check_scaling_fresh(
        "rt_pvec_shared_persistent_set_ops",
        2_000,
        3,
        |ops| (setup_pvec_fixture(4_096).unwrap(), ops),
        |(fixture, ops)| run_pvec_shared_persistent_set_ops(fixture, ops).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(
        &r_pvec_shared_ops,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
    );

    let r_pmap_crud = check_scaling_allocating(
        "rt_pmap_insert_lookup_remove",
        8_000,
        3,
        |n| n,
        |&n| run_pmap_insert_lookup_remove(n).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(
        &r_pmap_crud,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
    );

    // Perceus unique `pmap_insert` scaled by **map size `N` (`2_048 -> 16_384`)** at fixed
    // 16_000 updates with strictly zero allocations (`0 -> 0` B): proves genuine `O(log N)`
    // AVL descent (`<= 2.0x` work — any `O(N)` full-copy or linear scan explodes to `~8.0x`).
    let r_pmap_uniq_size = check_scaling_fresh(
        "rt_pmap_perceus_unique_update_by_size",
        2_048,
        3,
        |n| setup_pmap_fixture(n).unwrap(),
        |fixture| run_pmap_perceus_unique_update_ops(fixture, 16_000).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_pmap_uniq_size, BytesExpectation::ExpectZero, 2.0);
    assert!(
        r_pmap_uniq_size.work_ratio <= 2.0,
        "unique pmap_insert must be sublinear O(log N) in map size: {:.2}x",
        r_pmap_uniq_size.work_ratio
    );

    // Perceus unique `pmap_insert` scaled by **operation count (`4_000 -> 32_000`)** on a
    // 2_048-entry map with strictly zero allocations (`<= 9.0x` work, `0 -> 0` B).
    let r_pmap_uniq_ops = check_scaling_fresh(
        "rt_pmap_perceus_unique_update_ops",
        4_000,
        3,
        |ops| (setup_pmap_fixture(2_048).unwrap(), ops as i64),
        |(fixture, ops)| run_pmap_perceus_unique_update_ops(fixture, ops).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_pmap_uniq_ops, BytesExpectation::ExpectZero, 2.0);

    let r_pset = check_scaling_allocating(
        "rt_pset_algebra",
        1_000,
        3,
        |n| n,
        |&n| run_pset_algebra(n).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_pset, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    // Backing buffer (16 KiB -> 128 KiB) AND slice ops (4_096 -> 32_768) both scale 8x
    // with strictly zero allocations (`0 -> 0` B, including zero-allocation intrusive teardown).
    let r_bytes = check_scaling_fresh(
        "rt_bytes_zero_copy_reuse_slice",
        4_096,
        3,
        |n| setup_bytes_fixture(n).unwrap(),
        |fixture| run_bytes_zero_copy_reuse_slice(fixture).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_bytes, BytesExpectation::ExpectZero, 1.15);

    let r_range = check_scaling_allocating(
        "rt_range_index_and_iter",
        8_000,
        3,
        |n| n,
        |&n| run_range_index_and_iter(n).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_range, BytesExpectation::MustAllocate, 1.15);
    assert_eq!(r_range.bytes_ratio, Some(1.0));

    // Symmetric O(m log(n/m + 1)) pmap algebra in `(small, big)` order
    // (fixed m = 16, n = 2_048 -> 16_384, <= 2.0x work & bytes!).
    let r_pmap_sub = check_scaling_fresh(
        "rt_pmap_sublinear_small_left",
        2_048,
        3,
        |n| setup_pmap_sublinear_fixture(n, 16).unwrap(),
        |fixture| run_pmap_sublinear_small_left(fixture).unwrap(),
    )
    .unwrap();
    assert_preferred_scaling(&r_pmap_sub, BytesExpectation::MustAllocate, 2.0);
    assert!(
        r_pmap_sub.work_ratio <= 2.0,
        "small-left pmap algebra must be sublinear O(m log(n/m + 1)): {:.2}x",
        r_pmap_sub.work_ratio
    );
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_pmap_sublinear_fixture(
    n: usize,
    m: usize,
) -> Result<(RtHeap, Word, Word, usize, usize), RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut big = heap.alloc_pmap_empty()?;
        for k in 0..n as i64 {
            big = heap.pmap_insert(big, Word::int(k), Word::int(k + 1))?;
        }
        let mut small = heap.alloc_pmap_empty()?;
        let stride = (n / m.max(1)).max(1) as i64;
        for i in 0..m {
            let k = if i % 2 == 0 {
                i as i64 * stride
            } else {
                (n as i64) + i as i64 * 3 + 1
            };
            small = heap.pmap_insert(small, Word::int(k), Word::int(i as i64 + 7))?;
        }
        Ok((heap, small, big, n, m))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pmap_sublinear_small_left(
    (mut heap, small, big, n, m): (RtHeap, Word, Word, usize, usize),
) -> Result<u64, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut acc = 0u64;
        for _ in 0..80 {
            let u = heap.pmap_union(small, big)?;
            let inter = heap.pmap_intersect(small, big)?;
            let diff = heap.pmap_diff(small, big)?;
            assert_eq!(heap.pmap_len(u)?, (n + m / 2) as u64);
            assert_eq!(heap.pmap_len(inter)?, (m / 2) as u64);
            assert_eq!(heap.pmap_len(diff)?, (m / 2) as u64);
            acc = acc
                .wrapping_add(heap.pmap_len(u)?)
                .wrapping_add(heap.pmap_len(inter)?)
                .wrapping_add(heap.pmap_len(diff)?);
            heap.dec_rc(u)?;
            heap.dec_rc(inter)?;
            heap.dec_rc(diff)?;
        }
        heap.dec_rc(small)?;
        heap.dec_rc(big)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(acc)
    }
}
