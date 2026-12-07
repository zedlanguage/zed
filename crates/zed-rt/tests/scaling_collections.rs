//! 1x-vs-8x scaling benchmarks for `R3-01` persistent collections (`pvec`, `pmap`,
//! `pset`, zero-copy `Bytes`, and exact `Range`), enforcing `<= 9.0x` on retired
//! instructions and heap bytes (and `<= 2.0x` on sublinear `O(m log(n/m + 1))` algebra).
//!
//! All fixtures are constructed strictly outside the timed region and returned by value
//! from measured closures so `Drop` / `dec_rc` teardown and leak assertions execute
//! strictly after PMU and allocator counters stop.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn require_int(w: Word) -> Result<i64, RtError> {
    w.as_int()
        .ok_or_else(|| RtError::NotHeapPtr { tag: w.tag() })
}

fn assert_preferred_scaling(
    report: &ScalingReport,
    expected_bytes: BytesExpectation,
    max_bytes_ratio: f64,
) -> TestRes {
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
    report.assert_bytes(expected_bytes)?;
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
    Ok(())
}

struct SingleWordFixture {
    heap: RtHeap,
    root: Word,
    aux: Word,
    size: usize,
    produced: Vec<Word>,
}

impl Drop for SingleWordFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own RtHeap Words outside measurement"
    )]
    fn drop(&mut self) {
        // SAFETY: Every Word stored in this fixture belongs to `self.heap`.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            for w in [self.root, self.aux] {
                if !w.is_unit() {
                    assert_eq!(self.heap.dec_rc(w), Ok(()));
                }
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn setup_empty_pvec_fixture(n: usize) -> Result<SingleWordFixture, RtError> {
    let mut heap = RtHeap::new();
    let root = heap.alloc_pvec_empty()?;
    Ok(SingleWordFixture {
        heap,
        root,
        aux: Word::unit(),
        size: n,
        produced: Vec::new(),
    })
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pvec_push_get_pop(mut fx: SingleWordFixture) -> Result<(SingleWordFixture, i64), RtError> {
    // SAFETY: Test operates on live Words allocated in `fx.heap`.
    unsafe {
        let n = fx.size;
        for i in 0..n as i64 {
            fx.root = fx.heap.pvec_push(fx.root, Word::int(i))?;
        }
        let mut acc = 0i64;
        for i in 0..n as u64 {
            let idx = (i.wrapping_mul(37)) % (n as u64);
            let elem = require_int(fx.heap.pvec_get(fx.root, idx)?)?;
            acc = acc.wrapping_add(elem);
        }
        for _ in 0..n {
            let (next, popped) = fx.heap.pvec_pop(fx.root)?;
            acc = acc.wrapping_add(require_int(popped)?);
            fx.root = next;
        }
        Ok((fx, acc))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_pvec_fixture(n: usize, reserve_produced: usize) -> Result<SingleWordFixture, RtError> {
    let mut heap = RtHeap::new();
    let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
    // SAFETY: All items are immediate integer Words allocated into local `heap`.
    let v = unsafe { heap.alloc_pvec(&items)? };
    Ok(SingleWordFixture {
        heap,
        root: v,
        aux: Word::unit(),
        size: n,
        produced: Vec::with_capacity(reserve_produced),
    })
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pvec_perceus_unique_set(
    mut fx: SingleWordFixture,
) -> Result<(SingleWordFixture, i64), RtError> {
    // SAFETY: Test operates on live Words allocated in `fx.heap`.
    unsafe {
        let allocs_before = fx.heap.stats().total_allocs;
        for i in 0..fx.size {
            let idx = ((i.wrapping_mul(131)) % fx.size) as u64;
            fx.root = fx.heap.pvec_set(fx.root, idx, Word::int(i as i64))?;
        }
        assert_eq!(fx.heap.stats().total_allocs, allocs_before);
        let out = require_int(fx.heap.pvec_get(fx.root, 0)?)?;
        Ok((fx, out))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pvec_shared_persistent_set_ops(
    mut fx: SingleWordFixture,
    ops: usize,
) -> Result<(SingleWordFixture, i64), RtError> {
    // SAFETY: Test operates on live Words allocated in `fx.heap`.
    unsafe {
        let mut acc = 0i64;
        for i in 0..ops {
            fx.heap.inc_rc(fx.root)?;
            let idx = ((i.wrapping_mul(97)) % fx.size) as u64;
            let v1 = fx.heap.pvec_set(fx.root, idx, Word::int(i as i64))?;
            let readback = require_int(fx.heap.pvec_get(v1, idx)?)?;
            assert_eq!(readback, i as i64);
            acc = acc.wrapping_add(readback);
            fx.produced.push(v1);
        }
        Ok((fx, acc))
    }
}

fn setup_empty_pmap_fixture(n: usize) -> Result<SingleWordFixture, RtError> {
    let mut heap = RtHeap::new();
    let root = heap.alloc_pmap_empty()?;
    Ok(SingleWordFixture {
        heap,
        root,
        aux: Word::unit(),
        size: n,
        produced: Vec::new(),
    })
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pmap_insert_lookup_remove(
    mut fx: SingleWordFixture,
) -> Result<(SingleWordFixture, i64), RtError> {
    // SAFETY: Test operates on live Words allocated in `fx.heap`.
    unsafe {
        let n = fx.size;
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for i in 0..n as i64 {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let key = (seed >> 16) as i64;
            fx.root = fx.heap.pmap_insert(fx.root, Word::int(key), Word::int(i))?;
        }
        let mut acc = 0i64;
        for (k, v) in fx.heap.pmap_entries(fx.root)? {
            acc = acc
                .wrapping_add(require_int(k)?)
                .wrapping_add(require_int(v)?);
        }
        seed = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..(n / 2) {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let key = (seed >> 16) as i64;
            let v = fx
                .heap
                .pmap_get(fx.root, Word::int(key))?
                .ok_or(RtError::NotHeapPtr { tag: 0 })?;
            acc = acc.wrapping_add(require_int(v)?);
            let (next, _) = fx.heap.pmap_remove(fx.root, Word::int(key))?;
            fx.root = next;
        }
        Ok((fx, acc))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_pmap_fixture(n: usize) -> Result<SingleWordFixture, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut m = heap.alloc_pmap_empty()?;
        for k in 0..n as i64 {
            m = heap.pmap_insert(m, Word::int(k), Word::int(k))?;
        }
        Ok(SingleWordFixture {
            heap,
            root: m,
            aux: Word::unit(),
            size: n,
            produced: Vec::new(),
        })
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pmap_perceus_unique_update_ops(
    mut fx: SingleWordFixture,
    ops: i64,
) -> Result<(SingleWordFixture, i64), RtError> {
    // SAFETY: Test operates on live Words allocated in `fx.heap`.
    unsafe {
        let map_len = fx.size as i64;
        let allocs_before = fx.heap.stats().total_allocs;
        for i in 0..ops {
            let k = (i.wrapping_mul(37)) % map_len;
            fx.root = fx.heap.pmap_insert(fx.root, Word::int(k), Word::int(i))?;
        }
        assert_eq!(fx.heap.stats().total_allocs, allocs_before);
        let found = fx
            .heap
            .pmap_get(fx.root, Word::int(0))?
            .ok_or(RtError::NotHeapPtr { tag: 0 })?;
        let out = require_int(found)?;
        Ok((fx, out))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_pset_algebra_fixture(n: usize) -> Result<SingleWordFixture, RtError> {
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
        Ok(SingleWordFixture {
            heap,
            root: a,
            aux: b,
            size: n,
            produced: Vec::with_capacity(3),
        })
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_pset_algebra(mut fx: SingleWordFixture) -> Result<(SingleWordFixture, u64), RtError> {
    // SAFETY: `fx.root` and `fx.aux` belong exclusively to `fx.heap`.
    unsafe {
        let u = fx.heap.pset_union(fx.root, fx.aux)?;
        let inter = fx.heap.pset_intersect(fx.root, fx.aux)?;
        let diff = fx.heap.pset_diff(fx.root, fx.aux)?;
        let total = fx.heap.pset_len(u)? + fx.heap.pset_len(inter)? + fx.heap.pset_len(diff)?;
        fx.produced.push(u);
        fx.produced.push(inter);
        fx.produced.push(diff);
        Ok((fx, total))
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_bytes_fixture(n: usize) -> Result<SingleWordFixture, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let buf_data = vec![0x5au8; n * 4];
        let full = heap.alloc_bytes(&buf_data)?;
        let sub = heap.bytes_slice(full, 0, buf_data.len())?;
        Ok(SingleWordFixture {
            heap,
            root: sub,
            aux: full,
            size: n,
            produced: Vec::new(),
        })
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_bytes_zero_copy_reuse_slice(
    mut fx: SingleWordFixture,
) -> Result<(SingleWordFixture, u64), RtError> {
    // SAFETY: Test operates on live Words allocated in `fx.heap`.
    unsafe {
        let allocs_before = fx.heap.stats().total_allocs;
        let mut acc = 0u64;
        for i in 0..fx.size {
            let len = fx.heap.bytes_len(fx.root)?;
            fx.root = fx.heap.bytes_slice_or_reuse(fx.root, 1, len - 1)?;
            let b = fx
                .heap
                .bytes_get(fx.root, i % fx.heap.bytes_len(fx.root)?)?;
            assert_eq!(b, 0x5a);
            acc = acc.wrapping_add(u64::from(b));
        }
        assert_eq!(fx.heap.stats().total_allocs, allocs_before);
        Ok((fx, acc))
    }
}

fn setup_range_fixture(n: usize) -> Result<SingleWordFixture, RtError> {
    let mut heap = RtHeap::new();
    let open = heap.alloc_range_open(10, 3)?;
    Ok(SingleWordFixture {
        heap,
        root: open,
        aux: Word::unit(),
        size: n,
        produced: Vec::with_capacity(1),
    })
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_range_index_and_iter(
    mut fx: SingleWordFixture,
) -> Result<(SingleWordFixture, i64), RtError> {
    // SAFETY: `fx.root` belongs exclusively to `fx.heap`.
    unsafe {
        let mut acc = 0i64;
        for i in 0..fx.size as u64 {
            let v = fx.heap.range_get(fx.root, i)?;
            acc = acc.wrapping_add(v);
            assert!(fx.heap.range_contains(fx.root, v)?);
            acc = acc.wrapping_add(1);
        }
        let finite = fx.heap.range_slice(fx.root, 0, Some(fx.size as u64))?;
        for v in fx.heap.range_iter(finite)? {
            acc = acc.wrapping_add(v);
        }
        fx.produced.push(finite);
        Ok((fx, acc))
    }
}

struct SublinearCollFixture {
    heap: RtHeap,
    small: Word,
    big: Word,
    n: usize,
    m: usize,
    produced: Vec<Word>,
}

impl Drop for SublinearCollFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own RtHeap Words outside measurement"
    )]
    fn drop(&mut self) {
        // SAFETY: Every produced Word, `small`, and `big` belong to `self.heap`.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            assert_eq!(self.heap.dec_rc(self.small), Ok(()));
            assert_eq!(self.heap.dec_rc(self.big), Ok(()));
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn setup_sublinear_coll_fixture(
    is_set: bool,
    n: usize,
    m: usize,
    iters: usize,
) -> Result<SublinearCollFixture, RtError> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let stride = (n / m.max(1)).max(1) as i64;
        let (small, big) = if is_set {
            let mut big = heap.alloc_pset_empty()?;
            for k in 0..n as i64 {
                big = heap.pset_insert(big, Word::int(k))?;
            }
            let mut small = heap.alloc_pset_empty()?;
            for i in 0..m {
                let k = if i % 2 == 0 {
                    i as i64 * stride
                } else {
                    (n as i64) + i as i64 * 3 + 1
                };
                small = heap.pset_insert(small, Word::int(k))?;
            }
            (small, big)
        } else {
            let mut big = heap.alloc_pmap_empty()?;
            for k in 0..n as i64 {
                big = heap.pmap_insert(big, Word::int(k), Word::int(k + 1))?;
            }
            let mut small = heap.alloc_pmap_empty()?;
            for i in 0..m {
                let k = if i % 2 == 0 {
                    i as i64 * stride
                } else {
                    (n as i64) + i as i64 * 3 + 1
                };
                small = heap.pmap_insert(small, Word::int(k), Word::int(i as i64 + 7))?;
            }
            (small, big)
        };
        Ok(SublinearCollFixture {
            heap,
            small,
            big,
            n,
            m,
            produced: Vec::with_capacity(iters),
        })
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn run_sublinear_coll_op(
    mut fx: SublinearCollFixture,
    is_set: bool,
    small_left: bool,
    op_kind: u8,
    iters: usize,
) -> Result<(SublinearCollFixture, u64), RtError> {
    // SAFETY: `fx.small` and `fx.big` are live collections in `fx.heap`.
    unsafe {
        let (a, b) = if small_left {
            (fx.small, fx.big)
        } else {
            (fx.big, fx.small)
        };
        let expected_len = match op_kind {
            0 => (fx.n + fx.m / 2) as u64,
            1 => (fx.m / 2) as u64,
            _ if small_left => (fx.m / 2) as u64,
            _ => (fx.n - fx.m / 2) as u64,
        };
        let mut acc = 0u64;
        for _ in 0..iters {
            let out = match (is_set, op_kind) {
                (false, 0) => fx.heap.pmap_union(a, b)?,
                (false, 1) => fx.heap.pmap_intersect(a, b)?,
                (false, _) => fx.heap.pmap_diff(a, b)?,
                (true, 0) => fx.heap.pset_union(a, b)?,
                (true, 1) => fx.heap.pset_intersect(a, b)?,
                (true, _) => fx.heap.pset_diff(a, b)?,
            };
            let len = if is_set {
                fx.heap.pset_len(out)?
            } else {
                fx.heap.pmap_len(out)?
            };
            assert_eq!(len, expected_len);
            acc = acc.wrapping_add(len);
            fx.produced.push(out);
        }
        Ok((fx, acc))
    }
}

#[test]
fn rt_pvec_push_get_pop_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "rt_pvec_push_get_pop",
        4_000,
        3,
        setup_empty_pvec_fixture,
        |fx_res| -> Result<(SingleWordFixture, i64), RtError> { run_pvec_push_get_pop(fx_res?) },
    )?;
    assert_preferred_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO)
}

#[test]
fn rt_pvec_perceus_unique_and_shared_set_scaling() -> TestRes {
    let r_uniq = check_scaling_fresh(
        "rt_pvec_perceus_unique_set",
        2_048,
        3,
        |n| setup_pvec_fixture(n, 0),
        |fx_res| -> Result<(SingleWordFixture, i64), RtError> {
            run_pvec_perceus_unique_set(fx_res?)
        },
    )?;
    assert_preferred_scaling(&r_uniq, BytesExpectation::ExpectZero, 3.0)?;

    let r_shared_size = check_scaling_fresh(
        "rt_pvec_shared_persistent_set_by_size",
        2_048,
        3,
        |n| setup_pvec_fixture(n, 4_000),
        |fx_res| -> Result<(SingleWordFixture, i64), RtError> {
            run_pvec_shared_persistent_set_ops(fx_res?, 4_000)
        },
    )?;
    assert_preferred_scaling(&r_shared_size, BytesExpectation::MustAllocate, 2.0)?;
    r_shared_size.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;

    let r_shared_ops = check_scaling_fresh(
        "rt_pvec_shared_persistent_set_ops",
        2_000,
        3,
        |ops| (setup_pvec_fixture(4_096, ops), ops),
        |(fx_res, ops)| -> Result<(SingleWordFixture, i64), RtError> {
            run_pvec_shared_persistent_set_ops(fx_res?, ops)
        },
    )?;
    assert_preferred_scaling(
        &r_shared_ops,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
    )
}

#[test]
fn rt_pmap_crud_and_perceus_unique_update_scaling() -> TestRes {
    let r_crud = check_scaling_fresh(
        "rt_pmap_insert_lookup_remove",
        8_000,
        3,
        setup_empty_pmap_fixture,
        |fx_res| -> Result<(SingleWordFixture, i64), RtError> {
            run_pmap_insert_lookup_remove(fx_res?)
        },
    )?;
    assert_preferred_scaling(&r_crud, BytesExpectation::MustAllocate, PREFERRED_RATIO)?;

    let r_uniq_size = check_scaling_fresh(
        "rt_pmap_perceus_unique_update_by_size",
        2_048,
        3,
        setup_pmap_fixture,
        |fx_res| -> Result<(SingleWordFixture, i64), RtError> {
            run_pmap_perceus_unique_update_ops(fx_res?, 16_000)
        },
    )?;
    assert_preferred_scaling(&r_uniq_size, BytesExpectation::ExpectZero, 2.0)?;
    r_uniq_size.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;

    let r_uniq_ops = check_scaling_fresh(
        "rt_pmap_perceus_unique_update_ops",
        4_000,
        3,
        |ops| (setup_pmap_fixture(2_048), ops as i64),
        |(fx_res, ops)| -> Result<(SingleWordFixture, i64), RtError> {
            run_pmap_perceus_unique_update_ops(fx_res?, ops)
        },
    )?;
    assert_preferred_scaling(&r_uniq_ops, BytesExpectation::ExpectZero, 2.0)
}

#[test]
fn rt_pset_bytes_and_range_scaling() -> TestRes {
    let r_pset = check_scaling_fresh(
        "rt_pset_algebra",
        1_000,
        3,
        setup_pset_algebra_fixture,
        |fx_res| -> Result<(SingleWordFixture, u64), RtError> { run_pset_algebra(fx_res?) },
    )?;
    assert_preferred_scaling(&r_pset, BytesExpectation::MustAllocate, PREFERRED_RATIO)?;

    let r_bytes = check_scaling_fresh(
        "rt_bytes_zero_copy_reuse_slice",
        4_096,
        3,
        setup_bytes_fixture,
        |fx_res| -> Result<(SingleWordFixture, u64), RtError> {
            run_bytes_zero_copy_reuse_slice(fx_res?)
        },
    )?;
    assert_preferred_scaling(&r_bytes, BytesExpectation::ExpectZero, 1.15)?;

    let r_range = check_scaling_fresh(
        "rt_range_index_and_iter",
        8_000,
        3,
        setup_range_fixture,
        |fx_res| -> Result<(SingleWordFixture, i64), RtError> { run_range_index_and_iter(fx_res?) },
    )?;
    assert_preferred_scaling(&r_range, BytesExpectation::MustAllocate, 1.15)?;
    assert_eq!(r_range.bytes_ratio, Some(1.0));
    Ok(())
}

#[test]
fn rt_pmap_pset_sublinear_algebra_scaling() -> TestRes {
    let sublinear_cases: [(&str, bool, bool, u8); 12] = [
        ("rt_pmap_union_sublinear_small_left", false, true, 0),
        ("rt_pmap_union_sublinear_big_left", false, false, 0),
        ("rt_pmap_intersect_sublinear_small_left", false, true, 1),
        ("rt_pmap_intersect_sublinear_big_left", false, false, 1),
        ("rt_pmap_diff_sublinear_small_left", false, true, 2),
        ("rt_pmap_diff_sublinear_big_left", false, false, 2),
        ("rt_pset_union_sublinear_small_left", true, true, 0),
        ("rt_pset_union_sublinear_big_left", true, false, 0),
        ("rt_pset_intersect_sublinear_small_left", true, true, 1),
        ("rt_pset_intersect_sublinear_big_left", true, false, 1),
        ("rt_pset_diff_sublinear_small_left", true, true, 2),
        ("rt_pset_diff_sublinear_big_left", true, false, 2),
    ];
    let iters = 80usize;
    for (name, is_set, small_left, op_kind) in sublinear_cases {
        let rep = check_scaling_fresh(
            name,
            2_048,
            3,
            |n| setup_sublinear_coll_fixture(is_set, n, 16, iters),
            |fx_res| -> Result<(SublinearCollFixture, u64), RtError> {
                run_sublinear_coll_op(fx_res?, is_set, small_left, op_kind, iters)
            },
        )?;
        assert_preferred_scaling(&rep, BytesExpectation::MustAllocate, 2.0)?;
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    }
    Ok(())
}

#[test]
fn rt_collections_scaling_negative_controls() -> TestRes {
    let neg_sub = check_scaling(
        "collections_neg_linear_for_sublinear",
        512,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| black_box(xs.iter().copied().fold(0i64, i64::wrapping_add)),
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "collections_neg_alloc_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
