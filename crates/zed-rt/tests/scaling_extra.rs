//! Hardware-PMU `1x -> 8x` scaling benchmarks for persistent vector slicing &
//! bulk construction, out-of-range PAM / disjoint PMap split short-circuits,
//! `PamTree::map_values`, `PamTree::sym_diff`, and canonical `f64` prefix scans.
//!
//! All fixtures are built outside the timed region and returned from measured
//! closures so teardown runs strictly after PMU and allocator counters stop.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{PamBudget, PamTree, RtError, RtHeap, SizeOnly, StdOrd, SumI64, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type SumTree = PamTree<i64, i64, SumI64>;

fn assert_report(
    report: &ScalingReport,
    expected_work: WorkExpectation,
    expected_bytes: BytesExpectation,
    max_work_ratio: f64,
    max_bytes_ratio: f64,
) -> Result<(), Box<dyn Error>> {
    eprintln!(
        "[scaling_extra] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_work(expected_work)?;
    report.assert_bytes(expected_bytes)?;
    assert!(
        !report.above_preferred,
        "report `{}` exceeded PREFERRED_RATIO ({PREFERRED_RATIO:.2}x): {report:?}",
        report.name
    );
    assert!(
        report.work_ratio <= max_work_ratio,
        "work ratio exceeded {max_work_ratio:.2}x in `{}`: {:.2}x",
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

struct HeapCollFixture {
    heap: RtHeap,
    primary: Word,
    secondary: Word,
    items: Vec<Word>,
    param: usize,
    produced: Vec<Word>,
}

impl Drop for HeapCollFixture {
    #[expect(
        unsafe_code,
        reason = "benchmark fixture releases own RtHeap Words outside measurement"
    )]
    fn drop(&mut self) {
        // SAFETY: Every Word stored in this fixture belongs exclusively to `self.heap`.
        unsafe {
            for w in self.produced.drain(..) {
                assert_eq!(self.heap.dec_rc(w), Ok(()));
            }
            for w in [self.primary, self.secondary] {
                if !w.is_unit() {
                    assert_eq!(self.heap.dec_rc(w), Ok(()));
                }
            }
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

#[expect(unsafe_code, reason = "benchmark fixture builds PVec on local RtHeap")]
fn setup_pvec_fixture(
    len: usize,
    param: usize,
    reserve_produced: usize,
) -> Result<HeapCollFixture, RtError> {
    let mut heap = RtHeap::new();
    let items: Vec<Word> = (0..len as i64).map(Word::int).collect();
    // SAFETY: All items are immediate integer Words allocated into local `heap`.
    let root = unsafe { heap.alloc_pvec(&items)? };
    Ok(HeapCollFixture {
        heap,
        primary: root,
        secondary: Word::unit(),
        items: Vec::new(),
        param,
        produced: Vec::with_capacity(reserve_produced),
    })
}

fn setup_bulk_items_fixture(n: usize) -> HeapCollFixture {
    let heap = RtHeap::new();
    let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
    HeapCollFixture {
        heap,
        primary: Word::unit(),
        secondary: Word::unit(),
        items,
        param: n,
        produced: Vec::with_capacity(1),
    }
}

#[expect(
    unsafe_code,
    reason = "benchmark fixture builds disjoint PMap pair on own RtHeap"
)]
fn setup_disjoint_pmap_fixture(n: usize, iters: usize) -> Result<HeapCollFixture, RtError> {
    let mut heap = RtHeap::new();
    // SAFETY: All PMap words belong exclusively to `heap`.
    unsafe {
        let mut big = heap.alloc_pmap_empty()?;
        for k in 0..n as i64 {
            big = heap.pmap_insert(big, Word::int(k), Word::int(k + 1))?;
        }
        let disjoint = heap.alloc_pmap(&[(Word::int(1_000_000), Word::int(7))])?;
        Ok(HeapCollFixture {
            heap,
            primary: big,
            secondary: disjoint,
            items: Vec::new(),
            param: n,
            produced: Vec::with_capacity(iters),
        })
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test benchmarks unsafe raw-Word RtHeap PVec and PMap APIs"
)]
fn zed_rt_extra_scaling_suite() -> Result<(), Box<dyn Error>> {
    // SAFETY: All Words belong to each fixture's local `RtHeap` and drop post-PMU.
    unsafe {
        // 1. Full-range `pvec_slice(0..n)` is O(1) with strictly zero heap allocations.
        let iters = 2_000usize;
        let r_full_slice = check_scaling_fresh(
            "rt_pvec_slice_full_zero_alloc",
            2_048,
            3,
            |n| setup_pvec_fixture(n, n, iters).expect("setup_pvec_fixture"),
            |mut fx| {
                let allocs_before = fx.heap.stats().total_allocs;
                let mut acc = 0u64;
                for _ in 0..iters {
                    let sl = fx
                        .heap
                        .pvec_slice(fx.primary, 0, fx.param as u64)
                        .expect("pvec_slice full");
                    assert_eq!(sl, fx.primary);
                    acc = acc.wrapping_add(fx.heap.pvec_len(sl).expect("pvec_len"));
                    fx.produced.push(sl);
                }
                assert_eq!(fx.heap.stats().total_allocs, allocs_before);
                (fx, acc)
            },
        )?;
        assert_report(
            &r_full_slice,
            WorkExpectation::Sublinear { max_ratio: 1.5 },
            BytesExpectation::ExpectZero,
            1.5,
            1.0,
        )?;

        // 2. Wide partial `pvec_slice(17..17+k)` promotes to chunk-tree and scales in O(log n)
        //    (<= 2.0x work and <= 2.0x bytes across k = 2_048 -> 16_384).
        let r_partial_slice = check_scaling_fresh(
            "rt_pvec_slice_partial_wide_log_n",
            2_048,
            3,
            |k| setup_pvec_fixture(20_000, k, 1).expect("setup_pvec_fixture"),
            |mut fx| {
                let start = 17u64;
                let end = start + fx.param as u64;
                let sl = fx
                    .heap
                    .pvec_slice(fx.primary, start, end)
                    .expect("pvec_slice partial");
                assert_eq!(fx.heap.pvec_len(sl).expect("pvec_len"), fx.param as u64);
                assert_eq!(
                    fx.heap.pvec_get(sl, 0).expect("first elem"),
                    Word::int(start as i64)
                );
                assert_eq!(
                    fx.heap
                        .pvec_get(sl, (fx.param - 1) as u64)
                        .expect("last elem"),
                    Word::int((end - 1) as i64)
                );
                fx.produced.push(sl);
                (fx, end)
            },
        )?;
        assert_report(
            &r_partial_slice,
            WorkExpectation::Sublinear { max_ratio: 2.0 },
            BytesExpectation::MustAllocate,
            2.0,
            2.0,
        )?;

        // 3. Bulk bottom-up `alloc_pvec(&items)` scales linearly O(n) (2_048 -> 16_384).
        let r_bulk = check_scaling_fresh(
            "rt_pvec_alloc_bulk_linear",
            2_048,
            3,
            setup_bulk_items_fixture,
            |mut fx| {
                let pv = fx.heap.alloc_pvec(&fx.items).expect("alloc_pvec bulk");
                assert_eq!(fx.heap.pvec_len(pv).expect("pvec_len"), fx.param as u64);
                assert_eq!(fx.heap.pvec_get(pv, 0).expect("first"), Word::int(0));
                assert_eq!(
                    fx.heap.pvec_get(pv, (fx.param - 1) as u64).expect("last"),
                    Word::int((fx.param - 1) as i64)
                );
                fx.produced.push(pv);
                let n = fx.param;
                (fx, n)
            },
        )?;
        assert_report(
            &r_bulk,
            WorkExpectation::Linear { min_ratio: 5.0 },
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            PREFERRED_RATIO,
        )?;
    }

    // 4. Out-of-range `PamTree::split_by_budgeted` short-circuits with ZERO allocations
    //    and O(log n) work (2_048 -> 16_384, <= 2.0x work, ExpectZero bytes).
    let split_iters = 2_000usize;
    let r_oob_split = check_scaling_fresh(
        "pam_split_by_out_of_range_zero_alloc",
        2_048,
        3,
        |n| {
            let tree: SumTree =
                PamTree::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1))).expect("build tree");
            let kept: Vec<(SumTree, SumTree)> = Vec::with_capacity(split_iters);
            (tree, n as i64, kept)
        },
        |(tree, len, mut kept)| {
            let mut local_b = PamBudget::new();
            let mut acc = 0u64;
            for i in 0..split_iters {
                let pivot = if i % 2 == 0 { -1 } else { len + 100 };
                let (l, found, r) = tree
                    .share()
                    .expect("share")
                    .split_by_budgeted(&StdOrd, &pivot, &mut Some(&mut local_b))
                    .expect("split_by_budgeted");
                assert!(found.is_none());
                acc = acc.wrapping_add(l.len()).wrapping_add(r.len());
                kept.push((l, r));
            }
            assert_eq!(local_b.stats().total_allocs, 0);
            (tree, kept, acc)
        },
    )?;
    assert_report(
        &r_oob_split,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        BytesExpectation::ExpectZero,
        2.0,
        1.0,
    )?;

    // SAFETY: Disjoint PMap fixtures own all their Words and release them post-PMU.
    unsafe {
        // 5. Out-of-range disjoint `pmap_diff` allocates strictly 1 PMap wrapper per call
        //    (0 PMapNodes) and runs in O(log n) work (<= 2.0x work, <= 1.2x bytes).
        let pmap_iters = 200usize;
        let r_disjoint_diff = check_scaling_fresh(
            "rt_pmap_disjoint_diff_sublinear",
            2_048,
            3,
            |n| setup_disjoint_pmap_fixture(n, pmap_iters).expect("setup_disjoint_pmap"),
            |mut fx| {
                let allocs_before = fx.heap.stats().total_allocs;
                let mut acc = 0u64;
                for _ in 0..pmap_iters {
                    let out = fx
                        .heap
                        .pmap_diff(fx.primary, fx.secondary)
                        .expect("pmap_diff disjoint");
                    let len = fx.heap.pmap_len(out).expect("pmap_len");
                    assert_eq!(len, fx.param as u64);
                    acc = acc.wrapping_add(len);
                    fx.produced.push(out);
                }
                assert_eq!(
                    fx.heap.stats().total_allocs - allocs_before,
                    pmap_iters as u64,
                    "disjoint pmap_diff must allocate only 1 wrapper per op (0 PMapNodes)"
                );
                (fx, acc)
            },
        )?;
        assert_report(
            &r_disjoint_diff,
            WorkExpectation::Sublinear { max_ratio: 2.0 },
            BytesExpectation::MustAllocate,
            2.0,
            1.2,
        )?;

        // 6. Out-of-range disjoint `pmap_union` runs in O(log n) work and O(log n) bytes (<= 2.0x).
        let r_disjoint_union = check_scaling_fresh(
            "rt_pmap_disjoint_union_sublinear",
            2_048,
            3,
            |n| setup_disjoint_pmap_fixture(n, pmap_iters).expect("setup_disjoint_pmap"),
            |mut fx| {
                let mut acc = 0u64;
                for _ in 0..pmap_iters {
                    let out = fx
                        .heap
                        .pmap_union(fx.primary, fx.secondary)
                        .expect("pmap_union disjoint");
                    let len = fx.heap.pmap_len(out).expect("pmap_len");
                    assert_eq!(len, (fx.param + 1) as u64);
                    acc = acc.wrapping_add(len);
                    fx.produced.push(out);
                }
                (fx, acc)
            },
        )?;
        assert_report(
            &r_disjoint_union,
            WorkExpectation::Sublinear { max_ratio: 2.0 },
            BytesExpectation::MustAllocate,
            2.0,
            2.0,
        )?;
    }

    // 7. `PamTree::map_values` scales linearly O(n) (2_048 -> 16_384, <= 9.0x work & bytes).
    let r_map = check_scaling_allocating(
        "pam_map_values_linear",
        2_048,
        3,
        |n| {
            PamTree::<i64, i64, SumI64>::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1)))
                .expect("build map tree")
        },
        |tree| {
            let mapped: SumTree = tree
                .map_values(|k, v| v.wrapping_mul(3).wrapping_add(*k))
                .expect("map_values");
            assert_eq!(mapped.len(), tree.len());
            let s = mapped.summary();
            (mapped, s)
        },
    )?;
    assert_report(
        &r_map,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 8. `PamTree::sym_diff` scales linearly O(n) on 50%-overlapping trees (2_048 -> 16_384).
    let r_sym_diff = check_scaling_allocating(
        "pam_sym_diff_linear",
        2_048,
        3,
        |n| {
            let half = (n / 2) as i64;
            let a: SumTree =
                PamTree::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1))).expect("build a");
            let b: SumTree = PamTree::from_sorted((0..n).map(|i| (half + i as i64, i as i64 + 1)))
                .expect("build b");
            (a, b, n as u64)
        },
        |(a, b, expected_len)| {
            let out = PamTree::sym_diff(a, b).expect("sym_diff");
            assert_eq!(out.len(), *expected_len);
            let s = out.summary();
            (out, s)
        },
    )?;
    assert_report(
        &r_sym_diff,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 9. `canonical_f64_prefix_scan_inclusive` scales linearly O(n) (2_048 -> 16_384).
    let build_f64_tree = |n: usize| {
        PamTree::<i64, f64, SizeOnly>::from_sorted((0..n).map(|i| {
            let v = match i % 4 {
                0 => 1e12,
                1 => 0.25,
                2 => -1e12,
                _ => 0.75,
            };
            (i as i64, v)
        }))
        .expect("build f64 tree")
    };
    let r_f64_inc = check_scaling_allocating(
        "canonical_f64_prefix_scan_inclusive",
        2_048,
        3,
        build_f64_tree,
        |tree| {
            let out = tree
                .canonical_f64_prefix_scan_inclusive(|_, v| *v)
                .expect("canonical_f64_prefix_scan_inclusive");
            assert_eq!(out.len(), tree.len());
            let last_bits = out.nth(out.len() - 1).expect("last entry").1.to_bits();
            (out, last_bits)
        },
    )?;
    assert_report(
        &r_f64_inc,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 10. `canonical_f64_prefix_scan_exclusive` scales linearly O(n) (2_048 -> 16_384).
    let r_f64_exc = check_scaling_allocating(
        "canonical_f64_prefix_scan_exclusive",
        2_048,
        3,
        build_f64_tree,
        |tree| {
            let out = tree
                .canonical_f64_prefix_scan_exclusive(|_, v| *v)
                .expect("canonical_f64_prefix_scan_exclusive");
            assert_eq!(out.len(), tree.len());
            assert_eq!(
                out.nth(0).expect("first entry").1.to_bits(),
                (-0.0f64).to_bits()
            );
            let last_bits = out.nth(out.len() - 1).expect("last entry").1.to_bits();
            (out, last_bits)
        },
    )?;
    assert_report(
        &r_f64_exc,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 11. Negative controls: O(n^2) CPU work and unexpected allocation under ExpectZero.
    let quad = check_scaling(
        "neg_control_quadratic_extra",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= 10.5),
        "expected quadratic control to fail WorkLimitExceeded, got: {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_control_expect_zero_extra",
        128,
        3,
        |n| n,
        |&n| vec![0u64; n],
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected ExpectZero negative control to fail UnexpectedAllocation"
    );
    Ok(())
}
