//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks and soundness
//! tests for `FlatMap`, `PMap`, `PVec`, and `PAM` hot paths, plus fail-closed
//! quadratic and allocation negative controls.
//!
//! Fixtures are constructed strictly outside measured closures and returned by
//! value so teardown executes strictly after PMU and allocator counters stop.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::{PamError, PamTree, RtError, RtHeap, SumI64, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type PamSum = PamTree<i64, i64, SumI64>;

const O1_MAX_RATIO: f64 = 1.5;
const OLOGN_MAX_RATIO: f64 = 2.0;
const HARD_LINEAR_MAX_RATIO: f64 = 10.5;

struct WordFixture {
    heap: RtHeap,
    root: Word,
}

impl Drop for WordFixture {
    #[expect(unsafe_code, reason = "fixture teardown outside timed closure")]
    fn drop(&mut self) {
        // SAFETY: `self.root` belongs exclusively to `self.heap`.
        assert_eq!(unsafe { self.heap.dec_rc(self.root) }, Ok(()));
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn log_report(r: &ScalingReport) {
    eprintln!(
        "[audit_rt_maps_pvec_pam_fastpath_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
    );
}

#[expect(unsafe_code, reason = "fixture setup outside timed closure")]
fn setup_map(n: usize, flat: bool) -> Result<WordFixture, RtError> {
    let mut heap = RtHeap::new();
    let mut root = if flat {
        heap.alloc_flat_map_empty()?
    } else {
        heap.alloc_pmap_empty()?
    };
    // SAFETY: immediate int keys and values on local `heap`.
    unsafe {
        for i in 0..n as i64 {
            let v = if flat { i * 5 + 1 } else { i * 3 + 7 };
            root = heap.pmap_insert(root, Word::int(i), Word::int(v))?;
        }
    }
    Ok(WordFixture { heap, root })
}

#[expect(unsafe_code, reason = "fixture setup outside timed closure")]
fn setup_pvec(n: usize) -> Result<WordFixture, RtError> {
    let mut heap = RtHeap::new();
    let mut root = heap.alloc_pvec_empty()?;
    // SAFETY: immediate int values on local `heap`.
    unsafe {
        for i in 0..n as i64 {
            root = heap.pvec_push(root, Word::int(i))?;
        }
    }
    Ok(WordFixture { heap, root })
}

fn setup_pam_sum(n: usize) -> Result<PamSum, PamError> {
    PamTree::from_sorted((0..n).map(|i| (i as i64, i as i64 + 1)))
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises FlatMap lookup")]
fn pmu_flat_map_lookup_o1_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "flat_map_lookup_o1_zero_alloc",
        1_024,
        3,
        |n| (setup_map(n, true), n),
        |(fx_res, n)| -> Result<(WordFixture, i64), RtError> {
            let fx = fx_res?;
            let mut acc = 0_i64;
            // SAFETY: `fx.root` is a live FlatMap on `fx.heap`.
            unsafe {
                for step in 0..1_024_usize {
                    let k = ((step * 997) % n) as i64;
                    if let Some(v) = fx.heap.pmap_get(fx.root, Word::int(k))? {
                        acc = acc.wrapping_add(v.as_int().unwrap_or(0));
                    }
                }
            }
            Ok(black_box((fx, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= O1_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises FlatMap build")]
fn pmu_flat_map_unique_build_linear() -> TestRes {
    let rep = check_scaling_fresh(
        "flat_map_unique_build_linear",
        1_024,
        3,
        |n| (RtHeap::new(), n),
        |(mut heap, n)| -> Result<WordFixture, RtError> {
            let mut root = heap.alloc_flat_map_empty()?;
            // SAFETY: immediate int keys and values on `heap`.
            unsafe {
                for i in 0..n as i64 {
                    root = heap.pmap_insert(root, Word::int(i), Word::int(i * 3))?;
                }
            }
            Ok(black_box(WordFixture { heap, root }))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= HARD_LINEAR_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "measured closure exercises FlatMap RC==1 overwrite"
)]
fn pmu_flat_map_unique_overwrite_o1_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "flat_map_unique_overwrite_o1_zero_alloc",
        1_024,
        3,
        |n| (setup_map(n, true), n),
        |(fx_res, n)| -> Result<WordFixture, RtError> {
            let mut fx = fx_res?;
            // SAFETY: `fx.root` is uniquely owned (`rc == 1`) FlatMap on `fx.heap`.
            unsafe {
                for step in 0..1_024_usize {
                    let k = ((step * 613) % n) as i64;
                    fx.root = fx
                        .heap
                        .pmap_insert(fx.root, Word::int(k), Word::int(step as i64))?;
                }
            }
            Ok(black_box(fx))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= O1_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises PVec RC==1 push")]
fn pmu_pvec_unique_push_linear() -> TestRes {
    let rep = check_scaling_fresh(
        "pvec_unique_push_linear",
        2_048,
        3,
        |n| (RtHeap::new(), n),
        |(mut heap, n)| -> Result<WordFixture, RtError> {
            let mut root = heap.alloc_pvec_empty()?;
            // SAFETY: immediate int values on `heap`.
            unsafe {
                for i in 0..n as i64 {
                    root = heap.pvec_push(root, Word::int(i))?;
                }
            }
            Ok(black_box(WordFixture { heap, root }))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises PVec RC==1 get/set")]
fn pmu_pvec_unique_get_set_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "pvec_unique_get_set_zero_alloc",
        1_024,
        3,
        |n| (setup_pvec(n), n),
        |(fx_res, n)| -> Result<(WordFixture, i64), RtError> {
            let mut fx = fx_res?;
            let mut acc = 0_i64;
            // SAFETY: `fx.root` is uniquely owned (`rc == 1`) PVec on `fx.heap`.
            unsafe {
                for step in 0..1_024_usize {
                    let idx = ((step * 389) % n) as u64;
                    let cur = fx.heap.pvec_get(fx.root, idx)?.as_int().unwrap_or(0);
                    acc = acc.wrapping_add(cur);
                    fx.root = fx.heap.pvec_set(fx.root, idx, Word::int(cur + 1))?;
                }
            }
            Ok(black_box((fx, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= OLOGN_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises PVec RC==1 pop")]
fn pmu_pvec_unique_pop_linear_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "pvec_unique_pop_linear_zero_alloc",
        1_024,
        3,
        |n| (setup_pvec(n), n),
        |(fx_res, n)| -> Result<(WordFixture, i64), RtError> {
            let mut fx = fx_res?;
            let mut acc = 0_i64;
            // SAFETY: `fx.root` is uniquely owned (`rc == 1`) PVec on `fx.heap`.
            unsafe {
                for _ in 0..n {
                    let (next, popped) = fx.heap.pvec_pop(fx.root)?;
                    fx.root = next;
                    acc = acc.wrapping_add(popped.as_int().unwrap_or(0));
                }
            }
            Ok(black_box((fx, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises PMap lookup")]
fn pmu_pmap_lookup_ologn_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "pmap_lookup_ologn_zero_alloc",
        1_024,
        3,
        |n| (setup_map(n, false), n),
        |(fx_res, n)| -> Result<(WordFixture, i64), RtError> {
            let fx = fx_res?;
            let mut acc = 0_i64;
            // SAFETY: `fx.root` is a live PMap on `fx.heap`.
            unsafe {
                for step in 0..1_024_usize {
                    let k = ((step * 997) % n) as i64;
                    if let Some(v) = fx.heap.pmap_get(fx.root, Word::int(k))? {
                        acc = acc.wrapping_add(v.as_int().unwrap_or(0));
                    }
                }
            }
            Ok(black_box((fx, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= OLOGN_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "measured closure exercises PMap RC==1 build")]
fn pmu_pmap_unique_insert_nlogn() -> TestRes {
    let rep = check_scaling_fresh(
        "pmap_unique_insert_nlogn",
        1_024,
        3,
        |n| (RtHeap::new(), n),
        |(mut heap, n)| -> Result<WordFixture, RtError> {
            let mut root = heap.alloc_pmap_empty()?;
            // SAFETY: immediate int keys and values on `heap`.
            unsafe {
                for i in 0..n as i64 {
                    root = heap.pmap_insert(root, Word::int(i), Word::int(i * 2))?;
                }
            }
            Ok(black_box(WordFixture { heap, root }))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= HARD_LINEAR_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_pam_range_summary_ologn_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "pam_range_summary_ologn_zero_alloc",
        1_024,
        3,
        |n| (setup_pam_sum(n), n),
        |(tree_res, n)| -> Result<(PamSum, i128), PamError> {
            let tree = tree_res?;
            let mut acc = 0_i128;
            for step in 0..1_024_usize {
                let lo = ((step * 313) % (n / 2)) as i64;
                let hi = lo + (n / 3) as i64;
                acc = acc.wrapping_add(tree.range_summary(&lo, &hi));
            }
            Ok(black_box((tree, acc)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= OLOGN_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_pam_union_nlogn() -> TestRes {
    let rep = check_scaling_fresh(
        "pam_union_nlogn",
        1_024,
        3,
        |n| {
            let a = PamSum::from_sorted((0..n).map(|i| ((i as i64) * 2, i as i64)));
            let b = PamSum::from_sorted((0..n).map(|i| ((i as i64) * 2 + 1, i as i64)));
            (a, b)
        },
        |(a_res, b_res)| -> Result<(PamSum, PamSum, PamSum), PamError> {
            let (a, b) = (a_res?, b_res?);
            let u = PamTree::union_with(&a, &b, |_, l, r| l + r)?;
            Ok(black_box((a, b, u)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= HARD_LINEAR_MAX_RATIO,
        "ratio {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "verifies FlatMap, PVec, PMap persistence and RC reuse"
)]
fn soundness_persistence_and_zero_leak() -> TestRes {
    let mut heap = RtHeap::new();
    let mut fm = heap.alloc_flat_map_empty()?;
    let mut pv = heap.alloc_pvec_empty()?;
    let mut pm = heap.alloc_pmap_empty()?;
    // SAFETY: all words are owned by `heap` and released before drop.
    unsafe {
        for i in 0..128_i64 {
            fm = heap.pmap_insert(fm, Word::int(i), Word::int(i * 10))?;
            pv = heap.pvec_push(pv, Word::int(i))?;
            pm = heap.pmap_insert(pm, Word::int(i), Word::int(i * 7))?;
        }
        heap.inc_rc(fm)?;
        heap.inc_rc(pv)?;
        heap.inc_rc(pm)?;
        let fm2 = heap.pmap_insert(fm, Word::int(5), Word::int(999))?;
        let pv2 = heap.pvec_set(pv, 5, Word::int(888))?;
        let pm2 = heap.pmap_insert(pm, Word::int(5), Word::int(777))?;
        assert_eq!(heap.pmap_get(fm, Word::int(5))?, Some(Word::int(50)));
        assert_eq!(heap.pmap_get(fm2, Word::int(5))?, Some(Word::int(999)));
        assert_eq!(heap.pvec_get(pv, 5)?, Word::int(5));
        assert_eq!(heap.pvec_get(pv2, 5)?, Word::int(888));
        assert_eq!(heap.pmap_get(pm, Word::int(5))?, Some(Word::int(35)));
        assert_eq!(heap.pmap_get(pm2, Word::int(5))?, Some(Word::int(777)));
        assert!(heap.flat_map_to_pmap(pv).is_err());
        for w in [fm, fm2, pv, pv2, pm, pm2] {
            heap.dec_rc(w)?;
        }
    }
    assert_eq!(heap.live_objects(), 0);
    let t = setup_pam_sum(64)?;
    let expected: i128 = (10_i128..=19).map(|i| i + 1).sum();
    assert_eq!(t.range_summary(&10, &19), expected);
    Ok(())
}

#[test]
fn pmu_neg_ctrl_quadratic_rejected() -> TestRes {
    let res = check_scaling_fresh(
        "neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(res, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}

#[test]
fn pmu_neg_ctrl_unexpected_alloc_rejected() -> TestRes {
    let rep = check_scaling_fresh(
        "neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |n| black_box((0..n as u64).collect::<Vec<u64>>()),
    )?;
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn pmu_neg_ctrl_unexpected_zero_bytes_rejected() -> TestRes {
    let rep = check_scaling_fresh(
        "neg_ctrl_unexpected_zero_bytes",
        512,
        3,
        |n| n,
        |n| black_box((0..n as u64).fold(0_u64, |a, i| a.wrapping_add(black_box(i)))),
    )?;
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
